import ApproxQFT.Proofs.CoreSummary

namespace ArithmeticAQFT.Comparison
open Shor Submission

/-- The registration supplies the immutable configuration, physical layout, compiler,
precision and global capacity. The caller supplies one allowance triple for the entire list. -/
structure Frame where
  base : Registered
  qft : ℚ
  arithmetic : ℚ
  total : ℚ

structure Candidate where
  label : String
  work : FourierChoice
  dataCarry : FourierChoice
  scratch : FourierChoice
  deriving Repr

def Candidate.uniform (label : String) (c : FourierChoice) : Candidate := ⟨label, c, c, c⟩

def Candidate.choice (k : Candidate) : Role → FourierChoice
  | .work => k.work
  | .dataCarry => k.dataCarry
  | .scratch => k.scratch

def Frame.template (f : Frame) (k : Candidate) : Template :=
  { f.base.template with
    policy := ⟨f.base.template.policy.compiler, k.choice⟩
    qftAllowance := f.qft
    arithmeticAllowance := f.arithmetic
    coreAllowance := f.total }

inductive Rejection where
  | zeroParameter (site : Site)
  | shortReserve (site : Site) (required available : ℕ)
  | qftBudget (achieved allowance : ℚ)
  | negativeArithmetic (allowance : ℚ)
  | arithmeticBudget (requiredSquared allowanceSquared : ℚ)
  | totalBudget (allocated allowance : ℚ)
  deriving DecidableEq, Repr

/-- Use the selected policy's two pool sizes at the actual active width, before pool selection. -/
def checkSite (L : PhaseProductLowerer) (s : Site) (r : ExtReg) : FourierChoice → Option Rejection
  | .exact => none
  | .classic n | .directCT n => if 1 ≤ n then none else some (.zeroParameter s)
  | .arithmeticCT n =>
    if 1 ≤ n then
      let need := tableWorkspaceNeed L n r.width
      if need.1 + need.2 ≤ r.capacity then none
      else some (.shortReserve s (need.1 + need.2) r.capacity)
    else some (.zeroParameter s)

theorem checkSite_eq_none_iff (L : PhaseProductLowerer) (s : Site) (r : ExtReg) (c : FourierChoice) :
    checkSite L s r c = none ↔ c.Fits L r := by
  have cap (n : ℕ) : TableReserveOK L n r ↔
      (tableWorkspaceNeed L n r.width).1 + (tableWorkspaceNeed L n r.width).2 ≤ r.capacity :=
    ⟨fun h => h.reserve_large_enough, fun h => ⟨h⟩⟩
  cases c with
  | exact => simp [checkSite, FourierChoice.Fits, FourierChoice.ParameterOK, FourierChoice.ReserveFits]
  | classic n | directCT n =>
    by_cases h : 1 ≤ n <;>
      simp [checkSite, h, FourierChoice.Fits, FourierChoice.ParameterOK,
        FourierChoice.ReserveFits, PositiveParameter]
  | arithmeticCT n =>
    by_cases positive : 1 ≤ n
    · by_cases enough : (tableWorkspaceNeed L n r.width).1 + (tableWorkspaceNeed L n r.width).2 ≤ r.capacity <;>
        simp only [checkSite, positive, ite_true, enough, ite_false, FourierChoice.Fits,
          FourierChoice.ParameterOK, FourierChoice.ReserveFits, PositiveParameter, cap,
          and_true, and_false, Option.some_ne_none, iff_self]
    · simp only [checkSite, positive, ite_false, FourierChoice.Fits, FourierChoice.ParameterOK,
        PositiveParameter, false_and, Option.some_ne_none, iff_self]

private def firstIssue (test : Site → Option Rejection) : List Site → Option Rejection
  | [] => none
  | s :: ss => (test s).orElse fun _ => firstIssue test ss

private theorem firstIssue_none (test : Site → Option Rejection) (ss : List Site) :
    firstIssue test ss = none ↔ ∀ s ∈ ss, test s = none := by
  induction ss with
  | nil => simp [firstIssue]
  | cons s ss ih =>
    cases h : test s <;> simp [firstIssue, h, ih]

private def siteIssue (t : Template) := firstIssue (fun s =>
  checkSite t.policy.compiler s (siteRegister t.ctx s) (t.policy.choice (siteRole s))) coreSites

private theorem siteIssue_none (t : Template) : siteIssue t = none ↔
    ∀ s, (t.policy.choice (siteRole s)).Fits t.policy.compiler (siteRegister t.ctx s) := by
  simp only [siteIssue, firstIssue_none, checkSite_eq_none_iff]
  exact ⟨fun h s => h s (by cases s <;> simp [coreSites]), fun h s _ => h s⟩

private def budgetIssue (t : Template) : Option Rejection :=
  let achieved := coreQFTBudget t.policy t.ctx
  if achieved > t.qftAllowance then some (.qftBudget achieved t.qftAllowance)
  else if t.arithmeticAllowance < 0 then some (.negativeArithmetic t.arithmeticAllowance)
  else if 3200 * t.eta > t.arithmeticAllowance ^ 2 then
    some (.arithmeticBudget (3200 * t.eta) (t.arithmeticAllowance ^ 2))
  else if t.qftAllowance + t.arithmeticAllowance > t.coreAllowance then
    some (.totalBudget (t.qftAllowance + t.arithmeticAllowance) t.coreAllowance)
  else none

private theorem budgetIssue_none (t : Template) : budgetIssue t = none ↔ t.budgetOK = true := by
  simp only [budgetIssue, Template.budgetOK, decide_eq_true_eq]
  repeat' split <;> simp_all

def validate (t : Template) : Option Rejection :=
  (siteIssue t).orElse fun _ => budgetIssue t

theorem validate_eq_none_iff (t : Template) : validate t = none ↔
    (∀ s, (t.policy.choice (siteRole s)).Fits t.policy.compiler (siteRegister t.ctx s)) ∧
    t.budgetOK = true := by
  rw [← siteIssue_none, ← budgetIssue_none]
  cases h : siteIssue t <;> simp [validate, h]

/-- Every admitted row is indexed by its fixed inputs and exact candidate. -/
structure Accepted (f : Frame) (k : Candidate) where
  registered : Registered
  sameTemplate : registered.template = f.template k

private theorem admitted (f : Frame) (k : Candidate) (h : validate (f.template k) = none) :
    Nonempty (Admission (f.template k)) := by
  obtain ⟨a⟩ := f.base.certificate
  obtain ⟨fits, budget⟩ := (validate_eq_none_iff _).mp h
  exact ⟨{
    cfg := a.cfg
    sameContext := a.sameContext
    admissible := a.admissible
    isolated := a.isolated
    fits := fits
    capacity := f.base.capacity
    budget := budget }⟩

def check (f : Frame) (k : Candidate) : Except Rejection (Accepted f k) :=
  match h : validate (f.template k) with
  | some why => .error why
  | none => .ok ⟨⟨f.template k, f.base.capacity, admitted f k h⟩, rfl⟩

theorem Accepted.summary_models {f k} (row : Accepted f k) (P : ShorLoweringPolicy)
    (hA : f.base.template.policy.compiler = PhaseProductLowerer.ofPolicy P) :
    SignedPhaseSummary.Models (CoreSummary.total (f.template k).policy f.base.template.ctx)
      f.base.template.policy.compiler.policy row.registered.circuit := by
  have h := row.registered.summary_models P (by rw [row.sameTemplate]; exact hA)
  rw [row.sameTemplate] at h
  exact h

set_option maxRecDepth 8192 in
/-- The selected circuit meets the shared total allowance against the *base* configuration's
ideal gate. The base admission identifies that configuration, including its multiplier. -/
theorem Accepted.sound {f k} (row : Accepted f k) (baseAdmission : Admission f.base.template)
    {ψ} (hψ : ψ ∈ coreInputCode f.base.template.ctx) :
    ‖Model.evalLG row.registered.circuit ψ - Model.evalG baseAdmission.cfg.idealGate ψ‖ ≤
      (f.total : ℝ) * ‖ψ‖ := by
  obtain ⟨⟨t, hw, cert⟩, eq⟩ := row
  change t = f.template k at eq
  subst t
  obtain ⟨a⟩ := cert
  let sameCfg : Admission (f.template k) := {
    cfg := baseAdmission.cfg
    sameContext := baseAdmission.sameContext
    admissible := baseAdmission.admissible
    isolated := baseAdmission.isolated
    fits := a.fits
    capacity := hw
    budget := a.budget }
  exact Registered.circuit_sound (r := ⟨f.template k, hw, ⟨a⟩⟩) sameCfg hψ

end ArithmeticAQFT.Comparison
