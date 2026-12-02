import Hybrid.Construction
import Hybrid.Step3
import ApproxQFT.Integration.CoreValidity

namespace Hybrid

open Shor ArithmeticAQFT

/-- Bounded division by two, on classical public modulus data only. -/
def valuationFuel : Nat → Nat → Nat
  | 0, _ => 0
  | fuel+1, n => if n = 0 then 0 else
      if n % 2 = 0 then 1 + valuationFuel fuel (n/2) else 0

theorem valuation_factor (d N : Nat) (hN : 0 < N) (hfit : N < 2^d) :
    ∃ m, 0 < m ∧ m % 2 = 1 ∧ N = 2^(valuationFuel d N) * m ∧ valuationFuel d N < d := by
  induction d generalizing N with
  | zero => simp at hfit; omega
  | succ d ih =>
    have hn : N ≠ 0 := by omega
    by_cases he : N % 2 = 0
    · have hhalf : 0 < N/2 := by omega
      have hbound : N/2 < 2^d := by rw [pow_succ] at hfit; omega
      obtain ⟨m, hm, ho, hfact, hv⟩ := ih (N/2) hhalf hbound
      have hdef : valuationFuel (d+1) N = 1 + valuationFuel d (N/2) := by
        simp [valuationFuel, hn, he]
      refine ⟨m, hm, ho, ?_, ?_⟩
      · rw [hdef]
        calc
          N = 2 * (N/2) := by omega
          _ = 2 * (2^(valuationFuel d (N/2)) * m) := congrArg (2*·) hfact
          _ = 2^(1+valuationFuel d (N/2)) * m := by rw [pow_add]; ring
      · rw [hdef]; omega
    · refine ⟨N, hN, ?_, ?_, ?_⟩
      · have := Nat.mod_lt N (by decide : 0 < 2)
        omega
      · simp [valuationFuel, hn, he]
      · simp [valuationFuel, hn, he]

theorem valuation_quotient (d N : Nat) (hN : 0 < N) (hfit : N < 2^d) :
    let v := valuationFuel d N
    let M := N / 2^v
    0 < M ∧ Odd (M : ℤ) ∧ N = 2^v*M ∧ v < d := by
  obtain ⟨m, hm, ho, hf, hv⟩ := valuation_factor d N hN hfit
  have hp : 0 < 2^(valuationFuel d N) := by positivity
  have hq : N / 2^(valuationFuel d N) = m := by
    calc
      _ = (2^(valuationFuel d N)*m) / 2^(valuationFuel d N) := congrArg (· / 2^(valuationFuel d N)) hf
      _ = _ := Nat.mul_div_right _ hp
  have hOdd : Odd (m : ℤ) := by
    refine ⟨(m/2 : Nat), ?_⟩
    exact_mod_cast (show m = 2 * (m/2) + 1 by omega)
  simpa only [hq] using And.intro hm (And.intro hOdd (And.intro hf hv))

/-- The strictly fitting factoring profile. Upstream's actual precision
and reserve information remains in the original ModMulConfig. -/
def FactoringProfile (ctx : ArithmeticContext) : Prop :=
  2 ≤ ctx.data.width ∧ ctx.N < ASize ctx.data.active

def dataTop (ctx : ArithmeticContext) : Nat := ctx.data.reserve.qubits[0]!
def step4Helper (ctx : ArithmeticContext) : Nat := ctx.work.reserve.qubits[0]!
def step3Helper (ctx : ArithmeticContext) : Nat := ctx.work.active.qubits[0]!

theorem getElem!_zero_mem (xs : List Nat) (h : 0 < xs.length) : xs[0]! ∈ xs := by
  rw [getElem!_pos xs 0 h]
  exact List.getElem_mem h

theorem dataTop_mem (ctx : ArithmeticContext) : dataTop ctx ∈ ctx.data.reserve.qubits := by
  apply getElem!_zero_mem
  have h := ctx.hworkspace.1
  change 2 ≤ ctx.data.reserve.qubits.length at h
  omega

theorem step4Helper_mem (ctx : ArithmeticContext) : step4Helper ctx ∈ ctx.work.reserve.qubits := by
  apply getElem!_zero_mem
  exact ctx.hworkspace.2.1

private theorem work_at_least_data {η : ℝ} (cfg : ModMulConfig η) :
    (configContext cfg).data.width ≤ (configContext cfg).work.width := by
  have he := cfg.env.precision.2.2
  change (configContext cfg).work.width = (configContext cfg).data.width + algorithm1ExtraBits η at he
  omega

theorem step3Helper_mem {η : ℝ} (cfg : ModMulConfig η) (profile : FactoringProfile (configContext cfg)) :
    step3Helper (configContext cfg) ∈ (configContext cfg).work.active.qubits := by
  apply getElem!_zero_mem
  have hp := profile.1
  have hw := work_at_least_data cfg
  change 0 < (configContext cfg).work.width
  omega

private theorem take_first (xs : List Nat) (h : 0 < xs.length) : xs.take 1 = [xs[0]!] := by
  cases xs with
  | nil => simp at h
  | cons q qs => simp

theorem dataCarry_qubits (ctx : ArithmeticContext) :
    (ctx.data.grow 1).active.qubits = ctx.data.active.qubits ++ [dataTop ctx] := by
  change ctx.data.active.qubits ++ ctx.data.reserve.qubits.take 1 = _
  have h := ctx.hworkspace.1
  change 2 ≤ ctx.data.reserve.qubits.length at h
  rw [take_first _ (by omega)]
  rfl

def valuation (ctx : ArithmeticContext) := valuationFuel ctx.data.width ctx.N
def oddPart (ctx : ArithmeticContext) := ctx.N / 2^valuation ctx
def splitIndex (ctx : ArithmeticContext) := ctx.work.width - valuation ctx

theorem splitIndex_take_append_drop (ctx : ArithmeticContext) :
    (ctx.work.active.take (splitIndex ctx)).qubits ++ (ctx.work.active.drop (splitIndex ctx)).qubits =
      ctx.work.active.qubits := List.take_append_drop _ _

private theorem owned_laws (ctx : ArithmeticContext) :
    ctx.flag ≠ dataTop ctx ∧ ctx.flag ≠ step4Helper ctx ∧ ctx.flag ∉ ctx.work.active.qubits ∧
    ctx.flag ∉ ctx.data.active.qubits ∧
    dataTop ctx ≠ step4Helper ctx ∧ dataTop ctx ∉ ctx.work.active.qubits ∧
    dataTop ctx ∉ ctx.data.active.qubits ∧ step4Helper ctx ∉ ctx.work.active.qubits ∧
    step4Helper ctx ∉ ctx.data.active.qubits ∧
    ctx.work.active.qubits.Disjoint ctx.data.active.qubits := by
  have hD : ∀ {q}, q ∈ ctx.data.ownedQubits → q ≠ ctx.flag := by
    intro q hq he
    apply ctx.hstep4.flag_not_data
    rw [Gate.ExtReg.ownedQubits_grow, ← he]
    exact hq
  have hW : ∀ {q}, q ∈ ctx.work.ownedQubits → q ≠ ctx.flag :=
    fun hq he => ctx.hstep4.flag_not_work (he ▸ hq)
  have hdis := ctx.hworkspace.2.2
  have hd := dataTop_mem ctx
  have hw := step4Helper_mem ctx
  refine ⟨(hD (List.mem_append_right _ hd)).symm, (hW (List.mem_append_right _ hw)).symm,
    fun h => hW (List.mem_append_left _ h) rfl, fun h => hD (List.mem_append_left _ h) rfl,
    ?_, ?_, fun h => ctx.data.active_reserve_disjoint h hd,
    fun h => ctx.work.active_reserve_disjoint h hw, ?_, ?_⟩
  · intro he
    exact hdis (List.mem_append_right _ hd) (he ▸ List.mem_append_right _ hw)
  · intro h
    exact hdis (List.mem_append_right _ hd) (List.mem_append_left _ h)
  · intro h
    exact hdis (List.mem_append_left _ h) (List.mem_append_right _ hw)
  · intro q hq hd'
    exact hdis (List.mem_append_left _ hd') (List.mem_append_left _ hq)

def coreLayout (ctx : ArithmeticContext) : Layout where
  lowWork := ctx.work.active.take (splitIndex ctx)
  highWork := ctx.work.active.drop (splitIndex ctx)
  data := ctx.data.active
  top := dataTop ctx
  helper := step4Helper ctx
  flag := ctx.flag
  distinct := by
    rw [splitIndex_take_append_drop]
    obtain ⟨a,b,c,d,e,f,g,h,i,j⟩ := owned_laws ctx
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, ?_⟩⟩⟩
    · simp only [List.mem_cons, List.mem_append, not_or]; exact ⟨a,b,c,d⟩
    · simp only [List.mem_cons, List.mem_append, not_or]; exact ⟨e,f,g⟩
    · simp only [List.mem_append, not_or]; exact ⟨h,i⟩
    · exact List.Nodup.append ctx.work.active.nodup ctx.data.active.nodup j

private theorem reg_ext {r s : Reg} (h : r.qubits = s.qubits) : r = s := by
  cases r
  cases s
  cases h
  rfl

theorem coreLayout_fullData (ctx : ArithmeticContext) :
    (coreLayout ctx).fullData = (ctx.data.grow 1).active :=
  reg_ext (by rw [Layout.fullData_qubits, dataCarry_qubits]; rfl)

theorem coreLayout_work (ctx : ArithmeticContext) :
    (coreLayout ctx).work = ctx.work.active :=
  reg_ext (by exact splitIndex_take_append_drop ctx)

theorem coreLayout_admitted {η : ℝ} (cfg : ModMulConfig η) (profile : FactoringProfile (configContext cfg)) :
    let ctx := configContext cfg
    StreamAdmission (coreLayout ctx) ctx.N (oddPart ctx) := by
  let ctx := configContext cfg
  have hp := cfg.env.modulus_gt_one
  have hN : 0 < ctx.N := by exact Nat.zero_lt_of_lt hp
  have hf := profile.2
  change ctx.N < 2^ctx.data.width at hf
  obtain ⟨hm, ho, he, hv⟩ := valuation_quotient ctx.data.width ctx.N hN hf
  have hw : ctx.data.width ≤ ctx.work.width := work_at_least_data cfg
  have hs : valuation ctx ≤ ctx.work.width := by
    change valuation ctx < ctx.data.width at hv
    omega
  have hh : (coreLayout ctx).highWork.width = valuation ctx := by
    change (ctx.work.active.qubits.drop (ctx.work.width-valuation ctx)).length = _
    rw [List.length_drop]
    change ctx.work.width - (ctx.work.width - valuation ctx) = _
    omega
  refine ⟨hm, ho, ?_, profile.2⟩
  change ctx.N = oddPart ctx * 2^(coreLayout ctx).highWork.width
  rw [hh, Nat.mul_comm]
  exact he

theorem coreStep3Layout {η : ℝ} (cfg : ModMulConfig η) (profile : FactoringProfile (configContext cfg)) :
    let ctx := configContext cfg
    Step3.Layout (ctx.data.grow 1).active (step3Helper ctx) ctx.flag := by
  let ctx := configContext cfg
  have hhelper := step3Helper_mem cfg profile
  refine ⟨?_, ?_, ?_⟩
  · intro hq
    exact ctx.hstep4.data_work_disjoint
      (List.mem_append_left _ hq) (List.mem_append_left _ hhelper)
  · exact fun hq => ctx.hstep4.flag_not_data (List.mem_append_left _ hq)
  · intro h
    exact ctx.hstep4.flag_not_work (h ▸ List.mem_append_left _ hhelper)

theorem coreStep3_fits {η : ℝ} (cfg : ModMulConfig η) (profile : FactoringProfile (configContext cfg)) :
    let ctx := configContext cfg
    ctx.N < ASize (ctx.data.grow 1).active := by
  let ctx := configContext cfg
  have h : ASize (ctx.data.grow 1).active = 2 * ASize ctx.data.active := by
    simp [ASize, regSize, Reg.width, dataCarry_qubits, pow_succ, Nat.mul_comm]
  change ctx.N < ASize (ctx.data.grow 1).active
  rw [h]
  have hp : ctx.N < ASize ctx.data.active := profile.2
  omega

#print axioms valuation_quotient
#print axioms coreLayout_fullData
#print axioms coreLayout_work
#print axioms coreLayout_admitted
#print axioms coreStep3Layout
#print axioms coreStep3_fits

theorem step4Helper_zero_of_fresh (ctx : ArithmeticContext) (b : Model.ModelBasis)
    (h : ctx.work.FreshFor 1 b) : b (step4Helper ctx) = false := by
  apply (read_zero_iff (ctx.work.newBits 1).qubits b).mp h
  change step4Helper ctx ∈ ctx.work.reserve.qubits.take 1
  rw [take_first _ ctx.hworkspace.2.1]
  simp [step4Helper]

#print axioms step4Helper_zero_of_fresh

end Hybrid

