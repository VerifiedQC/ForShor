/-
Provenance (VE-2, V4 glue: the signed U4 replaces ForShor's exact step-4 comparator on the good subspace; by hand).
IF source: U4 DERIVATION:11–13 (the good-band argument), OB:38–41 (`u4_margin`), SPEC "Signed U4" note (only equality
on the good subspace is claimed). ForShor: `cmpLtNW` and its ket law `eval_cmp_lt_nw_ket` (step 4 of Algorithm 1).
VE-P7 (`Proofs/U4`, promoted): `U4Correct`.
-/
import ForShor.Extensions.VE2.Budget
import ForShor.Extensions.VE2.Proofs.U4
import ForShor.ShorVerification.Implementation.ModularExponentiation.Proofs.CmpLtNW

/-!
# Signed U4 = exact comparator on the good subspace (V4)

* `cmp_eq_overflow`: ForShor's exact predicate `[dc · 2^m < N t]` at `dc = (x + β) mod N` is the overflow flag
  `[N ≤ x + β]` whenever the label is within `ε < 1` of `β`.
* `u4Pred_eq_cmp`: at (e) (`N ≤ 2^2048`, `g ≥ 14`, `ε = 2^{−21}`) the signed predicate equals the exact one there.
* `SignedU4Spec`: the ket law a signed-U4 gate must meet (the `eval_cmp_lt_nw_ket` shape with `u4Pred`).
* `signedU4_eq_cmpLtNW`: such a gate acts as `cmpLtNW` on every good basis ket.
-/

namespace Shor.VE2.U4

open Shor

/-- **The exact comparator is the overflow flag near an integer label.** -/
theorem cmp_eq_overflow {N m x β t : ℕ} {ε : ℚ} (hx1 : 1 ≤ x) (hx : x < N) (hβ : β < N)
    (hgood : |(N : ℚ) * t / 2 ^ m - β| ≤ ε) (hε : ε < 1) :
    decide ((x + β) % N * 2 ^ m < N * t) = decide (N ≤ x + β) := by
  have hab := abs_le.mp hgood
  have h2 : (0 : ℚ) < 2 ^ m := by positivity
  have key : ∀ d : ℕ, (d * 2 ^ m < N * t ↔ (d : ℚ) < (N : ℚ) * t / 2 ^ m) := by
    intro d
    rw [lt_div_iff₀ h2]
    constructor
    · intro h; exact_mod_cast h
    · intro h; exact_mod_cast h
  by_cases hw : N ≤ x + β
  · have hmod : (x + β) % N = x + β - N := by
      rw [Nat.mod_eq_sub_mod hw, Nat.mod_eq_of_lt (by omega)]
    rw [hmod, decide_eq_true hw, decide_eq_true_iff, key]
    have : ((x + β - N : ℕ) : ℚ) ≤ (β : ℚ) - 1 := by
      have : x + β - N + 1 ≤ β := by omega
      have : ((x + β - N + 1 : ℕ) : ℚ) ≤ β := by exact_mod_cast this
      push_cast at this
      linarith
    linarith
  · have hmod : (x + β) % N = x + β := Nat.mod_eq_of_lt (by omega)
    rw [hmod, decide_eq_false hw, decide_eq_false_iff_not, key, not_lt]
    have : (β : ℚ) + 1 ≤ ((x + β : ℕ) : ℚ) := by
      have : ((β + 1 : ℕ) : ℚ) ≤ ((x + β : ℕ) : ℚ) := by exact_mod_cast (by omega : β + 1 ≤ x + β)
      push_cast at this ⊢
      linarith
    linarith

/-- **Signed = exact at (e)** on a good label. -/
theorem u4Pred_eq_cmp {N : ℕ} (hN : N ≤ 2 ^ 2048) (m : ℕ) {g : ℕ} (hg : 14 ≤ g)
    {x β t : ℕ} (hx1 : 1 ≤ x) (hx : x < N) (hβ : β < N)
    (hgood : |(N : ℚ) * t / 2 ^ m - β| ≤ 1 / 2 ^ 21) :
    u4Pred N m g ((x + β) % N) t = decide ((x + β) % N * 2 ^ m < N * t) := by
  rw [Budget.u4_correct_e Shor.VE2.Reference.ve_p7_main hN m hg hx1 hx hβ hgood,
    cmp_eq_overflow hx1 hx hβ hgood (by norm_num)]

variable (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]

/-- The ket law of a signed-U4 gate `G` on the kets satisfying `Clean`: `flag ^= u4Pred(data, work)`. -/
def SignedU4Spec (G : Gate) (N m g : ℕ) (data work : ExtReg) (flag : ℕ) (Clean : qs.Basis → Prop) : Prop :=
  ∀ b, Clean b →
    qs.eval G (qs.ket b) =
      qs.ket (RegEncoding.writeNat (qubitReg flag)
        (if RegEncoding.bit flag b then
            (if u4Pred N m g (RegEncoding.toNat data.active b) (RegEncoding.toNat work.active b) then 0 else 1)
          else
            (if u4Pred N m g (RegEncoding.toNat data.active b) (RegEncoding.toNat work.active b) then 1 else 0))
        b)

/-- **The signed U4 acts as ForShor's step-4 comparator on every good ket** (at (e)). -/
theorem signedU4_eq_cmpLtNW {G : Gate} {N g : ℕ} {data work scratch : ExtReg} {flag : ℕ}
    {Clean : qs.Basis → Prop} (hG : SignedU4Spec qs G N (regSize work.active) g data work flag Clean)
    (hws : CmpLtNWWorkspace N data work scratch flag) (hN : N ≤ 2 ^ 2048) (hg : 14 ≤ g)
    (b : qs.Basis) (hb : Clean b)
    (hdataFresh : data.FreshFor 1 b) (hworkFresh : work.FreshFor 1 b)
    (hscratchZero : RegEncoding.toNat scratch.active b = 0) (hscratchFresh : scratch.FreshFor 1 b)
    {x β : ℕ} (hdc : RegEncoding.toNat data.active b = (x + β) % N) (hx1 : 1 ≤ x) (hx : x < N) (hβ : β < N)
    (hgood : |(N : ℚ) * (RegEncoding.toNat work.active b) / 2 ^ (regSize work.active) - β| ≤ 1 / 2 ^ 21) :
    qs.eval G (qs.ket b) = qs.eval (cmpLtNW N data work scratch flag hws) (qs.ket b) := by
  rw [hG b hb, eval_cmp_lt_nw_ket N data work scratch flag hws b hdataFresh hworkFresh hscratchZero
    hscratchFresh, hdc, u4Pred_eq_cmp hN _ hg hx1 hx hβ hgood]
  by_cases hP : (x + β) % N * 2 ^ regSize work.active < N * RegEncoding.toNat work.active b <;>
    simp [hP, ASize]

end Shor.VE2.U4
