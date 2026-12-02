import ApproxHybridCore
import PeakCore

/-!
# The retained-CT approximate hybrid core: the same peak

`approxCT` lowers a leading-bit QFT plan with the resolver's middle and `RadixReverse`, so it is primitive-only
whenever the middle is; the approximate core then has the exact core's peak statement.
-/

namespace Hybrid
open Shor ArithmeticAQFT

theorem QFTPlan.lowerWith_primOnly (middle : MiddleEmitter) (perm : Reg → ℕ → LowGate)
    (hmid : ∀ r pairs, (middle r pairs).primOnly = true) (hperm : ∀ r n, (perm r n).primOnly = true) :
    ∀ {r : Reg} (p : QFTPlan r), (p.lowerWith middle perm).primOnly = true
  | _, .empty .. => rfl
  | _, .singleton .. => rfl
  | r, .split _ _ right pairs left => by
      have h1 := QFTPlan.lowerWith_primOnly middle perm hmid hperm right
      have h2 := QFTPlan.lowerWith_primOnly middle perm hmid hperm left
      simp only [QFTPlan.lowerWith, LowGate.primOnly, Bool.and_eq_true]
      exact ⟨h1, hmid _ _, h2, hperm _ _⟩

theorem leadingProviderMiddle_prim (R : CTResolver) (t : Nat) (r : Reg) :
    (leadingProviderMiddle R t r).primOnly = true :=
  CTResolver.middle_primOnly R _ _ _

theorem approxCT_prim (R : CTResolver) (t : Nat) (r : Reg) : (approxCT R t r).primOnly = true :=
  QFTPlan.lowerWith_primOnly _ _ (fun r _ => leadingProviderMiddle_prim R t r) (fun _ _ => rfl) _

private theorem seq_prim' {a b : LowGate} (ha : a.primOnly = true) (hb : b.primOnly = true) :
    (a ;; b).primOnly = true := by simp [LowGate.primOnly, ha, hb]

private theorem adj_prim' {a : LowGate} (ha : a.primOnly = true) : a.adj.primOnly = true := by
  simpa [LowGate.primOnly] using ha

theorem approxRetainedLoad_prim {id : String} {x z : Reg} {ctrl : Nat} {φ : Angle} (R : CTResolver) (t : Nat)
    (p : RetainedPhase id x z (some ctrl) φ) : (approxRetainedLoad R t p).primOnly = true :=
  seq_prim' (retainedHadamards_prim _) (seq_prim' (RetainedPhase.circuit_primOnly p)
    (adj_prim' (approxCT_prim R t z)))

theorem approxRetainedStep2_prim (R : CTResolver) (t : Nat) {id : String} {x z : Reg} {φ : Angle}
    (p : RetainedPhase id x z none φ) : (approxRetainedStep2 R t p).primOnly = true :=
  seq_prim' (approxCT_prim R t z) (seq_prim' (RetainedPhase.circuit_primOnly p)
    (adj_prim' (approxCT_prim R t z)))

theorem approxHybridCoreFor_primOnly (ctx : ArithmeticContext)
    (layout : Step3.Layout (ctx.data.grow 1).active (step3Helper ctx) ctx.flag)
    (R : CTResolver) (t1 t2 t5 : Nat) (p : CorePhases ctx) :
    (approxHybridCoreFor ctx layout R t1 t2 t5 p).primOnly = true := by
  unfold approxHybridCoreFor
  exact seq_prim' (approxRetainedLoad_prim R t1 _)
    (seq_prim' (approxRetainedStep2_prim R t2 _)
      (seq_prim' (Step3.step3_prim (CTResolver.middle_primOnly R) _ _)
        (seq_prim' (streamedComparator_prim (CTResolver.middle_primOnly R) _ _)
          (adj_prim' (approxRetainedLoad_prim R t5 _)))))

theorem approxHybridCore_primOnly {η : ℝ} (cfg : ModMulConfig η)
    (profile : FactoringProfile (configContext cfg)) (R : CTResolver) (t1 t2 t5 : Nat)
    (p : CorePhases (configContext cfg)) :
    (approxHybridCore cfg profile R t1 t2 t5 p).primOnly = true :=
  approxHybridCoreFor_primOnly _ _ R t1 t2 t5 p

/-- **Peak of the approximate hybrid core, started from its owned allocation, is the allocation.** -/
theorem approxHybridCore_peak_eq_owned {η : ℝ} (cfg : ModMulConfig η)
    (profile : FactoringProfile (configContext cfg)) (R : CTResolver) (t1 t2 t5 : Nat)
    (p : CorePhases (configContext cfg)) (iso : FullControlIsolated (configContext cfg)) :
    (approxHybridCore cfg profile R t1 t2 t5 p).peakQubits (coreOwned (configContext cfg)).toFinset =
      (configContext cfg).data.ownedQubits.length + (configContext cfg).work.ownedQubits.length + 2 := by
  rw [LowGate.peakQubits_eq_of_support _ (approxHybridCore_primOnly cfg profile R t1 t2 t5 p) _
    (approxHybridCore_support cfg profile R t1 t2 t5 p)]
  exact coreOwned_register_count iso

theorem approxHybridCore_peak_le {η : ℝ} (cfg : ModMulConfig η)
    (profile : FactoringProfile (configContext cfg)) (R : CTResolver) (t1 t2 t5 : Nat)
    (p : CorePhases (configContext cfg)) (L : Finset ℕ) :
    (approxHybridCore cfg profile R t1 t2 t5 p).peakQubits L ≤
      (L ∪ (coreOwned (configContext cfg)).toFinset).card :=
  LowGate.peakQubits_le_of_support _ (approxHybridCore_primOnly cfg profile R t1 t2 t5 p) L _
    (approxHybridCore_support cfg profile R t1 t2 t5 p)

#print axioms QFTPlan.lowerWith_primOnly
#print axioms approxCT_prim
#print axioms approxHybridCore_primOnly
#print axioms approxHybridCore_peak_eq_owned
#print axioms approxHybridCore_peak_le

end Hybrid
