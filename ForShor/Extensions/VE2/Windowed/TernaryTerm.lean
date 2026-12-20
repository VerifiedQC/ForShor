import ForShor.Extensions.VE2.Windowed.TernaryDefs

open Shor Shor.W1 Shor.VE2
namespace Shor.VE2.Native.Ternary
open PTPMultiply GeneralLeaf GeneralLeaf.Rec56.Dynamic.Lease Installed
open W1.F0 Shor.Reference W1.RunENV RunLayout LayoutNV M1 Words Compose

variable (p : Parts) {R : RunLayout} {S : ℕ → Setup (referencePrecision ℓe)} {i : ℕ} (f : Bool)

theorem measured {q : NProg} {b d : Model.qs.Basis} (hp : q.Pure)
    (h : EncodeY.Runs Model.qs q b d) : MeasuredAction q (Model.qs.ket b) (Model.qs.ket d) := by
  exact ⟨hp, h.adjoints, h.computes, h.ket,
    Fused60.catalyst_records q hp _ _ h.adjoints h.computes h.ket⟩

theorem pureMul : (mul p R S i f).Pure := by
  unfold mul Low.prog accumulate
  refine pure_flatMap fun _ _ => pure_flatMap fun _ _ => ?_
  unfold pair EncodeY.step loadK
  exact pure_append (pure_append (pure_cons trivial pure_nil)
    (pure_append (pure_append (pure_map fun _ _ => trivial) (pure_addN _ _ _))
      (pure_map fun _ _ => trivial))) (pure_cons trivial pure_nil)

theorem term (hw : R.FixedHardware) (hm : R.MatchWindow i (S i)) (b : Model.qs.Basis)
    (hz : Low.Clean (addr p R S i) b) (h : Middle p R S i f b) :
    MeasuredAction (block p R S i f) (Model.qs.ket b) (target R S i f b) := by
  let d := shifted R S i f b
  let u := (effect R S i f b).1
  let loadY := RegEncoding.writeNat (Basis := Model.qs.Basis) (Low.y (addr p R S i)) (Low.product (Low.args (S i) f b))
  have hp : (mul p R S i f).Pure := pureMul p f
  have forward := measured hp (Low.produce (p.extras i) f b hw hm hz).1
  have same : ∀ q ∉ R.cat.qubits, RegEncoding.bit q d = RegEncoding.bit q b := by
    intro q hq
    exact sf_bit_writeNat_out R.cat (effect R S i f b).2 b q hq
  have back := measured (pure_adj hp) (Low.undo (p.extras i) f b hw hm hz d same)
  have scaled : MeasuredAction (NProg.adj (mul p R S i f))
      (u • Model.qs.ket (loadY d)) (u • Model.qs.ket d) := by
    simpa only [Finset.range_one, Finset.sum_singleton] using
      measuredAction_linear (p := NProg.adj (mul p R S i f)) (n := 1) (by decide)
        (fun _ => u) (fun _ => Model.qs.ket (loadY d)) (fun _ => Model.qs.ket d)
        (fun _ _ => back)
  exact (measuredAction_append (measuredAction_append forward h).1 scaled).1

#print axioms measured
#print axioms pureMul
#print axioms term

end Shor.VE2.Native.Ternary
