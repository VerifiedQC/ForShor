import ForShor.Extensions.VE2.NativeAdj
import ForShor.Extensions.VE2.LoweredPureOps

open Shor Shor.W1
namespace Shor.VE2.Native.Slots

/-- Measurement order in the executed language, including every guarded reset. -/
def wires : MLowGateX → List ℕ
  | .seq a b => wires a ++ wires b
  | .measureReset q => [q]
  | _ => []

theorem guarded (f : Record → Bool) (g : MLowGateX) : wires (guard f g) = wires g := by
  induction g <;> simp_all [guard,wires]

theorem append (p q : NProg) : wires (NProg.toX (p ++ q)) = wires p.toX ++ wires q.toX := by
  induction p with
  | nil => rfl
  | cons a p ih => simp only [List.cons_append,NProg.toX,wires,ih,List.append_assoc]

theorem when_wires (f : Record → Bool) (p : NProg) : wires (NProg.when f p).toX = wires p.toX := by
  induction p with
  | nil => rfl
  | cons a p ih => simp only [NProg.when,List.map_cons,NProg.toX,NOp.toX,wires,guarded] at ih ⊢; rw [ih]

theorem wire_count (p : NProg) : (wires p.toX).length = p.numMeas := by
  have step (o : NOp) : (wires o.toX).length = o.numMeas := by
    induction o with
    | When f o ih => rw [NOp.toX,guarded,ih,NOp.numMeas]
    | _ => rfl
  induction p with
  | nil => rfl
  | cons o p ih => rw [NProg.toX,wires,List.length_append,step,ih,numMeas_cons]

theorem pure_count {p : NProg} (hp : p.Pure) : p.numMeas = cnt NOp.nAdj p := by
  unfold NProg.numMeas cnt
  congr 1
  apply List.map_congr_left
  intro o ho
  have e := hp o ho
  cases o <;> first | rfl | exact False.elim e

/-- A synchronous deletion witness. A true marker consumes exactly one physical
outcome, false consumes that same wire in both streams. -/
inductive Trace : List ℕ → List Bool → List ℕ → Prop
  | nil : Trace [] [] []
  | skip {w p m} (q : ℕ) : Trace w p m → Trace (q :: w) (true :: p) m
  | keep {w p m} (q : ℕ) : Trace w p m → Trace (q :: w) (false :: p) (q :: m)

namespace Trace
variable {w p m w' p' m'}
theorem join (a : Trace w p m) (b : Trace w' p' m') : Trace (w++w') (p++p') (m++m') := by
  induction a with
  | nil => exact b
  | skip q _ ih => exact .skip q ih
  | keep q _ ih => exact .keep q ih

theorem lengths (a : Trace w p m) : w.length = p.length ∧ m.length = nMain p := by
  induction a <;> simp_all [nMain_cons_false,nMain_cons_true,nMain_nil]

theorem project (a : Trace w p m) (f : ℕ → Bool) : keepMain p (w.map f) = m.map f := by
  induction a <;> simp_all [keepMain]

theorem dropAll (w : List ℕ) : Trace w (List.replicate w.length true) [] := by
  induction w with
  | nil => exact .nil
  | cons q w ih => rw [List.length_cons,List.replicate_succ]; exact .skip q ih

theorem keepAll (w : List ℕ) : Trace w (List.replicate w.length false) w := by
  induction w with
  | nil => exact .nil
  | cons q w ih => rw [List.length_cons,List.replicate_succ]; exact .keep q ih

theorem aux (e : w.length = m) : Trace w (List.replicate m true) [] := e ▸ dropAll w
end Trace

theorem unary_erase (oh : Reg) (u o l : ℕ) (B : ℕ → ℕ) (sel anc : List ℕ)
    (h : 1 ≤ sel.length) (he : sel.length ≤ anc.length+1) :
    cnt NOp.numMeas (unaryIter (eraseLeaf oh u o l B) sel anc) = 2^sel.length - 2 ∧
    cnt NOp.nAdj (unaryIter (eraseLeaf oh u o l B) sel anc) = 2^sel.length - 2 := by
  constructor <;> apply unary _ _ _ _ _ _ _ _ _ h he <;> intros <;>
    first | rfl | simp [eraseLeaf,cnt_map,NOp.nAdj,NOp.numMeas]

def fix (A bank oh anc : Reg) (B : ℕ → ℕ) (o : ℕ) : NProg :=
  oneHotOps oh (loBits A) ++ unaryIter (eraseLeaf oh (A.width/2) o bank.width B) (hiBits A) anc.qubits ++
    oneHotUndo oh (loBits A)

theorem fix_count (A bank oh anc : Reg) (B : ℕ → ℕ) (o : ℕ) (h : 2 ≤ A.width)
    (he : A.width - A.width/2 ≤ anc.width+1) :
    (fix A bank oh anc B o).numMeas = eraseAndSlots A.width ∧
    cnt NOp.nAdj (fix A bank oh anc B o) = eraseAndSlots A.width := by
  have lo : (loBits A).length = A.width/2 := by simp [loBits,Reg.width]; omega
  have hi : (hiBits A).length = A.width-A.width/2 := by simp [hiBits,Reg.width]
  have hu := unary_erase oh (A.width/2) o bank.width B (hiBits A) anc.qubits (by rw [hi]; omega)
    (by rw [hi]; exact he)
  have h1 : 1 ≤ (loBits A).length := by omega
  change cnt NOp.numMeas _ = _ ∧ _
  have undo (F : NOp → ℕ) : cnt F (oneHotUndo oh (loBits A)) =
      cnt (fun x => F x.inv) (oneHotOps oh (loBits A)) := by
    rw [oneHotUndo,List.map_reverse,cnt_reverse,cnt_map]; rfl
  simp only [fix,cnt_append,hu.1,hu.2,undo]
  constructor <;> rw [cnt_oneHotOps _ 0 (by intros; rfl) (by intros; rfl) (by intros; rfl) _ _ h1]
  all_goals rw [cnt_oneHotOps _ 1 (by intros; rfl) (by intros; rfl) (by intros; rfl) _ _ h1,lo,hi,eraseAndSlots]; omega

theorem bank_wires (qs : List ℕ) : wires (NProg.toX (qs.map NOp.meas)) = qs := by
  induction qs <;> simp_all [NProg.toX,NOp.toX,wires]

theorem erase_wires (A bank oh anc : Reg) (B : ℕ → ℕ) (o : ℕ) :
    wires (NProg.toX (eraseN A bank oh anc B o)) = bank.qubits ++ wires (fix A bank oh anc B o).toX := by
  have hz : wires (NProg.toX (bank.qubits.map NOp.h)) = [] := by
    apply List.eq_nil_of_length_eq_zero; rw [wire_count]
    simp [NProg.numMeas, Function.comp_def,NOp.numMeas]
  simp only [eraseN,fix,append,hz,bank_wires,List.nil_append,List.append_assoc]

def bitOps (R : RunLayout) (c P j : ℕ) : NProg :=
  let q := Lookup.qAt (R.A c) (c-1-j)
  ((List.range (min 25 (P+j))).reverse.map fun d =>
    NOp.ffrot (fun r => r.getD (R.slot (P+j-(d+1))) false) q (d+2) true) ++ [NOp.h q,NOp.meas q]

theorem readout_wires (R : RunLayout) (c P : ℕ) (js : List ℕ) :
    wires (NProg.toX (js.flatMap (bitOps R c P))) = js.map (fun j => Lookup.qAt (R.A c) (c-1-j)) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    have e : wires (bitOps R c P j).toX = [Lookup.qAt (R.A c) (c-1-j)] := by
      unfold bitOps
      dsimp only
      rw [append]
      have hz (q : ℕ) : wires (NProg.toX ((List.range (min 25 (P+j))).reverse.map fun d =>
          NOp.ffrot (fun r => r.getD (R.slot (P+j-(d+1))) false) q (d+2) true)) = [] := by
        apply List.eq_nil_of_length_eq_zero; rw [wire_count]; simp [NProg.numMeas,Function.comp_def,NOp.numMeas]
      rw [hz]; rfl
    rw [List.flatMap_cons,append,e,ih]; rfl

end Shor.VE2.Native.Slots
