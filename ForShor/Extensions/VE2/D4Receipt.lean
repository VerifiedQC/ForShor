import ForShor.Extensions.VE2.Proofs.TreePeak
import ForShor.Extensions.VE2.Proofs.TCount
import ForShor.Extensions.VE2.LeafRecords

/-! Selected31: occurrence-side inputs. IDs are local to an IF audit, while
q and t index the two global, independently compressed VE tables. -/
namespace Shor.VE2.Native.D4.Receipt
open TreePeak TCount Leaf

structure Ref where
  id : ℕ
  q : ℕ
  t : ℕ
  ports : ℕ
  peak : ℕ
  cost : ℕ

def Ref.s (x : Ref) : Summary := ⟨x.ports, x.ports, x.peak⟩

def Ref.cert (x : Ref) :=
  decide (x.q < runDag.length ∧ x.t < tDag.length ∧
    claimedTable[x.q]? = some x.s ∧ tClaimed[x.t]? = some x.cost)

def Ref.Exact (x : Ref) :=
  summary runDag x.q = some x.s ∧ tcount tDag x.t = some x.cost

theorem Ref.exact_of_cert {x : Ref} (h : x.cert = true) : x.Exact := by
  obtain ⟨hq,ht,eq,et⟩ := of_decide_eq_true h
  exact ⟨(Reference.ve_p10_sound _ _ Reference.ve_p10_certified _ hq).trans eq,
         (Reference.ve_p17_sound _ _ Reference.ve_p17_certified _ ht).trans et⟩

structure Call where
  slot : ℕ
  dst : Ref

structure Stop where
  index : ℕ
  wx : ℕ
  wz : ℕ
  acc : ℕ
  wrapper : Call
  leaf : Call

inductive Child where
  | stop (r : Stop)
  | split (branch : Call) (rs : List Stop)

def Child.call : Child → Call
  | .stop r => r.wrapper
  | .split c _ => c

structure Grid where
  k : ℕ
  m : ℕ
  child : ℕ
  slots : List ℕ
  forms : List (List ℤ)

structure Book where
  role : ℕ
  outer : Grid
  inner : Grid
  root : Ref
  core : Call
  children : List Child

def Book.entries (b : Book) : List (List ℕ × Stop) :=
  b.children.zipIdx.flatMap fun (ch,i) => match ch with
    | .stop r => [([i],r)]
    | .split _ rs => rs.zipIdx.map fun (r,j) => ([i,j],r)

def Book.refs (b : Book) := b.root :: b.core.dst :: b.children.flatMap fun ch =>
  match ch with
  | .stop r => [r.wrapper.dst,r.leaf.dst]
  | .split c rs => c.dst :: rs.flatMap fun r => [r.wrapper.dst,r.leaf.dst]

private def asCall : At → Option (ℕ × ℕ)
  | .call k f => some (k,f)
  | _ => none

/-- Only local call ordinals: skip a repeated block in constant space. -/
def slotAt : List It → ℕ → Option (ℕ × ℕ)
  | [], _ => none
  | .one a :: tail, n => match asCall a with
    | none => slotAt tail n
    | some c => if n = 0 then some c else slotAt tail (n-1)
  | .rep times block :: tail, n =>
    let calls := block.filterMap asCall
    let size := times*calls.length
    if n < size then calls[n % calls.length]? else slotAt tail (n-size)

def qCall (p : Ref) (c : Call) : Bool :=
  match runDag[p.q]? with
  | some (.body _ _ ids its) => match slotAt its c.slot with
    | some (j,frame) => ids[j]? == some c.dst.q && frame == c.dst.peak
    | none => false
  | _ => false

/-- T has no order. Check the full multiplicity for each selected class within
this parent. Other children (adders, product, etc.) remain in the native DAG. -/
def group (p : Ref) (cs : List Call) : Bool :=
  match tDag[p.t]? with
  | some (.body _ counts) => cs.all fun c =>
      qCall p c && (cs.countP fun u => u.dst.t == c.dst.t) ==
        (counts.map fun (j,n) => if j == c.dst.t then n else 0).sum
  | _ => false

def Stop.valid (role w : ℕ) (r : Stop) : Bool :=
  let triple := role != 2
  let ports := r.wx+r.wz+33
  match selected31Records[r.index]? with
  | none => false
  | some a =>
    a.role == role && a.mult == 1 && a.b == 32 && a.A == r.acc &&
    a.wx == r.wx && a.wz == r.wz && r.wx == w && r.wz == (if triple then 2*w else w) &&
    r.wrapper.dst.ports == ports && r.leaf.dst.ports == ports &&
    r.leaf.slot == (if triple then 3 else 0) && group r.wrapper.dst [r.leaf]

def Grid.valid (g : Grid) (cs : List Call) : Bool :=
  g.slots == cs.map Call.slot && g.forms.length == cs.length &&
    g.forms.all (fun f => f.length == g.k)

def Book.valid (b : Book) : Bool :=
  let cs := b.children.map Child.call
  b.refs.all Ref.cert && decide (b.refs.map Ref.id).Nodup &&
    group b.root [b.core] && b.outer.valid cs && group b.core.dst cs &&
    b.children.all fun ch => match ch with
    | .stop r => r.valid b.role b.outer.child
    | .split c rs =>
      let subs := rs.map Stop.wrapper
      b.inner.valid subs && group c.dst subs && rs.all (Stop.valid b.role b.inner.child)

theorem Book.exact_refs {b : Book} (h : b.valid = true) : ∀ x ∈ b.refs, Ref.Exact x := by
  simp only [Book.valid, Bool.and_eq_true] at h
  intro x hx
  exact Ref.exact_of_cert (List.all_eq_true.mp h.1.1.1.1.1 x hx)

#print axioms Book.exact_refs
end Shor.VE2.Native.D4.Receipt
