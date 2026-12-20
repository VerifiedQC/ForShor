import ForShor.Extensions.VE2.HeapPrimitive
import ForShor.Extensions.VE2.HeapBudget
import ForShor.Extensions.VE2.LoweredRunT
import ForShor.Extensions.VE2.LoweredCountsQ

namespace Shor.VE2.Native.Wired

variable {B : Type} [RegEncoding B]

def readBits (x : B) (ws : List ℕ) := ws.map (fun q => RegEncoding.bit q x)
def Clean (n : ℕ) (x : B) := ∀ q, n ≤ q → RegEncoding.bit q x = false
def Range (lo hi : ℕ) (ws : List ℕ) : Prop :=
  ws.Nodup ∧ ∀ q ∈ ws, lo ≤ q ∧ q < hi

variable {qs : QSemantics.{0}} [RegEncoding qs.Basis] [LowerGateClass qs]

/-- All obligations on one concrete word and its actual native adjoint. -/
structure Good (qs : QSemantics.{0}) [RegEncoding qs.Basis] [LowerGateClass qs]
    (n m : ℕ) (p : NProg) (k : ℕ) (x y : qs.Basis) : Prop where
  mono : n ≤ m
  run : EncodeY.Runs qs p x y
  pure : p.Pure
  cl : ∀ o ∈ p, sf_Cl o
  bound : Within (fun q => q < m) p
  frame : ∀ q, q < n ∨ m ≤ q → RegEncoding.bit q y = RegEncoding.bit q x
  clean : Clean m y
  t : p.tcost = 4 * k
  rev : (NProg.adj p).tcost = 0
  meas : p.numMeas = 0
  erase : (NProg.adj p).numMeas = k

def push (q n : ℕ) (inv : Bool) : NProg := [.cx q n] ++ if inv then [.x n] else []
def pad (n : ℕ) (u : Bool) : NProg := if u then [.x n] else []
def half (top : Bool) (a b n : ℕ) : NProg :=
  if top then [.cx a n, .cx b n] else HeapHalf.word a b n (n+1)
def full (top : Bool) (a b c n : ℕ) : NProg :=
  if top then [.cx a n, .cx b n, .cx c n] else HeapFullAdder.program a b c n (n+1)
def advance (top : Bool) (n : ℕ) := if top then n+1 else n+2
def carry (top : Bool) (n : ℕ) : List ℕ := if top then [] else [n+1]

structure Cell where
  prog : NProg
  next : ℕ
  sum : ℕ
  carries : List ℕ
  garbage : List ℕ

def compress (top : Bool) : List ℕ → ℕ → Cell
  | [], n => ⟨[],n+1,n,[],[]⟩
  | [a], n => ⟨[],n,a,[],[]⟩
  | [a,b], n => ⟨half top a b n, advance top n, n, carry top n, [a,b]⟩
  | a::b::c::xs, n =>
    let r := compress top (xs ++ [n]) (advance top n)
    ⟨full top a b c n ++ r.prog, r.next, r.sum, carry top n ++ r.carries,
     a::b::c::r.garbage⟩
termination_by xs _ => xs.length
decreasing_by simp_wf <;> (try simp) <;> omega

def shortcut (top : Bool) (a n : ℕ) : NProg :=
  push a n true ++ if top then [] else [.cx a (n+1)]

def column (top u : Bool) (xs : List ℕ) (n : ℕ) : Cell :=
  match xs with
  | [] => ⟨pad n u,n+1,n,[],[]⟩
  | a::rest =>
    if u then
      let r := compress top (n::rest) (advance top n)
      ⟨shortcut top a n ++ r.prog, r.next, r.sum, carry top n ++ r.carries, a::r.garbage⟩
    else compress top xs n

def CellOK (qs : QSemantics.{0}) [RegEncoding qs.Basis] [LowerGateClass qs]
    (n : ℕ) (xs : List ℕ) (r : Cell) (ref : HeapColumn.Output) (x : qs.Basis) : Prop :=
  ∃ y, Good qs n r.next r.prog (ref.fullAnds + ref.halfAnds) x y ∧
    RegEncoding.bit r.sum y = ref.y ∧ readBits y r.carries = ref.carries ∧
    readBits y r.garbage = ref.garbage ∧ Range n r.next r.carries ∧
    r.sum < r.next ∧ (∀ q ∈ r.garbage, q < r.next) ∧
    r.next + xs.length = n + 1 + r.carries.length + r.garbage.length

structure Heap where
  prog : NProg
  next : ℕ
  bits : List ℕ
  garbage : List ℕ

def sweep : List (List ℕ) → List ℕ → ℕ → ℕ → Heap
  | [], _, _, n => ⟨[],n,[],[]⟩
  | es::rest, cin, K, n =>
    let c := column rest.isEmpty (K%2 == 1) (es ++ cin) n
    let t := sweep rest c.carries (K/2) c.next
    ⟨c.prog ++ t.prog,t.next,c.sum::t.bits,c.garbage ++ t.garbage⟩

/-- A copy carries (source slot, destination column, complement?). -/
abbrev Entry := ℕ × ℕ × Bool
def plan (wire : ℕ → ℕ) (τ : ℚ) (wz A : ℕ) : List Entry :=
  (List.range wz).flatMap fun j =>
    ((HeapCopies.positions τ wz A j 1).map fun i => (wire j,i,false)) ++
    ((HeapCopies.positions τ wz A j (-1)).map fun i => (wire j,i,true))

def copies : List Entry → ℕ → NProg
  | [], _ => []
  | e::es, n => push e.1 n e.2.2 ++ copies es (n+1)

def queue : List Entry → ℕ → ℕ → List ℕ
  | [], _, _ => []
  | e::es, n, i => (if e.2.1 = i then [n] else []) ++ queue es (n+1) i

def queues (es : List Entry) (n A : ℕ) := (List.range A).map (queue es n)

def compileHeap (wire : ℕ → ℕ) (τ : ℚ) (wz A n : ℕ) : Heap :=
  let es := plan wire τ wz A
  let cols := queues es n A
  let K := (HeapCopies.offset τ wz A).toNat
  let tail := sweep cols [] K (n+es.length)
  {tail with prog := copies es n ++ tail.prog}

end Shor.VE2.Native.Wired
