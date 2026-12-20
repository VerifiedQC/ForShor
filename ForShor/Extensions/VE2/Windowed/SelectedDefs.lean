import ForShor.Extensions.VE2.Windowed.Consumer
import ForShor.Extensions.VE2.LeafRecords

open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.Visit.Geo.Selected

open GeneralLeaf

def rows : List (ℕ × Leaf.Rec) :=
  [(0, Leaf.rec0), (2, Leaf.rec2), (11, Leaf.rec11), (12, Leaf.rec12),
   (13, Leaf.rec13), (14, Leaf.rec14), (15, Leaf.rec15), (16, Leaf.rec16),
   (17, Leaf.rec17), (18, Leaf.rec18), (19, Leaf.rec19), (20, Leaf.rec20),
   (21, Leaf.rec21), (35, Leaf.rec35), (37, Leaf.rec37), (40, Leaf.rec40),
   (41, Leaf.rec41), (45, Leaf.rec45), (47, Leaf.rec47), (52, Leaf.rec52),
   (53, Leaf.rec53), (54, Leaf.rec54), (100, Leaf.rec100), (102, Leaf.rec102),
   (111, Leaf.rec111), (112, Leaf.rec112), (113, Leaf.rec113), (114, Leaf.rec114),
   (115, Leaf.rec115), (116, Leaf.rec116), (117, Leaf.rec117), (118, Leaf.rec118),
   (119, Leaf.rec119), (120, Leaf.rec120), (121, Leaf.rec121), (126, Leaf.rec126),
   (128, Leaf.rec128), (131, Leaf.rec131), (141, Leaf.rec141), (142, Leaf.rec142),
   (143, Leaf.rec143), (146, Leaf.rec146), (147, Leaf.rec147), (154, Leaf.rec154)]

variable (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℂ Y]

def AtShape (s : Leaf.Rec) (d k r C : ℕ) : Prop :=
  w d k r = s.wz ∧ Ordered s.τ s.wx d k r s.A C ∧
  let h := H d k r s.A s.τ
  let e := E d k r s.A s.τ
  let xs := bs d k r s.A e.bits.reverse
  let rev := U (src d k r s.A) s.τ s.wz s.A xs
  ∀ (t : Model.qs.Basis) (u z : ℕ → Bool), Live s.wx s.wz h u z t →
    ∀ (pre : Record) (a : ℂ) (T : Model.qs.State →ₗ[ℂ] Y),
      let φ := Grad.gradState (qs := Model.qs) (cat s.wx h) t
      publicMass (fun v => ‖T v‖ ^ 2) (GeneralLeaf.program s.wx s.A h) (prefixInput pre a φ) =
        publicMass (fun v => ‖T v‖ ^ 2) (eraseProgram s.wx s.A h e.prog rev) (prefixInput pre a φ)

def Bound (i : ℕ) (s : Leaf.Rec) : Prop :=
  s.role = (if i < 100 then 1 else 5) ∧ s.b = 32 ∧
    ((s.wx = 327 ∧ s.wz = 654 ∧ s.A = 370 ∧ AtShape Y s 130 5 4 7828) ∨
     (s.wx = 89 ∧ s.wz = 178 ∧ s.A = 130 ∧ AtShape Y s 44 4 2 1236))

def All : List (ℕ × Leaf.Rec) → Prop
  | [] => True
  | (i, s) :: rest => Bound Y i s ∧ All rest

end Shor.VE2.Native.Visit.Geo.Selected
