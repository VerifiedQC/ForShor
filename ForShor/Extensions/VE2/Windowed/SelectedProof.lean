import ForShor.Extensions.VE2.Windowed.SelectedDefs

open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.Visit.Geo.Selected

variable (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℂ Y]

theorem bind_327 (i : ℕ) (s : Leaf.Rec)
    (fields : s.role = (if i < 100 then 1 else 5) ∧ s.b = 32 ∧
      s.wx = 327 ∧ s.wz = 654 ∧ s.A = 370) : Bound Y i s := by
  obtain ⟨role, b, hx, hz, hA⟩ := fields
  refine ⟨role, b, Or.inl ⟨hx, hz, hA, ?_⟩⟩
  unfold AtShape
  rw [hx, hz, hA]
  have h := ordered_erase_327 s.τ
  exact ⟨h.1, h.2, ordered_erase_publicMass_linear_eq (Y := Y) s.τ 327 130 5 4 370
    (by decide) (by decide) (by decide) (by decide) (by decide)⟩

#print axioms bind_327

theorem bind_89 (i : ℕ) (s : Leaf.Rec)
    (fields : s.role = (if i < 100 then 1 else 5) ∧ s.b = 32 ∧
      s.wx = 89 ∧ s.wz = 178 ∧ s.A = 130) : Bound Y i s := by
  obtain ⟨role, b, hx, hz, hA⟩ := fields
  refine ⟨role, b, Or.inr ⟨hx, hz, hA, ?_⟩⟩
  unfold AtShape
  rw [hx, hz, hA]
  have h := ordered_erase_89 s.τ
  exact ⟨h.1, h.2, ordered_erase_publicMass_linear_eq (Y := Y) s.τ 89 44 4 2 130
    (by decide) (by decide) (by decide) (by decide) (by decide)⟩

#print axioms bind_89

theorem selected_ordered : All Y rows := by
  unfold rows
  exact ⟨bind_327 Y 0 Leaf.rec0 (by decide),
    bind_89 Y 2 Leaf.rec2 (by decide),
    bind_327 Y 11 Leaf.rec11 (by decide),
    bind_327 Y 12 Leaf.rec12 (by decide),
    bind_327 Y 13 Leaf.rec13 (by decide),
    bind_327 Y 14 Leaf.rec14 (by decide),
    bind_327 Y 15 Leaf.rec15 (by decide),
    bind_327 Y 16 Leaf.rec16 (by decide),
    bind_327 Y 17 Leaf.rec17 (by decide),
    bind_327 Y 18 Leaf.rec18 (by decide),
    bind_327 Y 19 Leaf.rec19 (by decide),
    bind_327 Y 20 Leaf.rec20 (by decide),
    bind_89 Y 21 Leaf.rec21 (by decide),
    bind_89 Y 35 Leaf.rec35 (by decide),
    bind_89 Y 37 Leaf.rec37 (by decide),
    bind_89 Y 40 Leaf.rec40 (by decide),
    bind_327 Y 41 Leaf.rec41 (by decide),
    bind_89 Y 45 Leaf.rec45 (by decide),
    bind_89 Y 47 Leaf.rec47 (by decide),
    bind_327 Y 52 Leaf.rec52 (by decide),
    bind_327 Y 53 Leaf.rec53 (by decide),
    bind_327 Y 54 Leaf.rec54 (by decide),
    bind_327 Y 100 Leaf.rec100 (by decide),
    bind_89 Y 102 Leaf.rec102 (by decide),
    bind_327 Y 111 Leaf.rec111 (by decide),
    bind_327 Y 112 Leaf.rec112 (by decide),
    bind_327 Y 113 Leaf.rec113 (by decide),
    bind_327 Y 114 Leaf.rec114 (by decide),
    bind_327 Y 115 Leaf.rec115 (by decide),
    bind_327 Y 116 Leaf.rec116 (by decide),
    bind_327 Y 117 Leaf.rec117 (by decide),
    bind_327 Y 118 Leaf.rec118 (by decide),
    bind_327 Y 119 Leaf.rec119 (by decide),
    bind_327 Y 120 Leaf.rec120 (by decide),
    bind_327 Y 121 Leaf.rec121 (by decide),
    bind_89 Y 126 Leaf.rec126 (by decide),
    bind_89 Y 128 Leaf.rec128 (by decide),
    bind_89 Y 131 Leaf.rec131 (by decide),
    bind_89 Y 141 Leaf.rec141 (by decide),
    bind_327 Y 142 Leaf.rec142 (by decide),
    bind_327 Y 143 Leaf.rec143 (by decide),
    bind_89 Y 146 Leaf.rec146 (by decide),
    bind_89 Y 147 Leaf.rec147 (by decide),
    bind_327 Y 154 Leaf.rec154 (by decide), True.intro⟩

#print axioms selected_ordered

end Shor.VE2.Native.Visit.Geo.Selected
