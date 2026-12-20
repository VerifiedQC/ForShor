import ForShor.Extensions.VE2.Windowed.ArchiveMeasured
import ForShor.Extensions.VE2.Windowed.ObserveMass

open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.GeneralLeaf

theorem program_measuredOn (τ : ℚ) (w wz A : ℕ) (H : Wired.Heap)
    (hw : 77 ≤ w) (hA : w + 40 ≤ A) (hr : Realized τ wz A H) :
    MeasuredOn τ w wz A H (program w A H) := by
  intro b x z live
  have m := (measured_realized τ w wz A H hw hA hr).2.2.2 b x z live
  have t := m [] 1
  exact ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, fun pre c => (m pre c).2.2.2.2⟩

#print axioms program_measuredOn

theorem measuredOn_publicMass_linear_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {τ : ℚ} {w wz A : ℕ} {H : Wired.Heap} {p q : NProg}
    (hp : MeasuredOn τ w wz A H p) (hq : MeasuredOn τ w wz A H q)
    (b : Model.qs.Basis) (x z : ℕ → Bool) (live : Live w wz H x z b)
    (pre : Record) (a : ℂ) (T : Model.qs.State →ₗ[ℂ] E) :
    let φ := Grad.gradState (qs := Model.qs) (cat w H) b
    publicMass (fun v => ‖T v‖ ^ 2) p (prefixInput pre a φ) =
      publicMass (fun v => ‖T v‖ ^ 2) q (prefixInput pre a φ) := by
  exact publicMass_linear_eq (hp b x z live) (hq b x z live) pre a T

#print axioms measuredOn_publicMass_linear_eq

end Shor.VE2.Native.GeneralLeaf

namespace Shor.VE2.Native.Visit.Geo

open GeneralLeaf

theorem canonical_realized (τ : ℚ) (d k r A : ℕ)
    (hr : 0 < r) (hrk : r ≤ k) (hA : 0 < A) (hk : k - 1 ≤ A) :
    Realized τ (w d k r) A (H d k r A τ) := by
  let e := E d k r A τ
  let xs := bs d k r A e.bits.reverse
  obtain ⟨part, mono, fits, good, _, _⟩ := geometry d k r A τ hr hrk hA hk
  have hq := Visit.borrowed_query (src d k r A) τ (w d k r) A (n d k r A) (δ r)
    e.next xs mono good
  have real := (SparseJoin.borrowed_sparse_realized (src d k r A) τ (w d k r) A
    (n d k r A) (δ r) (xs.map Block.B) (Visit.Q (src d k r A) τ (w d k r) A xs)
    part fits hq).1
  have hm : xs.map Block.B = chunks d k r := map_blocks d k r A hr hrk e.bits.reverse
  rw [hm] at real
  exact real

#print axioms canonical_realized

theorem ordered_erase_publicMass_linear_eq {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (τ : ℚ) (x d k r A : ℕ)
    (hx : 77 ≤ x) (hA : x + 40 ≤ A) (hr : 0 < r) (hrk : r ≤ k) (hk : k - 1 ≤ A)
    (t : Model.qs.Basis) (u z : ℕ → Bool) (live : Live x (w d k r) (H d k r A τ) u z t)
    (pre : Record) (a : ℂ) (T : Model.qs.State →ₗ[ℂ] Y) :
    let h := H d k r A τ
    let e := E d k r A τ
    let xs := bs d k r A e.bits.reverse
    let rev := U (src d k r A) τ (w d k r) A xs
    let φ := Grad.gradState (qs := Model.qs) (cat x h) t
    publicMass (fun v => ‖T v‖ ^ 2) (GeneralLeaf.program x A h) (prefixInput pre a φ) =
      publicMass (fun v => ‖T v‖ ^ 2) (eraseProgram x A h e.prog rev) (prefixInput pre a φ) := by
  have real := canonical_realized τ d k r A hr hrk (by omega) hk
  have hp := program_measuredOn τ x (w d k r) A (H d k r A τ) hx hA real
  have hq := (ordered_erase τ x d k r A hx hA hr hrk hk).2.2.2.2.2.2
  exact measuredOn_publicMass_linear_eq hp hq t u z live pre a T

#print axioms ordered_erase_publicMass_linear_eq

end Shor.VE2.Native.Visit.Geo
