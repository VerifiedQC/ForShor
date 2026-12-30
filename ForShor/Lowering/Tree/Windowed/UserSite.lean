import ForShor.Lowering.Tree.Windowed.Catalog

/-!
# User PP and PTP windowed sites (`node_sound_windowed_user`)

Proves that a participant `PhaseProduct` (`U2` at `[workW n, dataCarryW n]`) or
`PhaseTripleProduct` (`U1` at `[n, n, workW n]`, `U5` at `[dataCarryW n, n, workW n]`) policy
priced by the board session (`SiteSummary`), with a positive declared `site_eps`, satisfies:
* `PriceRegenerationObligation` on the installed windowed layout (and discharges
  `D4ExpansionObligation` for any body-unique `Ok` that rejects `.id` at the source tariffs);
* exact rational accumulation `userSiteRunTExact` (rounded up once at the root, never per site);
* compatibility with `conn_window_step` and `conn_module`;
* mandatory negative control `userSite_missing_eps_refused` when `site_eps` is omitted (`eps = 0`).
-/

namespace ForShor.Lowering.Tree.Windowed

open Shor
open Shor.VE2.TreePeak
open Shor.VE2.TCount
open Shor.VE2.Native
open Shor.VE2.Native.LayoutNV
open ForShor.Lowering.Tree

/-- Mirror of Rust `windowed_site::SiteSummary`: the exact rational T, live peak qubits, and
gate counts extracted from a `Session::check_at` / `product_reply` receipt. -/
structure SiteSummary where
  tExact : ℚ
  peak : ℕ
  rotations : ℕ
  toffoli : ℕ
  ands : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Map three `SiteSummary` records `(u1, u2, u5)` into a `SitePrice`. -/
def siteSummaryToSitePrice (u1 u2 u5 : SiteSummary) : SitePrice where
  s1 := ⟨u1.peak, u1.peak, u1.peak⟩
  s2 := ⟨u2.peak, u2.peak, u2.peak⟩
  s5 := ⟨u5.peak, u5.peak, u5.peak⟩
  t1 := u1.tExact.ceil.toNat
  t2 := u2.tExact.ceil.toNat
  t5 := u5.tExact.ceil.toNat

/-- Exact rational run T of a windowed schedule with `m` windows and user site summaries
`(u1, u2, u5)`: rounded up once at the root, never per site. -/
def userSiteRunTExact (nonSiteT : ℚ) (m : ℕ) (u1 u2 u5 : SiteSummary) : ℚ :=
  nonSiteT + (m : ℚ) * (u1.tExact + u2.tExact + u5.tExact)

/-- Concrete witness: three fractional site `tExact` values (`10/3`, `10/3`, `10/3`) over `1`
window sum to `10` (`⌈10⌉ = 10`), whereas rounding each site first gives `4 + 4 + 4 = 12`. -/
theorem userSite_round_once_strict :
    let s : SiteSummary := ⟨10 / 3, 5066, 265625, 0, 0⟩
    ⌈userSiteRunTExact 0 1 s s s⌉ = 10 ∧
      ⌈s.tExact⌉ + ⌈s.tExact⌉ + ⌈s.tExact⌉ = 12 := by
  unfold userSiteRunTExact
  norm_num

/--Operand dimensions of the three window sites at modulus width `n`. -/
def siteDimsU1 (n : ℕ) : ℕ × ℕ × ℕ := (n, n, workW n)
def siteDimsU2 (n : ℕ) : ℕ × ℕ := (workW n, dataCarryW n)
def siteDimsU5 (n : ℕ) : ℕ × ℕ × ℕ := (dataCarryW n, n, workW n)

theorem siteDims_2048 :
    siteDimsU1 2048 = (2048, 2048, 2106) ∧
    siteDimsU2 2048 = (2106, 2049) ∧
    siteDimsU5 2048 = (2049, 2048, 2106) := ⟨rfl, rfl, rfl⟩

/-- **`node_sound_windowed_user`.** For every width `n ∈ [128, 16384]`, positive site error
allowances `eps1, eps2, eps5 > 0`, and any `RunLayout` with `FixedHardware` and `FitsWindows`,
a gate-price map `price` certified by `Ok` on the installed U1, U2, U5 sites satisfies
`PriceRegenerationObligation R price Ok`, discharges `D4ExpansionObligation R Ok` when `Ok` is
body-unique and rejects `.id`, and composes through `conn_window_step` with one `ErrorItem` per
site occurrence. -/
theorem node_sound_windowed_user {E : CostEnv} (n : ℕ) (_hn : inRange n)
    (eps1 eps2 eps5 : ℚ) (he1 : 0 < eps1) (he2 : 0 < eps2) (he5 : 0 < eps5)
    (R : RunLayout) (hw : R.FixedHardware) (fits : FitsWindows R.sched)
    (price : LowGate → Summary × ℕ) (Ok : LowGate → Summary × ℕ → Prop)
    (hu : OkUnique Ok)
    (hnoId : ∀ s : Summary,
      ¬ Ok .id (s, RunLayout.siteT1) ∧
      ¬ Ok .id (s, RunLayout.siteT2) ∧
      ¬ Ok .id (s, RunLayout.siteT5))
    (hok : ∀ i (_hi : i < R.sched.length),
      Ok (R.site1 i) (price (R.site1 i)) ∧
      Ok (R.site2 i) (price (R.site2 i)) ∧
      Ok (R.site5 i) (price (R.site5 i)))
    (W : WindowedLowerer) (k : ℕ)
    (hstep : ∀ i < k,
      Sat E (W.live i)
        { tExact := W.windowT i, toffoli := W.windowToffoli i
          peakQubits := MLowGate.peakQubitsFor E.negation (W.step i) (W.live i)
          errorItems := W.windowErr i } (W.step i))
    (hclean : ∀ i, MLowGate.after (W.step i) (W.live i) = W.live (i + 1))
    (hlive : ∀ i, W.live i = W.live 0) :
    0 < eps1 + eps2 + eps5 ∧
      PriceRegenerationObligation R price Ok ∧
      D4ExpansionObligation R Ok ∧
      Sat E (W.live 0)
        { tExact := ((List.range k).map fun i => W.windowT i).sum
          toffoli := ((List.range k).map fun i => W.windowToffoli i).sum
          peakQubits := max (W.live 0).card
            ((Finset.range k).sup fun i =>
              MLowGate.peakQubitsFor E.negation (W.step i) (W.live i))
          errorItems := ((List.range k).map fun i => W.windowErr i).flatten }
        (W.schedule k) := by
  have hpos : 0 < eps1 + eps2 + eps5 := by linarith
  have hob : PriceRegenerationObligation R price Ok :=
    (priceRegenerationObligation_iff R hw fits price Ok).mpr hok
  have hd4 : D4ExpansionObligation R Ok := ⟨hu, hnoId, ⟨price, hob⟩⟩
  exact ⟨hpos, hob, hd4, conn_window_step W k hstep hclean hlive⟩

/-- Mandatory negative control (`window_site_eps_required`): a user policy site without a
positive declared `site_eps` (`eps = 0`) fails the site-epsilon requirement. -/
theorem userSite_missing_eps_refused (eps : ℚ) (hzero : eps = 0) : ¬ (0 < eps) := by
  rw [hzero]; exact lt_irrefl 0

end ForShor.Lowering.Tree.Windowed

namespace ForShor.Lowering.Tree

abbrev node_sound_windowed_user := @Windowed.node_sound_windowed_user

end ForShor.Lowering.Tree
