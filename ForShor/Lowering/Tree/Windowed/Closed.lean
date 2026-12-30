import ForShor.Extensions.VE2.ParticipantD4ShortFirst
import ForShor.Extensions.VE2.LoweredFixture

/-!
# Windowed modular exponentiation: closed window price and the width-`n` schedule

Two things live here.

* **The closed window price.** `nativeWindowPrice_closed`: for every window width
  `9 ≤ c ≤ 27`, the non-site T of one window of the live windowed layout
  (`Shor.VE2.Native.LayoutNV.nativeWindowPrice`) is
  `8803668 + 4·(2^(c−7) − 2) + 4·(2^⌊c/2⌋ + 2^⌈c/2⌉ − 4)`.
  The 19 cases are checked by the kernel (`decide +kernel`).

* **The schedule price at width `n`.** `lookupT_n`, `nativeWindowPrice_n`,
  `pricedWindowT_n` and `pricedScheduleT_n` restate the live window and run T of
  `ParticipantD4ShortFirst` with every quantity that comes from the modulus width
  written as a function of `n`:

  | live constant | width-`n` term | why |
  |---|---|---|
  | lookup word `2·2048` in `lookupT 2048 7 c` | `2·n` | the QROAM word holds `2n` bits |
  | QFT width `2106` | `n + windowPad` | work register `m = n + 58` (`R.m = 2106`, `R.data = 2048`) |
  | QFT width `2049` | `n + 1` | data-plus-carry register |
  | `u3T 2048` | `u3T n` | the U3 comparator/subtractor on `n` bits |
  | readout `12119450` | `readoutT (2n) 26 wordT` | semiclassical readout over the `2n`-bit exponent |

  The remaining constants are design parameters of the windowed layout, not functions
  of the width: swap bits `7` (`R.k`), work padding `58`, QFT precision `31` (`R.p`),
  readout cutoff `26`, and the `33`-qubit catalyst (`R.cat`, price `3917` each way).

  **U4.** The live U4 charge `u4NativeT = 5748596` is IF's comparator formula
  `u4TFormula n m N g` evaluated on the fixture modulus `ifN` (`u4T_fixture`). It
  depends on the modulus `N` through its NAF digits, not only on `n`. It therefore
  enters the width-`n` price as an explicit argument `u4`; at `n = 2048` with
  `u4 = u4NativeT` the width-`n` price is the live price (`pricedScheduleT_n_2048`),
  and `u4_fixture_eq` records that `u4NativeT` is the library formula at the
  width-`n` geometry.
-/

namespace ForShor.Lowering.Tree.Windowed

open Shor.VE2.TCount
open Shor.VE2.Native.LayoutNV

/-! ## The closed window price at `n = 2048` -/

set_option maxRecDepth 100000 in
/-- **Closed window price.** The non-site T of one width-`c` window, `9 ≤ c ≤ 27`. -/
theorem nativeWindowPrice_closed : ∀ c, 9 ≤ c → c ≤ 27 →
    nativeWindowPrice c =
      8803668 + 4 * (2 ^ (c - 7) - 2) + 4 * (2 ^ (c / 2) + 2 ^ ((c + 1) / 2) - 4) := by
  have h : ∀ c < 28, 9 ≤ c →
      nativeWindowPrice c =
        8803668 + 4 * (2 ^ (c - 7) - 2) + 4 * (2 ^ (c / 2) + 2 ^ ((c + 1) / 2) - 4) := by
    decide +kernel
  intro c h9 h27
  exact h c (by omega) h9

/-! ## Design parameters of the windowed layout (width-independent) -/

/-- Swap bits of the joint QROAM lookup (`RunLayout.Shape.k`). -/
def swapBits : ℕ := 7

/-- Work-register padding: the work register has `n + windowPad` qubits
(`RunLayout.Shape.m = 2106` at `n = 2048`). -/
def windowPad : ℕ := 58

/-- Precision of the four gradient QFTs (`RunLayout.Shape.p`). -/
def windowPrecision : ℕ := 31

/-- Last rotation index of the semiclassical readout (`TCount.readoutT`, `Σ_{j=2}^{26}`). -/
def readoutCutoff : ℕ := 26

/-- Width of the rotation catalyst (`RunLayout.Shape.cat`). -/
def catalystWidth : ℕ := 33

/-- Guard bits of the U4 comparator (`RunLayout.Shape.g`). -/
def windowGuard : ℕ := 14

/-! ## Width-`n` geometry -/

/-- Work register width `n + 58`. -/
def workW (n : ℕ) : ℕ := n + windowPad

/-- Data-plus-carry register width `n + 1`. -/
def dataCarryW (n : ℕ) : ℕ := n + 1

/-- Exponent bits `2n`: the total width of the window schedule and the readout chain. -/
def exponentBits (n : ℕ) : ℕ := 2 * n

/-- Joint QROAM lookup of a width-`c` window, `k` swap bits, word `2n`. -/
def lookupT_n (n k c : ℕ) : ℕ := 4 * (2 ^ (c - k) - 2 + 2 * n * (2 ^ k - 1))

/-- Semiclassical readout of the `2n`-bit exponent. -/
def readoutT_n (n : ℕ) : ℕ := readoutT (exponentBits n) readoutCutoff wordT

/-- Catalyst preparation (and, equally, cleanup). Width-independent. -/
def catalystT : ℕ := catalystPrepT catalystWidth wordT

/-- The non-site T of one width-`c` window at modulus width `n`, U4 charge `u4`. -/
def nativeWindowPrice_n (n u4 c : ℕ) : ℕ :=
  lookupT_n n swapBits c + qftT (workW n) windowPrecision +
    qftT (dataCarryW n) windowPrecision + qftT (dataCarryW n) windowPrecision + u3T n + u4 +
    qftT (workW n) windowPrecision + eraseT c

/-- Window T at modulus width `n` with U4 charge `u4` and supplied U1/U2/U5 prices,
in the order of `pricedWindowT`. -/
def pricedWindowT_n (n u4 c : ℕ) (p : SitePrice) : ℕ :=
  lookupT_n n swapBits c + p.t1 + qftT (workW n) windowPrecision +
    qftT (dataCarryW n) windowPrecision + p.t2 + qftT (dataCarryW n) windowPrecision + u3T n +
    u4 + qftT (workW n) windowPrecision + p.t5 + eraseT c

/-- Run T at modulus width `n`: catalyst, the windows, the `2n`-bit readout, catalyst. -/
def pricedScheduleT_n (n u4 : ℕ) (ws : List ℕ) (π : ℕ → SitePrice) : ℕ :=
  catalystT + (((List.range ws.length).map fun i =>
    pricedWindowT_n n u4 (ws.getD i 0) (π i)).sum + readoutT_n n) + catalystT

/-! ## Algebra at every width -/

theorem lookupT_n_eq (n k c : ℕ) : lookupT_n n k c = Shor.VE2.TCount.lookupT n k c := rfl

theorem pricedWindowT_n_eq_native (n u4 c : ℕ) (p : SitePrice) :
    pricedWindowT_n n u4 c p = nativeWindowPrice_n n u4 c + (p.t1 + p.t2 + p.t5) := by
  simp only [pricedWindowT_n, nativeWindowPrice_n]
  omega

theorem nativeWindowPrice_n_u4 (n u4 c : ℕ) :
    nativeWindowPrice_n n u4 c = nativeWindowPrice_n n 0 c + u4 := by
  simp only [nativeWindowPrice_n]
  omega

/-- The lookup at width `n`: a unary part plus `8n(2^k − 1)` swap T. -/
theorem lookupT_n_split (n k c : ℕ) :
    lookupT_n n k c = 4 * (2 ^ (c - k) - 2) + 8 * n * (2 ^ k - 1) := by
  unfold lookupT_n
  ring

/-- A schedule of `m` windows of one width `c` with one site price. -/
theorem pricedScheduleT_n_replicate (n u4 m c : ℕ) (p : SitePrice) :
    pricedScheduleT_n n u4 (List.replicate m c) (fun _ => p) =
      2 * catalystT + m * pricedWindowT_n n u4 c p + readoutT_n n := by
  unfold pricedScheduleT_n
  rw [List.length_replicate,
    List.map_congr_left (g := fun _ => pricedWindowT_n n u4 c p) (fun i hi => by
      rw [List.mem_range] at hi
      rw [List.getD_replicate (h := hi)]),
    List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]
  ring

/-! ## The live width: `n = 2048` -/

theorem workW_2048 : workW 2048 = 2106 := rfl

theorem dataCarryW_2048 : dataCarryW 2048 = 2049 := rfl

theorem readoutT_n_2048 : readoutT_n 2048 = 12119450 := by decide +kernel

theorem catalystT_eq : catalystT = 3917 := by decide +kernel

/-- `u4NativeT` is IF's U4 formula at the width-`n` geometry `n = 2048`, `m = workW 2048`,
guard `windowGuard`, on the fixture modulus. -/
theorem u4_fixture_eq :
    Shor.VE2.Native.u4TFormula 2048 (workW 2048) Shor.VE2.Native.ifN windowGuard = u4NativeT :=
  Shor.VE2.Native.u4T_fixture

theorem lookupT_n_2048 (c : ℕ) : lookupT_n 2048 swapBits c = Shor.VE2.TCount.lookupT 2048 7 c := rfl

theorem nativeWindowPrice_n_2048 (c : ℕ) :
    nativeWindowPrice_n 2048 u4NativeT c = nativeWindowPrice c := rfl

/-- Per window: the width-`n` window price at `n = 2048` is the live `pricedWindowT`. -/
theorem pricedWindowT_n_2048 (c : ℕ) (p : SitePrice) :
    pricedWindowT_n 2048 u4NativeT c p = pricedWindowT c p := rfl

/-- The width-`n` schedule price at `n = 2048` is the live `pricedScheduleT`. -/
theorem pricedScheduleT_n_2048 : pricedScheduleT_n 2048 u4NativeT = pricedScheduleT := by
  funext ws π
  simp only [pricedScheduleT_n, pricedScheduleT, pricedWindowT_n_2048, readoutT_n_2048,
    catalystT_eq]

/-- The closed window price restated on the width-`n` window price. -/
theorem nativeWindowPrice_n_closed_2048 (c : ℕ) (h9 : 9 ≤ c) (h27 : c ≤ 27) :
    nativeWindowPrice_n 2048 u4NativeT c =
      8803668 + 4 * (2 ^ (c - 7) - 2) + 4 * (2 ^ (c / 2) + 2 ^ ((c + 1) / 2) - 4) := by
  rw [nativeWindowPrice_n_2048]
  exact nativeWindowPrice_closed c h9 h27

end ForShor.Lowering.Tree.Windowed
