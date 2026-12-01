import ForShor.ShorVerification.ElemGate.DesignParameters.Proofs.Gidney

/-!
# The size of the reference design

The ripple has six gates per position, so the Cuccaro adder has at most `6 w` gates, `w` the operand width. A Toffoli
ladder has at most two gates per control and the multi-controlled `X` at most four, so the borrowing negation has at
most `19 w + 4`. Gidney's ripple has at most twelve gates per position, one measurement in all but the
last, and one Toffoli in all but the last, against two per position for the Cuccaro ripple.
-/

namespace Shor

namespace ElemGate

theorem gateCount_ripple : ∀ (c : ℕ) (ts ss : List ℕ), (ripple c ts ss).gateCount ≤ 6 * ts.length
  | c, t :: ts, s :: ss => by
    have h := gateCount_ripple s ts ss
    show 3 + ((ripple s ts ss).gateCount + 3) ≤ 6 * (ts.length + 1)
    omega
  | _, [], _ => Nat.zero_le _
  | _, _ :: _, [] => Nat.zero_le _

theorem gateCount_cuccaroAdd (a b anc : Reg) : (cuccaroAdd a b anc).gateCount ≤ 6 * regSize a := by
  unfold cuccaroAdd
  split
  · exact gateCount_ripple _ _ _
  · exact Nat.zero_le _

theorem gateCount_xAll : ∀ l : List ℕ, (xAll l).gateCount = l.length
  | [] => rfl
  | q :: l => by
    show 1 + (xAll l).gateCount = l.length + 1
    rw [gateCount_xAll l]
    omega

theorem gateCount_toffoliLadder (x : ℕ) : ∀ cs ns : List ℕ, (toffoliLadder x cs ns).gateCount ≤ 2 * cs.length
  | [], _ => Nat.zero_le _
  | [_], [] => Nat.zero_le _
  | [_], [_] => by show 1 ≤ 2 * 1; omega
  | [_], _ :: _ :: _ => Nat.zero_le _
  | _ :: _ :: _, [] => Nat.zero_le _
  | _ :: _ :: _, [_] => Nat.zero_le _
  | c :: c' :: cs, n :: n' :: ns => by
    have h := gateCount_toffoliLadder x (c' :: cs) (n' :: ns)
    show 1 + ((toffoliLadder x (c' :: cs) (n' :: ns)).gateCount + 1) ≤ 2 * (c :: c' :: cs).length
    simp only [List.length_cons] at h ⊢
    omega

theorem gateCount_mcx (xs hs : List ℕ) (t : ℕ) : (mcx xs hs t).gateCount ≤ 4 * xs.length + 1 := by
  match xs with
  | [] => show 1 ≤ _; omega
  | [_] => show 1 ≤ _; simp
  | x :: c :: cs =>
    have h₁ := gateCount_toffoliLadder x (c :: cs) (t :: hs.take cs.length)
    have h₂ := gateCount_toffoliLadder x cs (hs.take cs.length)
    show (toffoliLadder x (c :: cs) _).gateCount + (toffoliLadder x cs _).gateCount ≤ _
    simp only [List.length_cons] at h₁ ⊢
    omega

theorem gateCount_addBit (E : ElemGate) (c : ℕ) (ts ss : List ℕ) :
    (addBit E c ts ss).gateCount ≤ 14 * ts.length + 2 * E.gateCount := by
  have h₁ := gateCount_xAll ts
  have h₂ := gateCount_ripple c ts ss
  show (xAll ts).gateCount + ((ripple c ts ss).gateCount + ((xAll ts).gateCount + (E.gateCount +
    ((ripple c ts ss).gateCount + E.gateCount)))) ≤ _
  omega

theorem gateCount_increment (ts : List ℕ) (c : ℕ) (pad : List ℕ) :
    (increment ts c pad).gateCount ≤ 18 * ts.length + 4 := by
  obtain ⟨L, hL⟩ : ∃ L, L = ts.take (ts.length / 2) := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = ts.drop (ts.length / 2) := ⟨_, rfl⟩
  have hmap : (increment ts c pad).gateCount = (addBit (mcx L H c) c H ((L ++ pad).take H.length)).gateCount +
      (addBit (.X c) c L (H.take L.length)).gateCount := by rw [hL, hH]; rfl
  have h₁ := gateCount_addBit (mcx L H c) c H ((L ++ pad).take H.length)
  have h₂ := gateCount_mcx L H c
  have h₃ := gateCount_addBit (.X c) c L (H.take L.length)
  have hX : (ElemGate.X c).gateCount = 1 := rfl
  have hLl : L.length = ts.length / 2 := by rw [hL, List.length_take]; omega
  have hHl : H.length = ts.length - ts.length / 2 := by rw [hH, List.length_drop]
  rw [hmap]
  omega

theorem gateCount_borrowNegate (r anc : Reg) : (borrowNegate r anc).gateCount ≤ 19 * regSize r + 4 := by
  unfold borrowNegate
  cases anc.qubits with
  | nil => exact Nat.zero_le _
  | cons c pad =>
    have h₁ := gateCount_xAll r.qubits
    have h₂ := gateCount_increment r.qubits c pad
    show (xAll r.qubits).gateCount + (increment r.qubits c pad).gateCount ≤ _
    have : r.qubits.length = regSize r := rfl
    omega

theorem gateCount_adjIf (inv : Bool) (E : ElemGate) : (E.adjIf inv).gateCount = E.gateCount := by
  cases inv <;> rfl

theorem toffoli_ripple : ∀ (c : ℕ) (ts ss : List ℕ), ts.length = ss.length →
    (ripple c ts ss).resources.toffoli = 2 * ts.length
  | c, t :: ts, s :: ss, h => by
    have ih := toffoli_ripple s ts ss (by simpa using h)
    show 1 + ((ripple s ts ss).resources.toffoli + 1) = 2 * (ts.length + 1)
    omega
  | _, [], [], _ => rfl
  | _, [], _ :: _, h => absurd h (by simp)
  | _, _ :: _, [], h => absurd h (by simp)

theorem toffoli_xAll : ∀ l : List ℕ, (xAll l).resources.toffoli = 0
  | [] => rfl
  | q :: l => by
    show 0 + (xAll l).resources.toffoli = 0
    rw [toffoli_xAll l]

theorem toffoli_toffoliLadder (x : ℕ) : ∀ cs ns : List ℕ, cs.length = ns.length →
    (toffoliLadder x cs ns).resources.toffoli = 2 * cs.length - 1
  | [], [], _ => rfl
  | [_], [_], _ => rfl
  | c :: c' :: cs, n :: n' :: ns, h => by
    have ih := toffoli_toffoliLadder x (c' :: cs) (n' :: ns) (by simpa using h)
    show 1 + ((toffoliLadder x (c' :: cs) (n' :: ns)).resources.toffoli + 1) = 2 * (c :: c' :: cs).length - 1
    simp only [List.length_cons] at ih ⊢
    omega
  | [], _ :: _, h => absurd h (by simp)
  | _ :: _, [], h => absurd h (by simp)
  | [_], _ :: _ :: _, h => absurd h (by simp)
  | _ :: _ :: _, [_], h => absurd h (by simp)

/-- `k ≥ 3` controls cost `4 (k - 2)` Toffolis. -/
theorem toffoli_mcx (xs hs : List ℕ) (t : ℕ) (h3 : 3 ≤ xs.length) (hk : xs.length ≤ hs.length + 2) :
    (mcx xs hs t).resources.toffoli = 4 * (xs.length - 2) := by
  match xs, h3, hk with
  | x :: c :: cs, h3', hk' =>
    have hl : (x :: c :: cs).length = cs.length + 2 := rfl
    have hp : (hs.take cs.length).length = cs.length := by rw [List.length_take]; omega
    have h₁ := toffoli_toffoliLadder x (c :: cs) (t :: hs.take cs.length) (by simp [hp])
    have h₂ := toffoli_toffoliLadder x cs (hs.take cs.length) hp.symm
    have hl₁ : (c :: cs).length = cs.length + 1 := rfl
    show (toffoliLadder x (c :: cs) _).resources.toffoli + (toffoliLadder x cs _).resources.toffoli = _
    rw [h₁, h₂, hl, hl₁]
    omega

theorem toffoli_addBit (E : ElemGate) (c : ℕ) (ts ss : List ℕ) (hlen : ts.length = ss.length) :
    (addBit E c ts ss).resources.toffoli = 4 * ts.length + 2 * E.resources.toffoli := by
  have h₁ := toffoli_xAll ts
  have h₂ := toffoli_ripple c ts ss hlen
  show (xAll ts).resources.toffoli + ((ripple c ts ss).resources.toffoli + ((xAll ts).resources.toffoli +
    (E.resources.toffoli + ((ripple c ts ss).resources.toffoli + E.resources.toffoli)))) = _
  omega

/-- At width `w ≥ 6` the increment costs `4 w + 8 ⌊w / 2⌋ - 16` Toffolis. -/
theorem toffoli_increment (ts : List ℕ) (c : ℕ) (pad : List ℕ) (hlen : ts.length % 2 ≤ pad.length)
    (h6 : 6 ≤ ts.length) :
    (increment ts c pad).resources.toffoli = 4 * ts.length + 8 * (ts.length / 2) - 16 := by
  obtain ⟨L, hL⟩ : ∃ L, L = ts.take (ts.length / 2) := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = ts.drop (ts.length / 2) := ⟨_, rfl⟩
  have hLl : L.length = ts.length / 2 := by rw [hL, List.length_take]; omega
  have hHl : H.length = ts.length - ts.length / 2 := by rw [hH, List.length_drop]
  have hmap : (increment ts c pad).resources.toffoli =
      (addBit (mcx L H c) c H ((L ++ pad).take H.length)).resources.toffoli +
      (addBit (.X c) c L (H.take L.length)).resources.toffoli := by rw [hL, hH]; rfl
  rw [hmap, toffoli_addBit _ _ _ _ (by rw [List.length_take, List.length_append]; omega),
    toffoli_addBit _ _ _ _ (by rw [List.length_take]; omega), toffoli_mcx L H c (by omega) (by omega)]
  show 4 * H.length + 2 * (4 * (L.length - 2)) + (4 * L.length + 2 * 0) = _
  omega


/-- At width `w ≥ 6` the borrowing negation costs `4 w + 8 ⌊w / 2⌋ - 16` Toffolis, the increment's. -/
theorem toffoli_borrowNegate (r anc : Reg) (hw : regSize anc = regSize r % 2 + 1) (h6 : 6 ≤ regSize r) :
    (borrowNegate r anc).resources.toffoli = 4 * regSize r + 8 * (regSize r / 2) - 16 := by
  obtain ⟨c, pad, hcp⟩ : ∃ c pad, anc.qubits = c :: pad := by
    cases h : anc.qubits with
    | nil => exact absurd (show anc.qubits.length = regSize r % 2 + 1 from hw) (by simp [h])
    | cons c pad => exact ⟨c, pad, rfl⟩
  have hpad : pad.length = regSize r % 2 := by
    have : anc.qubits.length = regSize r % 2 + 1 := hw
    rw [hcp, List.length_cons] at this
    omega
  have hmap : (borrowNegate r anc).resources.toffoli =
      (xAll r.qubits).resources.toffoli + (increment r.qubits c pad).resources.toffoli := by
    unfold borrowNegate; rw [hcp]; rfl
  rw [hmap, toffoli_xAll, toffoli_increment r.qubits c pad (by rw [hpad]; rfl) h6, Nat.zero_add]
  rfl

end ElemGate

open ElemGate

theorem Resources.toffoli_add (a b : Resources) : (a + b).toffoli = a.toffoli + b.toffoli := rfl

theorem gates_uncomputeAnd (a b t c : ℕ) : (uncomputeAnd a b t c).resources.gates = 5 := rfl

theorem gates_gidneyRipple : ∀ (c : ℕ) (ts ss ks : List ℕ), (gidneyRipple c ts ss ks).resources.gates ≤ 12 * ts.length
  | _, [], _, _ => Nat.zero_le _
  | _, [_], [], _ => Nat.zero_le _
  | _, [_], _ :: _ :: _, _ => Nat.zero_le _
  | _, _ :: _ :: _, [], _ => Nat.zero_le _
  | _, _ :: _ :: _, [_], _ => Nat.zero_le _
  | _, _ :: _ :: _, _ :: _ :: _, [] => Nat.zero_le _
  | _, [_], [_], _ => by show 2 ≤ 12 * 1; omega
  | c, t :: t' :: T, s :: s' :: S, k :: K => by
    have ih := gates_gidneyRipple k (t' :: T) (s' :: S) K
    show (Prog.resources (.gate _) + (Prog.resources (gidneyRipple k (t' :: T) (s' :: S) K) +
      (Prog.resources (.gate _) + (Prog.resources (uncomputeAnd t s k k) + Prog.resources (.gate _))))).gates ≤ _
    simp only [Resources.gates_add, Prog.resources_gate, ElemGate.gates_resources, gates_uncomputeAnd]
    simp only [List.length_cons] at ih ⊢
    have h1 : (gidneyFwd c t s k).gateCount = 4 := rfl
    have h2 : (ElemGate.CNOT c k).gateCount = 1 := rfl
    have h3 : (ElemGate.seq (.CNOT c s) (.CNOT s t)).gateCount = 2 := rfl
    omega

theorem toffoli_gidneyRipple : ∀ (c : ℕ) (ts ss ks : List ℕ),
    (gidneyRipple c ts ss ks).resources.toffoli ≤ ts.length - 1
  | _, [], _, _ => Nat.zero_le _
  | _, [_], [], _ => Nat.zero_le _
  | _, [_], _ :: _ :: _, _ => Nat.zero_le _
  | _, _ :: _ :: _, [], _ => Nat.zero_le _
  | _, _ :: _ :: _, [_], _ => Nat.zero_le _
  | _, _ :: _ :: _, _ :: _ :: _, [] => Nat.zero_le _
  | _, [_], [_], _ => le_refl _
  | c, t :: t' :: T, s :: s' :: S, k :: K => by
    have ih := toffoli_gidneyRipple k (t' :: T) (s' :: S) K
    show 1 + ((gidneyRipple k (t' :: T) (s' :: S) K).resources.toffoli + (0 + (0 + 0))) ≤ _
    simp only [List.length_cons] at ih ⊢
    omega

theorem gates_gidneyAdd (a b anc : Reg) : (gidneyAdd a b anc).resources.gates ≤ 12 * regSize a := by
  unfold gidneyAdd
  split
  · exact gates_gidneyRipple _ _ _ _
  · exact Nat.zero_le _

theorem toffoli_gidneyAdd (a b anc : Reg) : (gidneyAdd a b anc).resources.toffoli ≤ regSize a - 1 := by
  unfold gidneyAdd
  split
  · exact toffoli_gidneyRipple _ _ _ _
  · exact Nat.zero_le _

end Shor
