import ApproxQFT.Proofs.Resources
import Std.Data.TreeMap.Lemmas

namespace ArithmeticAQFT

open Shor

/-- Literal rational-pi angles with multiplicities. Balanced search trees merge equal keys. -/
abbrev PhaseFrequency := Std.TreeMap Angle ℕ

namespace PhaseFrequency

def multiplicity (f : PhaseFrequency) (θ : Angle) := f[θ]?.getD 0

def record (f : PhaseFrequency) (θ : Angle) (n : ℕ) : PhaseFrequency :=
  if n = 0 then f else f.insert θ (f.multiplicity θ + n)

/-- Accumulate weighted bins without expanding any multiplicity. -/
def collect (bins : List (Angle × ℕ)) (init : PhaseFrequency := ∅) : PhaseFrequency :=
  bins.foldl (fun f p => f.record p.1 p.2) init

def union (f g : PhaseFrequency) := collect g.toList f

def push (q : Angle) (f : PhaseFrequency) :=
  collect (f.toList.map fun p => (q * p.1, p.2))

def inverse (f : PhaseFrequency) := push (-1) f

def occurrences (f : PhaseFrequency) := (f.toList.map Prod.snd).sum

def support (f : PhaseFrequency) := (f.toList.filter fun p => p.2 != 0).map Prod.fst

/-- Specification only. Efficient reports use the tree operations above. -/
def binHistogram (bins : List (Angle × ℕ)) : Multiset Angle :=
  (bins.map fun p => p.2 • ({p.1} : Multiset Angle)).sum

def histogram (f : PhaseFrequency) := binHistogram f.toList

@[simp] theorem binHistogram_nil : binHistogram [] = 0 := rfl

@[simp] theorem binHistogram_cons (p : Angle × ℕ) (ps) :
    binHistogram (p :: ps) = p.2 • {p.1} + binHistogram ps := rfl

@[simp] theorem binHistogram_append (bs cs) :
    binHistogram (bs ++ cs) = binHistogram bs + binHistogram cs := by
  simp [binHistogram]

private theorem count_absent (θ : Angle) (bs : List (Angle × ℕ))
    (h : ∀ p ∈ bs, p.1 ≠ θ) : (binHistogram bs).count θ = 0 := by
  induction bs with
  | nil => simp
  | cons p ps ih =>
    have h₁ := h p List.mem_cons_self
    have h₂ := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
    simp [Ne.symm h₁, h₂]

private theorem count_entry (bs : List (Angle × ℕ))
    (hd : bs.Pairwise (fun a b => a.1 ≠ b.1)) {p : Angle × ℕ}
    (hp : p ∈ bs) : (binHistogram bs).count p.1 = p.2 := by
  induction bs with
  | nil => simp at hp
  | cons t ts ih =>
    obtain ⟨h, ht⟩ := List.pairwise_cons.mp hd
    rcases List.mem_cons.mp hp with rfl | hp
    · simp [Multiset.count_nsmul, count_absent _ ts (fun u hu => (h u hu).symm)]
    · have hn := h p hp
      simp [Ne.symm hn, ih ht hp]

theorem count_histogram (f : PhaseFrequency) (θ : Angle) :
    (histogram f).count θ = f.multiplicity θ := by
  unfold histogram multiplicity
  cases he : f[θ]? with
  | none =>
    apply count_absent
    rintro ⟨k,v⟩ hp rfl
    simp [he] at hp
  | some n =>
    apply count_entry f.toList _ (p := (θ,n)) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr he)
    exact f.distinct_keys_toList.imp (fun h e => h (by simp [e]))

theorem multiplicity_record (f : PhaseFrequency) (k θ : Angle) (n : ℕ) :
    (f.record k n).multiplicity θ = f.multiplicity θ + if k = θ then n else 0 := by
  by_cases hn : n = 0
  · simp [record, hn]
  by_cases hk : k = θ
  · subst k
    simp [record, hn, multiplicity]
  · simp [record, hn, multiplicity, Std.TreeMap.getElem?_insert, hk]

theorem count_collect (bins : List (Angle × ℕ)) (f : PhaseFrequency) (θ : Angle) :
    (collect bins f).multiplicity θ = f.multiplicity θ + (binHistogram bins).count θ := by
  induction bins generalizing f with
  | nil => simp [collect]
  | cons p ps ih =>
    change (collect ps (f.record p.1 p.2)).multiplicity θ = _
    rw [ih, multiplicity_record]
    by_cases h : p.1 = θ <;> simp [h, Ne.symm, Multiset.count_nsmul, Nat.add_assoc]

theorem histogram_collect (bins : List (Angle × ℕ)) (f : PhaseFrequency) :
    (collect bins f).histogram = f.histogram + binHistogram bins := by
  ext θ
  simp [count_histogram, count_collect]

@[simp] theorem histogram_empty : histogram ∅ = 0 := rfl

theorem histogram_union (f g : PhaseFrequency) :
    (union f g).histogram = f.histogram + g.histogram := histogram_collect _ _

private theorem binHistogram_map (bs : List (Angle × ℕ)) (φ : Angle → Angle) :
    binHistogram (bs.map fun p => (φ p.1, p.2)) = (binHistogram bs).map φ := by
  induction bs with
  | nil => rfl
  | cons p ps ih => simp [ih, Multiset.map_nsmul]

theorem histogram_push (q : Angle) (f : PhaseFrequency) :
    (push q f).histogram = f.histogram.map (q * ·) := by
  rw [push, histogram_collect, histogram_empty, zero_add, binHistogram_map]
  rfl

theorem histogram_push_push (p q : Angle) (f : PhaseFrequency) :
    (push p (push q f)).histogram = (push (p*q) f).histogram := by
  simp [histogram_push, Multiset.map_map, mul_assoc]

theorem histogram_inverse (f : PhaseFrequency) :
    f.inverse.histogram = f.histogram.map Neg.neg := by simp [inverse, histogram_push]

theorem occurrences_eq (f : PhaseFrequency) : f.occurrences = f.histogram.card := by
  unfold occurrences histogram
  induction f.toList with
  | nil => rfl
  | cons p ps ih => simp [ih, Multiset.card_nsmul]

theorem mem_support (f : PhaseFrequency) (θ : Angle) :
    θ ∈ f.support ↔ f.multiplicity θ ≠ 0 := by
  simp only [support, List.mem_map, List.mem_filter, bne_iff_ne]
  cases he : f[θ]? with
  | none =>
    simp only [multiplicity, he, Option.getD_none, ne_self_iff_false, iff_false]
    rintro ⟨⟨k,n⟩, ⟨hm, _⟩, rfl⟩
    simp [he] at hm
  | some n =>
    simp only [multiplicity, he, Option.getD_some]
    constructor
    · rintro ⟨⟨k,v⟩, ⟨hm, hv⟩, rfl⟩
      have : n = v := Option.some.inj (he.symm.trans (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hm))
      simpa [this] using hv
    · exact fun hn => ⟨(θ,n), ⟨Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr he, hn⟩, rfl⟩

/-- Reference fold for an already emitted circuit. Width-only summaries bypass this traversal. -/
def ofGate (g : LowGate) (inv : Bool := false) : PhaseFrequency :=
  match g with
  | .seq u v => union (ofGate u inv) (ofGate v inv)
  | .adj u => ofGate u (!inv)
  | .Phase _ θ => collect [(if inv then -θ else θ, 1)]
  | _ => ∅

theorem histogram_ofGate (g : LowGate) (inv : Bool) :
    (ofGate g inv).histogram = phaseHistogram g inv := by
  induction g generalizing inv with
  | seq u v hu hv => simp [ofGate, histogram_union, hu, hv, phaseHistogram]
  | adj u hu => exact hu (!inv)
  | Phase q θ => simp [ofGate, histogram_collect, phaseHistogram]
  | _ => rfl

theorem multiplicity_ofGate (g : LowGate) (inv : Bool) (θ : Angle) :
    (ofGate g inv).multiplicity θ = (phaseHistogram g inv).count θ := by
  rw [← count_histogram, histogram_ofGate]

end PhaseFrequency
end ArithmeticAQFT
