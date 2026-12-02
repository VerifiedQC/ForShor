import Hybrid.CTProvider
import Hybrid.RectFamily
import Hybrid.CircuitIR
import Hybrid.StreamProof
import Hybrid.ProviderWitness

namespace Hybrid.Fixtures
open Shor ArithmeticAQFT

private theorem apart (x z : Reg) (h : Shor.Disjoint x z) (tag : String) (θ : Angle) :
    (⟨tag,x.qubits,z.qubits,none,θ⟩ : PhaseSite).Apart := by
  refine ⟨x.nodup,z.nodup,?_,?_⟩
  · intro a ha b hb he
    subst b
    exact h ha hb
  · simp

def resolver (contextTag : String) (relaxed : Bool) : CTResolver where
  tag x z θ := contextTag ++ ":" ++ toString x.qubits ++ ":" ++ toString z.qubits ++ ":" ++ toString θ
  choose x z θ h := if relaxed then largestSquarePolicy _ (apart x z h _ θ)
    else PhaseSite.grid _ (apart x z h _ θ)
  root x z θ h := by
    split
    · exact largestSquarePolicy_root _ _
    · rfl

def oddSmall : Layout where
  lowWork := ⟨[3,4],by decide⟩
  highWork := ⟨[],by decide⟩
  data := ⟨[0,1],by decide⟩
  top := 2
  helper := 6
  flag := 5
  distinct := by decide

def evenSmall : Layout where
  lowWork := ⟨[3],by decide⟩
  highWork := ⟨[4],by decide⟩
  data := ⟨[0,1],by decide⟩
  top := 2
  helper := 6
  flag := 5
  distinct := by decide

def oddRelaxed : Layout where
  lowWork := ⟨[4,5,6,7],by decide⟩
  highWork := ⟨[],by decide⟩
  data := ⟨[0,1,2],by decide⟩
  top := 3
  helper := 9
  flag := 8
  distinct := by decide

def qft8 : Reg := ⟨[0,1,2,3,4,5,6,7],by decide⟩

theorem oddSmall_admitted : StreamAdmission oddSmall 3 3 := by
  refine ⟨by decide,by decide,?_,?_⟩ <;> decide

theorem evenSmall_admitted : StreamAdmission evenSmall 2 1 := by
  refine ⟨by decide,by decide,?_,?_⟩ <;> decide

theorem oddRelaxed_admitted : StreamAdmission oddRelaxed 5 5 := by
  refine ⟨by decide,by decide,?_,?_⟩ <;> decide

def gates : List (String × LowGate) :=
  [("controlled-kmy",ProviderWitness.selected.circuit),
   ("comparator-odd-grid",streamedComparator (resolver "odd" false).middle oddSmall 3),
   ("comparator-even-grid",streamedComparator (resolver "even" false).middle evenSmall 1),
   ("comparator-odd-relaxed",streamedComparator (resolver "relaxed" true).middle oddRelaxed 5),
   ("ct8-relaxed",scaledCT (resolver "ct8" true).middle 1 qft8),
   ("scaled-ct8-relaxed",scaledCT (resolver "scaled-ct8" true).middle (-3) qft8),
   ("step3-grid",Step3.step3 (resolver "step3" false).middle
     (show Step3.Layout (⟨[0,1,2],by decide⟩ : Reg) 3 5 from ⟨by decide,by decide,by decide⟩) 3)]

def exportFixtures : IO Unit := do
  for (name,g) in gates do
    match CircuitIR.encode g with
    | none => throw (IO.userError ("unencodable fixture " ++ name))
    | some t => IO.println ("HYBRID_EXPORT " ++ (Lean.Json.mkObj
        [("name",.str name),("artifact",t.document)]).compress)

#print axioms oddSmall_admitted
#print axioms evenSmall_admitted
#print axioms oddRelaxed_admitted
#print axioms CTResolver.middle_exact
#eval exportFixtures
end Hybrid.Fixtures
