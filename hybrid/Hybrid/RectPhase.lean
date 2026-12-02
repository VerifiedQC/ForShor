import Hybrid.ProviderComposition

namespace Hybrid
open PhaseProduct.Physical PhaseProduct.Physical.KMY

/-- An explicit physical rectangular split. The lower-square provider is chosen
by the caller; no universal recursion arity is imposed by this interface. -/
structure Rectangle (site : PhaseSite) where
  x0 : List Nat
  x1 : List Nat
  z0 : List Nat
  z1 : List Nat
  left_eq : site.left = x0 ++ x1
  right_eq : site.right = z0 ++ z1

namespace Rectangle
variable {site : PhaseSite}

def split (site : PhaseSite) (q : Nat) : Rectangle site where
  x0 := site.left.take q
  x1 := site.left.drop q
  z0 := site.right.take q
  z1 := site.right.drop q
  left_eq := (List.take_append_drop q site.left).symm
  right_eq := (List.take_append_drop q site.right).symm

def subsite (site : PhaseSite) (tag : String) (xs zs : List Nat) (scale : ℚ) : PhaseSite :=
  ⟨site.id ++ tag,xs,zs,site.control,site.coefficient * scale⟩

def lower (r : Rectangle site) : PhaseSite := subsite site "/00" r.x0 r.z0 1
def upperRight (r : Rectangle site) : PhaseSite := subsite site "/01" r.x0 r.z1 (2^r.z0.length)
def lowerLeft (r : Rectangle site) : PhaseSite := subsite site "/10" r.x1 r.z0 (2^r.x0.length)
def upper (r : Rectangle site) : PhaseSite := subsite site "/11" r.x1 r.z1 (2^(r.x0.length+r.z0.length))

theorem sub_apart (a : site.Apart) (xs zs : List Nat)
    (hx : xs.Sublist site.left) (hz : zs.Sublist site.right) (tag : String) (scale : ℚ) :
    (subsite site tag xs zs scale).Apart := by
  refine ⟨hx.nodup a.1,hz.nodup a.2.1,?_,?_⟩
  · intro i hi j hj
    exact a.2.2.1 i (hx.subset hi) j (hz.subset hj)
  · intro c hc
    exact ⟨fun i hi => (a.2.2.2 c hc).1 i (hx.subset hi),
      fun j hj => (a.2.2.2 c hc).2 j (hz.subset hj)⟩

theorem x0_sub (r : Rectangle site) : r.x0.Sublist site.left := by
  rw [r.left_eq]; exact List.sublist_append_left _ _
theorem x1_sub (r : Rectangle site) : r.x1.Sublist site.left := by
  rw [r.left_eq]; exact List.sublist_append_right _ _
theorem z0_sub (r : Rectangle site) : r.z0.Sublist site.right := by
  rw [r.right_eq]; exact List.sublist_append_left _ _
theorem z1_sub (r : Rectangle site) : r.z1.Sublist site.right := by
  rw [r.right_eq]; exact List.sublist_append_right _ _

def part (tag : String) (xs zs : List Nat) (scale : ℚ)
    (hx : xs ⊆ site.left) (hz : zs ⊆ site.right)
    (p : PhaseProvider (subsite site tag xs zs scale))
    (root : p.authority = (subsite site tag xs zs scale).rootAuthority) : PhasePart site :=
  ⟨_,p,root,rfl,hx,hz⟩

def parts (r : Rectangle site) (a : site.Apart) (p : PhaseProvider r.lower)
    (root : p.authority = r.lower.rootAuthority) : List (PhasePart site) :=
  [part "/00" r.x0 r.z0 1 r.x0_sub.subset r.z0_sub.subset p root,
   part "/01" r.x0 r.z1 (2^r.z0.length) r.x0_sub.subset r.z1_sub.subset
     (PhaseSite.grid _ (sub_apart a _ _ r.x0_sub r.z1_sub _ _)) rfl,
   part "/10" r.x1 r.z0 (2^r.x0.length) r.x1_sub.subset r.z0_sub.subset
     (PhaseSite.grid _ (sub_apart a _ _ r.x1_sub r.z0_sub _ _)) rfl,
   part "/11" r.x1 r.z1 (2^(r.x0.length+r.z0.length)) r.x1_sub.subset r.z1_sub.subset
     (PhaseSite.grid _ (sub_apart a _ _ r.x1_sub r.z1_sub _ _)) rfl]

theorem phase_sum (r : Rectangle site) (a : site.Apart) (p : PhaseProvider r.lower)
    (root : p.authority = r.lower.rootAuthority) (s : Bits Nat) :
    PhaseComposition.exponent (r.parts a p root) s = site.exponent s := by
  simp only [parts,part,PhaseComposition.exponent,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,add_zero,PhaseSite.exponent,subsite,mul_one]
  rw [r.left_eq,r.right_eq,rectangular_phase]
  ring

/-- Actual complete trace: one caller-selected square implementation plus three
literal rectangular grid strips, all rebased with original nested loans intact. -/
def provider (r : Rectangle site) (a : site.Apart) (p : PhaseProvider r.lower)
    (root : p.authority = r.lower.rootAuthority) : PhaseProvider site :=
  PhaseComposition.provider site a (r.parts a p root) (r.phase_sum a p root)

theorem provider_root (r : Rectangle site) (a : site.Apart) (p : PhaseProvider r.lower)
    (root : p.authority = r.lower.rootAuthority) :
    (r.provider a p root).authority = site.rootAuthority := rfl

#print axioms phase_sum
#print axioms provider
end Rectangle
end Hybrid
