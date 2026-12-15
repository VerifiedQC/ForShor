import ForShor.ShorVerification.Implementation.AF.Proofs.KickPeakParts

/-!
# Kick-form qubit peaks: the open name nodes of the macro sites and unsigned products (lane K)

P-AF17r2 run 1's `usingOps` / `siteOps` variants of its proved `prodOps` facts (`SF17.sf_N5c_prodOps_names`,
`SF17.sf_N6_prodOps`), as statements. The J5 and hybrid peak statements need them (the full-board sites are
`siteOps` / `usingOps` streams). The run's N5b (`realise` preserves names) was false as written (a controlled tap
needs `ctrl = some c`; a register kick only appears at `cfg.mstar ≤ Q.length`) and is not restated: the variants
below are what is used.
-/

namespace Shor
namespace SF17

open AF AF.KickForm AF.KickLower AF.KickCert AF.KickBoards

/-- Every op of an unsigned product's stream names only its operands (and the control and the transient). -/
abbrev sf_N5c_usingOps_names_Stmt : Prop :=
  ∀ (P : ShorLoweringPolicy) (_hP : P.Admissible) (t : ShorLoweringTree) (cfg : Cfg) (ctrl : Option ℕ) (phi : Angle)
    (x z : Reg), ∀ o ∈ usingOps P t cfg ctrl phi x z, sf_Names ctrl cfg x z o

/-- The same for a macro site's stream. -/
abbrev sf_N5c_siteOps_names_Stmt : Prop :=
  ∀ (P : ShorLoweringPolicy) (_hP : P.Admissible) (t : ShorLoweringTree) (cfg : Cfg) (rho : ℚ) (ctrl : Option ℕ)
    (phi : Angle) (x z : Reg), ∀ o ∈ siteOps P t cfg rho ctrl phi x z, sf_Names ctrl cfg x z o

/-- Under AF-B2u below its threshold an unsigned product's stream has no register kick. -/
abbrev sf_N6_usingOps_Stmt : Prop :=
  ∀ (P : ShorLoweringPolicy) (_hP : P.Admissible) (t : ShorLoweringTree) (p : KParams) (tc : ℕ) (ctrl : Option ℕ)
    (phi : Angle) (x z : Reg) (_hw : B2uWidthsOK .b2u x.width z.width),
    ∀ o ∈ usingOps P t (Form.b2u.config p tc) ctrl phi x z, ∀ (Q : List ℕ) (s : Bool) (c : ℚ), o ≠ .kreg Q s c

/-- The same for a macro site's stream. -/
abbrev sf_N6_siteOps_Stmt : Prop :=
  ∀ (P : ShorLoweringPolicy) (_hP : P.Admissible) (t : ShorLoweringTree) (p : KParams) (tc : ℕ) (rho : ℚ)
    (ctrl : Option ℕ) (phi : Angle) (x z : Reg) (_hw : B2uWidthsOK .b2u x.width z.width),
    ∀ o ∈ siteOps P t (Form.b2u.config p tc) rho ctrl phi x z, ∀ (Q : List ℕ) (s : Bool) (c : ℚ), o ≠ .kreg Q s c

/-- The four, bundled. -/
structure PeakNodes : Prop where
  usingNames : sf_N5c_usingOps_names_Stmt
  siteNames : sf_N5c_siteOps_names_Stmt
  usingNoKreg : sf_N6_usingOps_Stmt
  siteNoKreg : sf_N6_siteOps_Stmt

end SF17
end Shor
