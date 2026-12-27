import PhaseTwo.ManuscriptSteinbergSection
import PhaseTwo.ManuscriptEarlyFormsPin
import PhaseTwo.ManuscriptEarlyClassWeyl

/-! # Simple root and fundamental module data for an ordinary Steinberg section -/

namespace PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank CharTwo.Lattice
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

variable {K A B R M ι : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
  [AddCommGroup M] [Module K M] {G : AffineGroup K A} {r p : ℕ}

open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open PhaseTwo.Manuscript.Forms PhaseTwo.Manuscript.ClassFunctions
variable {F : G.Flag} {d : F.Data}

/-- Integral root and weight coordinates and rank-one Gauss identities.
No unipotence condition formulated with the prime two is used. -/
structure System (d : F.Data) where
  α : Fin F.rank → F.P
  simple : ∀ i, α i ∈ simpleRoots d.roots
  indep : LinearIndependent ℤ α
  positive : ∀ i, 0 < d.height (α i)
  ω : Fin F.rank → F.P
  pairing : ∀ i j, Lattice.pair (ω i) (d.coroot (α j)) = if j = i then 1 else 0
  basis : ∀ a : F.P, (∑ i, Lattice.pair a (d.coroot (α i)) • ω i) = a
  regular : ∀ i, 0 < d.height (ω i)
  pin : ∀ i, Pin d (α i)

/-- A finite weight basis with one highest vector. -/
structure Highest (F : G.Flag) where
  V : Type
  [add : AddCommGroup V]
  [module : Module K V]
  ρ : G.Representation V
  I : Type
  [finite : Fintype I]
  b : Module.Basis I K V
  wt : I → F.P
  diag : ∀ (t : TorusPoints K F.rank) (j : I),
    ρ.onPoints (F.T.τ t) (b j) = (character (wt j) t : K) • b j
  top : I

attribute [instance] Highest.add Highest.module Highest.finite

namespace Highest
variable (V : Highest F)

abbrev mat := V.ρ.pointMatrix V.b K

theorem torus (t : TorusPoints K F.rank) (i j : V.I) :
    V.mat (F.T.τ t) i j = if i = j then (character (V.wt j) t : K) else 0 := by
  refine (V.ρ.regular_coeff (V.b.coord i) (V.b j) _).trans ?_
  rw [V.diag,
    map_smul,Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_apply]
  by_cases h : i = j
  · simp [h]
  · simp [h,Ne.symm h]

abbrev tr : A := PhaseTwo.Manuscript.ClassFunctions.trace V.ρ V.b

theorem tr_eval (x : G.Point K) : x.eval V.tr = (V.mat x).trace := by
  rw [tr,PhaseTwo.Manuscript.ClassFunctions.trace,map_sum,Matrix.trace]
  rfl

end Highest

/-- One fundamental representation per node with its usual extremal
weight. Lower weights need not be specified. -/
structure Family (D : System d) where
  rep : Fin F.rank → Highest F
  highest : ∀ i, (rep i).wt (rep i).top = D.ω i
  lower : ∀ i (j : (rep i).I), j ≠ (rep i).top →
    d.height ((rep i).wt j) < d.height (D.ω i)

namespace System
variable (D : System d)

abbrev pairingAt (a : F.P) (i : Fin F.rank) : ℤ := Lattice.pair a (d.coroot (D.α i))
abbrev exp (a : F.P) (i : Fin F.rank) : ℕ := (D.pairingAt a i).toNat
def Positive (a : F.P) : Prop := ∀ i, 0 ≤ D.pairingAt a i

end System

namespace Family
variable {D : System d} (V : Family D)

/-- Fundamental traces minus their values at the identity. -/
def χ (i : Fin F.rank) : A := (V.rep i).tr - (Fintype.card (V.rep i).I : A)

theorem subset : Ideal.span (Set.range V.χ) ≤ traceIdeal G := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  let W := V.rep i
  exact Ideal.subset_span ⟨W.V,W.add,W.module,W.ρ,W.I,W.finite,inferInstance,W.b,rfl⟩

end Family

end
end PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
