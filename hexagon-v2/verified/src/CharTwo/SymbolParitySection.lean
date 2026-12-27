import CharTwo.SymbolParityCentral
import CharTwo.DerivedCharacter

/-! # The central character on costandard sections and their torus weights -/

noncomputable section
namespace CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {a b c x y : F.P}
open scoped TensorProduct
variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
variable {M : Type} [AddCommGroup M] [Module K M]

theorem zeta_weight [Infinite K] (d : F.Data) (V : G.Representation M) (z : rootsOfUnity 2 R)
    {m : M} (hm : m ∈ d.weight V a) :
    V.onTest R (d.zeta R z) (1 ⊗ₜ[K] m) = ((z.val ^ d.height a : Rˣ) : R) ⊗ₜ[K] m := by
  have h := (d.weight_test V a m).mp hm R (d.zetaTorus R z)
  rw [GroupLike.value,d.zetaTorus_eval] at h
  exact h

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] (d : F.Data) (red : G.Reductive)
include red

theorem zeta_section (z : rootsOfUnity 2 R) (a : F.P) (m : d.nabla a) (g : G.Point R) :
    ((d.zeta R z)⁻¹*g).eval (Induced.coordinate (G.separating_of_smooth red.smooth) d.weights a m) =
      ((z.val ^ d.height a : Rˣ) : R) *
        g.eval (Induced.coordinate (G.separating_of_smooth red.smooth) d.weights a m) := by
  let e := Induced.coordinate (G.separating_of_smooth red.smooth) d.weights a
  have hm : G.regular (e m) ∈ d.nabla a := by
    rw [show G.regular (e m) = m.val from Induced.regular_coordinate _ _ _ m]
    exact m.property
  have ht := (d.nabla_scheme red a _).mp hm R g
    ((Torus.torusInto (d.halves red).2).point (d.zetaTorus R z))
  rw [Torus.torusInto_incl,GroupLike.value,d.borelCharacter_pull,← Hom.point_eval,
    Torus.schemeProjection_torus,d.zetaTorus_eval] at ht
  rw [(d.zeta_commute red z g).inv_left.eq]
  exact ht

theorem zeta_induced_weight (z : rootsOfUnity 2 R) (i a : F.P)
    {m : d.nabla i} (hn : m ≠ 0)
    (hm : m ∈ d.schemeWeight (Induced.rep (G.separating_of_smooth red.smooth) d.weights i) a) :
    z.val ^ d.height a = z.val ^ d.height i := by
  let hd := G.separating_of_smooth red.smooth
  let e := Induced.coordinate hd d.weights i
  obtain ⟨g,hg⟩ : ∃ g : G.Point K, g.eval (e m) ≠ 0 := by
    by_contra! h
    exact hn (Induced.inj hd _ _ (hd (fun g => (h g).trans (by rw [map_zero,map_zero]))))
  have hu : IsUnit ((base R g).eval (e m)) :=
    (isUnit_iff_ne_zero.mpr hg).map (algebraMap K R)
  rw [schemeWeight_eq] at hm
  have he := Induced.onTest hd d.weights i (d.zeta R z) (base R g) (1 ⊗ₜ[K] m)
  rw [d.zeta_weight _ z hm,Induced.value_tmul,Induced.value_tmul,one_mul,d.zeta_section red] at he
  exact Units.ext (hu.mul_right_cancel he)

end CharTwo.AffineGroup.Flag.Data
