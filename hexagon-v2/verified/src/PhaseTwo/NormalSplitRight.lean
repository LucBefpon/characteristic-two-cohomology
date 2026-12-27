import PhaseTwo.NormalSplitLower

/-! # Right-translation equations at the split torus and lower unipotent -/

noncomputable section
namespace PhaseTwo.NormalSplit
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K L A B U : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B] [CommRing U] [Algebra L U]
    {G : AffineGroup K A} {X : G.AlgebraAction B} {Y : (G.extendField L).AlgebraAction U}
    {F : (G.extendField L).Flag} {d : F.Data} {σ : (splitTorus K F.rank).Hom G}
    {f : B →+* U} (hb : Scalar.Extends K L f)
    (hx : ∀ b, Y.ρ (f b) = hb.coactionMap A (X.ρ b))
    (hs : ∀ t, (σ.scalarExtension L).point (UpperField.parameter K t) = F.T.τ t)

open UpperField HeightField
variable [Algebra.FiniteType K A] [CharP L 2] [IsAlgClosed L]
    (red : G.Reductive) (d : F.Data)

variable (x : L ⊗[K] A) (μ : F.P)
open AddMonoidAlgebra

include red in
theorem right_eigen (u : (G.extendField L).Point L) (c : L) :
    (G.extendField L).rightRegular.act u x = c • x ↔
    ∀ g, (G.extendField L).regular x (g * u) = c * (G.extendField L).regular x g := by
  let J := G.extendField L
  have e (g) : J.regular (J.rightRegular.act u x) g = J.regular x (g * u) := by
    rw [← AlgebraAction.act_rep,J.rightRegular_points,J.regular_right]
  constructor
  · intro h g
    rw [← e,h,map_smul,Pi.smul_apply,smul_eq_mul]
  intro h
  apply J.separating_of_smooth (red.extendField L).smooth
  intro g
  change J.regular (J.rightRegular.act u x) g = J.regular (c • x) g
  rw [e,h,map_smul,Pi.smul_apply,smul_eq_mul]

include hs red

theorem lower_equation :
    x ∈ ((lower hs red d).incl.scalarExtension L).invariants (G.extendField L).rightRegular ↔
    ∀ g, ∀ u ∈ d.weights.lower,
      (G.extendField L).regular x (g*u⁻¹) = (G.extendField L).regular x g := by
  rw [invariants_points (lower_sep hs red d)]
  constructor
  · intro h g u hu
    obtain ⟨y,hy⟩ := (lower_image hs red d u⁻¹).mpr (unipotents_inv hu)
    have e := (right_eigen red x u⁻¹ 1).mp (by rw [← hy,h,one_smul]) g
    rwa [one_mul] at e
  intro h y
  let u := ((lower hs red d).incl.scalarExtension L).point y
  have hm := (lower_image hs red d u).mp ⟨y,rfl⟩
  apply Eq.trans _ (one_smul L x)
  apply (right_eigen red x u 1).mpr
  intro g
  rw [one_mul]
  simpa only [inv_inv] using h g u⁻¹ (unipotents_inv hm)

theorem torus_equation :
    ((G.extendField L).rightRegular.alongHom (σ.scalarExtension L)).ρ x =
      x ⊗ₜ[L] ((1:L) ⊗ₜ[K] single (-μ) (1:K)) ↔
    ∀ g, ∀ t ∈ d.weights.torus,
      (G.extendField L).regular x (g*t⁻¹) = d.weights.χ μ t * (G.extendField L).regular x g := by
  let := splitTorus_finiteType K F.rank
  have sep := ((splitTorus K F.rank).extendField L).separating_of_smooth
    (Smooth.extendField (G := splitTorus K F.rank) L (splitTorus_smooth K F.rank))
  rw [eigen_points sep]
  constructor
  · rintro h g _ ⟨t,rfl⟩
    have ht := h (parameter K t⁻¹)
    rw [hs t⁻¹,parameter_eval,character_neg,character_inv,inv_inv] at ht
    change _ = F.T.χ μ (F.T.τ t) * _
    rw [F.T.χ_apply,← _root_.map_inv]
    exact (right_eigen red x _ _).mp ht g
  intro h z
  obtain ⟨t,rfl⟩ := parameter_onto K z
  rw [hs t,parameter_eval,character_neg]
  apply (right_eigen red x _ _).mpr
  intro g
  have ht := h g (F.T.τ t⁻¹) ⟨t⁻¹,rfl⟩
  change _ = F.T.χ μ (F.T.τ t⁻¹) * _ at ht
  rwa [F.T.χ_apply,character_inv,_root_.map_inv,inv_inv] at ht

end PhaseTwo.NormalSplit
