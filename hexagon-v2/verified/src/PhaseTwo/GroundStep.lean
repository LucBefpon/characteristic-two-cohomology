import PhaseTwo.GroundRigid

/-!
# From approximate multiplicativity to zero error

Vanishing below m reduces the product rule in degree m to a derivation
at the counit. Restriction from the group algebra suffices to test it.
-/
namespace PhaseTwo.Ground
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open CharTwo.ExtensionA204.FaceAndDoubleRees
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}

variable [IsAlgClosed K] {red : G.Reductive} {φ : G.Involutions ≃ₐ[K] G.Cone}

def ProjectedRule (φ : G.Involutions ≃ₐ[K] G.Cone)
    (δ : G.Involutions →ₗ[K] G.Cone) (m : ℕ) : Prop :=
  ∀ x y, coneProj G m (δ (x*y)) =
    coneProj G m (δ x * φ y) + coneProj G m (φ x * δ y)

def Below (δ : G.Involutions →ₗ[K] G.Cone) (m : ℕ) : Prop :=
  ∀ i, i < m → ∀ b, coneProj G i (δ b) = 0

theorem displacement_of_rule (hφ : Realizes red φ)
    (δ : G.Involutions →ₗ[K] G.Cone)
    (he : ∀ g : G.Point K, ∀ b,
      δ ((G.involutionAction red.smooth).act g b) = (G.coneAction red.smooth).act g (δ b))
    (m : ℕ) (hb : Below δ m) (hp : ProjectedRule φ δ m) :
    Displacement red.smooth m
      ((coneProj G m).comp (δ.comp (Inversion.restrict G.σ).toLinearMap)) := by
  refine ⟨?_,?_,fun _ => coneProj_mem_coneDegree _ _ _⟩
  · intro a b
    simp only [LinearMap.comp_apply,AlgHom.toLinearMap_apply]
    rw [map_mul,hp,mul_comm (φ _),leading_product (fun i hi => hb i hi _),
      leading_product (fun i hi => hb i hi _),(jet_terms hφ a).1,(jet_terms hφ b).1,
      Algebra.smul_def,Algebra.smul_def,add_comm,mul_comm (algebraMap K G.Cone _),
      mul_comm (algebraMap K G.Cone _)]
  intro g a
  simp only [LinearMap.comp_apply,AlgHom.toLinearMap_apply]
  rw [← projection_act,← he,G.involution_act,actI,Hom.pullI_restrict]

theorem zero_error (hφ : Realizes red φ) (δ : G.Involutions →ₗ[K] G.Cone)
    (he : ∀ g : G.Point K, ∀ b,
      δ ((G.involutionAction red.smooth).act g b) = (G.coneAction red.smooth).act g (δ b))
    (hb : Below δ 2)
    (hp : ∀ m, 1 < m → Below δ m → ProjectedRule φ δ m) :
    ∀ b, δ b = 0 := by
  have hz (m : ℕ) : ∀ b, coneProj G m (δ b) = 0 := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      by_cases hm : m < 2
      · exact hb _ hm
      have h := displacement_of_rule hφ δ he m ih (hp m (by omega) ih)
      intro b
      obtain ⟨a,rfl⟩ := Inversion.restrict_surjective G.σ b
      exact displacement_zero red (by omega) h a
  intro b
  obtain ⟨n,hn⟩ := coneProj_decompose G (δ b)
  exact hn.symm.trans (Finset.sum_eq_zero fun q _ => hz q b)

theorem projected_square {δ : G.Involutions →ₗ[K] G.Cone}
    {m : ℕ} (hm : 1 < m) (hb : Below δ m) (x y : G.Involutions) :
    coneProj G m (δ x * δ y) = 0 := by
  rw [leading_product (fun i hi => hb i hi x),hb 0 (by omega),mul_zero]

end
end PhaseTwo.Ground
