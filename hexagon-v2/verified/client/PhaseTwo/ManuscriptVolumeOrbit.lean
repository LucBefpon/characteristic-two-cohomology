import PhaseTwo.ManuscriptVolumeInvariant

/-!
# The relative dual of ordinary orbit functions over infinitesimal invariants
-/
namespace PhaseTwo.ManuscriptVolume
noncomputable section
open CharTwo CharTwo.Jacobson Module
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 180000

variable {ι K E : Type} [Field K] [Field E] [Algebra K E]
    {s t : ι → E} {d e : ι → E →ₗ[K] E}
open CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Cartier PhaseTwo.DefectGood
open scoped Matrix

variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {H : Subgroup (G.Point K)} {C : Submodule K G.lie}
    [Fintype ι] {v : ι → G.lie}

variable {B : Type} [CommRing B] [Algebra K B] [CharP K 2] [IsAlgClosed K]
   [Algebra.FiniteType K A] {X : G.AlgebraAction B} {y : B →ₐ[K] K}

abbrev middle (X : G.AlgebraAction B) (y : B →ₐ[K] K) (s : G.Smooth) :
    X.firstInvariants →ₐ[K] model X y := (inclusion X y s).comp X.firstInvariants.val

theorem orbit [IsDomain A] [IsDomain X.firstInvariants] [IsIntegrallyClosed X.firstInvariants]
    (s : G.Smooth) (h : X.OrbitBounds y (AlgHom.id K X.firstInvariants))
    (hd : finrank K (LinearMap.range (X.orbitDifferential y)) = Fintype.card ι)
    (hi : ∀ x : ι → model X y, jac v x ∈ model X y) (x : ι → model X y)
    (hx : G.ε (jac v x) ≠ 0) :
    let _ := (middle X y s).toAlgebra
    ∃ t : model X y →ₗ[X.firstInvariants] X.firstInvariants, Perfect t ∧
      Covariant K t x (⟨jac v x,hi x⟩ : model X y) := by
  let f := middle X y s
  have hf : Function.Injective f := fun a b h' => h.detect (congrArg Subtype.val h')
  have dense : ∀ a, (∀ g : G.Point K, g.eval ((modelAction X y s).orbitAt (modelPoint X y) a) = 0) →
      a = 0 := by
    intro a ha
    have horb : (modelAction X y s).orbitAt (modelPoint X y) = (model X y).val :=
      stationary_orbit s _ _
    rw [horb] at ha
    exact Subtype.ext (G.separating_of_smooth s fun g => (ha g).trans (map_zero g.eval).symm)
  have he := (modelAction X y s).dense_degree (modelPoint X y) f.toRingHom hf
    (model_invariants s h) dense
  rw [model_rank,hd] at he
  refine invariant s f hf he (fun a => ?_) (fun b => ?_) hi x hx
  · obtain ⟨b,hb⟩ := (AlgHom.mem_range _).mp (h.lower a.val a.property.1)
    exact ⟨b,Subtype.ext hb⟩
  obtain ⟨r,hr⟩ := (mem_squares_iff (K := K) _).mp (X.orbitAt_square y s b.property)
  exact ⟨r,hr.symm⟩

end
end PhaseTwo.ManuscriptVolume
