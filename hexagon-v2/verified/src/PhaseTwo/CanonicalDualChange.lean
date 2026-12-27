import PhaseTwo.CanonicalDual

/-!
# Scalar extension of the dual in the presence of a generator

Taking a coefficient of a dual vector means evaluating on classes
over the ground field and applying a linear functional. This proves
injectivity on the extended dual without assuming finite dimension.
If a generator extends to a generator, surjectivity follows in every
degree by expressing its multipliers over the original field.
-/
namespace PhaseTwo.CanonicalField
noncomputable section
open CharTwo CharTwo.Canonical CharTwo.Bar
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K L R S : Type} [Field K] [Field L] [Algebra K L]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra L S]
    {e : R →+* S} {h : Scalar.Extends K L e}
variable {U : IndexedAlgebra K R ℤ} {V : IndexedAlgebra L S ℤ}
    {n m : ℕ} {i j : ℤ}
variable (p : Compatible h U V)


def Compatible.omegaDown (u : Module.Dual K L) (n : ℕ) (j : ℤ) : Omega V n j →+ Omega U n j :=
  AddMonoidHom.mk' (fun w =>
    { toFun := fun x => u (w (p.localUp n (-j) x))
      map_add' := fun x y => by rw [map_add,map_add,map_add]
      map_smul' := fun c x => by
        rw [p.up_smul,map_smul w]
        change u (algebraMap K L c * w (p.localUp n (-j) x)) = c • u _
        rw [← Algebra.smul_def,map_smul] })
    (fun w z => LinearMap.ext fun x => u.map_add (w (p.localUp n _ x)) (z (p.localUp n _ x)))

variable [CharP L 2] [IsNoetherianRing R] (T : Internal V)

theorem Compatible.omega_down_up (u : Module.Dual K L) (c : L) (w : Omega U n j) :
    p.omegaDown u n j (c • p.omegaUp T w) = u c • w := by
  apply LinearMap.ext
  intro x
  change u (c * p.omegaUp T w (p.localUp n _ x)) = u c * w x
  rw [p.omega_eval,mul_comm c,← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]

theorem Compatible.omega_slice (u : Module.Dual K L) (x : L ⊗[K] Omega U n j) :
    p.omegaDown u n j (p.omegaChange T n j x) = slice u x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add]
  | tmul c x => rw [p.omegaChange_tmul,p.omega_down_up,slice_tmul]

theorem Compatible.omegaChange_injective (n : ℕ) (j : ℤ) :
    Function.Injective (p.omegaChange T n j) := by
  intro x y he
  exact slice_ext fun u => by rw [← p.omega_slice T,← p.omega_slice T,he]

theorem Compatible.multipliers (w : Omega U n j) (b : V.space i) :
    ∃ (s : Finset (Scalar.Idx K L)) (v : Scalar.Idx K L → U.space i),
      ∑ k ∈ s, Scalar.basis K L k • p.omegaUp T (generatorMap w i (v k)) =
        generatorMap (p.omegaUp T w) i b := by
  obtain ⟨s,v,hv⟩ := p.span b.val b.property
  have he : ∑ k ∈ s, Scalar.basis K L k • p.element (v k) = b := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    exact hv
  refine ⟨s,v,?_⟩
  rw [← he,map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul]
  exact congrArg (Scalar.basis K L k • ·) (p.omegaUp_mul T (v k) w)

theorem Compatible.omegaChange_bijective {w : Omega U n j}
    (hz : Generates (p.omegaUp T w)) (i : ℤ) :
    Function.Bijective (p.omegaChange T n (i+j)) := by
  refine ⟨p.omegaChange_injective T n _,fun y => ?_⟩
  obtain ⟨b,rfl⟩ := (hz i).surjective y
  obtain ⟨s,v,hv⟩ := p.multipliers T w b
  refine ⟨∑ k ∈ s, Scalar.basis K L k ⊗ₜ[K] generatorMap w i (v k),?_⟩
  rw [map_sum]
  exact (Finset.sum_congr rfl fun _ _ => p.omegaChange_tmul T _ _).trans hv

theorem Compatible.generates_descend {w : Omega U n j} (hz : Generates (p.omegaUp T w)) :
    Generates w := by
  intro i
  change Function.Bijective (generatorMap w i)
  constructor
  · intro a b he
    apply Subtype.ext
    apply h.injective
    change (p.element a).val = (p.element b).val
    apply congrArg Subtype.val
    apply (hz i).injective
    exact (p.omegaUp_mul T a w).symm.trans ((congrArg (p.omegaUp T) he).trans
      (p.omegaUp_mul T b w))
  intro y
  obtain ⟨u,hu⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : L) ≠ 0)
  obtain ⟨b,hb⟩ := (hz i).surjective (p.omegaUp T y)
  obtain ⟨s,v,hv⟩ := p.multipliers T w b
  have he := congrArg (p.omegaDown u n (i+j)) (hv.trans hb)
  have hy : p.omegaDown u n (i+j) (p.omegaUp T y) = y := by
    simpa only [one_smul,hu] using p.omega_down_up T u 1 y
  rw [map_sum,hy] at he
  refine ⟨∑ k ∈ s, u (Scalar.basis K L k) • v k,?_⟩
  rw [map_sum]
  exact (Finset.sum_congr rfl fun _ _ => by rw [map_smul,p.omega_down_up]).trans he

end
end PhaseTwo.CanonicalField
