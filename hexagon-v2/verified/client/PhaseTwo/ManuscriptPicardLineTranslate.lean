import PhaseTwo.ManuscriptPicardLineCommon

/-! # Moving a common denominator over a projective orbit -/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 35000
namespace FlagImage

open CharTwo CharTwo.AffineGroup CharTwo.Projective CharTwo.Symbol
variable {K A V : Type} [Field K] [CommRing A] [Algebra K A] [AddCommGroup V] [Module K V]
    {G : AffineGroup K A} {ρ : CharTwo.Symbol.Action K (G.Point K) V} {v : V} {D : Set V}
    {a : A} {p : ℕ}

def move (g : G.Point K) (c : K) (x : A[X] →ₐ[K] K) : A[X] →ₐ[K] K :=
  eval₂AlgHom (g*⟨x.comp CAlgHom⟩).eval (c * x X) (fun _ => Commute.all _ _)

theorem move_C (g : G.Point K) (c : K) (x : A[X] →ₐ[K] K) (b : A) :
    move g c x (C b) = (g*⟨x.comp CAlgHom⟩).eval b := by
  rw [move,eval₂AlgHom_apply,eval₂_C]
  rfl

theorem moved (g : G.Point K) (c : K) (x : A[X] →ₐ[K] K) (b : A) :
    move g c x (C (G.regularL g b)) = x (C b) := by
  rw [move_C,left,inv_mul_cancel_left]
  rfl

theorem move_vector (g : G.Point K) (c : K) (x : A[X] →ₐ[K] K) :
    vector ρ v (move g c x) = (c • ρ g) (vector ρ v x) := by
  have he : (⟨(move g c x).comp CAlgHom⟩ : G.Point K) = g * ⟨x.comp CAlgHom⟩ :=
    Point.ext (AlgHom.ext (move_C g c x))
  have hx : move g c x X = c * x X := by rw [move,eval₂AlgHom_apply,eval₂_X]
  rw [vector,he,hx,map_mul,mul_apply_eq_comp,mul_smul,LinearMap.smul_apply,vector,map_smul]

def translate (g : G.Point K) (c : K) (d : pol K V) : pol K V :=
  ⟨_,precomp d (c • ρ g)⟩

variable [Algebra.FiniteType K A] [IsAlgClosed K] [IsDomain A]
    (h : Flag.RegularCoefficients ρ) (v : V)

theorem move_ray (g : G.Point K) (c : K) (x : A[X] →ₐ[K] K) (d : pol K V) :
    move g c x (ray h v d) = x (ray h v (translate (ρ := ρ) g c d)) := by
  rw [ray_apply,move_vector,ray_apply]
  rfl

theorem translate_denominator {d : pol K V} {m : ℕ} {g : G.Point K}
    (c : K) (hd : d ∈ denominators (ray h v) (C (G.regularL g a) ^ m)) :
    translate (ρ := ρ) g c d ∈ denominators (ray h v) (C a ^ m) := by
  obtain ⟨u,hu⟩ := in_denominators.mp hd
  change ray h v u = _ at hu
  refine in_denominators.mpr ⟨translate (ρ := ρ) g c u,test_eq K ?_⟩
  intro x
  change x (ray h v _) = _
  rw [← move_ray,hu,map_mul,map_pow,moved,move_ray,map_mul,map_pow]

theorem covers (p : ℕ) [Fact p.Prime] [CharP K p] (d : LineOrbit ρ D)
    (hv : v ∈ D) (hn : v ≠ 0) (ha : Fixed (Projective.line ρ v) a) :
    ∃ n : ℕ, ∀ y ∈ D, y ≠ 0 → ∃ b ∈ denominators (ray d.regular v) (C a ^ (p^n : ℕ)),
      b.val y ≠ 0 := by
  obtain ⟨e,he⟩ := Module.Projective.exists_dual_ne_zero K hn
  obtain ⟨n,u,hu,hw⟩ := common d.regular v p hn ha
  have hz : ∃ x : A[X] →ₐ[K] K, x (ray d.regular v (coord e * u)) ≠ 0 := by
    by_contra! hz
    have hh := test_zero K hz
    rw [map_mul] at hh
    exact mul_ne_zero (ray_nonzero d.regular v he) hu hh
  obtain ⟨x,hx⟩ := hz
  let z := vector ρ v x
  have hD : z ∈ D := d.cone.stable _ _ _ hv
  rw [ray_apply] at hx
  change e z * u.val z ≠ 0 at hx
  have hz : z ≠ 0 := fun h => hx (by rw [h,map_zero,zero_mul])
  refine ⟨n,?_⟩
  intro y hy hy'
  obtain ⟨g,c,hg⟩ := d.transitive y hy hy' z hD hz
  refine ⟨_,translate_denominator d.regular v c (hw g),?_⟩
  change u.val (c • ρ g y) ≠ 0
  rw [←hg]
  exact right_ne_zero_of_mul hx

end FlagImage

end PhaseTwo.ManuscriptPicard.Unipotent
