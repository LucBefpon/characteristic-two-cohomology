import PhaseTwo.ParityLeviProjection
import PhaseTwo.ParityLeviMatrix

/-!
# Recovering a Levi matrix coefficient on the opposite product

Let P be the upper cutoff at the height of x. On g = l m u the
compression B(g) = P ρ(g) P + 1 − P sends ρ(u⁻¹m⁻¹)x to x.
The weight component at x therefore recovers ρ(m⁻¹)x by Cramer's rule.
-/
namespace PhaseTwo.Parity.Levi
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.Symbol
open CharTwo.AstraSprint.Levi
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} {M : AffineGroup K B}
    {ι : M.Hom G} {r : ℕ} {T : G.Torus r} {η : CharTwo.Lattice r}

variable {V : Type} [AddCommGroup V] [Module K V] [Infinite K]
    {π : Action K (G.Point K) V} (s : T.testWeights.Split π)
    {i j : CharTwo.Lattice r} {x : V} {m : G.Point K}

variable [Module.Finite K V]

def compression (η i : CharTwo.Lattice r) (g : G.Point K) : Module.End K V :=
  let P := high s η i
  (P.comp ((π g).comp P)) + (LinearMap.id - P)

theorem compression_apply (η i : CharTwo.Lattice r) (g : G.Point K) (x : V) :
    compression s η i g x =
      high s η i (π g (high s η i x)) + (x - high s η i x) := rfl

theorem compression_regular (reg : RegularCoefficients π) (η i : CharTwo.Lattice r)
    (f : V →ₗ[K] K) (x : V) :
    ∃ a : A, ∀ g : G.Point K, g.eval a = f (compression s η i g x) := by
  obtain ⟨a,ha⟩ := reg (f.comp (high s η i)) (high s η i x)
  refine ⟨a + algebraMap K A (f (x - high s η i x)),fun g => ?_⟩
  rw [map_add,ha,AlgHom.commutes,Algebra.algebraMap_self_apply,compression_apply,map_add]
  rfl

theorem compression_central (η i : CharTwo.Lattice r) (hm : m ∈ T.central ⊤) (x : V) :
    compression s η i m x = π m (high s η i x) + (x - high s η i x) := by
  rw [compression_apply,high_central s η i hm,high_high]

theorem compression_inverse (η i : CharTwo.Lattice r) (hm : m ∈ T.central ⊤) :
    compression s η i m⁻¹ * compression s η i m = 1 := by
  have hi := (T.central ⊤).inv_mem hm
  apply LinearMap.ext
  intro x
  rw [mul_apply_eq_comp,compression_central s η i hi,compression_central s η i hm,
    map_add,high_central s η i hm,map_sub,high_high,sub_self,add_zero,← mul_apply_eq_comp,
    ← map_mul,inv_mul_cancel,map_one π,one_apply_eq_self,one_apply_eq_self]
  abel

theorem compression_det (η i : CharTwo.Lattice r) (hm : m ∈ T.central ⊤) :
    LinearMap.det (compression s η i m) ≠ 0 := by
  intro he
  have h := congrArg LinearMap.det (compression_inverse s η i hm)
  rw [map_mul,map_one,he,mul_zero] at h
  exact zero_ne_one h

variable (reg : RegularCoefficients π)
include reg

theorem compression_solve {l u : G.Point K} (hl : l ∈ T.rising (-η))
    (hm : m ∈ T.central ⊤) (hu : u ∈ T.rising η) (hx : x ∈ T.testWeights.eig π i) :
    compression s η i (l*m*u) (π u⁻¹ (π m⁻¹ x)) = x ∧
    s.proj i (π u⁻¹ (π m⁻¹ x)) = π m⁻¹ x := by
  obtain ⟨hw,hp⟩ := high_raising s reg ((T.rising η).inv_mem hu)
    (central_weight ((T.central ⊤).inv_mem hm) hx)
  refine ⟨?_,hp⟩
  have h : π (l*m*u) (π u⁻¹ (π m⁻¹ x)) = π l x := by
    rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel_right,← mul_apply_eq_comp,
      ← map_mul,mul_inv_cancel_right]
  rw [compression_apply,hw,sub_self,add_zero,h]
  exact high_lowering s reg hl hx

include s in
theorem weight_fraction (η : CharTwo.Lattice r) (hx : x ∈ T.testWeights.eig π i)
    (f : V →ₗ[K] K) :
    ∃ z d : A, (∀ m ∈ T.central ⊤, m.eval d ≠ 0) ∧
      ∀ l ∈ T.rising (-η), ∀ m ∈ T.central ⊤, ∀ u ∈ T.rising η,
        (l*m*u).eval z = (l*m*u).eval d * f (π m⁻¹ x) := by
  obtain ⟨z,d,hd,hz⟩ := regular_inverse (compression s η i)
    (compression_regular s reg η i) (f.comp (s.proj i)) x
  refine ⟨z,d,fun m hm => (hd m).symm ▸ compression_det s η i hm,?_⟩
  intro l hl m hm u hu
  obtain ⟨he,hp⟩ := compression_solve s reg hl hm hu hx
  rw [hz _ _ he,LinearMap.comp_apply,hp]

end
end PhaseTwo.Parity.Levi
