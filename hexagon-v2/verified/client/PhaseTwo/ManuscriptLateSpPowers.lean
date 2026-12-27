import PhaseTwo.ManuscriptLateSpHom
import CharTwo.VertexSymmetricCotangent

/-! # Theorem 12.6, first-order separation in the symplectic morphism

Injectivity of the differential forces every kernel point in an
infinitesimal neighborhood of the identity into all its powers.
-/
namespace PhaseTwo.ManuscriptLate.Sp
noncomputable section
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 790000
variable {K A B R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  [CommRing R] [Algebra K R] {G : AffineGroup K A} {H : AffineGroup K B} {π : G.Hom H}

theorem one_of_vanish {x : G.Point R} (h : ∀ a ∈ G.m, x.eval a = 0) : x = 1 := by
  apply Point.ext
  apply AlgHom.ext
  intro a
  have hh := h _ (G.centered_mem a)
  rw [centered_apply,map_sub,AlgHom.commutes,sub_eq_zero] at hh
  exact hh

variable [CharP K 2] [Algebra.FiniteType K B]

theorem cotangent_span (h : Function.Injective π.tangent) (a : A) (ha : a ∈ G.m) :
    ∃ b ∈ H.m, a - π.pull b ∈ G.m^2 := by
  obtain ⟨l,hl⟩ := LinearMap.dualMap_surjective_of_injective h (G.jetCovector a)
  obtain ⟨b,rfl⟩ := H.jetCovector_surjective l
  refine ⟨H.centered b,H.centered_mem _,?_⟩
  have hm : π.pull (H.centered b) ∈ G.m := by
    rw [G.mem_m,π.counit]
    exact (H.mem_m _).mp (H.centered_mem _)
  apply (G.jetCovector_ker (by rw [pow_one]; exact G.m.sub_mem ha hm)).mp
  rw [map_sub,sub_eq_zero,← hl,← H.jetCovector_centered b]
  rfl

theorem all_powers (h : Function.Injective π.tangent) {x : G.Point R} (hx : π.point x = 1)
    (J : Ideal R) (hJ : ∀ a ∈ G.m, x.eval a ∈ J) :
    ∀ n : ℕ, ∀ a ∈ G.m, x.eval a ∈ J^n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro a ha
    obtain ⟨b,hb,he⟩ := cotangent_span h a ha
    have hz : x.eval (π.pull b) = 0 := by
      rw [← Hom.point_eval,hx,Point.one_eval,(H.mem_m _).mp hb,map_zero]
    rw [← sub_zero (x.eval a),← hz,← map_sub,pow_succ]
    rw [pow_two] at he
    generalize a - π.pull b = z at he ⊢
    refine Submodule.mul_induction_on he ?_ ?_
    · intro u hu v hv
      rw [map_mul]
      exact Ideal.mul_mem_mul (ih u hu) (hJ v hv)
    intro u v hu hv
    rw [map_add]
    exact Ideal.add_mem _ hu hv
end
end PhaseTwo.ManuscriptLate.Sp
