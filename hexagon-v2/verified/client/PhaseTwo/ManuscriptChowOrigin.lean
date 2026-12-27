import PhaseTwo.ManuscriptChowEquivalence
import PhaseTwo.ParityThree

/-!
# The class of the origin is nonzero over the chosen field
-/
namespace PhaseTwo.ManuscriptChow
noncomputable section
open CharTwo CharTwo.ExtensionA204.ChowObstruction
open _root_.PhaseTwo.Parity Module
open scoped Classical TensorProduct Polynomial
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

variable {F R A B : Type} [Field F] [CommRing R] [CommRing A] [CommRing B]

variable [Algebra F A] {a b : F}

theorem three_ext {f g : Three a b →ₐ[F] A}
    (h : ∀ i, f (universal a b i) = g (universal a b i)) : f = g := by
  let p := Ideal.Quotient.mkₐ F (Ideal.span {chowPoly a b 1 0 0 0})
  have he : f.comp p = g.comp p := by
    apply MvPolynomial.algHom_ext
    exact h
  exact AlgHom.ext fun x => by
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mkₐ_surjective F (Ideal.span {chowPoly a b 1 0 0 0}) x
    exact DFunLike.congr_fun he y

def origin (a b : F) : Three a b →ₐ[F] F :=
  (chart_point (0 : Fin 4 → F) (show threefold a b 0 = 0 by simp [threefold])).choose

theorem origin_apply (a b : F) (i : Fin 4) : origin a b (universal a b i) = 0 :=
  (chart_point (0 : Fin 4 → F) (show threefold a b 0 = 0 by simp [threefold])).choose_spec i

abbrev originIdeal (a b : F) := RingHom.ker (origin a b)

theorem origin_span (a b : F) :
    originIdeal a b = Ideal.span (Set.range (universal a b)) := by
  let I := Ideal.span (Set.range (universal a b))
  let q := Ideal.Quotient.mkₐ F I
  have he : q = (Algebra.ofId F _).comp (origin a b) := by
    apply Ideal.Quotient.algHom_ext F
    apply MvPolynomial.algHom_ext
    intro i
    change q (universal a b i) = (Algebra.ofId F _).comp (origin a b) (universal a b i)
    rw [AlgHom.comp_apply,origin_apply,map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i,rfl⟩)
  apply le_antisymm
  · intro x hx
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q x = 0
    rw [he,AlgHom.comp_apply,show origin a b x = 0 from hx,map_zero]
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact origin_apply a b i

theorem origin_length (a b : F) : finrank F (Three a b ⧸ originIdeal a b) = 1 :=
  (dim_quot (origin a b) _ (fun _ => Iff.rfl)
    (fun x => ⟨algebraMap F _ x,(origin a b).commutes x⟩)).trans (finrank_self F)

theorem origin_finite (a b : F) : Module.Finite F (Three a b ⧸ originIdeal a b) :=
  Module.finite_of_finrank_pos (by rw [origin_length]; decide)

def originClass (a b : F) : CH₀ F (Three a b) := pointClass F _ (origin_finite a b)

theorem origin_nonzero [Infinite F] [CharP F 2] (ha : PurelyInsepQuadFormAniso a b) :
    originClass a b ≠ 0 := by
  obtain ⟨φ,hφ⟩ := degree_mod_two ha
  intro h
  have he := hφ _ (origin_finite a b)
  unfold originClass at h
  rw [origin_length,Nat.cast_one,h,map_zero] at he
  exact zero_ne_one he

end
end PhaseTwo.ManuscriptChow
