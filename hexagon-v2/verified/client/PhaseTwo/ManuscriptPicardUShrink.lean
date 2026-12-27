import PhaseTwo.ManuscriptPicardNormal
import PhaseTwo.ManuscriptPicardUnipotent

/-!
# The split unipotent radical as an affine space

The coordinates need not be centered at one. A linear interpolation
in the chosen coordinates contracts the radical to one over its
ground field and remains a contraction on arbitrary test algebras.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000

open CharTwo CharTwo.AffineGroup Algebra.TensorProduct

variable {K L A B C R T : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing T] [Algebra K T]
    {G : AffineGroup K A} {H : AffineGroup K B} {N : AffineGroup K C}
    {π : H.Hom G} {j : N.Hom H} {p : ℕ}

open Path

structure Shrink (H : AffineGroup K B) where
  line : H.Point B[X]
  zero : Point.extend (ev K (0:B)) line = 1
  one : Point.extend (ev K (1:B)) line = H.generic

namespace Shrink

variable (s : Shrink H)

def move (x : H.Point T) := change x.eval s.line

theorem at_zero (x : H.Point T) : Point.extend (ev K (0:T)) (s.move x) = 1 := by
  rw [move,← map_zero x.eval,ev_change,s.zero,map_one]

theorem at_one (x : H.Point T) : Point.extend (ev K (1:T)) (s.move x) = x := by
  rw [move,← map_one x.eval,ev_change,s.one,extend_generic]

theorem mapped (j : H.Hom G) (x : H.Point T) :
    Point.extend (ev K (0:T)) (j.point (s.move x)) = 1 ∧
    Point.extend (ev K (1:T)) (j.point (s.move x)) = j.point x := by
  exact ⟨(congrArg j.point (s.at_zero x)).trans (map_one _),congrArg j.point (s.at_one x)⟩

include s in
theorem geometric (L : Type) [Field L] [Algebra K L] : Paths (H.extendField L) := by
  intro x
  let u := H.restrictPoint L L x
  refine ⟨(H.restrictPoint L L[X]).symm (s.move u),?_,?_⟩
  · apply (H.restrictPoint L L).injective
    rw [H.restrictPoint_natural,MulEquiv.apply_symm_apply,map_one]
    exact s.at_zero u
  apply (H.restrictPoint L L).injective
  rw [H.restrictPoint_natural,MulEquiv.apply_symm_apply]
  exact s.at_one u

private theorem regular {f : H.Point L → L} (hf : H.Regular f) (x : H.Point L[X]) :
    ∃ q : L[X], ∀ t : L, f (Point.extend (ev K t) x) = q.eval t := by
  obtain ⟨n,b,c,h⟩ := hf
  refine ⟨∑ i, Polynomial.C (c i) * x.eval (b i),fun t => ?_⟩
  rw [h,eval_finsetSum]
  exact Finset.sum_congr rfl fun i _ => by rw [eval_mul,eval_C]; rfl

include s in
theorem connected : H.GeometricallyConnected := by
  intro L _ _ _
  have side (U V : Set (H.Point L)) (hU : H.Closed U) (hV : H.Closed V)
      (hc : Set.univ ⊆ U ∪ V) (ho : (1 : H.Point L) ∉ V) : Set.univ ⊆ U := by
    intro x _
    by_contra hn
    obtain ⟨f,hf,hfx,hfu⟩ := hU x hn
    obtain ⟨g,hg,hgo,hgv⟩ := hV 1 ho
    obtain ⟨r,hr⟩ := regular hf (s.move x)
    obtain ⟨w,hw⟩ := regular hg (s.move x)
    have hz : r*w = 0 := by
      apply Polynomial.funext
      intro t
      rw [eval_mul,eval_zero,← hr,← hw]
      rcases hc (Set.mem_univ _) with h|h
      · rw [hfu _ h,zero_mul]
      rw [hgv _ h,mul_zero]
    rcases mul_eq_zero.mp hz with h|h
    · have e := hr 1
      rw [at_one,h,eval_zero] at e
      exact hfx e
    have e := hw 0
    rw [at_zero,h,eval_zero] at e
    exact hgo e
  refine ⟨⟨1,Set.mem_univ _⟩,fun U V hU hV hc hd => ?_⟩
  by_cases h : (1 : H.Point L) ∈ V
  · right
    apply side V U hV hU (by rwa [Set.union_comm])
    intro h'
    have he : (1 : H.Point L) ∈ Set.univ ∩ U ∩ V := ⟨⟨Set.mem_univ _,h'⟩,h⟩
    exact Set.notMem_empty _ (hd ▸ he)
  exact Or.inl (side U V hU hV hc h)

end Shrink

def Space (_H : AffineGroup K B) : Prop := ∃ n : ℕ, Nonempty (B ≃ₐ[K] MvPolynomial (Fin n) K)

namespace Space

theorem shrink (h : Space H) : Nonempty (Shrink H) := by
  obtain ⟨n,⟨e⟩⟩ := h
  let a (i : Fin n) := e.symm (MvPolynomial.X i)
  let d : MvPolynomial (Fin n) K →ₐ[K] B[X] := MvPolynomial.aeval (fun i =>
    Polynomial.C ((1 : H.Point B).eval (a i)) * (1-X) + Polynomial.C (a i) * X)
  have hd : (ev K (0:B)).comp d = (1 : H.Point B).eval.comp e.symm.toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [d,ev_apply,a]
  have he : (ev K (1:B)).comp d = e.symm.toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [d,ev_apply,a]
  refine ⟨⟨⟨d.comp e.toAlgHom⟩,Point.ext ?_,Point.ext ?_⟩⟩
  · change ((ev K (0:B)).comp d).comp e.toAlgHom = _
    rw [hd,AlgHom.comp_assoc]
    simp
  change ((ev K (1:B)).comp d).comp e.toAlgHom = _
  rw [he]
  exact AlgHom.ext fun b => e.symm_apply_apply b

theorem smooth (h : Space H) : H.Smooth := by
  obtain ⟨n,⟨e⟩⟩ := h
  intro R S _ _ _ _ f hf _ g
  choose u hu using fun i : Fin n => hf (g (e.symm (MvPolynomial.X i)))
  have he : f.comp (MvPolynomial.aeval (R := K) u) = g.comp e.symm.toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,MvPolynomial.aeval_X,hu]
    rfl
  refine ⟨(MvPolynomial.aeval u).comp e.toAlgHom,AlgHom.ext fun b => ?_⟩
  exact (DFunLike.congr_fun he (e b)).trans (congrArg g (e.symm_apply_apply b))

theorem group (h : Space H) : SmoothConnected H := ⟨h.smooth,h.shrink.some.connected⟩

end Space
end PhaseTwo.ManuscriptPicard.Unipotent
