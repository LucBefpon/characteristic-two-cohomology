import PhaseTwo.ManuscriptSteinbergProjectiveLimit

/-! # Projective specialization preserves the fixed-line condition -/

namespace PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank CharTwo.Lattice
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

variable {K A B R M ι : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
  [AddCommGroup M] [Module K M] {G : AffineGroup K A} {r p : ℕ}

open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open PhaseTwo.Manuscript.Forms PhaseTwo.Manuscript.ClassFunctions
variable {F : G.Flag} {d : F.Data}

open CharTwo.Symbol CharTwo.Projective
namespace Flags
variable {T : G.Torus r} {η : Lattice r} {π : CharTwo.Symbol.Action K (G.Point K) M}
  {D : Set M} {H J : Subgroup (G.Point K)}

def family (a : ι → G.Point K) : A →ₐ[K] (ι → K) where
  toFun b i := (a i).eval b
  map_zero' := funext fun i => map_zero (a i).eval
  map_one' := funext fun i => map_one (a i).eval
  map_add' b c := funext fun i => map_add (a i).eval b c
  map_mul' b c := funext fun i => map_mul (a i).eval b c
  commutes' b := funext fun i => (a i).eval.commutes b

namespace Limit

variable {a : ι → G.Point K} {w : ι → M} {x : G.Point K} {y : M}
    (l : Limit (family a) w x.eval) [Module.Finite K M]

theorem vector (c : Cone π D) (hw : ∀ i, w i ∈ D) :
    ∃ y ∈ D, l.form y = 1 ∧ ∀ f : pol K M, l.φ (l.target f) = f.val y := by
  obtain ⟨y,hy⟩ := Projective.character (l.φ.comp l.target)
  refine ⟨y,?_,(hy (coord l.form)).symm.trans l.nonzero,hy⟩
  apply c.closed
  intro f hf
  have hz : l.target f = 0 := by
    apply Subtype.ext
    rw [l.target_apply]
    funext i
    have hh := c.stable 1 (l.scale i) _ (hw i)
    rw [map_one,one_apply_eq_self] at hh
    exact mem_vanish.mp hf _ hh
  rw [←hy,AlgHom.comp_apply,hz,map_zero]

theorem coefficient (reg : Flag.RegularCoefficients π)
    (hy : ∀ f : pol K M, l.φ (l.target f) = f.val y) (e : M →ₗ[K] K) :
    ∃ b : l.ring, (∀ i, b.val i = e (π (a i) ((l.scale i) • w i))) ∧ l.φ b = e (π x y) := by
  let B := Module.finBasis K M
  choose r hr using fun k => reg e (B k)
  have he (g : G.Point K) (z : M) : ∑ k, g.eval (r k) * B.coord k z = e (π g z) := by
    conv_rhs => rw [← B.sum_repr z,map_sum,map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hr,map_smul,map_smul,smul_eq_mul,mul_comm]
    rfl
  refine ⟨∑ k, l.source (r k) * l.target (coord (B.coord k)),fun i => ?_,?_⟩
  · rw [← he]
    change (l.ring.val (∑ k, l.source (r k) * l.target (coord (B.coord k)))) i = _
    rw [map_sum,Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    change ((l.source (r k)).val i * (l.target (coord (B.coord k))).val i) = _
    rw [l.source_apply,l.target_apply]
    rfl
  rw [map_sum,← he]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul,l.special,hy]
  rfl

theorem fixed (reg : Flag.RegularCoefficients π) (h : ∀ i, a i ∈ Projective.line π (w i))
    (hu : l.form y = 1) (hy : ∀ f : pol K M, l.φ (l.target f) = f.val y) :
    x ∈ Projective.line π y := by
  obtain ⟨b,hb,he⟩ := l.coefficient reg hy l.form
  refine ⟨l.form (π x y),sub_eq_zero.mp ((Module.forall_dual_apply_eq_zero_iff K _).mp ?_)⟩
  intro e
  obtain ⟨z,hz,hh⟩ := l.coefficient reg hy e
  have eq : z * l.target (coord l.form) = b * l.target (coord e) := by
    apply Subtype.ext
    funext i
    obtain ⟨c,hc⟩ := h i
    change z.val i * (l.target (coord l.form)).val i = b.val i * (l.target (coord e)).val i
    rw [hz,hb,l.target_apply,l.target_apply]
    change e (π (a i) (l.scale i • w i)) * l.form (l.scale i • w i) =
      l.form (π (a i) (l.scale i • w i)) * e (l.scale i • w i)
    simp only [map_smul,hc,smul_eq_mul]
    ring
  have ht := congrArg l.φ eq
  rw [map_mul,map_mul,he,hh,hy,hy] at ht
  change e (π x y) * l.form y = l.form (π x y) * e y at ht
  rw [hu,mul_one] at ht
  rw [map_sub,map_smul,smul_eq_mul,ht,sub_self]

end Limit


end Flags

end
end PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
