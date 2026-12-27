import RealizationBorelCone
import CharTwo.SymbolIndexRetraction
import CharTwo.SymbolTorusCentral

/-! # A Borel element has a limit in the connected centralizer

For conjugation by a strictly positive cocharacter, projection onto
weight zero is multiplicative after evaluation on the positive Borel.
Its image lies in the identity component. Removing this component
leaves an element of the actual contracted subgroup.
-/
noncomputable section
namespace PhaseTwo.Manuscript.Forms.Realization
open CharTwo CharTwo.Symbol CharTwo.AffineGroup CharTwo.Lattice
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {L B : Type} [Field L] [CommRing B] [Algebra L B] {H : AffineGroup L B}
  {D : H.Flag} {E : D.Data} {x y : B} {a b : D.P} {η : D.Y}

theorem strictOnCone (h : ∀ c ∈ E.roots, 0 < Lattice.pair c η)
    (hx : a ∈ AddSubmonoid.closure (E.roots : Set D.P)) :
    a = 0 ∨ 0 < Lattice.pair a η := by
  induction hx using AddSubmonoid.closure_induction with
  | zero => exact .inl rfl
  | mem _ hx => exact .inr (h _ hx)
  | add x y _ _ hx hy =>
    rcases hx with h₁|h₁
    · rw [h₁,zero_add];exact hy
    rcases hy with h₂|h₂
    · rw [h₂,add_zero];exact .inr h₁
    exact .inr (by rw [add_pair];omega)

variable [Infinite L] [Algebra.FiniteType L B]
  (h : ∀ c ∈ E.roots, 0 < Lattice.pair c η)
include h

theorem diagonalNegative (g : D.plus) (hx : x ∈ D.T.testWeights.eig H.diagonal a)
    (ha : a ≠ 0) (he : g.val.eval x ≠ 0) : Lattice.pair a η < 0 := by
  have hn := (strictOnCone h (borelCone E hx g.property he)).resolve_left (neg_ne_zero.mpr ha)
  rwa [neg_pair,neg_pos] at hn

theorem limitProduct (g : D.plus) (hx : x ∈ D.T.testWeights.eig H.diagonal a)
    (hy : y ∈ D.T.testWeights.eig H.diagonal b) :
    g.val.eval (D.T.diagonal_split.proj 0 (x*y)) =
      g.val.eval (D.T.diagonal_split.proj 0 x) * g.val.eval (D.T.diagonal_split.proj 0 y) := by
  let s := D.T.diagonal_split
  by_cases ha : a = 0
  · subst a
    rw [s.proj_same hx]
    have hxy := diagonalMul hx hy
    rw [zero_add] at hxy
    by_cases hb : b = 0
    · subst b
      rw [s.proj_same hy,s.proj_same hxy,map_mul]
    rw [s.proj_other (Ne.symm hb) hy,s.proj_other (Ne.symm hb) hxy,map_zero,mul_zero]
  rw [s.proj_other (Ne.symm ha) hx,map_zero,zero_mul]
  by_cases he : a+b = 0
  · have hb : b ≠ 0 := by intro hz;rw [hz,add_zero] at he;exact ha he
    have hxy := diagonalMul hx hy
    rw [he] at hxy
    rw [s.proj_same hxy,map_mul]
    by_contra hn
    obtain ⟨hx',hy'⟩ := mul_ne_zero_iff.mp hn
    have hp := diagonalNegative h g hx ha hx'
    have hq := diagonalNegative h g hy hb hy'
    have hz : Lattice.pair (a+b) η = 0 := by rw [he,zero_pair]
    rw [add_pair] at hz
    omega
  rw [s.proj_other (Ne.symm he) (diagonalMul hx hy),map_zero]

theorem limitMul (g : D.plus) (x y : B) :
    g.val.eval (D.T.diagonal_split.proj 0 (x*y)) =
      g.val.eval (D.T.diagonal_split.proj 0 x) * g.val.eval (D.T.diagonal_split.proj 0 y) := by
  let s := D.T.diagonal_split
  rw [← s.sum_proj x,← s.sum_proj y,Finset.sum_mul,map_sum,map_sum,map_sum,map_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum,map_sum,map_sum,map_sum,map_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => limitProduct h g (s.weight_proj _ _) (s.weight_proj _ _)

def borelLimit (h : ∀ c ∈ E.roots, 0 < Lattice.pair c η) (g : D.plus) : H.Point L := by
  let p := g.val.eval.toLinearMap.comp (D.T.diagonal_split.proj 0)
  have h1 : p 1 = 1 := by
    have he : (1:B) ∈ D.T.testWeights.eig H.diagonal 0 := by
      apply D.T.test_eig_iff.mpr
      intro t
      rw [H.diagonal_apply,map_one,character_zero,Units.val_one,one_smul]
    change g.val.eval (D.T.diagonal_split.proj 0 1) = _
    rw [D.T.diagonal_split.proj_same he,map_one]
  exact ⟨{ p with
    map_zero' := map_zero p
    map_one' := h1
    map_mul' := limitMul h g
    commutes' := fun c => by
      change p (algebraMap L B c) = algebraMap L L c
      rw [Algebra.algebraMap_eq_smul_one,map_smul,h1,Algebra.algebraMap_eq_smul_one] }⟩

theorem limitEval (g : D.plus) (z : B) :
    (borelLimit h g).eval z = g.val.eval (D.T.diagonal_split.proj 0 z) := rfl

theorem limitOne : borelLimit h 1 = 1 := by
  apply Point.ext
  apply AlgHom.ext
  intro z
  rw [limitEval]
  change (1 : H.Point L).eval (D.T.diagonal_split.proj 0 z) = (1 : H.Point L).eval z
  simpa only [map_one] using D.T.torus_projection 1 z

theorem limitCentral (g : D.plus) : borelLimit h g ∈ D.T.central ⊤ := by
  let S := Set.range (borelLimit h)
  have h1 : (1 : H.Point L) ∈ S := ⟨1,limitOne h⟩
  have hs : H.Connected S := by
    apply Hull.connected_test _ ⟨1,h1⟩
    intro x y hxy
    let := Algebra.FiniteType.isNoetherianRing L B
    let I := vanishIdeal (D.plus : Set (H.Point L))
    have hm : D.T.diagonal_split.proj 0 x * D.T.diagonal_split.proj 0 y ∈ I := by
      intro b hb
      rw [map_mul]
      exact hxy _ ⟨⟨b,hb⟩,rfl⟩
    rcases D.positive.1.2.1.prime.mem_or_mem hm with h₁|h₂
    · left
      rintro _ ⟨b,rfl⟩
      exact h₁ _ b.property
    right
    rintro _ ⟨b,rfl⟩
    exact h₂ _ b.property
  refine subset_neutral ?_ hs h1 (show borelLimit h g ∈ S from ⟨g,rfl⟩)
  rintro _ ⟨b,rfl⟩
  refine ⟨Subgroup.mem_top _,Subgroup.mem_centralizer_iff.mpr ?_⟩
  rintro _ ⟨t,rfl⟩
  apply eq_inv_mul_iff_mul_eq.mp
  rw [← mul_assoc,← conjugate_at]
  apply Point.ext
  apply AlgHom.ext
  intro z
  rw [Hom.point_eval,← H.diagonal_apply,limitEval,limitEval,
    D.T.diagonal_split.torus_proj ⟨t,rfl⟩]
  change _ = b.val.eval (D.T.χ 0 (D.T.τ t) • _)
  rw [D.T.χ_apply,character_zero,Units.val_one,one_smul]

theorem limitContracts (sep : H.separating) (g : D.plus) :
    (borelLimit h g)⁻¹ * g.val ∈ D.T.rising η := by
  let c := borelLimit h g
  have hc := D.T.central_commutes ⊤ (limitCentral h g)
  apply D.T.rising_test.mpr
  intro i a ha hi
  let y := H.regularL c a
  have hy : y ∈ D.T.testWeights.eig H.diagonal i := by
    apply D.T.test_eig_iff.mpr
    intro t
    have he : c⁻¹ * (D.T.τ t)⁻¹ = (D.T.τ t)⁻¹*c⁻¹ :=
      by
        have eq : D.T.τ t * c = c * D.T.τ t := Subgroup.mem_centralizer_iff.mp hc _ ⟨t,rfl⟩
        simpa only [mul_inv_rev] using congrArg (fun a : H.Point L => a⁻¹) eq
    apply sep
    intro b
    have ht := congrArg (c⁻¹*b).eval (D.T.test_eig_iff.mp ha t)
    rw [H.diagonal_apply,← Hom.point_eval,conjugate_at,map_smul] at ht
    rw [H.diagonal_apply,← Hom.point_eval,conjugate_at,map_smul]
    change H.regular (H.regularL c a) ((D.T.τ t)⁻¹*b*D.T.τ t) =
      (character i t : L) • H.regular (H.regularL c a) b
    rw [H.regular_left,H.regular_left,H.regular_apply,H.regular_apply,← mul_assoc,← mul_assoc,
      he,mul_assoc _ c⁻¹ b]
    exact ht
  have hev (b : H.Point L) : b.eval y = (c⁻¹*b).eval a := H.regular_left a c b
  change (c⁻¹*g.val).eval a = H.ε a
  rw [← hev]
  by_cases hz : i = 0
  · subst i
    have hm : c.eval y = g.val.eval y := by
      change (borelLimit h g).eval y = _
      rw [limitEval,D.T.diagonal_split.proj_same hy]
    rw [← hm,hev,inv_mul_cancel,Point.one_eval,Algebra.algebraMap_self_apply]
  rw [(H.mem_m a).mp (diagonalAug hz ha)]
  exact Classical.byContradiction fun hn => (not_lt_of_ge hi) (diagonalNegative h g hy hz hn)

#print axioms limitCentral
#print axioms limitContracts
end PhaseTwo.Manuscript.Forms.Realization
