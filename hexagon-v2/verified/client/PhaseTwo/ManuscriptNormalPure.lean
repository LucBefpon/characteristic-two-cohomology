import PhaseTwo.ManuscriptNormalRestriction
import PhaseTwo.ManuscriptProduct

/-!
# Restriction of a pure Peter–Weyl row to the diagonal

Take a lift whose only nonzero component in the upper row is at the pair
(λ*, λ). On restriction the only possible highest weight at that height
is the sum and the tested coefficient is the product of the sections.
-/
namespace PhaseTwo.ManuscriptNormal
noncomputable section
open CharTwo CharTwo.Symbol CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.AstraSprint.TheoremD
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open _root_.PhaseTwo.Manuscript.PeterWeyl
open scoped Classical Pointwise TensorProduct DirectSum
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {K A C : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {q : d.SectionData} {a b : F.P} {x y z : A} {m : ℕ}
    [AddCommGroup C] [Module K C] {V : G.Representation C} {f : A →ₗ[K] C}
    {e : C →ₗ[K] K}

omit [CharP K 2] in
theorem vanishing (q : d.SectionData) {i : Label d m} {x : P d m}
    (ho : ∀ j : Label d m, j ≠ i → Manuscript.PeterWeyl.component q j x = 0) (g : G.Point K × G.Point K)
    (j : F.P × F.P) (hh : q.big.weights.ht j = 2*(m:ℤ)) (hne : j ≠ label i) :
    q.big.decomposition.proj j (G.biaction g x.val) = 0 := by
  let D := q.big.decomposition
  have up : D.Raises := bi_raises q.big.split q.big.unit q.big.up
  by_contra hn
  have high := D.proj_highest up (D.level_stable _ g _ x.property) hh
  have eq := q.match_of_nonzero high.1 (q.big.highest_nonzero high hn)
  have eq₁ : j.1 = -d.w₀ j.2 := by rw [eq,map_neg,q.representative.involution,neg_neg]
  have hd := q.parameters.dominant_regular (q.big.upper_left high) hn
  change d.height j.1 + d.height j.2 = 2 * (m : ℤ) at hh
  have he : d.height j.1 = d.height j.2 := by rw [eq₁,opposite_height q]
  have hd' : d.Dominant j.2 := by
    have h := q.opposes.dominant q.representative hd
    rwa [eq]
  let k : Label d m := ⟨j.2,hd',by omega⟩
  have hk : label k = j := Prod.ext eq₁.symm rfl
  have hne' : k ≠ i := fun e => hne (hk.symm.trans (congrArg label e))
  have h := (Manuscript.PeterWeyl.component_zero q k x).mp (ho k hne')
  rw [hk] at h
  have hz := congrFun h g⁻¹
  rw [Weights.Split.matrix_apply,inv_inv] at hz
  exact q.big.highest_nonzero high hn hz

theorem tensor_lift (red : G.Reductive) (h : q.parameters.RootSpaces) (hr : d.NoDouble)
    (hc : F.T.SelfCentralizing) (i : Label d m)
    (l : d.nabla (label i).1) (u : d.nabla (label i).2) :
    ∃ x : P d m, Manuscript.PeterWeyl.component q i x = l ⊗ₜ[K] u ∧
      ∀ j : Label d m, j ≠ i → Manuscript.PeterWeyl.component q j x = 0 := by
  let := red.domain
  obtain ⟨x,hx⟩ := rows_onto q hr hc h red.smooth m
    (DirectSum.lof K _ Factor i (l ⊗ₜ[K] u))
  refine ⟨x,?_,fun j hj => ?_⟩
  · have he := DFunLike.congr_fun hx i
    change Manuscript.PeterWeyl.component q i x = DFinsupp.single (β := Factor) i (l ⊗ₜ[K] u) i at he
    rwa [DFinsupp.single_eq_same] at he
  have he := DFunLike.congr_fun hx j
  change Manuscript.PeterWeyl.component q j x = DFinsupp.single (β := Factor) i (l ⊗ₜ[K] u) j at he
  rwa [DFinsupp.single_eq_of_ne hj] at he

namespace Restricts
variable (r : Restricts q V f e)
include r

theorem pure (red : G.Reductive) (h : q.parameters.RootSpaces) (hr : d.NoDouble)
    (hc : F.T.SelfCentralizing) (i : Label d m)
    (l : d.nabla (label i).1) (u : d.nabla (label i).2) :
    ∃ x ∈ f.range, x ∈ d.W V (2*(m:ℤ)) ∧
      ∀ j : F.P, d.height j = 2*(m:ℤ) → ∀ g : G.Point K,
      e (Manuscript.Hull.value d V j g x) =
      if j = (label i).1+(label i).2 then l.val g * u.val g else 0 := by
  obtain ⟨x,he,ho⟩ := tensor_lift red h hr hc i l u
  refine ⟨f x.val,LinearMap.mem_range_self _ _,r.level x.property,fun j hj g => ?_⟩
  rw [Manuscript.Hull.value,LinearMap.comp_apply,r.act,G.diagonal_biaction,
    r.projection (vanishing q ho (g⁻¹,g⁻¹)) hj]
  split
  · rw [r.test]
    have hh := Manuscript.PeterWeyl.component_apply q i x
    rw [he] at hh
    have hm := congrFun hh (g,g)
    rw [Weights.Split.matrix_apply,BigCell.asFunction_tensor] at hm
    exact hm.symm
  rw [map_zero]

end Restricts

end
end PhaseTwo.ManuscriptNormal
