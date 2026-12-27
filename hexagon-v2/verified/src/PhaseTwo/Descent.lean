import PhaseTwo.Defect
import PhaseTwo.Leading
import Extension.Splitting

/-!
# Descent of the splitting by infinitesimal rigidity

Use a retraction of the scalar field as a vector space. The induced
equivariant linear map lifts the same symbols. If its difference from
the original splitting first occurs at excess degree m, the product
defect is supported in excess at least 2m. The leading part of the
difference would give a homogeneous equivariant derivation of degree m.
-/
namespace PhaseTwo
open CharTwo CharTwo.AffineGroup CharTwo.Extension.ConstantRees
open CharTwo.Extension.Splitting CharTwo.Extension.Rigidity
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A}

theorem lift_order (red : G.Reductive) {q : ℕ} {x : G.FirstExt} (hx : x ∈ G.FirstExtq q) :
    ∃ (a : G.T) (ha : a ∈ G.orderAt (q : ℤ)), red.orderSumSymbol (G.orderTerm q a ha) = x := by
  obtain ⟨z, rfl⟩ := red.orderSumSymbol.surjective x
  obtain ⟨b, rfl⟩ := (red.orderSumSymbol_degree q z).mp hx
  obtain ⟨a, ha, rfl⟩ := G.orderClass_surjective q b
  exact ⟨a, ha, rfl⟩

theorem order_difference (red : G.Reductive) {q : ℕ} {x y : G.T}
    (hx : x ∈ G.orderAt (q : ℤ)) (hy : y ∈ G.orderAt (q : ℤ))
    (he : red.orderSumSymbol (G.orderTerm q x hx) = red.orderSumSymbol (G.orderTerm q y hy)) :
    x - y ∈ G.F (q + 1) := by
  have hx' : x ∈ G.F q := (G.orderSpace_mem (q := q)).mp hx
  have hy' : y ∈ G.F q := (G.orderSpace_mem (q := q)).mp hy
  apply (Symbol.term_eq_iff G.F hx' hy').mp
  rw [← G.orderSumEquiv_nat, ← G.orderSumEquiv_nat]
  exact congrArg G.orderSumEquiv (red.orderSumSymbol.injective he)

variable (L : Type) [Field L] [Algebra K L] [CharP L 2]

theorem degree_span (G : AffineGroup K A) (q : ℕ) :
    (G.extendField L).FirstExtq q =
      Submodule.span L (G.scalarExt L '' (G.FirstExtq q : Set G.FirstExt)) := by
  rw [← G.extendExt_degree L q, Submodule.baseChange_eq_span, Submodule.map_span,
    Submodule.map_coe, Set.image_image]
  have he : (fun a => (G.extendExt L).toLinearMap
      ((TensorProduct.mk K L G.FirstExt 1) a)) = G.scalarExt L :=
    funext (G.scalarExt_extends L).equiv_one
  exact congrArg (fun m : G.FirstExt → (G.extendField L).FirstExt =>
    Submodule.span L (m '' (G.FirstExtq q : Set G.FirstExt))) he

theorem degree_scalar {q : ℕ} {x : G.FirstExt} (hx : x ∈ G.FirstExtq q) :
    G.scalarExt L x ∈ (G.extendField L).FirstExtq q := by
  rw [degree_span L G q]
  exact Submodule.subset_span ⟨x, hx, rfl⟩

variable {L} {red : G.Reductive} {φ : (G.extendField L).FirstExt ≃ₐ[L] (G.extendField L).T}
  (hφ : IsSplitting (G.extendField L) (red.extendField L) φ)
  (u : L →ₗ[K] K) (hu : u 1 = 1)

include hφ in
theorem symbol_approximation {q : ℕ} {x : G.FirstExt} (hx : x ∈ G.FirstExtq q) :
    ∃ a : G.T, φ (G.scalarExt L x) - G.scalarT L a ∈ (G.F (q + 1)).map (G.scalarT L) := by
  obtain ⟨a, ha, he⟩ := lift_order red hx
  refine ⟨a, ?_⟩
  rw [G.scalarT_F]
  apply order_difference (red.extendField L)
    (((G.extendField L).orderAt_nat q).symm ▸ hφ.mem_F (degree_scalar L hx)) (G.scalarOrder_mem L ha)
  rw [← G.scalarOrderSum_term L q a ha, red.orderSumSymbol_scalar L, he]
  exact hφ.symbol_apply (degree_scalar L hx)

include hφ hu in
theorem initial_raise :
    Raises (difference (G.scalarExt_extends L) (G.scalarT_extends L) u φ) 1 := by
  let f := difference (G.scalarExt_extends L) (G.scalarT_extends L) u φ
  intro q
  rw [degree_span]
  suffices Submodule.span L (G.scalarExt L '' (G.FirstExtq q : Set G.FirstExt)) ≤
      (extTail (G.extendField L) (q + 1)).comap f from fun _ hx => this hx
  apply Submodule.span_le.mpr
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨a, ha⟩ := symbol_approximation (red := red) hφ hx
  rw [SetLike.mem_coe, Submodule.mem_comap, ← hφ.mem_F_iff, ← G.scalarT_F]
  exact difference_mem (G.scalarExt_extends L) (G.scalarT_extends L) u hu φ x a ha

include hφ hu in
theorem quadratic_raise {m : ℕ} (hm : 0 < m)
    (hr : Raises (difference (G.scalarExt_extends L) (G.scalarT_extends L) u φ) m)
    (p : ℕ) (x : (G.extendField L).FirstExt) (hx : x ∈ (G.extendField L).FirstExtq p)
    (q : ℕ) (y : (G.extendField L).FirstExt) (hy : y ∈ (G.extendField L).FirstExtq q) :
    leibnizError (difference (G.scalarExt_extends L) (G.scalarT_extends L) u φ) x y ∈
      extTail (G.extendField L) (p + q + m + 1) := by
  rw [degree_span] at hx hy
  refine error_span _ _ ?_ hx hy
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  rw [← hφ.mem_F_iff, ← G.scalarT_F]
  apply error_mem (G.scalarExt_extends L) (G.scalarT_extends L) u hu φ
  rw [G.scalarT_F]
  have h₁ := (hφ.mem_F_iff _ _).mpr (hr p _ (degree_scalar L ha))
  have h₂ := (hφ.mem_F_iff _ _).mpr (hr q _ (degree_scalar L hb))
  apply Symbol.Filtration.down (W := (G.extendField L).F)
    (show p + q + m + 1 ≤ (p + m) + (q + m) by omega)
  exact Symbol.mul_mem h₁ h₂

include hφ in
theorem difference_equivariant (v : (G.extendField L).Dual) (x : (G.extendField L).FirstExt) :
    let f := difference (G.scalarExt_extends L) (G.scalarT_extends L) u φ
    (G.extendField L).extAction.rep.action v (f x) = f ((G.extendField L).extAction.rep.action v x) := by
  let a := average (G.scalarExt_extends L) (G.scalarT_extends L) u φ
  have ha : (G.extendField L).tateAction.rep.action v (a x) =
      a ((G.extendField L).extAction.rep.action v x) :=
    average_action (G.scalarExt_extends L) (G.scalarT_extends L)
      G.extAction (G.extendField L).extAction G.tateAction (G.extendField L).tateAction
      (G.scalarExt_action L) (G.scalarT_action L) u φ
      (fun w z => AlgebraAction.Equivariant.on_rep hφ.equivariant.forward w z) v x
  have hinv : (G.extendField L).extAction.rep.action v (φ.symm (a x)) =
      φ.symm ((G.extendField L).tateAction.rep.action v (a x)) :=
    AlgebraAction.Equivariant.on_rep hφ.equivariant.backward v (a x)
  change (G.extendField L).extAction.rep.action v (x - φ.symm (a x)) =
    (G.extendField L).extAction.rep.action v x - φ.symm (a ((G.extendField L).extAction.rep.action v x))
  exact (map_sub _ _ _).trans (congrArg (fun b => (G.extendField L).extAction.rep.action v x - b)
    (hinv.trans (congrArg φ.symm ha)))

include hφ in
theorem descend_of_noRaising (rigid : NoRaising (G.extendField L)) :
    ∃ ψ : G.FirstExt ≃ₐ[K] G.T, IsSplitting G red ψ ∧
      ∀ x, G.scalarT L (ψ x) = φ (G.scalarExt L x) := by
  obtain ⟨u, hu⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : L) ≠ 0)
  have hz := zero_of_approximate (red.extendField L).smooth rigid
    (difference (G.scalarExt_extends L) (G.scalarT_extends L) u φ)
    (difference_equivariant (red := red) hφ u) (initial_raise (red := red) hφ u hu)
    (fun _ hm hr => quadratic_raise (red := red) hφ u hu hm hr)
  exact hφ.descend L (image_of_difference_zero (G.scalarExt_extends L) (G.scalarT_extends L) u φ hz)

theorem splitting_of_geometric_rigidity (red : G.Reductive)
    (rigid : NoRaising (G.extendField (AlgebraicClosure K))) :
    ∃! ψ : G.FirstExt ≃ₐ[K] G.T, IsSplitting G red ψ := by
  obtain ⟨ψ, hψ, _⟩ := descend_of_noRaising (red := red)
    (canonicalSplittingAlgClosed_spec (red.extendField (AlgebraicClosure K))) rigid
  exact ⟨ψ, hψ, fun _ h => IsSplitting.unique red h hψ⟩

end
end PhaseTwo
