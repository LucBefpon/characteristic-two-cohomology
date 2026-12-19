import CharTwo.VertexDualityProjection

/-!
# Internal degree of the fundamental Ext class

A homogeneous lift is obtained from any lift by projecting. Its shift
is decreased by the degree of each relation in turn.
-/
namespace CharTwo.Canonical.Ambient
noncomputable section
set_option autoImplicit false
variable {K P T ι : Type} [Field K] [CommRing P] [Algebra K P] [CommRing T] [Algebra P T]
    {q : ι → T} {S : Finset ι} {i : ι} {n : ℕ}
    [Algebra K T] [IsScalarTower K P T]
    {U : IndexedAlgebra K P ℤ} {V : IndexedAlgebra K T ℤ}
    (L : Internal U) (M : Internal V)
    (H : Over U V) {j p : ℤ}

theorem project_act (j : ℤ) {t : T} (ht : t ∈ V.space p) (f : Hom K P T n) :
    act t (project L M H j f) = project L M H (p+j) (act t f) := by
  apply by_degree M
  intro l a ha
  rw [act_apply,project_apply L M H j f (V.mul ht ha),project_apply L M H _ _ ha,
    act_apply,show p+l+j = l+(p+j) by omega]

omit [IsScalarTower K P T] in
theorem HasDegree.acted {x : Hom K P T n} (hx : HasDegree U V j x)
    {t : T} (ht : t ∈ V.space p) : HasDegree U V (p+j) (act t x) := by
  intro l a ha
  rw [act_apply,show l+(p+j) = p+l+j by omega]
  exact hx _ _ (V.mul ht ha)

omit [IsScalarTower K P T] in
theorem HasDegree.diff {x : Hom K P T n} (hx : HasDegree U V j x) :
    HasDegree U V j (homD K P T n x) := fun l a ha => homogeneous_d U (hx l a ha)

variable {w : ι → ℤ} (hq : ∀ i, q i ∈ V.space (w i)) (hr : Regular q)

include L M H hq hr in
theorem homogeneous_lift (hi : i ∉ S) {x : Hom K P T (n+1)}
    (hx : Kills q S x) (hg : HasDegree U V j x) :
    ∃ y : Hom K P T (n+1), Kills q S y ∧ act (q i) y = x ∧ HasDegree U V (j-w i) y := by
  obtain ⟨u,hu,he⟩ := hr.divide hi hx
  refine ⟨project L M H (j-w i) u,fun l hl => ?_,?_,project_degree _ _ _ _ _⟩
  · rw [project_act L M H _ (hq l),hu _ hl,project_zero]
  rw [project_act L M H _ (hq i),he,project_pure L M H hg,ite_eq_left (by omega)]

variable [CharP K 2] {B : Type} [Fintype B] (J : Trace P T B)

include L M H hq hr in
theorem Trace.fundamental (ht : ∀ i x, x ∈ V.space i → J.tr x ∈ U.space (i+j)) (S : Finset ι) :
    ∃ z : Hom K P T (S.card+1), Top q S z ∧ HasDegree U V (j - ∑ i ∈ S, w i) z := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty,Finset.sum_empty,sub_zero]
    refine ⟨J.start K,J.initial q,?_⟩
    exact HasDegree.diff (x := (show Hom K P T 0 from J.tr)) ht
  | insert i S hi ih =>
    obtain ⟨x,hx,hg⟩ := ih
    obtain ⟨y,hy,he,hd⟩ := homogeneous_lift L M H hq hr hi hx.closed.1 hg
    rw [Finset.card_insert_of_notMem hi,Finset.sum_insert hi,
      show j - (w i + ∑ a ∈ S,w a) = j - (∑ a ∈ S,w a) - w i by omega]
    exact ⟨_,hx.advance hr hi hy he,hd.diff⟩

end
end CharTwo.Canonical.Ambient
