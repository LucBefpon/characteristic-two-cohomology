import PhaseTwo.KernelFieldCoordinates

/-! # One paired dense orbit over a finite extension, even for a nonsplit group -/
namespace PhaseTwo.KernelField
noncomputable section
open CharTwo CharTwo.AffineGroup
open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 760000

open HeightConjugate LineField CharTwo.Extension.OrbitGeometry
open CharTwo.AstraSprint.TheoremD
variable {K A L : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} (red : G.Reductive)
    [Field L] [Algebra K L] [CharP L 2]

omit [CharP K 2] [CharP L 2] in
theorem finite_descent [Algebra.IsAlgebraic K L] {B C : Type} [CommRing B] [Algebra K B]
    [Algebra.FiniteType K B] [CommRing C] [Algebra K C] [Algebra.FiniteType K C]
    (p : B →ₐ[K] L) (q : C →ₐ[K] L) :
    ∃ E : IntermediateField K L, FiniteDimensional K E ∧
      ∃ (u : B →ₐ[K] E) (v : C →ₐ[K] E), E.val.comp u = p ∧ E.val.comp v = q := by
  obtain ⟨S,hS⟩ := (Vertex.range_fg p).sup (Vertex.range_fg q)
  let E := IntermediateField.adjoin K (S : Set L)
  have h : p.range ⊔ q.range ≤ E.toSubalgebra := by
    rw [← hS,Algebra.adjoin_le_iff]
    exact IntermediateField.subset_adjoin K _
  have hu (b : B) : p b ∈ E.toSubalgebra := h ((le_sup_left : p.range ≤ p.range ⊔ q.range) ⟨b,rfl⟩)
  have hv (c : C) : q c ∈ E.toSubalgebra := h ((le_sup_right : q.range ≤ p.range ⊔ q.range) ⟨c,rfl⟩)
  have hf : FiniteDimensional K E := IntermediateField.finiteDimensional_adjoin
    (fun z _ => (Algebra.IsAlgebraic.isAlgebraic (R := K) z).isIntegral)
  exact ⟨E,hf,p.codRestrict _ hu,q.codRestrict _ hv,rfl,rfl⟩

omit [CharP L 2] in
theorem finite_coords [Algebra.IsAlgebraic K L]
    {p : G.Cone →ₐ[K] L} {q : G.Involutions →ₐ[K] L} (hp : SquarePair.Paired red p q)
    (hd : DenseAt (G.coneAction red.smooth) p) :
    ∃ E : IntermediateField K L, FiniteDimensional K E ∧
      ∃ (u : G.Cone →ₐ[K] E) (v : G.Involutions →ₐ[K] E),
        E.val.comp u = p ∧ E.val.comp v = q ∧ SquarePair.Paired red u v ∧
        DenseAt (G.coneAction red.smooth) u := by
  let : Algebra.FiniteType K G.Cone := Algebra.FiniteType.of_surjective _ G.polyD.restrict_surjective
  let : Algebra.FiniteType K G.Involutions :=
    Algebra.FiniteType.of_surjective _ (Inversion.restrict_surjective G.σ)
  obtain ⟨E,hf,u,v,rfl,rfl⟩ := finite_descent p q
  exact ⟨E,hf,u,v,rfl,rfl,fun a => E.val.injective (hp a),(dense_transport _ _ _).mp hd⟩

theorem one_finite :
    ∃ E : IntermediateField K (AlgebraicClosure K), FiniteDimensional K E ∧
      ∃ x y, Pair (red.extendField E) x y ∧ Dense (red.extendField E) x ∧
        (Fixes x y ↔ DerivedCover.Absolute red) := by
  let F := AlgebraicClosure K
  obtain ⟨x,y,hp,hd⟩ := exists_dense (red.extendField F)
  obtain ⟨p,rfl⟩ := (nullEquiv red F).surjective x
  obtain ⟨q,rfl⟩ := (involEquiv red F).surjective y
  obtain ⟨E,hf,u,v,_,_,hu,hv⟩ := finite_coords red ((pair_coordinates red p q).mp hp)
    ((dense_coordinates red p).mp hd)
  exact ⟨E,hf,_,_,(pair_coordinates red u v).mpr hu,(dense_coordinates red u).mpr hv,
    dense_coords_iff red hu hv⟩

theorem finite_iff :
    DerivedCover.Absolute red ↔
      ∀ E : IntermediateField K (AlgebraicClosure K), FiniteDimensional K E →
        ∀ x y, Pair (red.extendField E) x y → Fixes x y := by
  refine ⟨fun h E _ => (all_iff red).mp h E,fun h => ?_⟩
  obtain ⟨E,hf,x,y,hp,_,he⟩ := one_finite red
  exact he.mp (h E hf x y hp)

end
end PhaseTwo.KernelField
