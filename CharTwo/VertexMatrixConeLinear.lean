import CharTwo.VertexFixedVectors
import CharTwo.SymbolFlag

/-!
# Linear realizations over arbitrary fields

A finite set of vectors is contained in a finite subcomodule. Apply
this to algebra generators in the right regular representation, and
recover each generator as a coefficient by the counit. Neither
smoothness nor density of rational points enters the construction.
-/
namespace CharTwo.AffineGroup
open scoped TensorProduct
open Bar.FiniteGroup
noncomputable section
set_option autoImplicit false

variable {K A M : Type} [Field K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] {G : AffineGroup K A}

theorem Representation.finite_subrepresentation_set (V : G.Representation M) (s : Finset M) :
    ∃ W : Submodule K M, (s : Set M) ⊆ W ∧ Module.Finite K W ∧
      ∃ Y : G.Representation W, Y.Intertwines V W.subtype := by
  choose U hu hf Y hy using V.finite_subrepresentation
  let W := s.sup U
  have hw : V.CoeffStable W := by
    intro u
    change s.sup U ≤ W.comap (V.action u)
    refine Finset.sup_le fun i hi x hx => ?_
    have e := (intertwines_all _ _ _).mp (hy i) u ⟨x,hx⟩
    change V.action u x ∈ W
    have he : V.action u x = ((Y i).action u ⟨x,hx⟩).val := e
    rw [he]
    exact Finset.le_sup (f := U) hi ((Y i).action u ⟨x,hx⟩).property
  refine ⟨W,fun x hx => Finset.le_sup (f := U) hx (hu x),
    Module.Finite.iff_fg.mpr (Submodule.fg_finset_sup _ _ fun i _ =>
      Module.Finite.iff_fg.mp (hf i)),Representation.induce _ _ W.subtype_injective ?_⟩
  intro u x
  rw [Submodule.range_subtype]
  exact hw u x.val x.property

theorem right_coefficient (G : AffineGroup K A) (x : A) :
    G.rightRegular.rep.coeff G.ε.toLinearMap x = x := by
  change CharTwo.slice G.ε.toLinearMap (G.Δ x) = _
  refine Eq.trans ?_ (G.counit_left x)
  generalize G.Δ x = t
  induction t using TensorProduct.inductionOn with
  | add t s ht hs => rw [map_add, map_add, ht, hs]
  | tmul a b =>
    rw [slice_tmul, Algebra.TensorProduct.productMap_apply_tmul, Algebra.smul_def]
    rfl

/-- The affine matrix coefficients can be chosen to generate A over K.
This works even for finite fields and nonreduced groups. -/
theorem closed_linear_realization (G : AffineGroup K A) [Algebra.FiniteType K A] :
    ∃ W : Submodule K A, Module.Finite K W ∧ ∃ V : G.Representation W,
      V.MatrixEmbedding ∧ V.Intertwines G.rightRegular.rep W.subtype := by
  obtain ⟨s,hs⟩ := Algebra.FiniteType.out (R := K) (A := A)
  obtain ⟨W,hw,hf,V,hv⟩ := G.rightRegular.rep.finite_subrepresentation_set s
  refine ⟨W,hf,V,?_,hv⟩
  unfold Representation.MatrixEmbedding
  apply top_unique
  rw [← hs]
  apply Algebra.adjoin_mono
  intro a ha
  let x : W := ⟨a,hw ha⟩
  refine ⟨G.ε.toLinearMap.comp W.subtype,x,?_⟩
  refine Eq.trans ?_ (G.right_coefficient (W.subtype x))
  change CharTwo.slice _ (V.coact x) = CharTwo.slice _ (G.rightRegular.rep.coact _)
  rw [hv]
  exact (CharTwo.slice_map W.subtype G.ε.toLinearMap (V.coact x)).symm

end
end CharTwo.AffineGroup
