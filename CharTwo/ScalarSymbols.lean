import CharTwo.ScalarAdic

/-!
# Descent of the prescribed symbol comparison

The formula on all fixed representatives is preserved by extension.
Consequently any comparison over L carries the original graded algebra
into the original cohomology ring, so it descends along arbitrary field
extensions, without separability or Galois hypotheses.
-/
namespace CharTwo.AffineGroup
open Symbol Frontier.Tate
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] (G : AffineGroup K A)
    (s : G.Smooth) (L : Type) [Field L] [Algebra K L]

theorem scalarGrT_term {q : ℕ} (a : fixedRing G.σ.toRingHom) (ha : a.val ∈ G.m ^ q) :
    G.scalarGrT L (term G.F q (cls _ a) (cls_mem_F ha)) =
      term (G.extendField L).F q (cls _ (G.scalarFixed L a)) (cls_mem_F (G.extend_mem L ha)) :=
  Scalar.graded_term (G.scalarT L) (G.scalarT_F L) (cls_mem_F ha)

variable [CharP K 2] [CharP L 2] [Algebra.FiniteType K A]

set_option maxHeartbeats 480000 in
theorem symbols_descend (h : Nonempty ((G.extendField L).SymbolIso (s.extendField L))) :
    Nonempty (G.SymbolIso s) := by
  obtain ⟨e⟩ := h
  have hm (q : ℕ) (a : fixedRing G.σ.toRingHom) (ha : a.val ∈ G.m ^ q) :
      G.scalarH L s (G.initialClass s a ha) =
        e.equiv (G.scalarGrT L (term G.F q (cls _ a) (cls_mem_F ha))) := by
    rw [G.scalarH_initialClass L s a ha,G.scalarGrT_term L a ha,e.formula q _ (G.extend_mem L ha)]
  have he (x : G.GrT) : ∃ c, G.scalarH L s c = e.equiv (G.scalarGrT L x) := by
    induction x using gr_induction G.F with
    | zero => exact ⟨0,by rw [map_zero,map_zero,map_zero]⟩
    | add x y hx hy =>
      obtain ⟨u,hu⟩ := hx
      obtain ⟨v,hv⟩ := hy
      have hadd : G.scalarH L s (u+v) = G.scalarH L s u + G.scalarH L s v :=
        (G.scalarH L s).map_add' u v
      exact ⟨u+v,by rw [hadd,hu,hv,map_add,map_add]⟩
    | hom q z hz =>
      obtain ⟨a,ha,rfl⟩ := hz
      exact ⟨_,hm q a ha⟩
  obtain ⟨f,hf⟩ := (G.scalarGrT_extends L).descend (G.scalarH_extends L s) e.equiv he
  refine ⟨⟨f,fun q a ha => (G.scalarH_extends L s).injective ?_⟩⟩
  exact (hf _).trans (hm q a ha).symm

end
end CharTwo.AffineGroup
