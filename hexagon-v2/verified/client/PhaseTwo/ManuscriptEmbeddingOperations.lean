import PhaseTwo.ManuscriptEmbeddingResidue

/-!
# Translations, derivatives and Cartier maps commute with specialization
-/
namespace PhaseTwo.ManuscriptEmbedding
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.Vertex.FRegular _root_.PhaseTwo.Trace
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 170000

variable {K A R S E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [Field E]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction S} {j : R →ₐ[K] A} {C : R →+ R}
    {L : Type} [Field L] [Algebra R E] [Algebra S L] {q : R →ₐ[K] S}
    {x x' : E} {y y' : L}

theorem Residue.operator {D : E →+ E} {V : S →+ S} {W : L →+ L}
    (h : Residue q x y) (hd : Extension C D) (hw : Extension V W)
    (hc : ∀ a, V (q a) = q (C a)) : Residue q (D x) (W y) := by
  obtain ⟨a,b,hb,hx,hy⟩ := h.present
  exact ⟨C a,b,hb,by rw [mul_comm,hd.clear hx],by rw [mul_comm,hw.clear hy,hc]⟩

variable [IsDomain R] [IsDomain S] [IsFractionRing R E] [IsFractionRing S L]

theorem Residue.derivative [CharP R 2] [CharP S 2] (h : Residue q x y)
    (he : X.Equivariant Y q) (w : G.lie) : Residue q (diff X E w x) (diff Y L w y) := by
  obtain ⟨a,b,hb,hx,hy⟩ := h.present
  exact ⟨_,b^2,by rw [map_pow];exact pow_ne_zero _ hb,diff_clear w hx,
    by rw [map_pow,diff_clear w hy,he.on_rep]⟩

variable [Algebra K E] [Algebra K L] [IsScalarTower K R E] [IsScalarTower K S L]

omit [IsDomain R] [IsDomain S] in
theorem Residue.translated (h : Residue q x y) (he : X.Equivariant Y q)
    (g : G.Point K) : Residue q (translate X E g x) (translate Y L g y) := by
  obtain ⟨a,b,hb,hx,hy⟩ := h
  have hx' := congrArg (translate X E g) hx
  have hy' := congrArg (translate Y L g) hy
  rw [map_mul,translate_base,translate_base] at hx'
  rw [map_mul,translate_base,translate_base,he.on_act,he.on_act] at hy'
  refine ⟨_,_,?_,hx',hy'⟩
  rw [←he.on_act]
  intro hz
  have h₀ := congrArg (Y.act g⁻¹) hz
  rw [map_zero,show Y.act g⁻¹ (Y.act g (q b)) = q b from by
    simpa only [inv_inv] using Canonical.act_inv_apply Y g⁻¹ (q b)] at h₀
  exact hb h₀

end
end PhaseTwo.ManuscriptEmbedding
