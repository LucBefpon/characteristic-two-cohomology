import CharTwo.FlagChoices
import CharTwo.LocalTorusOpposite

/-!
# Theorem B with any prescribed maximal torus and positive Borel

The manuscript fixes just these two choices. Transporting the constructed
opposite pair by a normalizer representative gives the additional opposite
Borel in the indexing structure, without changing the input torus or Borel.
-/
namespace CharTwo.AffineGroup.Torus
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [IsAlgClosed K] [CharP K 2] [CommRing A]
    [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A} {r : ℕ}
    (T : G.Torus r) (red : G.Reductive) (ht : T.Maximal) {B : Subgroup (G.Point K)}
    (hb : G.Borel B) (htb : T.τ.range ≤ B)

include red ht hb htb in
theorem opposite_for_borel :
    ∃ C : Subgroup (G.Point K), G.Borel C ∧ B ⊓ C = T.τ.range := by
  have h := T.structureCriteria red ht
  obtain ⟨P,Q,hp,hq,he⟩ := T.opposite_pair h red
  have htp : T.τ.range ≤ P := he ▸ inf_le_left
  obtain ⟨n,hn,hb'⟩ := h.conjugacy B P hb hp htb htp
  refine ⟨_,hq.transport n,?_⟩
  apply Subgroup.ext
  intro g
  rw [Subgroup.mem_inf,Subgroup.mem_comap,conjugate_at,hb' g,hn g,← Subgroup.mem_inf,he]

include htb in
theorem theoremB_for_borel :
    ∃ (C : Subgroup (G.Point K)) (hc : G.Borel C) (he : B ⊓ C = T.τ.range),
      let F : G.Flag := ⟨r,T,ht,B,C,hb,hc,he⟩
      Nonempty F.Data ∧ ∀ d : F.Data, d.TheoremBAt red.smooth := by
  obtain ⟨C,hc,he⟩ := T.opposite_for_borel red ht hb htb
  let F : G.Flag := ⟨r,T,ht,B,C,hb,hc,he⟩
  exact ⟨C,hc,he,F.data_exists red,fun d => CharTwo.theoremB K G red F d⟩

end
end CharTwo.AffineGroup.Torus

#print axioms CharTwo.AffineGroup.Torus.opposite_for_borel
#print axioms CharTwo.AffineGroup.Torus.theoremB_for_borel
