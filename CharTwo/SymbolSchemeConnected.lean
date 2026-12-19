import CharTwo.SymbolSchemeMaximal
import CharTwo.DescentReductive

/-!
# Connectedness of reduced closed subgroups

Over an algebraically closed field, finite type and reducedness allow
the idempotent test for connectedness to be applied directly to the
ground points. No smoothness hypothesis on the subgroup is needed.
-/
namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
variable {K A B : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] [CommRing B] [Algebra K B] {G : AffineGroup K A}
  {D : AffineGroup K B}

theorem SchemeConnected.ground [IsReduced A] (hc : G.SchemeConnected) :
    G.Connected (Set.univ : Set (G.Point K)) := by
  refine ⟨⟨1,Set.mem_univ _⟩,?_⟩
  intro U V hU hV cover disj
  have top : vanishIdeal U ⊔ vanishIdeal V = ⊤ := by
    by_contra h
    obtain ⟨M,hM,hm⟩ := Ideal.exists_le_maximal _ h
    obtain ⟨χ,hχ⟩ := Vertex.maximal_character K M
    have hl : vanishIdeal U ⊔ vanishIdeal V ≤ RingHom.ker χ := by rw [hχ]; exact hm
    let x : G.Point K := ⟨χ⟩
    have hu : x ∈ U := hU.test fun a ha => hl (Ideal.mem_sup_left (show a ∈ vanishIdeal U from ha))
    have hv : x ∈ V := hV.test fun a ha => hl (Ideal.mem_sup_right (show a ∈ vanishIdeal V from ha))
    have he : x ∈ (Set.univ : Set (G.Point K)) ∩ U ∩ V := ⟨⟨Set.mem_univ _,hu⟩,hv⟩
    exact Set.notMem_empty _ (disj ▸ he)
  obtain ⟨a,ha,b,hb,he⟩ := Submodule.mem_sup.mp
    (show (1 : A) ∈ vanishIdeal U ⊔ vanishIdeal V by rw [top];exact Submodule.mem_top)
  have hab : a*b = 0 := by
    apply G.separating_of_reduced
    intro x
    rw [map_mul,map_zero]
    rcases cover (Set.mem_univ x) with h|h
    · rw [ha x h,zero_mul]
    · rw [hb x h,mul_zero]
  have hi : IsIdempotentElem a := by
    have e := congrArg (a * ·) he
    rwa [mul_add,hab,add_zero,mul_one] at e
  rcases hc a hi with hz|ho
  · left
    have he' : b = 1 := by simpa only [hz,zero_add] using he
    intro x hx
    exact (cover hx).resolve_right (fun h => one_ne_zero
      (by simpa only [he',map_one] using hb x h : (1:K) = 0))
  right
  intro x hx
  exact (cover hx).resolve_left (fun h => one_ne_zero
    (by simpa only [ho,map_one] using ha x h : (1:K) = 0))

theorem schemeConnected_iff_ground (G : AffineGroup K A) [IsReduced A] :
    G.SchemeConnected ↔ G.Connected (Set.univ : Set (G.Point K)) := by
  refine ⟨SchemeConnected.ground,fun h => ?_⟩
  let := G.separating_of_reduced.domain h
  exact G.separating_of_reduced.geometric.scheme

theorem SchemeConnected.smooth [CharP K 2] [IsReduced A] (hc : G.SchemeConnected) :
    G.Smooth := by
  let : IsDomain A := G.separating_of_reduced.domain hc.ground
  intro R S _ _ _ _ p
  exact G.smooth_of_domain p

namespace Hom.ClosedImmersion
variable {f : D.Hom G} [IsReduced B] (hf : f.ClosedImmersion)
include hf

theorem connected_iff :
    D.SchemeConnected ↔ G.Connected ((f.point (R := K)).range : Set (G.Point K)) := by
  let := hf.finite_type
  refine ⟨fun h => f.image_connected h.ground,fun h => ?_⟩
  have hd := D.separating_of_reduced
  let : IsDomain hf.equations.Coord := by
    change IsDomain (A ⧸ RingHom.ker f.pull.toRingHom)
    rw [f.ker_eq_vanish hd]
    exact Hull.domain _ h
  let e := hf.coordinateEquiv
  let := Function.Injective.isDomain e.symm e.symm.injective
  exact hd.geometric.scheme

theorem point_range (S : Type) [CommRing S] [Algebra K S] :
    (f.point (R := S)).range = ((Hull.incl (f.point (R := K)).range).point (R := S)).range := by
  let := hf.finite_type
  exact hf.image_hull D.separating_of_reduced

end Hom.ClosedImmersion
end
end CharTwo.AffineGroup
