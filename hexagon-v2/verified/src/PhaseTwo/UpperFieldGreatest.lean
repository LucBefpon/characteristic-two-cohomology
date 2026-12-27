import PhaseTwo.UpperFieldUnipotent
import CharTwo.ChangeCoordinates

/-! # Maximality of every upper subgroup and its converse -/

noncomputable section
namespace PhaseTwo.UpperField
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 590000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} {H : AffineGroup K B}

variable {C : Type} [CommRing C] [Algebra K C] {D : AffineGroup K C}
    {v : H.Hom G} {f : D.Hom G}
variable [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A] (red : G.Reductive)
    {F P : G.Flag}

theorem upper_smooth (d : F.Data) : SmoothUnipotent d.upperInclusion :=
  ⟨Hull.onto _,d.upperSmooth,(Hull.geometric _ (F.T.rising_connected d.twiceRho)).scheme,
    F.T.risingFixed d.twiceRho⟩

include red

theorem upper_antichain (h : F.U ⊆ P.U) : P.U ⊆ F.U := by
  let := red.domain
  obtain ⟨d⟩ := F.data_exists red
  have hc : G.Closed F.U := by
    rw [(d.radicals red).1]
    exact F.T.rising_closed _
  obtain ⟨g,hg⟩ := P.positive.conjugate F.positive
  have hg' : ∀ x ∈ P.U, g⁻¹ * x * g ∈ F.U := by
    rintro x ⟨hx,n,hn⟩
    refine ⟨(hg x).mp hx,n,?_⟩
    rw [← conjugate_at,← map_pow,hn,map_one]
  have hk := hc.inverse_conjugate (g := g) (fun x hx => hg' x (h hx))
  intro x hx
  have hh := hk _ (hg' x hx)
  simpa only [← mul_assoc,mul_inv_cancel,one_mul,mul_inv_cancel_right] using hh

theorem unipotent_of_upper (hv : v.ClosedImmersion) (s : H.separating)
    (he : ((v.point (R := K)).range : Set (G.Point K)) = F.U) :
    SmoothUnipotent v := by
  let := hv.finite_type
  obtain ⟨d⟩ := F.data_exists red
  have hc : G.Connected ((v.point (R := K)).range : Set (G.Point K)) := by
    rw [he,(d.radicals red).1]
    exact F.T.rising_connected _
  let := Hull.domain _ hc
  obtain ⟨p,q,_,_,hp,hq⟩ := hv.isomorphic_hull s
  let e : H.Isomorphism (Hull.scheme (v.point (R := K)).range) := ⟨p,q,hp,hq⟩
  let := Function.Injective.isDomain _ e.coordinates.symm.injective
  refine ⟨hv,?_,s.geometric.scheme,?_⟩
  · intro R S _ _ _ _ u
    exact H.smooth_of_domain u
  apply (hv.fixed_iff_ground (G.separating_of_smooth red.smooth) s).mpr
  intro x hx
  exact (Set.ext_iff.mp he x |>.mp hx).2

theorem maximal_of_upper (hv : v.ClosedImmersion) (s : H.separating)
    (he : ((v.point (R := K)).range : Set (G.Point K)) = F.U) :
    MaximalUnipotent v := by
  refine ⟨unipotent_of_upper red hv s he,?_⟩
  intro C _ _ D f h hi
  obtain ⟨P,hP⟩ := h.in_flag red
  have hu : F.U ⊆ P.U := by
    rw [← he]
    exact fun _ hx => hP (hi K hx)
  refine inside_of_image h.closed h.sep hv s (fun x hx => ?_)
  exact (Set.ext_iff.mp he x).mpr (upper_antichain red hu (hP hx))

theorem MaximalUnipotent.upper (h : MaximalUnipotent v) :
    ∃ F : G.Flag, ((v.point (R := K)).range : Set (G.Point K)) = F.U := by
  obtain ⟨F,hF⟩ := h.in_flag red
  obtain ⟨d⟩ := F.data_exists red
  have hi := inside_of_image h.closed h.sep (upper_smooth d).closed (upper_smooth d).sep
    (fun x hx => (Set.ext_iff.mp (d.upperPoints red) x).mpr (hF hx))
  have he := h.maximal _ _ (upper_smooth d) hi K
  exact ⟨F,Set.Subset.antisymm hF (fun x hx => he ((Set.ext_iff.mp (d.upperPoints red) x).mpr hx))⟩

end PhaseTwo.UpperField
