import RealizationCentral
import CharTwo.LocalTorusOrder

/-! # Solvability of the contracted group together with the connected centralizer -/
noncomputable section
namespace PhaseTwo.Manuscript.Forms.Realization

open CharTwo CharTwo.Symbol CharTwo.AffineGroup CharTwo.Lattice
open scoped Pointwise
set_option autoImplicit false
set_option maxHeartbeats 450000

variable {L B : Type} [Field L] [CommRing B] [Algebra L B] {H : AffineGroup L B}
  {r : ℕ} (T : H.Torus r)

theorem normalizedSolvable {C U : Subgroup (H.Point L)} (h : Hull.Normalizes C U)
    (hc : Group.IsSolvable C) (hu : Group.IsSolvable U) : Group.IsSolvable (C ⊔ U : Subgroup _) := by
  let S := C ⊔ U
  let W : Subgroup S := U.comap S.subtype
  have decomp (x : S) : ∃ c : C, ∃ u : U, c.val*u.val = x.val := by
    have hx : x.val ∈ ((C ⊔ U : Subgroup _) : Set _) := x.property
    rw [h.product] at hx
    obtain ⟨c,hc,u,hu,e⟩ := hx
    exact ⟨⟨c,hc⟩,⟨u,hu⟩,e⟩
  let : W.Normal := by
    constructor
    intro n hn x
    obtain ⟨c,u,he⟩ := decomp x
    change x.val * n.val * x.val⁻¹ ∈ U
    rw [← he,mul_inv_rev]
    simpa only [mul_assoc] using h _ c.property _
      (U.mul_mem (U.mul_mem u.property (show n.val ∈ U from hn)) (U.inv_mem u.property))
  let q := QuotientGroup.mk' W
  let i := Subgroup.inclusion (show C ≤ S from le_sup_left)
  let j := Subgroup.inclusion (show U ≤ S from le_sup_right)
  have sur : Function.Surjective (q.comp i) := by
    intro y
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective W y
    obtain ⟨c,u,he⟩ := decomp x
    have hu' : q (j u) = 1 := (QuotientGroup.eq_one_iff (j u)).mpr (show j u ∈ W from u.property)
    have hx : i c * j u = x := Subtype.ext he
    exact ⟨c,by rw [MonoidHom.comp_apply,← hx,map_mul,hu',mul_one]⟩
  let : Group.IsSolvable (S ⧸ W) := Group.isSolvable_of_surjective sur
  apply Group.isSolvable_of_ker_le_range j q
  intro x hx
  have hw : x ∈ W := (QuotientGroup.eq_one_iff x).mp (show q x = 1 from hx)
  exact ⟨⟨x.val,hw⟩,rfl⟩

theorem centralNormalizes (η : Lattice r) :
    Hull.Normalizes (T.central ⊤) (T.rising η) := by
  intro t ht g hg a
  obtain ⟨p,hp,he⟩ := (show T.Collapses η g from hg) ((conjugate t⁻¹).pull a)
  refine ⟨p,hp.trans (Hom.counit _ _),fun z => ?_⟩
  have hz : T.flow η z t = t := by
    rw [T.flow_eq,Subgroup.mem_centralizer_iff.mp (T.central_commutes _ ht) _
      ⟨cocharacter η z,rfl⟩,mul_inv_cancel_right]
  rw [he,← Hom.point_eval,conjugate_at,inv_inv,map_mul,map_mul,map_inv,hz]

variable [IsAlgClosed L] [Algebra.FiniteType L B]

theorem contractedSolvable (η : Lattice r) : Group.IsSolvable (T.rising η) := by
  obtain ⟨W,ρ,hW,reg,hi⟩ := H.finite_faithful
  let μ : Action L (T.rising η) W := ρ.comp (T.rising η).subtype
  have hu (g) : IsNilpotent (μ g - 1) :=
    ⟨_,unipotentOfEigen (μ g) fun _ _ hx he => T.rising_eigen (T.split_regular reg) reg
      g.property hx he⟩
  obtain ⟨_,h⟩ := unipotentFlag hu
  exact h.solvable (hi.comp Subtype.val_injective)

theorem contractedProduct [CharZero L] (h : T.Maximal) (sep : H.separating) (η : Lattice r) :
    H.SolvableConnected (T.central ⊤ ⊔ T.rising η) := by
  have hs := centralSolvable sep h (T.central_commutes ⊤) (T.central_connected ⊤)
  have hc : H.Closed ((⊤ : Subgroup (H.Point L)) : Set (H.Point L)) :=
    fun _ hn => (hn (Subgroup.mem_top _)).elim
  exact ⟨(centralNormalizes T η).closed_sup (T.central_closed hc) (T.central_connected _)
    (T.rising_closed η) (T.rising_connected η),
    Hull.connected_sup (T.central_connected _) (T.rising_connected η),
    normalizedSolvable (centralNormalizes T η) hs (contractedSolvable T η)⟩

#print axioms normalizedSolvable
#print axioms contractedProduct
end PhaseTwo.Manuscript.Forms.Realization
