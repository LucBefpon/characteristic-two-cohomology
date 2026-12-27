import PhaseTwo.ManuscriptLinearScalar
import PhaseTwo.ManuscriptLinearOrder

/-! # Section 12, the mixed admissibility condition -/
namespace PhaseTwo.ManuscriptLate.LinearCone
noncomputable section
open Finset Minors
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 1050000
variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n r : ℕ}


abbrev Pair (n : ℕ) := Sets n × Sets n
def encode (x : Pair n) : Tile n := (x.1.image e,x.2.image f)
def decode (x : Tile n) : Pair n := (x.1.image idx,x.2.image idx)

@[simp] theorem idx_left (I : Sets n) : (I.image e).image idx = I := by
  simp [image_image,Function.comp_def,idx_e]
@[simp] theorem idx_right (I : Sets n) : (I.image f).image idx = I := by
  simp [image_image,Function.comp_def,idx_f]
@[simp] theorem decoded (x : Pair n) : decode (encode x) = x := by simp [encode,decode]

variable [CharP R 2] {I H : Col n} {X : Sq n R} {P : AddSubgroup R}

theorem support (h : minor (rect X) I H ≠ 0) :
    encode (decode (I,H)) = (I,H) := by
  have hI (i : Letter n) (hi : i ∈ I) : i = e (idx i) := by
    rcases letter i with he|he
    · exact he
    apply False.elim
    apply h
    conv => lhs; arg 2; rw [← insert_erase hi]
    rw [minor_insert _ _ _ (notMem_erase _ _)]
    exact sum_eq_zero fun j _ => by rw [he,rz,zero_mul]
  have hH (j : Letter n) (hj : j ∈ H) : j = f (idx j) := by
    rcases letter j with he|he
    · apply False.elim
      apply h
      rw [transpose]
      conv => lhs; arg 2; rw [← insert_erase hj]
      rw [minor_insert _ _ _ (notMem_erase _ _)]
      exact sum_eq_zero fun i _ => by rw [Matrix.transpose_apply,he,zr,zero_mul]
    exact he
  simp only [encode,decode,image_image,Prod.mk.injEq]
  exact ⟨image_congr (g := id) (fun i hi => (hI i hi).symm) |>.trans image_id,
    image_congr (g := id) (fun j hj => (hH j hj).symm) |>.trans image_id⟩

omit [CharP R 2] in
theorem merged_spec (I J : Sets n) :
    (I.image e ∪ J.image f).card = I.card + J.card ∧
    mass (I.image e ∪ J.image f) = mass (I.image e) + mass (J.image f) :=
  ⟨by rw [card_union_of_disjoint (disj I J),card_image_of_injective _ einj,card_image_of_injective _ finj],
    mass_union (disj I J)⟩

theorem mixed_good {A B : Sets n} (hr : Pf.MatrixRelations (polar X) 0)
    (h : Worst (rect X) P [(A.image e,B.image f)]) :
    Admissible (A.image e ∪ B.image f) := by
  by_contra hn
  apply single_bad h
  obtain ⟨S,g,hs,hg⟩ := hr.improve hn
  rw [← extended_minor,hs]
  apply P.sum_mem
  intro J hj
  by_cases hz : g J = 0
  · rw [hz];exact P.zero_mem
  obtain ⟨L,hc,hm,he⟩ := hg J hj hz
  obtain ⟨U,V,rfl⟩ := join L
  rw [extended_minor] at he
  have huv : U.card = V.card := by
    by_contra hne
    rw [rect_minor,minor_wrong _ _ _ hne] at he
    exact hz he
  obtain ⟨hp,hab⟩ : 0 < (A.image e).card ∧ (A.image e).card = (B.image f).card := h.one
  rw [(merged_spec _ _).1,(merged_spec _ _).1] at hc
  rw [(merged_spec _ _).2,(merged_spec _ _).2] at hm
  rw [card_image_of_injective _ einj,card_image_of_injective _ finj] at hab
  rw [card_image_of_injective _ einj] at hp
  rw [he,← value_one]
  refine h.accepts _ (single_legal.mpr ?_) ?_ (.inl ?_)
  · simp only [Proper,card_image_of_injective _ einj,card_image_of_injective _ finj]
    omega
  · simp only [degree,List.map_singleton,List.sum_singleton,card_image_of_injective _ einj]
    omega
  simpa only [content,List.map_singleton,List.sum_singleton] using hm

end
end PhaseTwo.ManuscriptLate.LinearCone
