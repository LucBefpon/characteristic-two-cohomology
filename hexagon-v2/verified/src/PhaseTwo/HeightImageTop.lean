import PhaseTwo.HeightImageEvaluation

/-! # Determination of a top weight vector by one coefficient in any height comparison -/

namespace PhaseTwo.HeightImage
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AstraSprint.Levi CharTwo.AffineGroup.Flag.Data
open _root_.PhaseTwo.HeightLevi
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {H : AffineGroup K A} {G : AffineGroup K B} {F : H.Flag} {P : G.Flag}
    {ι : H.Hom G} {e : F.P ≃ₗ[ℤ] P.P}

variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {X : G.AlgebraAction R} {Y : H.AlgebraAction S} {π : R →ₐ[K] S}
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    {d : F.Data} (redH : H.Reductive) (E : d.HeightIso Y)
    {m : ℤ} {i : d.Λ}

include redH

theorem coeffAt_detects (hm : d.height i.val = m)
    {x : d.W Y.rep m} (hw : x.val ∈ d.weight Y.rep i.val)
    (hz : coeffAt E m i 1 x = 0) : x.val = 0 := by
  let p := d.orderSectionData redH
  have hh := (d.split Y.rep).proj_highest ((p.parameters.contracts p.positive).rational Y.rep).1
    x.property (i := i.val) hm
  rw [(d.split Y.rep).proj_same hw] at hh
  have he : E.equiv (d.leading Y m x.val x.property) = 0 := by
    apply cartan_ext
    intro j
    change _ = 0
    apply p.on_upper ((E.equiv (d.leading Y m x.val x.property)).property j) (Submodule.zero_mem _)
    intro v hv
    change coeffAt E m j v⁻¹ x = 0
    rw [← coeffAt_translate]
    have he : (⟨_,(d.split Y.rep).level_stable m v _ x.property⟩ : d.W Y.rep m) = x :=
      Subtype.ext (hh.2 v hv)
    rw [he]
    by_cases hi : j = i
    · rwa [hi]
    rw [coeffAt_proj]
    have ht := (d.split Y.rep).proj_other (show j.val ≠ i.val from fun e => hi (Subtype.ext e)) hw
    exact (congrArg _ (Subtype.ext ht : (_ : d.W Y.rep m) = 0)).trans (map_zero _)
  rw [map_eq_zero_iff _ E.equiv.injective,d.leading_zero_iff] at he
  by_contra hn
  have hle := d.W_weight Y.rep he hw hn
  omega

theorem coeffAt_proportional (hm : d.height i.val = m)
    {x y : d.W Y.rep m} (hx : x.val ∈ d.weight Y.rep i.val)
    (hy : y.val ∈ d.weight Y.rep i.val) :
    coeffAt E m i 1 y • x = coeffAt E m i 1 x • y := by
  apply sub_eq_zero.mp
  apply Subtype.ext
  apply coeffAt_detects redH E hm
  · exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hx) (Submodule.smul_mem _ _ hy)
  rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm,sub_self]


end
end PhaseTwo.HeightImage
