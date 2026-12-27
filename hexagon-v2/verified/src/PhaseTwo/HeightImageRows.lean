import PhaseTwo.HeightImageDiagonal

/-! # Leading restriction in the actual Cartan presentations -/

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
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    {d : F.Data} {u : P.Data}
    (redH : H.Reductive) (redG : G.Reductive) (hi : ι.ClosedImmersion) (h : Matches ι e)
    (hπ : Y.Over X ι π)
    (U : u.HeightIso X) (D : d.HeightIso Y)
    (p : (u.heightFiltration X).Preserves (d.heightFiltration Y) π)
    {i : d.Λ} {j : u.Λ}

/-- The Cartan labels supported on irreducible components wholly in the Levi. -/
def Supported (u : P.Data) (e : F.P ≃ₗ[ℤ] P.P) (z : d.Cartan) : Prop :=
  ∀ i : d.Λ, ¬ Retained d u e i.val → z.val.coeff i = 0

include h hπ redH redG

theorem diagonal (he : e i.val = j.val)
    (hd : d.height i.val = u.height j.val) (hn : NonzeroAt X j π) :
    ∃ c : K, c ≠ 0 ∧ ∀ (z : u.GrW X) (g : H.Point K),
      (D.equiv (p.grMap z)).val.coeff i g = c * (U.equiv z).val.coeff j (ι.point g) := by
  obtain ⟨c,hc,ht⟩ := transfer redH redG h hπ U D p he hd rfl hn
  refine ⟨c,hc,fun z g => ?_⟩
  induction z using (u.heightFiltration X).induction with
  | zero => simp only [map_zero,Subalgebra.coe_zero,AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply,Pi.zero_apply,mul_zero]
  | add x y hx hy =>
    rw [map_add,map_add,map_add,Subalgebra.coe_add,Subalgebra.coe_add,
      AddMonoidAlgebra.coeff_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,
      Finsupp.add_apply,Pi.add_apply,Pi.add_apply,mul_add,hx,hy]
  | hom m x =>
    by_cases hm : u.height j.val = m
    · subst m
      rw [p.grMap_term]
      exact ht x g
    have hz := (U.height _ _).mpr (show _ ∈ (u.heightFiltration X).grade m from ⟨x,rfl⟩)
    have heq := (D.height _ _).mpr (p.grMap_grade (m := m) ⟨x,rfl⟩)
    rw [hz j hm,heq i (hd ▸ hm),Pi.zero_apply,Pi.zero_apply,mul_zero]

include hi

theorem supported (z : u.GrW X) : Supported u e (D.equiv (p.grMap z)) := by
  intro i hn
  induction z using (u.heightFiltration X).induction with
  | zero => rw [map_zero,map_zero]; rfl
  | add x y hx hy =>
    rw [map_add,map_add,Subalgebra.coe_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,
      hx,hy,add_zero]
  | hom m x =>
    rw [p.grMap_term]
    funext g
    change coeffAt D m i g (rowMap p m x) = 0
    by_contra hne
    obtain ⟨he,hw⟩ := coeffAt_ne D m i g (rowMap p m x) hne
    exact hn (top (f := π.toLinearMap) (over_points hπ) redH redG hi h d u
      x.property g⁻¹ he.ge hw).2.2


end
end PhaseTwo.HeightImage
