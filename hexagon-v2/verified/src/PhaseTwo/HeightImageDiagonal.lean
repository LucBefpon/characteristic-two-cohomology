import PhaseTwo.HeightImageTop

/-! # Diagonal formula on matching Cartan summands of equal height -/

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

def NonzeroAt (X : G.AlgebraAction R) (j : u.Λ) (π : R →ₐ[K] S) : Prop :=
  ∃ x : u.W X.rep (u.height j.val), x.val ∈ u.weight X.rep j.val ∧ π x.val ≠ 0

def rowMap (m : ℤ) : u.W X.rep m →ₗ[K] d.W Y.rep m :=
  (π.toLinearMap.domRestrict (u.W X.rep m)).codRestrict _ fun x => p m _ x.property

omit [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
theorem rowMap_val {m : ℤ} (x : u.W X.rep m) :
    (rowMap p m x).val = π x.val := rfl

include h hπ redH redG

theorem transfer_one {m : ℤ} (he : e i.val = j.val)
    (hd : d.height i.val = m) (hu : u.height j.val = m) (hn : NonzeroAt X j π) :
    ∃ c : K, c ≠ 0 ∧ ∀ x : u.W X.rep m,
      coeffAt D m i 1 (rowMap p m x) = c * coeffAt U m j 1 x := by
  subst hu
  let m := u.height j.val
  obtain ⟨y,hy,hny⟩ := hn
  have hw : (rowMap p m y).val ∈ d.weight Y.rep i.val := by
    apply HeightLevi.weight (f := π.toLinearMap) (over_points hπ) h d u
    rwa [he]
  have h₁ : coeffAt U m j 1 y ≠ 0 := fun hz =>
    hny ((congrArg π (coeffAt_detects redG U rfl hy hz)).trans (map_zero π))
  have h₂ : coeffAt D m i 1 (rowMap p m y) ≠ 0 := fun hz =>
    hny (coeffAt_detects redH D hd hw hz)
  refine ⟨_ / _,div_ne_zero h₂ h₁,fun x => ?_⟩
  let x' : u.W X.rep m := ⟨_,u.proj_W X x.property j.val⟩
  have h₃ : coeffAt U m j 1 x = coeffAt U m j 1 x' := coeffAt_proj U m j x
  have h₄ : coeffAt D m i 1 (rowMap p m x) = coeffAt D m i 1 (rowMap p m x') := by
    rw [coeffAt_proj]
    apply congrArg (coeffAt D m i 1)
    apply Subtype.ext
    change (d.split Y.rep).proj i.val (π x.val) = π ((u.split X.rep).proj j.val x.val)
    exact (projection (f := π.toLinearMap) (over_points hπ) h d u i.val x.val).trans
      (congrArg (fun a => π ((u.split X.rep).proj a x.val)) he)
  have hv := coeffAt_proportional redG U (m := m) rfl (x := x') (y := y)
    ((u.split X.rep).weight_proj _ _) hy
  have heq := congrArg (fun z => coeffAt D m i 1 (rowMap p m z)) hv
  simp only [map_smul,smul_eq_mul] at heq
  rw [h₃,h₄,div_mul_eq_mul_div,eq_div_iff h₁,mul_comm,heq,mul_comm]

theorem transfer {m : ℤ} (he : e i.val = j.val)
    (hd : d.height i.val = m) (hu : u.height j.val = m) (hn : NonzeroAt X j π) :
    ∃ c : K, c ≠ 0 ∧ ∀ (x : u.W X.rep m) (g : H.Point K),
      coeffAt D m i g (rowMap p m x) = c * coeffAt U m j (ι.point g) x := by
  obtain ⟨c,hc,h₁⟩ := transfer_one redH redG h hπ U D p he hd hu hn
  refine ⟨c,hc,fun x g => ?_⟩
  have ht := coeffAt_translate D m i g⁻¹ (rowMap p m x)
  have hs := coeffAt_translate U m j (ι.point g⁻¹) x
  rw [inv_inv] at ht
  rw [map_inv,inv_inv] at hs
  rw [← ht,← hs,← h₁]
  apply congrArg (coeffAt D m i 1)
  exact Subtype.ext ((over_points hπ g⁻¹ x.val).trans
    (congrArg (fun v => π (X.rep.onPoints v x.val)) (map_inv ι.point g)))


end
end PhaseTwo.HeightImage
