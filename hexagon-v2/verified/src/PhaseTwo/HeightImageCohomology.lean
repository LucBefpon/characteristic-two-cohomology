import PhaseTwo.HeightImageTate
import PhaseTwo.Splitting

/-! # Transport of top-line nonvanishing by the splitting and bar comparison -/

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

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K B]
    {u : P.Data} {j : u.Λ}

theorem of_rational_iso (redG : G.Reductive) {C D : Type} [CommRing C] [Algebra K C]
    [CommRing D] [Algebra K D] {Z : G.AlgebraAction C} {ρ : C →ₐ[K] D}
    {φ : R ≃ₐ[K] C} (hφ : RationalIso X Z φ) (h : NonzeroAt X j π)
    (hρ : ∀ x, ρ (φ x) = 0 → π x = 0) : NonzeroAt Z j ρ := by
  obtain ⟨x,hw,hn⟩ := h
  have hv : ∀ g : G.Point K, ∀ r, Z.rep.onPoints g (φ r) =
      φ (X.rep.onPoints ((Hom.id G).point g) r) := by
    intro g r
    rw [AlgebraAction.act_rep,AlgebraAction.act_rep]
    exact hφ.act g r
  have hl := image_le (f := φ.toLinearMap) hv redG redG (fun b => ⟨b,rfl⟩)
    (id_matches P) u u (u.height j.val)
  exact ⟨⟨_,hl ⟨x.val,x.property,rfl⟩⟩,
    HeightLevi.weight (f := φ.toLinearMap) hv (id_matches P) u u hw,
    fun hz => hn (hρ x.val hz)⟩

variable [Algebra.FiniteType K A] {d : F.Data} (redH : H.Reductive) (redG : G.Reductive)
    (hι : IsLevi ι) (h : Matches ι e) (i : d.Λ) (j : u.Λ) (he : e i.val = j.val)

include redH redG hι h he

theorem ext_nonzero : NonzeroAt (G.extUntwist redG.smooth) j (Untwist.extend ι.pullExt) := by
  have hs : RationalIso (G.tateUntwist redG.smooth) (G.extUntwist redG.smooth)
      (Untwist.equiv (splitting redG).symm) :=
    (splitting_spec redG).equivariant.symm.untwist redG.smooth _ _
  apply of_rational_iso redG hs (tate_nonzero redH redG h i j he)
  intro x hx
  have hz : ι.pullExt ((splitting redG).symm x.val) = 0 :=
    (Untwist.of K H.FirstExt).injective (hx.trans (map_zero _).symm)
  have hc := CharTwo.AstraSprint.Levi.splitting_levi redH redG ι hι
    (splitting_spec redH) (splitting_spec redG) ((splitting redG).symm x.val)
  rw [AlgEquiv.apply_symm_apply,hz,map_zero] at hc
  exact (congrArg (Untwist.of K H.T) hc).trans (map_zero _)

theorem bar_nonzero : NonzeroAt (G.cupUntwist redG.smooth) j (Untwist.extend ι.pullH) := by
  apply of_rational_iso redG (G.untwistBar redG.smooth) (ext_nonzero redH redG hι h i j he)
  intro x hx
  have hz : ι.pullH (G.barExt.symm x.val) = 0 :=
    (Untwist.of K H.H).injective (hx.trans (map_zero _).symm)
  have hc := ι.pullExt_barExt (G.barExt.symm x.val)
  rw [AlgEquiv.apply_symm_apply,hz,map_zero] at hc
  exact (congrArg (Untwist.of K H.FirstExt) hc).trans (map_zero _)


end
end PhaseTwo.HeightImage
