import PhaseTwo.HeightImageRows
import PhaseTwo.HeightImageSections

/-! # Exact image of graded restriction in the Cartan algebra -/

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

variable (hs : Standard ι e d u)
    (hn : ∀ i : d.Λ, Retained d u e i.val → ∀ j : u.Λ, e i.val = j.val → NonzeroAt X j π)

include hs hn hπ redH redG hi U

/-- Each retained section can be lifted with no other Cartan coefficients
in the target. The lift in the source can itself be supported on a single label. -/
theorem single_lift (i : d.Λ) (hr : Retained d u e i.val) (f : d.nabla i.val) :
    ∃ (j : u.Λ) (v : u.nabla j.val), e i.val = j.val ∧
      D.equiv (p.grMap (U.equiv.symm (u.cartanFamily.incl j v))) = d.cartanFamily.incl i f := by
  classical
  obtain ⟨j,he,hh⟩ := hs.label redH redG hi i hr
  obtain ⟨c,hc,ht⟩ := diagonal redH redG hs.torus hπ U D p he hh (hn i hr j he)
  obtain ⟨v,hv⟩ := hs.sections redH redG he (c⁻¹ • f)
  let z := U.equiv.symm (u.cartanFamily.incl j v)
  have hz : U.equiv z = u.cartanFamily.incl j v := U.equiv.apply_symm_apply _
  refine ⟨j,v,he,?_⟩
  apply d.cartan_ext
  intro k
  rw [d.cartanFamily.incl_val i f,AddMonoidAlgebra.coeff_single]
  by_cases hk : k = i
  · subst k
    rw [Finsupp.single_eq_same]
    funext g
    rw [ht z,hz,u.cartanFamily.incl_val j v,AddMonoidAlgebra.coeff_single,Finsupp.single_eq_same,hv]
    exact mul_inv_cancel_left₀ hc (f.val g)
  rw [Finsupp.single_eq_of_ne hk]
  by_cases hkr : Retained d u e k.val
  · obtain ⟨l,hl,hlh⟩ := hs.label redH redG hi k hkr
    have hlj : l ≠ j := fun heq => hk (Subtype.ext (e.injective
      (hl.trans ((congrArg Subtype.val heq).trans he.symm))))
    obtain ⟨_,_,hlt⟩ := diagonal redH redG hs.torus hπ U D p hl hlh (hn k hkr l hl)
    funext g
    rw [hlt z,hz,u.cartanFamily.incl_val j v,AddMonoidAlgebra.coeff_single,Finsupp.single_eq_of_ne hlj,
      Pi.zero_apply,mul_zero,Pi.zero_apply]
  exact supported redH redG hi hs.torus hπ D p z k hkr

/-- For any choice of height comparisons, exactly the sections with
labels supported on the retained components occur. -/
theorem exact_image (a : d.Cartan) :
    a ∈ (D.equiv.toAlgHom.comp p.grMap).range ↔ Supported u e a := by
  constructor
  · rintro ⟨z,rfl⟩
    exact supported redH redG hi hs.torus hπ D p z
  intro ha
  rw [← d.cartanFamily.total a]
  apply Subalgebra.sum_mem
  intro i hi'
  have hr : Retained d u e i.val := Classical.byContradiction fun hnr =>
    (Finsupp.mem_support_iff.mp hi') (ha i hnr)
  obtain ⟨j,v,_,hv⟩ := single_lift redH redG hi hπ U D p hs hn i hr (d.cartanFamily.component i a)
  exact ⟨_,hv⟩


end
end PhaseTwo.HeightImage
