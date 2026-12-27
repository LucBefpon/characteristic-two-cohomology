import PhaseTwo.RepPosition
import PhaseTwo.RepLifts

/-!
# Every involution is a dense representative of a reductive Levi

The first theorem retains the ambient flag, the Weyl action and the
dominant cocharacter defining the Levi. The second forgets those choices.
The Levi map is a closed immersion whose point image is the identity
component of a torus centralizer, in the sense used for Levi restriction.
-/

noncomputable section
namespace PhaseTwo.Rep

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.Rigidity

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

open CharTwo.AstraSprint.Levi

variable {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
  {L : AffineGroup K B} {FL : L.Flag} {dL : FL.Data}

omit [Algebra.FiniteType K A] in
theorem RootPosition.implements {ι : L.Hom G} {e : FL.P ≃ₗ[ℤ] F.P}
    {w : F.P ≃ₗ[ℤ] F.P} (h : RootPosition d ι dL e w)
    (redL : L.Reductive) (r : dL.CascadeParameters) :
    F.Implements (ι.point r.n) w.toLinearMap := by
  have he : e.symm.trans (dL.w₀.trans e) = w := by
    apply LinearEquiv.ext
    intro i
    change e (dL.w₀ (e.symm i)) = w i
    rw [h.longest,e.apply_symm_apply]
  have hr := h.matches.push (cascade_implements redL r)
  rwa [he] at hr

theorem group_representative_at (red : G.Reductive) (d : F.Data)
    (y : G.Point K) (hy : y ^ 2 = 1) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra K B) (_ : Algebra.FiniteType K B)
      (L : AffineGroup K B), L.Reductive ∧ ∃ ι : L.Hom G, IsLevi ι ∧
      ∃ (FL : L.Flag) (dL : FL.Data) (r : dL.CascadeParameters)
        (e : FL.P ≃ₗ[ℤ] F.P) (w : F.P ≃ₗ[ℤ] F.P),
        IsConj y (ι.point r.n) ∧ RootPosition d ι dL e w ∧
        F.Implements (ι.point r.n) w.toLinearMap ∧
        (∀ a ∈ d.roots, w a ∈ d.roots ∨ w a = -a) ∧
        ∃ μ : F.Y, DominantCochar d μ ∧ Preserves w μ ∧ OppositeOn d μ w := by
  have hy' : y⁻¹ = y := inv_eq_of_mul_eq_one_right (by rwa [← sq])
  obtain ⟨n,hc,w,hn,μ,hd,hw,ho⟩ := standard_position red d y hy'
  obtain ⟨s,π,hs,hπ⟩ := pairing_quotient μ
  let T := subtorus F.T hs
  let H := T.central ⊤
  let L := Hull.scheme H
  let ι := Hull.incl H
  have redL : L.Reductive := central_reductive red d hs
  have hm : n ∈ H := normalizer_subcentral red hd hs hπ hn hw
  obtain ⟨J,b,e,hpos,himp⟩ := central_position red d hs hπ hn hw ho hm
  obtain ⟨r⟩ := b.cascadeParameters_exist redL
  let m := Hull.member H hm
  have hi : m⁻¹ = m := by
    apply Hull.point_inj H
    rw [map_inv,Hull.incl_member,conjugate_inv hy' hc]
  have hconj : IsConj n (ι.point r.n) := by
    have hm' : IsConj m r.n :=
      conjugate_cascade redL r himp hi (fun a ha =>
        hpos.negative a ((b.mem_signedRoots _).mpr (.inl ha)))
    obtain ⟨g,hg⟩ := isConj_iff.mp hm'
    refine isConj_iff.mpr ⟨ι.point g,?_⟩
    have he := congrArg ι.point hg
    rw [map_mul,map_mul,map_inv,Hull.incl_member] at he
    exact he
  obtain ⟨rank,_⟩ := root_structure K G red F d
  exact ⟨Hull.Coord H,inferInstance,inferInstance,inferInstance,L,redL,ι,central_isLevi T,
    J,b,r,e,w,hc.trans hconj,hpos,hpos.implements redL r,
    standard_signs rank.support hd hn hw ho,μ,hd,hw,ho⟩

theorem group_representative (red : G.Reductive) (y : G.Point K) (hy : y ^ 2 = 1) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra K B) (_ : Algebra.FiniteType K B)
      (L : AffineGroup K B), L.Reductive ∧ ∃ ι : L.Hom G, IsLevi ι ∧
      ∃ (FL : L.Flag) (dL : FL.Data) (r : dL.CascadeParameters), IsConj y (ι.point r.n) := by
  obtain ⟨_,⟨p⟩⟩ := G.scheme_pair_exists red
  obtain ⟨d⟩ := p.has_data red
  obtain ⟨B,hB,aB,fB,L,redL,ι,hι,FL,dL,r,_,_,hc,_⟩ := group_representative_at red d y hy
  exact ⟨B,hB,aB,fB,L,redL,ι,hι,FL,dL,r,hc⟩

end PhaseTwo.Rep
