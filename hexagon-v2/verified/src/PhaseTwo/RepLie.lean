import PhaseTwo.RepGroup
import AstraSprint.Lines

/-!
# Every restricted-nullcone point comes from a Levi cascade

The canonical integration sends the tangent of the cascade to the
corrected representative, conjugate to the normalizer representative.
Use functoriality of integration for Levi inclusions and its injectivity
on points to transfer the group result to the Lie algebra.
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

open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open CharTwo.Extension.RootWeights CharTwo.Extension.FixedVectorOrbit
open CharTwo.Extension.FixedVector CharTwo.Extension.Splitting
open CharTwo.Extension.Integration

theorem exp_cascade_conjugate (red : G.Reductive) (r : d.CascadeParameters)
    (hx : G.rsq r.X = 0) : IsConj r.n (expPoint red ⟨r.X,hx⟩).val := by
  let := red.domain
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  obtain ⟨p,hs,he⟩ := r.extend red
  have hex := hs.lattice rank.central
  have hp := hs.support.signed.positive
  have hw := (hs.longestRepresentative rank.central).involutive
  have himp := hs.longest rank.central
  let fr := buildNCompatFrame p hs hd rank himp
  obtain ⟨g,hg,_⟩ := exists_z_conjugation fr red hs hd rank hex hp hw
  have h := expPoint_X_eq_yStar fr red r hs he hd rank hex hp hw himp (hs.conjugates rank.central)
  obtain ⟨hn,_,hX⟩ := r.realizes he
  have ht : velocity (p.curve (hs.support.strong p)) = (⟨r.X,hx⟩ : Null G) :=
    Subtype.ext (hX _)
  refine isConj_iff.mpr ⟨g,?_⟩
  rw [← hn,hg,← ht]
  exact h.symm

variable {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
  {L : AffineGroup K B} {FL : L.Flag} {dL : FL.Data}

omit [IsAlgClosed K] in
def lieImage (ι : L.Hom G) (x : Null L) : Null G :=
  ⟨ι.tangent x.val,(ι.tangent_sq x.val).symm.trans (by
    change ι.tangent (L.rsq x.val) = 0
    rw [x.property,map_zero])⟩

theorem lie_from_group (red : G.Reductive) (redL : L.Reductive) (ι : L.Hom G)
    (hι : IsLevi ι) (r : dL.CascadeParameters) (x : Null G)
    (hc : IsConj (expPoint red x).val (ι.point r.n)) :
    ∃ g : G.Point K, x.val = localAd g (ι.tangent r.X) := by
  obtain ⟨_,hx,_⟩ := r.manuscript redL
  let X : Null L := ⟨r.X,hx⟩
  have ht : IsConj (ι.point r.n) (expPoint red (lieImage ι X)).val := by
    have h : (expPoint red (lieImage ι X)).val = ι.point (expPoint redL X).val :=
      expPoint_levi redL red ι hι X
    rw [h]
    obtain ⟨k,hk⟩ := isConj_iff.mp (exp_cascade_conjugate redL r hx)
    refine isConj_iff.mpr ⟨ι.point k,?_⟩
    rw [← map_inv,← map_mul,← map_mul,hk]
  obtain ⟨g,hg⟩ := isConj_iff.mp (hc.trans ht).symm
  have he : x = tr (lieImage ι X) g := by
    apply (expEquiv red).injective
    exact Subtype.ext (hg.symm.trans (expPoint_equivariant red g (lieImage ι X)).symm)
  exact ⟨g,congrArg Subtype.val he⟩

theorem lie_representative_at (red : G.Reductive) (d : F.Data) (x : Null G) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra K B) (_ : Algebra.FiniteType K B)
      (L : AffineGroup K B), L.Reductive ∧ ∃ ι : L.Hom G, IsLevi ι ∧
      ∃ (FL : L.Flag) (dL : FL.Data) (r : dL.CascadeParameters)
        (e : FL.P ≃ₗ[ℤ] F.P) (w : F.P ≃ₗ[ℤ] F.P),
        (∃ g : G.Point K, x.val = localAd g (ι.tangent r.X)) ∧
        IsConj (expPoint red x).val (ι.point r.n) ∧ RootPosition d ι dL e w ∧
        F.Implements (ι.point r.n) w.toLinearMap ∧
        (∀ a ∈ d.roots, w a ∈ d.roots ∨ w a = -a) ∧
        ∃ μ : F.Y, DominantCochar d μ ∧ Preserves w μ ∧ OppositeOn d μ w := by
  obtain ⟨B,hB,aB,fB,L,redL,ι,hι,FL,dL,r,e,w,hc,h⟩ :=
    group_representative_at red d (expPoint red x).val (expPoint red x).property
  exact ⟨B,hB,aB,fB,L,redL,ι,hι,FL,dL,r,e,w,lie_from_group red redL ι hι r x hc,hc,h⟩

theorem lie_representative (red : G.Reductive) (x : Null G) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra K B) (_ : Algebra.FiniteType K B)
      (L : AffineGroup K B), L.Reductive ∧ ∃ ι : L.Hom G, IsLevi ι ∧
      ∃ (FL : L.Flag) (dL : FL.Data) (r : dL.CascadeParameters) (g : G.Point K),
        x.val = localAd g (ι.tangent r.X) := by
  obtain ⟨B,hB,aB,fB,L,redL,ι,hι,FL,dL,r,hc⟩ :=
    group_representative red (expPoint red x).val (expPoint red x).property
  exact ⟨B,hB,aB,fB,L,redL,ι,hι,FL,dL,r,lie_from_group red redL ι hι r x hc⟩

end PhaseTwo.Rep
