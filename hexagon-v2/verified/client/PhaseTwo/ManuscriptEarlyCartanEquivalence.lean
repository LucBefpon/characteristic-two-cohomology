import PhaseTwo.ManuscriptEarlyCartanHeight

/-! # Surjectivity and filtered transfer for the whole domain in Proposition 7.1 -/

namespace PhaseTwo.Manuscript.Cartan
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.FaceData CharTwo.AstraSprint CharTwo.AstraSprint.FaceRegular
open CharTwo.Vertex CharTwo.ExtensionA204.OrbitAndOrdinary PhaseTwo.Manuscript.Hull
open CharTwo.Extension.FaceCartan (cartanFaceFamily cartanFace)
open AddMonoidAlgebra
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 720000

variable {K A B : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {J : Finset F.P} {L : AddSubgroup F.P} {X : G.AlgebraAction B}
    {a b : F.P} {m n : ℤ} {x y : B}

namespace UpperIso
variable (e : UpperIso d J L X) [CharP K 2] [Algebra.FiniteType K A] (red : G.Reductive)

/-- An individual lattice-cut section comes from a single elementary row
with the normalized highest vector prescribed by the monoid algebra. -/
theorem hull_section (I : GoodFiltrationSub d X.rep ⊤) (i : face d J)
    (hi : i.val ∈ L) (f : d.nabla i.val) :
    ∃ z, (e.hull red z).val = (cartanFaceFamily d J).incl i f := by
  let j : Cut d J L := ⟨i.val,i.property,hi⟩
  obtain ⟨x,_,hx⟩ := good_full red I (d.height i.val) ⟨i.val,rfl⟩ (e.vector j)
    Submodule.mem_top (e.vector_highest red j) f
  let y : d.W X.rep (d.height i.val) := ⟨x,hx.1⟩
  refine ⟨(d.heightFiltration X).term _ y,?_⟩
  rw [hull_term]
  apply Subtype.ext
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro a
  change (e.top red _ y).val.val.coeff a = (single i f.val).coeff a
  rw [e.top_coeff,coeff_single]
  by_cases ha : a = i
  · subst a
    rw [ite_eq_left rfl,Finsupp.single_eq_same]
    funext g
    change e.scalar i (value d X.rep i.val g x) = _
    rw [hx.2 ⟨i.val,rfl⟩ g,ite_eq_left rfl,map_smul,e.scalar_vector i hi,smul_eq_mul,mul_one]
  rw [Finsupp.single_eq_of_ne ha]
  split
  · next hh =>
    funext g
    change e.scalar a (value d X.rep a.val g x) = 0
    rw [hx.2 ⟨a.val,hh⟩ g,ite_eq_right (show a.val ≠ i.val from fun h => ha (Subtype.ext h)),
      map_zero]
  rfl

theorem hull_surjective (I : GoodFiltrationSub d X.rep ⊤) :
    Function.Surjective (e.hull red) := by
  let E := cartanFaceFamily d J
  let p := LatticeCut.retract E L
  have h (y : E.sums) : ∃ z, e.hull red z = p y := by
    induction y using E.induction with
    | zero => exact ⟨0,by rw [map_zero,map_zero]⟩
    | add y w hy hw =>
      obtain ⟨u,hu⟩ := hy
      obtain ⟨v,hv⟩ := hw
      exact ⟨u+v,by rw [map_add,hu,hv,map_add]⟩
    | hom i f =>
      by_cases hi : i.val ∈ L
      · obtain ⟨z,hz⟩ := e.hull_section red I i hi f
        refine ⟨z,Subtype.ext ?_⟩
        change _ = LatticeCut.project E L (E.incl i f)
        rw [LatticeCut.project_incl,ite_eq_left hi]
        exact hz
      refine ⟨0,Subtype.ext ?_⟩
      change _ = LatticeCut.project E L (E.incl i f)
      rw [LatticeCut.project_incl,ite_eq_right hi,map_zero]
      rfl
  intro y
  obtain ⟨z,hz⟩ := h y.val
  exact ⟨z,hz.trans (Subtype.ext y.property)⟩

def equivalence (I : GoodFiltrationSub d X.rep ⊤) : d.GrW X ≃ₐ[K] sections d J L :=
  AlgEquiv.ofBijective (e.hull red) ⟨e.hull_injective red,e.hull_surjective red I⟩

theorem hull_symm (I : GoodFiltrationSub d X.rep ⊤) (z : sections d J L) :
    e.hull red ((e.equivalence red I).symm z) = z :=
  (e.equivalence red I).apply_symm_apply _

def height (I : GoodFiltrationSub d X.rep ⊤) :
    Transfer.Height K (d.heightFiltration X) (FaceRegular.heightPart d J L) where
  equiv := (e.equivalence red I).symm
  bottom := negative red d X.rep (by decide)
  grade m z := by
    have h := e.hull_grade red m ((e.equivalence red I).symm z)
    rw [e.hull_symm] at h
    exact h

include e red in
theorem proposition7_1_ring (I : GoodFiltrationSub d X.rep ⊤)
    (hJ : OppositionStable d J) (hL : LatticeCut.finiteIndex (face d J) L)
    (hδ : deltaFace d J ∈ L) : RingProperties K B (D_J d J) :=
  (FaceRegular.filtered_properties d J L red hJ hL hδ (e.height red I)).1

end UpperIso

end
end PhaseTwo.Manuscript.Cartan
