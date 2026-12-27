import PhaseTwo.ManuscriptEarlyCartanCenter
import PhaseTwo.ManuscriptEarlyCartanInduced
import CharTwo.SymbolCanonicalDual

/-! # Canonical generator and invariant shift for the domain in Proposition 7.1 -/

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
variable {U : IndexedAlgebra K B ℤ} {ℓ : F.P → ℤ}
    (e : UpperIso d J L X) [CharP K 2] [Algebra.FiniteType K A] (red : G.Reductive)
    (D : Decomposition U) (hU : Canonical.Graded U X) (hp : Placed d X U ℓ)
include e red

theorem height_zero_scalar (hx : x ∈ d.W X.rep 0) : ∃ c : K, x = c • (1 : B) := by
  let z : d.W X.rep 0 := ⟨x,hx⟩
  have hh : FaceRegular.heightPart d J L 0 (e.top red 0 z) := by
    intro i hi
    change (e.top red _ z).val.val.coeff i = _
    rw [e.top_coeff,ite_eq_right hi]
  obtain ⟨c,hc⟩ := FaceRegular.height_connected d J L red _ hh
  let y : d.W X.rep 0 := ⟨1,d.W_one X⟩
  have he : e.top red 0 (z-c • y) = 0 := by
    rw [map_sub,map_smul,← hc,show e.top red 0 y = 1 from e.top_one red,
      Algebra.algebraMap_eq_smul_one,sub_self]
  have hm := (e.top_zero red _).mp he
  rw [negative red d X.rep (show (0:ℤ)-1 < 0 by decide),Submodule.mem_bot] at hm
  exact ⟨c,sub_eq_zero.mp hm⟩

include D hU hp in
theorem degree_zero_scalar (hl : ℓ = d.degree ∨ ℓ = d.height) (x : B)
    (hx : x ∈ U.space 0) : ∃ c : K, x = c • (1 : B) := by
  by_cases hn : x = 0
  · exact ⟨0,by rw [hn,zero_smul]⟩
  obtain ⟨i,hi,hi'⟩ := e.placed_bound red D hU hp hx hn
  let s := d.orderSectionData red
  have hz : i = 0 := by
    rcases hl with rfl | rfl
    · exact s.expansion.degree_eq_zero.mp hi'
    exact s.expansion.height_eq_zero.mp hi'
  have h0 : d.height i.val = 0 := s.expansion.height_eq_zero.mpr hz
  rw [h0] at hi
  exact e.height_zero_scalar red hi

include D hU hp in
/-- The internal degree can be either of the two linear forms in the
printed proposition. The action here is the one on the graded dual
of local cohomology of the given algebra. -/
theorem proposition7_1_canonical (I : GoodFiltrationSub d X.rep ⊤)
    (hJ : OppositionStable d J) (hL : LatticeCut.finiteIndex (face d J) L)
    (hδ : deltaFace d J ∈ L) (hl : ℓ = d.degree ∨ ℓ = d.height) :
    hU.FixedGenerator (D_J d J) (ℓ (deltaFace d J)) := by
  have hc : FaceRegular.gradingChoice d J L (part d J L ℓ) (ℓ (deltaFace d J)) := by
    rcases hl with rfl | rfl
    · exact Or.inr ⟨rfl,rfl⟩
    exact Or.inl ⟨rfl,rfl⟩
  obtain ⟨w,hw⟩ : ∃ w : Canonical.Omega U (D_J d J) (ℓ (deltaFace d J)),
      Canonical.Generates w :=
    FaceRegular.filtered_canonical d J L red hJ hL hδ hc (e.internal red D hU hp hl)
      (e.associated red D hU hp I)
  refine ⟨w,hw,fun g => ?_⟩
  by_cases hn : w = 0
  · rw [hn,map_zero]
  obtain ⟨χ,hχ,hz⟩ := hw.character hn (e.degree_zero_scalar red D hU hp hl) hU
  let s := d.orderSectionData red
  rw [hχ,s.parameters.trivial_character s.big red χ
    (fun t ht => hz t (e.central red ht)),one_smul]

end UpperIso

end
end PhaseTwo.Manuscript.Cartan
