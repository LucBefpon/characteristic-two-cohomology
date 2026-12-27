import PhaseTwo.ManuscriptOrdinaryProjection
import PhaseTwo.RepMovedFace
import PhaseTwo.RepOrbitProjection
import PhaseTwo.RepOpenLabel

/-!
# Ordinary highest weights at an open representative, Proposition 10.1

Identify the full right-invariant ring with the untwist in Theorem C.
Its highest lines are given by the integral anti-invariant lattice.
The zero projection selects exactly the image of the integral difference.
-/
namespace PhaseTwo.ManuscriptOrdinary
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.AffineGroup.AlgebraAction
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open _root_.PhaseTwo.Rep _root_.PhaseTwo.DefectGood _root_.PhaseTwo.Orbit
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K} {i : F.P}

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem highest_iff {B C : Type} [AddCommGroup B] [Module K B] [AddCommGroup C] [Module K C]
    {X : Symbol.Action K (G.Point K) B} {Y : Symbol.Action K (G.Point K) C}
    (f : B →ₗ[K] C) (hf : Function.Injective f) (h : ∀ g b, f (X g b) = Y g (f b)) (b : B) :
    d.weights.Highest Y i (f b) ↔ d.weights.Highest X i b := by
  simp only [Symbol.Weights.Highest,Symbol.Weights.mem_eig,← h,← map_smul,hf.eq_iff]

/-- Ambient left highest vectors with values in the given subalgebra. -/
def HasLine (d : F.Data) (S : Subalgebra K A) (i : F.P) : Prop :=
  ∃ a ∈ S, a ≠ 0 ∧ d.weights.Highest G.regularL i a

abbrev allRights (red : G.Reductive) (x : Null G) :=
  G.rightInvariants ((groupAction red x).stabilizer (groupPoint red x))

theorem reduced_lines (red : G.Reductive) (x : Null G)
    (hn : F.Implements (expPoint red x).val w.toLinearMap)
    (ho : OpenAt F (expPoint red x).val) (d : F.Data) (i : F.P) :
    HasLine d (allRights red x) i ↔ d.Dominant i ∧ w i = -i := by
  obtain ⟨J,⟨hj,hL,hG⟩,_⟩ := paired_face.{0} red d x
  have eq := CReview.anti_eq_faceLattice hj hL (IsConj.refl _) ho hn
  have hm : i ∈ face d J ↔ d.Dominant i ∧ w i = -i := by
    rw [mem_face_iff_faceLattice_dominant,← eq,mem_antiFixed,and_comm]
  rw [← hm]
  obtain ⟨u⟩ := hG.upper
  let Y := groupAction red x
  let y := groupPoint red x
  let U := firstUntwist Y red.smooth
  have hb := (group_model red x).bounds red.smooth (group_full red x (cone_full red x))
  let e := hb.rootEquiv red.smooth
  let f := (allRights red x).val.toLinearMap.comp e.toLinearMap
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  have he (g : G.Point K) (b : Untwist K Y.firstInvariants) :
      f (U.rep.onPoints g b) = G.regularL g (f b) := by
    rw [U.act_rep]
    exact Y.orbitRoot_act y (AlgHom.id K Y.firstInvariants) red.smooth
      (firstAction Y red.smooth) (first_factors Y red.smooth) (first_equivariant Y red.smooth) g b
  have test := highest_iff (d := d) (i := i) f hf he
  constructor
  · rintro ⟨a,ha,hne,hh⟩
    obtain ⟨b,hb'⟩ := e.surjective ⟨a,ha⟩
    have ef : f b = a := congrArg Subtype.val hb'
    rw [← ef,test] at hh
    refine highest_in_face u ⟨b,fun g hg => (U.act_rep g b).symm.trans (hh.2 g hg)⟩ hh.1 ?_
    change b ≠ 0
    exact fun hz => hne (ef.symm.trans (by rw [hz,map_zero]))
  intro hi
  let j : face d J := ⟨i,hi⟩
  refine ⟨f (faceLine u j),(e _).property,?_,(test _).mpr (faceLine_highest u j)⟩
  exact (map_ne_zero_iff _ hf).mpr (faceLine_ne u j)

theorem right_fixed (red : G.Reductive) (x : Null G) (a : A) :
    a ∈ allRights red x ↔ RightFixed (expPoint red x).val a := by
  rw [allRights,(group_model red x).stabilizer,atE,involution_invariant]

theorem ordinary_lines_open (red : G.Reductive) (x : Null G)
    (hn : F.Implements (expPoint red x).val w.toLinearMap)
    (ho : OpenAt F (expPoint red x).val) (d : F.Data) (i : F.P) :
    HasLine d (orbit_normal red x) i ↔ d.Dominant i ∧ ∃ b, i = b - w b := by
  let n := (expPoint red x).val
  have hi : n^2 = 1 := (expPoint red x).property
  have sep := G.separating_of_smooth red.smooth
  constructor
  · rintro ⟨a,ha,hne,hh⟩
    obtain ⟨hd,hiw⟩ := (reduced_lines red x hn ho d i).mp ⟨a,ha.1,hne,hh⟩
    have hv := open_counit red hi ho ((right_fixed red x a).mp ha.1) hh hne
    refine ⟨hd,(toral_test red d hn hi i hiw).mp ?_⟩
    intro v
    have hz : Cartier.field G v.val a = 0 := by
      apply ha.2
      rw [model_differential red.smooth (group_model red x),atE,involution_kernel]
      exact v.property.2
    have he := left_field sep hh v.property.1
    rw [hz,map_zero,F.T.dChar_neg v.property.1] at he
    exact neg_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_right hv)
  rintro ⟨hd,b,rfl⟩
  have hw : Function.Involutive w := by
    intro z
    have h := w.symm_apply_apply z
    rw [action_involutive hn (inv_eq_of_mul_eq_one_right (by rwa [← sq]))] at h
    exact h
  have hm := (mem_antiFixed w _).mp (sub_apply_mem_antiFixed w hw b)
  obtain ⟨a,ha,hne,hh⟩ := (reduced_lines red x hn ho d _).mpr ⟨hd,hm⟩
  have hv := open_counit red hi ho ((right_fixed red x a).mp ha) hh hne
  have hz := (toral_test red d hn hi _ hm).mpr ⟨b,rfl⟩
  let D := toralDiagonal sep d n
  let Q := open_projection red d x hn (open_label red d hi hn (open_cell_self ho)).2.1
  refine ⟨D.proj 0 a,Q.maps a ha,?_,highest_proj sep hh D 0⟩
  intro h₀
  exact hv ((project_counit sep hh D hz).symm.trans (by rw [h₀,map_zero]))

end
end PhaseTwo.ManuscriptOrdinary
