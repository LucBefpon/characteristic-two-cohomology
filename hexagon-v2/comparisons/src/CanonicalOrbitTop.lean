import CanonicalOrbitSplit

/-! # The degree and a homogeneous top input for the relative functional -/

namespace CanonicalOrbit
noncomputable section
open CharTwo CharTwo.Canonical CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.TheoremD
open CharTwo.AstraSprint.Lines (Null)
open CharTwo.AstraSprint.Levi CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open CharTwo.Extension.Splitting CharTwo.ExtensionA204.OrbitAndOrdinary
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.FaceData CharTwo.Extension
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.DefectGood
open _root_.PhaseTwo.ManuscriptOrbit _root_.PhaseTwo.Chart _root_.PhaseTwo.ManuscriptVolume
open _root_.PhaseTwo.OrbitFieldStabilizer
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 190000

variable {K A : Type} [Field K] [IsAlgClosed K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag}
    (red : G.Reductive) (x : Null G)

open CharTwo.ExtensionA204.FaceAndDoubleRees

theorem graded_top (h : StronglyFRegular (lieRing red x)) {j : ℤ} :
    letI := (incl red x).toAlgebra
    ∀ t : S red x →ₗ[lieRing red x] lieRing red x, Perfect t →
      (∀ c z, t (scale red x c z) = (↑(c^j) : K) • twistB red x c (t z)) →
      (∀ i z, z ∈ (ordinaryIndex red x).space i → t z ∈ (baseIndex red x).space (i-j)) ∧
      (∃ a, a ∈ (ordinaryIndex red x).space j ∧ t a = 1) := by
  let := (incl red x).toAlgebra
  let : IsScalarTower K (lieRing red x) (S red x) :=
    IsScalarTower.of_algebraMap_eq fun c => ((incl red x).commutes c).symm
  let := (normal red x).target
  let := CharP.of_ringHom_of_ne_zero (algebraMap K (S red x)) 2 (by decide)
  intro t ht hd
  have hm (i : ℤ) (z : S red x) (hz : z ∈ (ordinaryIndex red x).space i) :
      t z ∈ (baseIndex red x).space (i-j) := by
    rw [base_degree]
    intro c
    have he := hd c z
    rw [hz c,LinearMap.map_smul_of_tower] at he
    apply smul_right_injective (lieRing red x) (c^j).ne_zero
    dsimp only
    rw [← he,smul_smul,← Units.val_mul,← zpow_add,add_sub_cancel]
  refine ⟨hm,?_⟩
  have hs : Squares (lieRing red x) (S red x) := by
    intro a
    have hl := (cone_model red.smooth x.property).bounds red.smooth (cone_full red x)
    obtain ⟨b,hb⟩ := (AlgHom.mem_range _).mp (hl.lower a.val a.property.1)
    exact ⟨b,Subtype.ext hb⟩
  obtain ⟨a,ha⟩ := perfect_top (incl_inj red x) hs h ht
  let L := ordinaryGrading red x
  let T := PhaseTwo.ManuscriptVolume.grading red x
  have hh : t (L.proj j a) = T.proj 0 (t a) := by
    obtain ⟨I,hI⟩ := L.decompose a
    rw [← hI,map_sum,map_sum,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [L.on_pure (L.homogeneous i a),T.on_pure (hm i _ (L.homogeneous i a))]
    split
    · rw [ite_eq_left (by omega)]
    rw [map_zero,ite_eq_right (by omega)]
  exact ⟨_,L.homogeneous j a,hh.trans (by rw [ha,T.fixed (baseIndex red x).one])⟩

#print axioms CanonicalOrbit.graded_top

end
end CanonicalOrbit
