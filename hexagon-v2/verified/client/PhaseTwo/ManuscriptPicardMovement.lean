import PhaseTwo.ManuscriptPicardRadial
import PhaseTwo.RepOpenLabel

/-!
# Detecting positive-root summands in the orbit differential
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.FaceData CharTwo.Lattice
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.ManuscriptStabilizer
open _root_.PhaseTwo.DerivedCover _root_.PhaseTwo.ManuscriptOrbit.Translation
open scoped Classical TensorProduct
open Algebra.TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000

variable {K A B C R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {Y : AffineGroup K A} {D : AffineGroup K B} {G : AffineGroup K C}
    {z : Y.Point B} {π : Y.Hom G}
    {F : Y.Flag} {w : F.P ≃ₗ[ℤ] F.P} {n : Y.Point K} {d : F.Data}

open CharTwo.AffineGroup.OrbitRank CharTwo.AffineGroup.Cartier Module
open _root_.PhaseTwo.OrbitFieldGradedLocal

namespace Toral
open _root_.PhaseTwo.ManuscriptPicard.Label
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K C]
    {redY : Y.Reductive} {y : Null Y} {red : G.Reductive} {x : Null G}

def moved (d : F.Data) (w : F.P ≃ₗ[ℤ] F.P) := d.roots.filter fun b => w b ≠ b

abbrev Positive (d : F.Data) (w : F.P ≃ₗ[ℤ] F.P) := ↥(moved d w)

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem count (hd : d.Signed) : Fintype.card (Positive d w) = p_w d w := by
  have hc := Finset.card_filter_add_card_filter_not (s := d.roots) (p := fun b => w b = b)
  rw [p_w_eq_N_sub_fixed_pos hd]
  change Fintype.card ↥(d.roots.filter fun b => w b ≠ b) =
    d.roots.card - (d.roots.filter fun b => w b = b).card
  rw [Fintype.card_coe,← hc,Nat.add_sub_cancel_left]

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem positive (b : Positive d w) : b.val ∈ d.roots := (Finset.mem_filter.mp b.property).1

def plus (q : d.RootGroups) (b : Positive d w) :=
  (q.root b.val (positive b)).plus.vector

omit [Algebra.FiniteType K A] in
theorem plus_weight (q : d.RootGroups) (b : Positive d w) : F.T.Weight b.val (plus q b) :=
  (q.root b.val (positive b)).plus.vector_weight

theorem backward (redY : Y.Reductive) (hn : F.Implements n w.toLinearMap)
    (hi : n^2 = 1) (ho : OpenAt F n) (b : Positive d w) :
    -w b.val ∈ d.roots :=
  ((open_label redY d hi hn (open_cell_self ho)).2.2 b.val (positive b)).resolve_left
    (Finset.mem_filter.mp b.property).2

variable {q : d.RootGroups}

theorem detect_positive (redY : Y.Reductive) (hn : F.Implements n w.toLinearMap)
    (hi : n^2 = 1) (ho : OpenAt F n) (hq : q.RootSpaces) (c : Positive d w → K)
    (h : ∀ b : F.P, b ≠ 0 →
      d.weightProj b ((∑ i, c i • plus q i) + localAd n (∑ i, c i • plus q i)) = 0)
    (i : Positive d w) : c i = 0 := by
  have h₀ := h i.val ((d.positive _).mp (positive i)).1
  have hn' (b : Positive d w) : i.val ≠ w b.val := by
    intro he
    have hp := positive i
    rw [he] at hp
    exact hq.support.signed.asymmetric hp (backward redY hn hi ho b)
  have hh (b : Positive d w) : d.weightProj i.val (localAd n (plus q b)) = 0 :=
    d.weightProj_other (hn' b) (hn.adjoint (plus_weight q b))
  simp only [map_add,map_sum,map_smul,hh,smul_zero,Finset.sum_const_zero,add_zero] at h₀
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _),d.weightProj_same (plus_weight q i)] at h₀
  · exact (smul_eq_zero.mp h₀).resolve_right (hq.plus_nonzero (positive i))
  intro b _ hb
  rw [d.weightProj_other (Subtype.val_injective.ne hb.symm) (plus_weight q b),smul_zero]

end Toral
end PhaseTwo.ManuscriptPicard
