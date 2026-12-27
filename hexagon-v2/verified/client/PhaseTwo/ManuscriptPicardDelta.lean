import PhaseTwo.ManuscriptPicardMovement
import PhaseTwo.ManuscriptGorensteinRoots

/-!
# The weight of the determinant is the restriction of the Weyl vector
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

theorem sum_origin (redY : Y.Reductive) (hn : F.Implements n w.toLinearMap)
    (hi : n^2 = 1) (ho : OpenAt F n) (d : F.Data) :
    (∑ b ∈ moved d w, -w b) = ∑ b ∈ moved d w, b := by
  have hw := (open_label redY d hi hn (open_cell_self ho)).1.involutive
  have ha (b : F.P) (hb : b ∈ moved d w) : -w b ∈ moved d w := by
    apply Finset.mem_filter.mpr
    refine ⟨backward redY hn hi ho ⟨b,hb⟩,?_⟩
    rw [map_neg,hw,ne_eq,neg_inj]
    exact (Finset.mem_filter.mp hb).2.symm
  have hb (b : F.P) (_ : b ∈ moved d w) : -w (-w b) = b := by
    rw [map_neg,neg_neg,hw]
  exact Finset.sum_bij' (fun b _ => -w b) (fun b _ => -w b) ha ha hb hb (fun _ _ => rfl)

theorem delta (redY : Y.Reductive) (hn : F.Implements n w.toLinearMap)
    (hi : n^2 = 1) (ho : OpenAt F n) {ρ : F.P} (hρ : (2 : ℤ) • ρ = ∑ b ∈ d.roots, b) :
    (∑ b ∈ moved d w, b) = ρ - w ρ := by
  have he : (∑ b ∈ moved d w, (b - w b)) = ∑ b ∈ d.roots, (b - w b) := by
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun b hb hb' => ?_)
    have he' : w b = b := not_ne_iff.mp (fun h => hb' (Finset.mem_filter.mpr ⟨hb,h⟩))
    rw [he',sub_self]
  conv_lhs at he => simp only [sub_eq_add_neg,Finset.sum_add_distrib,sum_origin redY hn hi ho d]
  conv_rhs at he => rw [Finset.sum_sub_distrib,← map_sum,← hρ,map_smul]
  funext i
  have hh := congrFun he i
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hh ⊢
  omega

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra K B] in
theorem product {ι : Type} (S : Finset ι) (a : ι → F.P) (t : Fin F.rank → Bˣ) :
    (∏ i ∈ S, (ringCharacter (a i) t : B)) = (ringCharacter (∑ i ∈ S, a i) t : B) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,ringCharacter_add,Units.val_mul,ih]

end Toral
end PhaseTwo.ManuscriptPicard
