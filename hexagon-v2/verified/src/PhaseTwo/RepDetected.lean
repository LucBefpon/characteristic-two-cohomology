import PhaseTwo.RepDifferences
import PhaseTwo.RepPairing

/-!
# Torus detection and the open paired representatives

The dominant anti-invariant characters visible in the untwisted cup
algebra detect all differences of a character and its Weyl translate.
This proves both tests used by the orbit closure machinery.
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

open CharTwo.AstraSprint.Orbit

theorem torus_detected (red : G.Reductive) (d : F.Data) (x : Null G)
    {w : F.P ≃ₗ[ℤ] F.P} (hn : F.Implements (expPoint red x).val w.toLinearMap)
    (hi : (expPoint red x).val⁻¹ = (expPoint red x).val) (hw : w.symm = w)
    (hs : ∀ a ∈ d.roots, w a = a ∨ -w a ∈ d.roots) :
    TorusDetected red.smooth d x.property := by
  intro t ht
  have hχ (i : F.P) (hd : d.Dominant i) (he : w i = -i) : character i t = 1 := by
    obtain ⟨v,hv,hv'⟩ := detected_line red x hd hn hi he
    exact ht i v hv hv'
  obtain ⟨rank,_⟩ := root_structure K G red F d
  have h (i : F.P) : character i t = character (w i) t := by
    obtain ⟨a,b,ha,ha',hb,hb',he⟩ := dominant_differences rank.support hn hw hs i
    have he' := congrArg (fun j => character j t) he
    simp only [sub_eq_add_neg,character_add,character_neg,hχ a ha ha',hχ b hb hb',
      inv_one,mul_one] at he'
    exact mul_inv_eq_one.mp he'
  obtain ⟨u,hu,he⟩ := hn t
  have hut : t = u := Lattice.character_separates_points (fun i => (h i).trans (he i))
  rw [← hut] at hu
  let n := (expPoint red x).val
  have hc : F.T.τ t * n * (F.T.τ t)⁻¹ = (1 : G.Point K) * n * 1⁻¹ := by
    have heq : F.T.τ t * n = n * F.T.τ t := by
      calc
        _ = n * (n⁻¹ * F.T.τ t * n) := by simp only [mul_assoc,mul_inv_cancel_left]
        _ = _ := congrArg (n * ·) hu
    rw [heq,mul_inv_cancel_right,one_mul,inv_one,mul_one]
  exact (congrArg Subtype.val (tr_pair red x hc)).trans (localAd_one x.val)

theorem exists_open_pair (red : G.Reductive) (d : F.Data) (x : Null G) :
    ∃ g : G.Point K, OpenAt F (expPoint red (tr x g)).val ∧
      ∃ w : F.P ≃ₗ[ℤ] F.P, F.Implements (expPoint red (tr x g)).val w.toLinearMap ∧
        (expPoint red (tr x g)).val⁻¹ = (expPoint red (tr x g)).val ∧ w.symm = w ∧
        (∀ a ∈ d.roots, w a = a ∨ -w a ∈ d.roots) := by
  obtain ⟨n,hc,hi,ho,w,hn,hw,a,ha,hh,hl⟩ :=
    exists_open_normalizer red d (expPoint red x).val (expPoint red x).property
  obtain ⟨g,hg⟩ := isConj_iff.mp hc
  have he : (expPoint red (tr x g)).val = n := (expPoint_equivariant red g x).trans hg
  refine ⟨g,?_⟩
  rw [he]
  exact ⟨ho,w,hn,hi,hw,minimal_signs red ha hh hn hi hl⟩

theorem exists_detected (red : G.Reductive) (d : F.Data) (x : Null G) :
    ∃ g : G.Point K, BorelDenseAt red.smooth F (tr x g).property ∧
      TorusDetected red.smooth d (tr x g).property := by
  obtain ⟨g,ho,w,hn,hi,hw,hs⟩ := exists_open_pair red d x
  exact ⟨g,borel_dense red d _ ho,torus_detected red d _ hn hi hw hs⟩

theorem exists_covered (red : G.Reductive) (d : F.Data) (x : Null G) :
    ∃ g : G.Point K, Covered red d (tr x g).property := by
  obtain ⟨g,hb,ht⟩ := exists_detected red d x
  exact ⟨g,covered_of_detected red d _ (scalable red (tr x g).property) hb ht⟩


end PhaseTwo.Rep
