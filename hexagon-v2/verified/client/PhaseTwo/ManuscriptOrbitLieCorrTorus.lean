import PhaseTwo.ManuscriptOrbitTranslationVertical
import PhaseTwo.ManuscriptOrbitDegrees
import CharTwo.VertexCartanProjection

/-!
# Removing nonzero torus weights from the Lie translation problem

Let the torus fix the upper mark. Modulo its centralizer and the
reduced stabilizer, there is no nonzero fixed vector.
This statement concerns the full tangent space and
uses no separability of the orbit map.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.LieTranslation

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry CharTwo.Vertex
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.ManuscriptStabilizer
open scoped Classical TensorProduct
open Algebra.TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {K A B C R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {Y : AffineGroup K A} {D : AffineGroup K B} {G : AffineGroup K C}
    {z : Y.Point B} {π : Y.Hom G}


open CharTwo.Lattice CharTwo.Geometric CharTwo.Stabilizer
open _root_.PhaseTwo.Chart _root_.PhaseTwo.Residual
open CharTwo.Extension.WeylInvolutions CharTwo.Symbol CharTwo.Highest

variable {U : Y.SubgroupEquations} {J H : Subgroup (Y.Point K)} {f : Y.Point K}
    {r : ℕ} {T : Y.Torus r} {t : TorusPoints K r}
    {I : Ideal R} {g : Y.Point R} {v : Y.lie}

def joint (H J : Subgroup (Y.Point K)) := subgroupLie H ⊔ subgroupLie J

theorem joint_stable (hf : f ∈ H) (hf' : f ∈ J) (hv : v ∈ joint H J) :
    localAd f v ∈ joint H J := by
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hv
  rw [map_add]
  exact Submodule.mem_sup.mpr ⟨_,subgroupLie_localAd_mem
    (fun _ hy => H.mul_mem (H.mul_mem hf hy) (H.inv_mem hf)) ha,
    _,subgroupLie_localAd_mem (fun _ hy => J.mul_mem (J.mul_mem hf' hy) (J.inv_mem hf')) hb,rfl⟩

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem joint_of_diff (redY : Y.Reductive) (ht : T.τ.range ≤ J)
    (hv : ∀ g ∈ T.τ.range, localAd g v - v ∈ joint (T.central ⊤) J) :
    v ∈ joint (T.central ⊤) J := by
  have hh : T.τ.range ≤ T.central ⊤ := T.le_central le_top
  have hs : ∀ g ∈ T.testWeights.torus, ∀ u ∈ joint (T.central ⊤) J,
      Y.localAction g u ∈ joint (T.central ⊤) J :=
    fun _ hg _ hu => joint_stable (hh hg) (ht hg) hu
  have he : T.ad_split.proj 0 v - v ∈ joint (T.central ⊤) J := by
    apply T.ad_split.project_mod hs
    rintro _ ⟨u,rfl⟩
    change localAd (T.τ u) v - T.χ 0 (T.τ u) • v ∈ _
    rw [T.χ_apply,character_zero,Units.val_one,one_smul]
    exact hv _ ⟨u,rfl⟩
  have hw : T.Weight 0 (T.ad_split.proj 0 v) :=
    T.test_eig_iff.mp (T.ad_split.weight_proj _ _)
  have hc : Y.Closed ((⊤ : Subgroup (Y.Point K)) : Set (Y.Point K)) :=
    fun _ hn => (hn (Subgroup.mem_top _)).elim
  have hm : T.ad_split.proj 0 v ∈ subgroupLie (T.central ⊤) := by
    apply (T.central_lie hc (redY.connected K) le_top).mpr
    refine ⟨?_,hw⟩
    intro b hb
    have hz : b = 0 := Y.separating_of_smooth redY.smooth fun g => by
      rw [hb g (Subgroup.mem_top _),map_zero]
    rw [hz,map_zero]
  have h := (joint (T.central ⊤) J).sub_mem (Submodule.mem_sup_left hm) he
  rwa [sub_sub_cancel] at h

end PhaseTwo.ManuscriptOrbit.LieTranslation
