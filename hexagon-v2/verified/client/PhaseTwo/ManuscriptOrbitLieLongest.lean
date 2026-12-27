import PhaseTwo.ManuscriptOrbitLieFull
import PhaseTwo.ManuscriptLateCentralLift

/-!
# The translating subgroup for the longest label

For the semisimple simply connected source every central point killed
by two lies in the moving torus. Conversely a point of that torus is
inverted by the longest element, so its central points are killed by two.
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

open CharTwo.Symbol.Jets
open CharTwo.AstraSprint.Levi CharTwo.Extension.Splitting CharTwo.Extension.FaceData
variable {F : Y.Flag} {d : F.Data} {n : Y.Point K} {w : F.P ≃ₗ[ℤ] F.P}
    {FD : D.Flag} {dD : FD.Data} {ι : D.Hom Y} {e : FD.P ≃ₗ[ℤ] F.P}

open _root_.PhaseTwo.ManuscriptLate.ConeDescent
open CharTwo.Extension.FaceCartan CharTwo.Extension Module
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    [Algebra.FiniteType K B] [Algebra.FiniteType K C]
    {redY : Y.Reductive} {red : G.Reductive} {y : Null Y} {x : Null G}
    {J₀ : Finset F.P}

open CharTwo.AstraSprint.TheoremD _root_.PhaseTwo.DefectGood
open CharTwo.OrbitOpen

open _root_.PhaseTwo.ManuscriptOrbit.Translation (quotientIncl quotient_iff
  quotientIncl_iff quotientIncl_injective)
open _root_.PhaseTwo.Span

open _root_.PhaseTwo.DerivedCover

omit [Algebra.FiniteType K C] in
theorem longest_minus (hs : Semisimple Y) (hc : SimplyConnected Y)
    (hπ : CentralIsogeny π) (o : d.Opposes) (p : d.Representative) (z : Y.Point R) :
    z ∈ Translation.minus π F d.w₀ R ↔ π.point z = 1 ∧ z^2 = 1 := by
  rw [Translation.minus_iff]
  refine and_congr_right fun hk => ⟨?_,central_in_image hs hc o p
    (ManuscriptLate.LocusDescent.central_kernel hπ hk)⟩
  rintro ⟨t,ht,rfl⟩
  have hcen := hπ.central _ _ hk
  have he : torusActRing d.w₀.toLinearMap t = t := by
    apply F.T.splitMap_closed.1 R
    rw [← normalizer_on_rings (n := p.n) (w := d.w₀.toLinearMap) p.acts,
      Subgroup.mem_center_iff.mp hcen,inv_mul_cancel_right]
  have h₂ : t^2 = 1 := by
    funext i
    let a : F.P := unitVector i
    have hu : ringCharacter a t = t i := by
      unfold a ringCharacter unitVector
      rw [Finset.prod_eq_single i]
      · simp
      · intro j _ hji
        simp [Pi.single_eq_of_ne hji]
      intro hm
      exact (hm (Finset.mem_univ i)).elim
    have hm := ht (a + d.w₀ a) ((mem_fixedLattice _ _).mpr (by
      rw [map_add,p.involution,add_comm]))
    rw [ringCharacter_add,← show ringCharacter a (torusActRing d.w₀.toLinearMap t) =
      ringCharacter (d.w₀ a) t from ringCharacter_torusActRing _ _ _,he,hu] at hm
    exact (sq (t i)).trans hm
  rw [← map_pow,h₂,map_one]

omit [Algebra.FiniteType K C] in
theorem longest_lie (hs : Semisimple Y) (hc : SimplyConnected Y)
    (hπ : CentralIsogeny π) (o : d.Opposes) (p : d.Representative) :
    minus π F d.w₀ = π.tangent.ker := by
  ext v
  rw [step_minus,longest_minus hs hc hπ o p,and_iff_left (step_square v),LinearMap.mem_ker,
    ← (step_injective (G := G)).eq_iff]
  rw [step,step,step,dual_zero,dual_map]

omit [Algebra.FiniteType K C] in
theorem longest_first (hs : Semisimple Y) (hc : SimplyConnected Y)
    (hπ : CentralIsogeny π) (o : d.Opposes) (p : d.Representative)
    (u : Module.Dual K Y.lie →ₗ[K] R) :
    first (minus π F d.w₀) u ↔ KernelOne π u := by
  refine ⟨first_kernel,fun hu => ⟨fun l => ?_,hu.2⟩⟩
  rw [longest_lie hs hc hπ o p,LinearMap.mem_ker]
  exact coeff_kernel hu l

end PhaseTwo.ManuscriptOrbit.LieTranslation
