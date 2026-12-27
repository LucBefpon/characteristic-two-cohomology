import PhaseTwo.ManuscriptOrbitLieCenter

/-!
# The full central stabilizer in the Lie algebra

Every tangent at the identity belongs to the two-torsion. Consequently,
if the kernel contains the central two-torsion, every element of the
Lie center projects to zero. Centrality over a test algebra is imposed
coefficient by coefficient in the underlying vector space.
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
variable {u : Module.Dual K Y.lie →ₗ[K] R}

def KillsCenterTwo (π : Y.Hom G) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra K R] (z : Y.Point R),
    z ∈ SchemeCenter.points Y R → z^2 = 1 → π.point z = 1

omit [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem step_square (v : Y.lie) : step v ^ 2 = 1 := by
  rw [sq (step v),← step_add,CharTwo.twice K]
  exact dual_zero Y

omit [Algebra.FiniteType K C] in
theorem KillsCenterTwo.kernel (h : KillsCenterTwo π) (redY : Y.Reductive) (d : F.Data) :
    adCenter Y ≤ π.tangent.ker := by
  intro v hv
  have h₀ := h _ _ (adCenter.central redY d hv) (step_square v)
  rw [LinearMap.mem_ker,← (step_injective (G := G)).eq_iff]
  rw [step,step,dual_zero,← dual_map]
  exact h₀

omit [Algebra.FiniteType K C] in
theorem KillsCenterTwo.eq (h : KillsCenterTwo π) (redY : Y.Reductive) (d : F.Data)
    (hπ : CentralIsogeny π) : adCenter Y = π.tangent.ker :=
  le_antisymm (h.kernel redY d) (fun _ hv => adCenter.kernel hπ hv)

omit [Algebra.FiniteType K C] in
theorem KillsCenterTwo.vertical (h : KillsCenterTwo π) (redY : Y.Reductive) (d : F.Data)
    (hc : ∀ l, coeff u l ∈ adCenter Y) : VerticalPoint π u := by
  intro b
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro l
  rw [← coeff_apply,LinearMap.comp_apply,LinearMap.mem_ker.mp (h.kernel redY d (hc l)),map_zero]

namespace Mark
variable (m : Mark red redY π x y F w)

include m

theorem full_stabilizer (hk : KillsCenterTwo π) (hc : ∀ l, coeff u l ∈ adCenter Y) :
    first (minus π F w) u ↔ OnClosure redY y (obs redY y (atMark redY y R) + u) :=
  m.stabilizes (hk.vertical redY m.data hc)

theorem full_orbit (hk : KillsCenterTwo π) (hc : ∀ l, coeff u l ∈ adCenter Y) :
    first (minus π F w) u ↔
      ∀ (S : Type) [CommRing S] [Algebra K S] (e : R →ₐ[K] S) (h : Y.Point S),
        ∃ g : Y.Point S, values (pos redY y g) = values (pos redY y h) + e.toLinearMap.comp u :=
  m.stabilizes_orbit (hk.vertical redY m.data hc)

end Mark

end PhaseTwo.ManuscriptOrbit.LieTranslation
