import PhaseTwo.ManuscriptOrbitLiePositions
import PhaseTwo.ManuscriptOrbitLieCorrFactor
import CharTwo.CentralRoots

/-!
# Centrality of a Lie translation on a test algebra

The displacement is fixed by conjugation. In particular the torus
which fixes the upper Lie representative still fixes its translate.
This makes the correction lemma applicable to every point of the
preimage of the lower stabilizer.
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

open _root_.PhaseTwo.ManuscriptLate.ConeDescent
open CharTwo.AstraSprint.Levi CharTwo.Extension.Splitting
variable [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K C]
    {redY : Y.Reductive} {red : G.Reductive} {y : Null Y} {x : Null G}

omit [Algebra.FiniteType K C] in
theorem fixed_kernel (hπ : CentralIsogeny π) {u : Module.Dual K Y.lie →ₗ[K] R}
    (hu : KernelOne π u) (f : Y.Point K) (b : Module.Dual K Y.lie) :
    u (b.comp (localAd f)) = u b := by
  let := Y.finite_lie
  obtain ⟨z,hz,he⟩ := hu.coordinates (Module.finBasis K Y.lie)
  rw [he,he b]
  exact Finset.sum_congr rfl fun i _ => by rw [LinearMap.comp_apply,hπ.tangent_ker_localAd (hz i)]

theorem grounded (hf : f ∈ reduced redY y) :
    base R f ∈ (stab redY y).points R := by
  rw [reduced,← schemeStabilizer_field] at hf
  exact (stab redY y).extend (Algebra.ofId K R) f hf

theorem values_base (redY : Y.Reductive) (y : Null Y) (f : Y.Point K)
    (g : Y.Point R) (b : Module.Dual K Y.lie) :
    values (pos redY y (base R f * g)) b =
      values (pos redY y g) (b.comp (localAd f)) := by
  rw [pos_base,actN,values_pull]
  rfl

omit [Algebra.FiniteType K C] in
theorem conjugate_fixed (hf : f ∈ reduced redY y) (hπ : CentralIsogeny π)
    (hg : KernelOne π (diff redY y g)) :
    pos redY y (base R f*g) = pos redY y g := by
  apply values_ext
  apply LinearMap.ext
  intro b
  have he := fixed_kernel hπ hg f b
  rw [diff,LinearMap.sub_apply,LinearMap.sub_apply,← values_base,← values_base,mul_one,
    (pos_eq redY y _).mp (grounded hf),sub_left_inj] at he
  exact he

omit [Algebra.FiniteType K C] in
theorem descends (ht : T.τ.range ≤ reduced redY y) (hπ : CentralIsogeny π)
    (hg : KernelOne π (diff redY y g)) :
    adjusted T (stab redY y) g := by
  intro f hf
  rw [relative_eq,pos_cancel,pos_fixed ((stab redY y).points R |>.inv_mem (grounded (ht hf)))]
  exact conjugate_fixed (ht hf) hπ hg

variable [IsAlgClosed K]

theorem reduction (redY : Y.Reductive) (hπ : CentralIsogeny π)
    (he : lieImage π y = x) (ht : T.τ.range ≤ reduced redY y)
    (hu : tangent (stab redY y) ≤ joint (T.central ⊤) (reduced redY y))
    (hg : g ∈ (fiber red π x).points R) :
    ∃ l ∈ (closed (T.central ⊤)).points R, pos redY y g = pos redY y l := by
  have hi : (stab redY y).ideal ≤ Hull.ideal (reduced redY y) := by
    rw [reduced,← stabilizer_radical]
    exact Ideal.le_radical
  obtain ⟨l,hl,j,hj,rfl⟩ := factor redY ht hu (cone_stabilizer_connected redY y.property)
    hi (fiber_radical redY hπ he red) hg
    (descends ht hπ (difference_kernel redY hπ he hg))
  exact ⟨l,hl,pos_fixed (points_le (V := closed (reduced redY y)) hi hj) l⟩

end PhaseTwo.ManuscriptOrbit.LieTranslation
