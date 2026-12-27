import PhaseTwo.ManuscriptOrbitLieFixed
import PhaseTwo.ManuscriptOrbitLieStep

/-!
# The derivations for an infinitesimal central translation

A right-invariant field in a chosen lifting direction differentiates
the ambient coordinates by constants. It preserves the ordinary Lie
orbit ring and its normalization. For the latter assertion we can
always take a squared denominator.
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

open CharTwo.AffineGroup.Cartier MvPolynomial

def eps (K : Type) [Field K] : Trunc K 2 := Chart.term 0 1

omit [CharP K 2] [IsAlgClosed K] in
theorem eps_sq : eps K ^ 2 = 0 := by
  apply first_ext
  · rw [map_pow,eps,res_term,sq,zero_mul,map_zero]
  rw [sq (eps K),eps,vel,DualTest.slope_mul]
  change res K _ * vel K _ + res K _ * vel K _ = _
  rw [res_term,zero_mul,zero_add,map_zero]

omit [CharP K 2] [IsAlgClosed K] in
theorem eps_cancel {a b : K} (h : algebraMap K (Trunc K 2) a * eps K =
    algebraMap K (Trunc K 2) b * eps K) : a = b := by
  rw [← Algebra.smul_def,← Algebra.smul_def] at h
  have e := congrArg (vel K) h
  rwa [map_smul,map_smul,eps,vel_term,smul_eq_mul,smul_eq_mul,mul_one,mul_one] at e

omit [Algebra.FiniteType K C] in
theorem field_linear (redY : Y.Reductive) (hπ : CentralIsogeny π)
    (hk : π.tangent (Y.model.ad y.val v) = 0) (f : Module.Dual K Y.lie) :
    field Y v (linearValue redY y f) = algebraMap K A (f (Y.model.ad y.val v)) := by
  obtain ⟨g,hg⟩ := linear_element redY v (eps_sq (K := K))
  apply Y.separating_of_smooth redY.smooth
  intro h
  have he := ground_add hπ (hg.kernel eps_sq hk redY) h f
  rw [hg.diff] at he
  let b := linearValue redY y f
  change (base _ h * g).eval b - (base _ h).eval b = _ at he
  rw [hg.translate,add_sub_cancel_left,Algebra.smul_def] at he
  rw [AlgHom.commutes,Algebra.algebraMap_self_apply]
  exact eps_cancel he

omit [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem field_sq_zero (v : Y.lie) (a : A) : field Y v (a^2) = 0 := by
  rw [sq,field_product,CharTwo.twice K]

omit [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A] in
theorem field_scalar (v : Y.lie) (c : K) : field Y v (algebraMap K A c) = 0 :=
  (Y.rightRegular.deriv v).map_algebraMap c

omit [Algebra.FiniteType K C] in
theorem field_ordinary (redY : Y.Reductive) (hπ : CentralIsogeny π)
    (hk : π.tangent (Y.model.ad y.val v) = 0) {a : A} (ha : a ∈ ordinary redY y) :
    field Y v a ∈ ordinary redY y := by
  obtain ⟨b,rfl⟩ := ha
  obtain ⟨p,rfl⟩ := Y.polyD.restrict_surjective b
  change field Y v (pull redY y (Y.polyD.restrict p)) ∈ _
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [C_eq_algebraMap,AlgHom.commutes,AlgHom.commutes,field_scalar]
    exact Subalgebra.zero_mem _
  | add p q hp hq =>
    rw [map_add,map_add,map_add]
    exact Subalgebra.add_mem _ hp hq
  | mul_X p i hp =>
    rw [map_mul,map_mul,field_product]
    refine Subalgebra.add_mem _ (Subalgebra.mul_mem _ ⟨_,rfl⟩ ?_)
      (Subalgebra.mul_mem _ ⟨_,rfl⟩ hp)
    rw [← Y.linearJet_coordLift,Y.linearJet_apply]
    rw [show ∀ f, pull redY y (Y.polyD.restrict (Y.model.linear f)) =
        linearValue redY y f from fun _ => rfl,field_linear redY hπ hk]
    exact Subalgebra.algebraMap_mem _ _

theorem squared_fraction (redY : Y.Reductive) {a : A} (ha : a ∈ normal redY y) :
    ∃ c ∈ ordinary redY y, c ≠ 0 ∧ a * c^2 ∈ ordinary redY y := by
  obtain ⟨b,c,hc,h⟩ := (fractions_lie redY y a).mp ha
  refine ⟨_,⟨c,rfl⟩,hc,?_⟩
  change a * (pull redY y c)^2 ∈ _
  rw [sq,← mul_assoc,h]
  exact Subalgebra.mul_mem _ ⟨b,rfl⟩ ⟨c,rfl⟩

omit [Algebra.FiniteType K C] in
theorem field_normal (redY : Y.Reductive) (hπ : CentralIsogeny π)
    (hk : π.tangent (Y.model.ad y.val v) = 0) {a : A} (ha : a ∈ normal redY y) :
    field Y v a ∈ normal redY y := by
  let := redY.domain
  obtain ⟨c,hc,hc',h⟩ := squared_fraction redY ha
  have he := field_ordinary redY hπ hk h
  rw [field_product,field_sq_zero,mul_zero,zero_add,mul_comm] at he
  obtain ⟨b,hb⟩ := he
  obtain ⟨u,hu⟩ := (ordinary redY y).pow_mem hc 2
  apply (fractions_lie redY y _).mpr
  change pull redY y u = c^2 at hu
  exact ⟨b,u,hu.symm ▸ pow_ne_zero _ hc',by rw [hu]; exact hb.symm⟩

end PhaseTwo.ManuscriptOrbit.LieTranslation
