import PhaseTwo.ManuscriptOrbitLieJoint
import PhaseTwo.ManuscriptOrbitLieTorusTransfer

/-!
# Scalar coefficients of the displacement

A translation belongs to the first Frobenius kernel of an additive
subspace when it satisfies the linear equations of that subspace and
all its linear coordinates have square zero. We use scalar slices
to test the linear equations over arbitrary K-algebras.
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

open _root_.PhaseTwo.Span

variable {u : Module.Dual K Y.lie →ₗ[K] R} {V : Submodule K Y.lie}

def coeff (u : Module.Dual K Y.lie →ₗ[K] R) (l : Module.Dual K R) : Y.lie :=
  letI := Y.finite_lie
  (Module.evalEquiv K Y.lie).symm (l.comp u)

def first (V : Submodule K Y.lie) (u : Module.Dual K Y.lie →ₗ[K] R) : Prop :=
  (∀ l, coeff u l ∈ V) ∧ ∀ f, (u f)^2 = 0

omit [IsAlgClosed K] in
theorem coeff_apply (u : Module.Dual K Y.lie →ₗ[K] R) (l : Module.Dual K R)
    (f : Module.Dual K Y.lie) : f (coeff u l) = l (u f) := by
  let := Y.finite_lie
  exact LinearMap.congr_fun ((Module.evalEquiv K Y.lie).apply_symm_apply (l.comp u)) f

omit [IsAlgClosed K] in
theorem first_equations :
    first V u ↔ (∀ f : Module.Dual K Y.lie, (∀ v ∈ V, f v = 0) → u f = 0) ∧
      ∀ f, (u f)^2 = 0 := by
  apply and_congr_left'
  constructor
  · intro h f hf
    exact (Module.forall_dual_apply_eq_zero_iff K _).mp fun l =>
      (coeff_apply u l f).symm.trans (hf _ (h l))
  intro h l
  apply (Submodule.Quotient.mk_eq_zero V).mp
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro f
  change (f.comp V.mkQ) (coeff u l) = 0
  rw [coeff_apply,h _ (fun v hv => by
    rw [LinearMap.comp_apply,Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero V).mpr hv,map_zero]),
    map_zero]

omit [IsAlgClosed K] [Algebra.FiniteType K C] in
theorem coeff_kernel (hu : KernelOne π u) (l : Module.Dual K R) :
    π.tangent (coeff u l) = 0 := by
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro f
  change (f.comp π.tangent) (coeff u l) = 0
  rw [coeff_apply,hu.1,map_zero]

omit [IsAlgClosed K] [Algebra.FiniteType K C] in
theorem first_kernel (hu : first (minus π F w) u) : KernelOne π u :=
  ⟨fun f => (first_equations.mp hu).1 _ fun _ hv => by
    rw [LinearMap.comp_apply,hv.1,map_zero],hu.2⟩

theorem coeff_null (b : Y.Cone →ₐ[K] R) (l : Module.Dual K R) :
    coeff (values b) l ∈ nullSpan Y := by
  apply (Submodule.Quotient.mk_eq_zero _).mp
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro f
  let a := f.comp (nullSpan Y).mkQ
  have he : Y.polyD.restrict (Y.model.linear a) = 0 := by
    apply CharTwo.PhaseTwo.AC.cone_ext
    intro y
    rw [coneEval_poly,Restricted.atVector_linear,map_zero]
    change f ((nullSpan Y).mkQ y.val) = 0
    rw [Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero _).mpr
      (show y.val ∈ nullSpan Y from Submodule.subset_span y.property),map_zero]
  change a (coeff (values b) l) = 0
  rw [coeff_apply,values_apply,he,map_zero,map_zero]

theorem coeff_diff (redY : Y.Reductive) (y : Null Y) (g : Y.Point R)
    (l : Module.Dual K R) : coeff (diff redY y g) l ∈ nullSpan Y := by
  have h : coeff (diff redY y g) l =
      coeff (values (pos redY y g)) l - coeff (values (pos redY y 1)) l := by
    apply sub_eq_zero.mp
    apply (Module.forall_dual_apply_eq_zero_iff K _).mp
    intro f
    rw [map_sub,map_sub,coeff_apply,coeff_apply,coeff_apply,diff,LinearMap.sub_apply,map_sub,sub_self]
  exact h.symm ▸ Submodule.sub_mem _ (coeff_null _ l) (coeff_null _ l)

theorem coeff_image (redY : Y.Reductive) (redD : D.Reductive)
    {q : Null D} (he : lieImage ι q = y) (b : D.Point R) (l : Module.Dual K R) :
    ι.tangent (coeff (diff redD q b) l) = coeff (diff redY y (ι.point b)) l := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro f
  rw [map_sub,sub_eq_zero]
  change (f.comp ι.tangent) _ = _
  rw [coeff_apply,coeff_apply,diff,diff,LinearMap.sub_apply,LinearMap.sub_apply,
    ← values_pull,← values_pull,pos_map redY redD he,pos_map redY redD he,map_one]

end PhaseTwo.ManuscriptOrbit.LieTranslation
