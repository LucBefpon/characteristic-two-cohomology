import PhaseTwo.ManuscriptOrbitLieCorrJet
import PhaseTwo.ManuscriptLateConePoints

/-!
# Equations for the preimage of a Lie stabilizer

We use the actual projection of the nullcone and its orbit morphism
on arbitrary test algebras. A point in the preimage has displacement
in the first Frobenius kernel of the differential kernel.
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

def stab (redY : Y.Reductive) (y : Null Y) : Y.SubgroupEquations :=
  (Y.coneAction redY.smooth).schemeStabilizer (coneEval y.val y.property)

def reduced (redY : Y.Reductive) (y : Null Y) : Subgroup (Y.Point K) :=
  (Y.coneAction redY.smooth).stabilizer (coneEval y.val y.property)

def fiber (red : G.Reductive) (π : Y.Hom G) (x : Null G) : Y.SubgroupEquations :=
  Translation.preimage π (stab red x)

def pos (redY : Y.Reductive) (y : Null Y) (g : Y.Point R) : Y.Cone →ₐ[K] R :=
  g.eval.comp (pull redY y)

def diff (redY : Y.Reductive) (y : Null Y) (g : Y.Point R) :
    Module.Dual K Y.lie →ₗ[K] R := values (pos redY y g) - values (pos redY y 1)

theorem pos_action (redY : Y.Reductive) (y : Null Y) (g : Y.Point R) :
    pos redY y g = (Y.coneAction redY.smooth).point
      ((Algebra.ofId K R).comp (coneEval y.val y.property)) g⁻¹ :=
  orbitAt_comp _ _ _

theorem pos_one (redY : Y.Reductive) (y : Null Y) :
    pos redY y (1 : Y.Point R) = (Algebra.ofId K R).comp (coneEval y.val y.property) := by
  rw [pos_action,inv_one,point_one]

theorem pos_ground (redY : Y.Reductive) (y : Null Y) (f : Y.Point K) :
    pos redY y f = coneEval (tr y f).val (tr y f).property :=
  AlgHom.ext (pull_apply redY y f)

theorem pos_mul (redY : Y.Reductive) (y : Null Y) (g h : Y.Point R) :
    pos redY y (g*h) = (Y.coneAction redY.smooth).point (pos redY y h) g⁻¹ := by
  rw [pos_action,mul_inv_rev,point_mul,pos_action]

theorem pos_base (redY : Y.Reductive) (y : Null Y) (g : Y.Point R) (f : Y.Point K) :
    pos redY y (base R f*g) = (pos redY y g).comp (actN f⁻¹) := by
  rw [pos_mul,← base_inv,← Y.cone_act redY.smooth,act,point_extend,extend_base]
  rfl

theorem pos_eq (redY : Y.Reductive) (y : Null Y) (g : Y.Point R) :
    g ∈ (stab redY y).points R ↔ pos redY y g = pos redY y 1 := by
  rw [pos_action,pos_one]
  rfl

theorem pos_cancel (redY : Y.Reductive) (y : Null Y) (g h : Y.Point R) :
    g⁻¹*h ∈ (stab redY y).points R ↔ pos redY y h = pos redY y g := by
  rw [pos_eq,pos_mul,inv_inv]
  let X := Y.coneAction redY.smooth
  constructor
  · intro he
    have e := congrArg (fun b => X.point b g⁻¹) he
    change X.point (X.point (pos redY y h) g) g⁻¹ = X.point (pos redY y 1) g⁻¹ at e
    rw [← point_mul,mul_inv_cancel,point_one,← pos_mul,mul_one] at e
    exact e
  intro he
  have e := pos_mul redY y g⁻¹ g
  rw [inv_inv,inv_mul_cancel] at e
  rw [he,e]

theorem pos_fixed {h : Y.Point R} (hh : h ∈ (stab redY y).points R) (g : Y.Point R) :
    pos redY y (g*h) = pos redY y g :=
  (pos_cancel redY y g _).mp (by rw [inv_mul_cancel_left]; exact hh)

variable [IsAlgClosed K]

theorem pull_map (red : G.Reductive) (redY : Y.Reductive)
    (he : lieImage π y = x) (b : G.Cone) :
    pull redY y (π.pullN b) = π.pull (pull red x b) := by
  apply Y.separating_of_smooth redY.smooth
  intro g
  suffices (pos redY y g).comp π.pullN = pos red x (π.point g) from DFunLike.congr_fun this b
  apply values_ext
  apply LinearMap.ext
  intro l
  rw [values_pull,pos_ground,pos_ground,values_apply,values_apply,coneEval_poly,coneEval_poly,
    Restricted.atVector_linear,Restricted.atVector_linear,LinearMap.comp_apply]
  apply congrArg l
  change π.tangent (localAd g y.val) = localAd (π.point g) x.val
  rw [Hom.adjoint_map,show π.tangent y.val = x.val from congrArg Subtype.val he]

theorem pos_map (red : G.Reductive) (redY : Y.Reductive)
    (he : lieImage π y = x) (g : Y.Point R) :
    (pos redY y g).comp π.pullN = pos red x (π.point g) := by
  apply AlgHom.ext
  intro b
  exact congrArg g.eval (pull_map red redY he b)

theorem fiber_iff (red : G.Reductive) (redY : Y.Reductive)
    (he : lieImage π y = x) (g : Y.Point R) :
    g ∈ (fiber red π x).points R ↔
    (pos redY y g).comp π.pullN = (pos redY y 1).comp π.pullN := by
  rw [pos_map red redY he,pos_map red redY he,map_one,← pos_eq]
  rfl

theorem difference_kernel (redY : Y.Reductive) (hπ : CentralIsogeny π)
    (he : lieImage π y = x) (hg : g ∈ (fiber red π x).points R) :
    KernelOne π (diff redY y g) :=
  ManuscriptLate.ConeDescent.difference redY hπ ((fiber_iff red redY he g).mp hg)

theorem fiber_radical (redY : Y.Reductive) (hπ : CentralIsogeny π)
    (he : lieImage π y = x) (red : G.Reductive) :
    Hull.ideal (reduced redY y) ≤ (fiber red π x).ideal.radical := by
  intro a ha
  rw [← Vertex.vanishes_iff_radical K]
  intro g hg
  apply ha ⟨g⟩
  rw [reduced,← schemeStabilizer_field]
  apply (pos_eq redY y _).mpr
  apply values_ext
  apply LinearMap.ext
  intro f
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((difference_kernel redY hπ he
    (g := ⟨g⟩) ((fiber red π x).test _ _ |>.mpr hg)).2 f))

end PhaseTwo.ManuscriptOrbit.LieTranslation
