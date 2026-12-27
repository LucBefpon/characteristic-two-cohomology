import PhaseTwo.ManuscriptOrbitLieAdjusted

/-!
# Additivity of central displacements

An arbitrary family over a test algebra R is first translated by
a ground-field point. Specializing the group variable of R ⊗ K[Y]
then gives the identity for every Y(R)-point.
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
theorem ground_add (hπ : CentralIsogeny π) (hg : KernelOne π (diff redY y g))
    (f : Y.Point K) (b : Module.Dual K Y.lie) :
    values (pos redY y (base R f * g)) b - values (pos redY y (base R f)) b = diff redY y g b := by
  have he := fixed_kernel hπ hg f b
  rw [diff,LinearMap.sub_apply,← values_base,← values_base,mul_one] at he
  exact he

variable [IsAlgClosed K]

omit [Algebra.FiniteType K C] in
theorem central_add (hπ : CentralIsogeny π) (hg : KernelOne π (diff redY y g))
    (h : Y.Point R) :
    values (pos redY y (h*g)) - values (pos redY y h) = diff redY y g := by
  apply LinearMap.ext
  intro b
  let i : R →ₐ[K] R ⊗[K] A := includeLeft
  let j : Y.Point (R ⊗[K] A) := ⟨includeRight⟩
  let u := values (pos redY y (j * Point.extend i g)) b - values (pos redY y j) b
  have apply_u (h : Y.Point R) :
      productMap (AlgHom.id K R) h.eval u =
        values (pos redY y (h*g)) b - values (pos redY y h) b := by
    let p := productMap (AlgHom.id K R) h.eval
    have hj : Point.extend p j = h := Point.ext (AlgHom.ext (product_right _ _))
    have hi : Point.extend p (Point.extend i g) = g :=
      Point.ext (AlgHom.ext fun a => product_left _ _ (g.eval a))
    change p (_ - _) = _
    rw [map_sub]
    change values (pos redY y (Point.extend p (j * Point.extend i g))) b -
      values (pos redY y (Point.extend p j)) b = _
    rw [map_mul,hj,hi]
  have hu : u = i (diff redY y g b) := by
    apply (Y.separating_of_smooth redY.smooth).specialize_ext
    intro f
    rw [specialize,apply_u,ground_add hπ hg]
    exact (product_left (AlgHom.id K R) (base R f).eval (diff redY y g b)).symm
  rw [LinearMap.sub_apply,← apply_u,hu]
  exact product_left (AlgHom.id K R) h.eval (diff redY y g b)

omit [Algebra.FiniteType K C] in
theorem diff_mul (hπ : CentralIsogeny π) (hg : KernelOne π (diff redY y g))
    (h : Y.Point R) : diff redY y (h*g) = diff redY y h + diff redY y g := by
  have e := sub_eq_iff_eq_add.mp (central_add hπ hg h)
  rw [diff,e,add_sub_assoc,add_comm]
  rfl

omit [IsAlgClosed K] in
theorem pos_tr (redY : Y.Reductive) (y : Null Y) (f : Y.Point K) (g : Y.Point R) :
    pos redY (tr y f) g = pos redY y (g * base R f) := by
  have he : pos redY y (base R f) =
      (Algebra.ofId K R).comp (coneEval (tr y f).val (tr y f).property) :=
    congrArg (Algebra.ofId K R |>.comp) (pos_ground redY y f)
  rw [pos_mul,he,pos_action]

omit [IsAlgClosed K] [Algebra.FiniteType K C] in
theorem diff_tr (hπ : CentralIsogeny π) (hg : KernelOne π (diff redY y g))
    (f : Y.Point K) : diff redY (tr y f) (base R f * g * (base R f)⁻¹) = diff redY y g := by
  rw [diff,pos_tr,pos_tr,inv_mul_cancel_right,one_mul]
  exact LinearMap.ext (ground_add hπ hg f)

end PhaseTwo.ManuscriptOrbit.LieTranslation
