import PhaseTwo.ManuscriptNormalRestriction
import PhaseTwo.DefectGood

/-!
# The comparison map at the longest representative

The actual orbit closure receives restriction from G through the reduced
involution variety. Its normalization is a stationary subalgebra of the
coordinate ring of G with the left regular action.
-/
namespace PhaseTwo.ManuscriptNormal
noncomputable section
open CharTwo CharTwo.Symbol CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.AstraSprint.TheoremD
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open _root_.PhaseTwo.Manuscript.PeterWeyl
open scoped Classical Pointwise TensorProduct DirectSum
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {K A C : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {q : d.SectionData} {a b : F.P} {x y z : A} {m : ℕ}
    [AddCommGroup C] [Module K C] {V : G.Representation C} {f : A →ₗ[K] C}
    {e : C →ₗ[K] K}
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.ManuscriptOrdinary
open CharTwo.Extension.WeylInvolutions

theorem open_longest (red : G.Reductive) (h : q.parameters.RootSpaces) :
    OpenAt F q.representative.n := by
  let r := q.highestRho h
  have hm : r ∈ d.inducedSpace d.rootSum := q.highestRho_mem h
  have hh : d.weights.Highest G.regularL d.rootSum r := q.topSection_high (q.rhoIndex h)
  have hw : F.Implements q.representative.n d.w₀.toLinearMap := q.representative.acts
  apply open_at_minimum red q.representative.inv (q.topSection_ne (q.rhoIndex h)) hh hw
  intro z _ i hi
  have hol := d.regular_split.proj_mem (S := d.inducedSpace d.rootSum)
    (fun t _ => d.inducedSpace_stable _ t) (d.inducedSpace_stable _ z _ hm) i
  have hs := d.inducedSpace_stable _ q.representative.n _ hol
  have he := q.representative.weight (d.regular_split.weight_proj i (G.regularL z r))
  have ht := inducedSpace_height q.big (q.parameters.contracts q.positive) hs he
    (act_ne G _ hi.1)
  rw [q.opposes.reverses q.representative] at ht ⊢
  omega

abbrev embed (red : G.Reductive) (x : Null G) : G.Involutions →ₐ[K] orbit_normal red x :=
  (group_inclusion red x).comp (groupRes red x)

abbrev restrictG (red : G.Reductive) (x : Null G) : A →ₐ[K] orbit_normal red x :=
  (embed red x).comp (Inversion.restrict G.σ)

abbrev mark (red : G.Reductive) (x : Null G) : orbit_normal red x →ₐ[K] K :=
  G.ε.comp (orbit_normal red x).val

theorem equiv (red : G.Reductive) (x : Null G) :
    (G.involutionAction red.smooth).Equivariant (orbit_normal_action red x) (embed red x) := by
  apply equivariant_action.mpr
  intro u a
  exact (Equivariant.on_rep (group_normalization red x).equivariant u (groupRes red x a)).trans
    (congrArg (group_inclusion red x) (Equivariant.on_rep (group_model red x).equiv u a))

theorem eval (red : G.Reductive) (x : Null G) (a : G.Involutions) :
    mark red x (embed red x a) = atE red x a := by
  change G.ε ((groupAction red x).orbitAt (groupPoint red x) (groupRes red x a)) = _
  rw [← G.regular_one,G.regular_apply,orbitAt_eval,inv_one,act_one,AlgHom.id_apply]
  exact (group_model red x).base a

theorem comparison (red : G.Reductive) (h : q.parameters.RootSpaces) (x : Null G)
    (hn : (expPoint red x).val = q.representative.n) :
    Restricts q (orbit_normal_action red x).rep (restrictG red x).toLinearMap
      (mark red x).toLinearMap := by
  constructor
  · intro g a
    change (orbit_normal_action red x).rep.onPoints g (embed red x (Inversion.restrict G.σ a)) =
      embed red x (Inversion.restrict G.σ (G.diagonal g a))
    rw [act_rep,Equivariant.on_act (equiv red x),Equivariant.on_act (G.involution_equivariant red.smooth),
      G.conjugation_act,G.diagonal_apply]
  · intro a
    change mark red x (embed red x (Inversion.restrict G.σ a)) = q.representative.n.eval a
    rw [eval,atE,involutionEval_restrict,hn]
  intro i v hv he
  by_contra hv'
  have ho : OpenAt F (expPoint red x).val := by rw [hn]; exact open_longest red h
  exact open_counit red (expPoint red x).property ho
    ((right_fixed red x _).mp v.property.1) ((high_normal red x v).mpr hv)
    (fun hv₀ => hv' (Subtype.ext hv₀)) he

def PairWeights (d : F.Data) : Prop :=
  ∀ i, d.Dominant i → (∃ b, i = b - d.w₀ b) → ∃ b, d.Dominant b ∧ i = -d.w₀ b + b

end
end PhaseTwo.ManuscriptNormal
