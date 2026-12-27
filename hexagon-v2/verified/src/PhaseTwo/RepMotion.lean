import PhaseTwo.RepRationalKernel

/-!
# Points and derivatives on a translated orbit closure

Work with the same quotient algebras throughout. Move only the
points used to test the maps.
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
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open CharTwo.AstraSprint.TheoremD
open CharTwo.AffineGroup.AlgebraAction CharTwo.ExtensionA204.IntegrationDischarge
open _root_.PhaseTwo.Orbit
open Module

variable {B C : Type} [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {X : G.AlgebraAction B} {x : B →ₐ[K] K} {Y : G.AlgebraAction C} {y : C →ₐ[K] K}

def move (X : G.AlgebraAction B) (x : B →ₐ[K] K) (g : G.Point K) : B →ₐ[K] K :=
  g.eval.comp (X.orbitAt x)

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem move_mul (X : G.AlgebraAction B) (x : B →ₐ[K] K) (g h : G.Point K) :
    move X (move X x h) g = move X x (g * h) := by
  apply AlgHom.ext
  intro b
  simp only [move,AlgHom.comp_apply,orbitAt_eval,mul_inv_rev,act_mul]

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem move_injective (hi : Function.Injective (X.orbitAt x)) (g : G.Point K) :
    Function.Injective (X.orbitAt (move X x g)) := by
  have he : move X x g = x.comp (X.act g⁻¹) := AlgHom.ext (X.orbitAt_eval x g)
  intro a b hab
  rw [orbitAt_translate he,orbitAt_translate he] at hab
  have hc (x : A) : G.rightPull g⁻¹ (G.rightPull g x) = x := by
    rw [← AlgHom.comp_apply,← rightPull_mul,inv_mul_cancel,rightPull_one,AlgHom.id_apply]
  exact hi ((hc _).symm.trans ((congrArg (G.rightPull g⁻¹) hab).trans (hc _)))

theorem move_model (s : G.Smooth) {π : B →ₐ[K] C} (m : Model X x Y y π)
    (g : G.Point K) {p : B →ₐ[K] K} (hp : ∀ b, g.eval (X.orbitAt x b) = p b) :
    Model X p Y (move Y y g) π := by
  refine ⟨m.onto,m.equiv,?_,move_injective m.inj g⟩
  intro b
  rw [move,AlgHom.comp_apply,compare_pull (G.separating_of_smooth s) m.equiv m.base,hp b]

theorem moved_cone_model (red : G.Reductive) (x : Null G) (g : G.Point K) :
    let Y := closureAction red.smooth x.property
    Model (G.coneAction red.smooth) (coneEval (tr x g).val (tr x g).property)
      Y (move Y (atRep x.property) g) (quotient x.property) :=
  move_model red.smooth (cone_model red.smooth x.property) g (pull_apply red x g)

theorem moved_group_model (red : G.Reductive) (x : Null G) (g : G.Point K) :
    let Y := groupAction red x
    Model (G.involutionAction red.smooth) (atE red (tr x g))
      Y (move Y (groupPoint red x) g) (groupRes red x) :=
  move_model red.smooth (group_model red x) g (groupPull_apply red x g)

theorem paired_detects (red : G.Reductive) (x : Null G) (g : G.Point K)
    (ho : OpenAt F (expPoint red (tr x g)).val) :
    let X := closureAction red.smooth x.property
    let Y := groupAction red x
    X.BorelDetects (move X (atRep x.property) g) F ∧
    Y.BorelDetects (move Y (groupPoint red x) g) F := by
  intro X Y
  have m := moved_cone_model red x g
  have n := moved_group_model red x g
  have sep := G.separating_of_smooth red.smooth
  constructor
  · intro b hb
    obtain ⟨a,rfl⟩ := m.onto b
    apply orbit_separates red.smooth m.inj
    apply dense_of_open red ho
    intro k l hl he
    have h := hb l hl
    rw [compare_pull sep m.equiv m.base] at h ⊢
    change l.eval (pull red (tr x g) a) = 0 at h
    change k.eval (pull red (tr x g) a) = 0
    rw [pull_apply]
    rwa [pull_apply,tr_pair red _ he] at h
  intro b hb
  obtain ⟨a,rfl⟩ := n.onto b
  apply orbit_separates red.smooth n.inj
  apply dense_of_open red ho
  intro k l hl he
  have h := hb l hl
  rw [compare_pull sep n.equiv n.base] at h ⊢
  change l.eval (groupPull red (tr x g) a) = 0 at h
  change k.eval (groupPull red (tr x g) a) = 0
  rw [groupPull_apply]
  rwa [groupPull_apply,tr_pair red _ he] at h


end PhaseTwo.Rep
