import CanonicalOrbitCovariant

/-!
# Rational action on the base and the relative trace

Use the actual first-invariant action and the normalization's
model action. The intertwiner identity holds on all test algebras.
-/

namespace CanonicalOrbit
noncomputable section
open CharTwo CharTwo.Canonical CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.TheoremD
open CharTwo.AstraSprint.Lines (Null)
open CharTwo.AstraSprint.Levi CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open CharTwo.Extension.Splitting CharTwo.ExtensionA204.OrbitAndOrdinary
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.FaceData CharTwo.Extension
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.DefectGood
open _root_.PhaseTwo.ManuscriptOrbit _root_.PhaseTwo.Chart _root_.PhaseTwo.ManuscriptVolume
open _root_.PhaseTwo.OrbitFieldStabilizer
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 190000

variable {K A : Type} [Field K] [IsAlgClosed K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag}
    (red : G.Reductive) (x : Null G)

open CharTwo.Vertex.Injective
open _root_.PhaseTwo.ManuscriptVolume (Perfect Dilated)
open CharTwo.Vertex.Duality (Degree)

variable {d : F.Data} {J : Finset F.P} {D : ℕ} {j : ℤ}

open CharTwo.Vertex.Free (System)
open _root_.PhaseTwo.ManuscriptVolume (twistB twistB_part twistB_incl)
open CharTwo.ExtensionA204.FaceAndDoubleRees

abbrev baseAction : G.AlgebraAction (lieRing red x) :=
  firstAction (lieAct red x) red.smooth

theorem incl_act (g : G.Point K) (b : lieRing red x) :
    (ringAction red x).act g (incl red x b) = incl red x ((baseAction red x).act g b) := by
  change (ringAction red x).act g (inj red x b.val) = inj red x ((baseAction red x).act g b).val
  exact (Equivariant.on_act (inclusion_equivariant (lieAct red x) (atRep x.property) red.smooth)
    g b.val).trans (congrArg (inj red x) (Equivariant.on_act
      (first_equivariant (lieAct red x) red.smooth) g b))

theorem twist_act (g : G.Point K) (c : Kˣ) (b : lieRing red x) :
    twistB red x c ((baseAction red x).act g b) =
      (baseAction red x).act g (twistB red x c b) := by
  apply incl_inj red x
  rw [← twistB_incl,← incl_act,scale_act,twistB_incl,incl_act]

theorem base_graded : Graded (baseIndex red x) (baseAction red x) := by
  intro g i b hb
  rw [base_degree] at hb ⊢
  intro c
  rw [twist_act,hb,map_smul]

variable (d : F.Data)

include d in
theorem base_fixed {v : Omega (baseIndex red x) D j} (hv : Generates v) (g : G.Point K) :
    (base_graded red x).omegaAction D j g v = v := by
  by_cases hn : v = 0
  · rw [hn,map_zero]
  have hzero : ∀ b ∈ (baseIndex red x).space 0, ∃ c : K, b = c • (1 : lieRing red x) := by
    intro b hb
    obtain ⟨c,hc⟩ := ordinaryConnected red x _ (scale_part hb)
    refine ⟨c,incl_inj red x ?_⟩
    rw [map_smul,map_one,← Algebra.algebraMap_eq_smul_one,hc]
  obtain ⟨χ,hχ,htr⟩ := hv.character hn hzero (base_graded red x)
  have ht (t : G.Point K) (ht : ∀ a, t*a = a*t) : χ t = 1 := by
    apply htr
    intro b
    exact incl_inj red x ((incl_act red x t b).symm.trans (central_trivial red x t ht _))
  rw [hχ,(d.adjoint_characters red).1 χ ht,one_smul]

include d in
theorem trace_test :
    letI := (incl red x).toAlgebra
    letI : IsScalarTower K (lieRing red x) (S red x) :=
      IsScalarTower.of_algebraMap_eq fun c => ((incl red x).commutes c).symm
    ∀ t : S red x →ₗ[lieRing red x] lieRing red x, Perfect t →
      (∀ c z, t (scale red x c z) = (↑(c^j) : K) • twistB red x c (t z)) →
      (ringAction red x).rep.TestMap (baseAction red x).rep (t.restrictScalars K) := by
  let := (incl red x).toAlgebra
  let : IsScalarTower K (lieRing red x) (S red x) :=
    IsScalarTower.of_algebraMap_eq fun c => ((incl red x).commutes c).symm
  intro t ht hd
  let := (normal red x).target
  have hzero : ∀ a : S red x, (∀ c, scale red x c a = a) →
      ∃ b : K, algebraMap K (S red x) b = a := by
    intro a ha
    apply ordinaryConnected red x
    intro c
    rw [ha,zpow_zero,Units.val_one,one_smul]
  have htr : ∀ χ : G.Point K →* K,
      (∀ g, (∀ z, (ringAction red x).act g z = z) → χ g = 1) → ∀ g, χ g = 1 := by
    intro χ hχ
    exact (d.adjoint_characters red).1 χ fun g hg => hχ g (central_trivial red x g hg)
  have h := relative_invariant hzero ht hd (ringAction red x) (baseAction red x)
    (incl_inj red x) (scale_act red x) (twist_act red x) (incl_act red x) htr
  apply (Representation.intertwines_test _ _ _).mp
  apply (Representation.intertwines_points (G.separating_of_smooth red.smooth) _ _ _).mpr
  intro g z
  rw [AlgebraAction.act_rep,AlgebraAction.act_rep]
  exact (h g z).symm

#print axioms CanonicalOrbit.base_fixed
#print axioms CanonicalOrbit.trace_test

end
end CanonicalOrbit
