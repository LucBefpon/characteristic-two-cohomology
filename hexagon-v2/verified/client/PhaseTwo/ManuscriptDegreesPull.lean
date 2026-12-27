import PhaseTwo.ManuscriptDegreesRestricted
import CharTwo.HighestBorel

/-! # Pulling back the actual polynomial cochain model and bar cohomology -/

namespace PhaseTwo.ManuscriptDegrees
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 120000

namespace Opposition
open CharTwo.Extension.FaceData CharTwo.Extension2C.ParabolicSubalgebra
open CharTwo.Extension.WeylInvolutions hiding rootVec rootVec_of_pos rootVec_of_neg
open CharTwo.Extension.Rigidity
open CharTwo.Extension2C.ParabolicNonzeroWeights
open PhaseTwo.Manuscript.Parabolic

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {a b c : F.P}

open CharTwo.G2SL4 MvPolynomial

variable (hp : p.RootSpaces) (ht : F.T.SelfCentralizing) (hd : d.NoDouble) (hu : Coherent p)

def pull : G.Q →ₐ[K] G.Q := RestrictedLie.pullQ (equiv hp ht hd hu).toHom G.lieBasis G.lieBasis

theorem at_pull (x : G.lie) (f : G.Q) :
    G.model.atVector x (pull hp ht hd hu f) = G.model.atVector (changeSign hp ht x) f :=
  RestrictedLie.polyAtVector_pullQ (equiv hp ht hd hu).toHom G.lieBasis G.lieBasis x f

theorem pull_involution (f : G.Q) : pull hp ht hd hu (pull hp ht hd hu f) = f := by
  apply sub_eq_zero.mp
  apply (Highest.atVector_eq_zero_iff _).mp
  intro x
  rw [map_sub,at_pull,at_pull,squares_to_id,sub_self]

theorem pull_torus (t : TorusPoints K F.rank) (f : G.Q) :
    pull hp ht hd hu (G.adjoint.act (F.T.τ t) f) =
      G.adjoint.act (F.T.τ (t⁻¹)) (pull hp ht hd hu f) := by
  apply sub_eq_zero.mp
  apply (Highest.atVector_eq_zero_iff _).mp
  intro x
  rw [map_sub,at_pull,Highest.atVector_adjoint_act,Highest.atVector_adjoint_act,
    at_pull,map_inv,inv_inv,anti_torus,map_inv,sub_self]

theorem chain (f : G.Q) :
    G.polyD.d (pull hp ht hd hu f) = pull hp ht hd hu (G.polyD.d f) := by
  rw [←RestrictedLie.polyD_of_group_d,←RestrictedLie.polyD_of_group_d]
  exact RestrictedLie.pullQ_d (equiv hp ht hd hu).toHom _ _ f

def pullClass : G.H →ₐ[K] G.H :=
  G.comparison.symm.toAlgHom.comp ((G.polyD.map G.polyD (pull hp ht hd hu) (chain hp ht hd hu)).comp
    G.comparison.toAlgHom)

def pullCycles : G.polyD.cycles →ₐ[K] G.polyD.cycles :=
  G.polyD.mapCycles G.polyD (pull hp ht hd hu) (chain hp ht hd hu)

theorem pull_cup (z : G.polyD.cycles) :
    pullClass hp ht hd hu (G.cupClass z) = G.cupClass (pullCycles hp ht hd hu z) := by
  apply G.comparison.injective
  rw [pullClass,AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,AlgEquiv.apply_symm_apply,
    AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,cupClass_compare,Differential.map_cls,cupClass_compare]
  rfl

theorem class_involution (x : G.H) : pullClass hp ht hd hu (pullClass hp ht hd hu x) = x := by
  obtain ⟨z,rfl⟩ := G.cupClass_surjective x
  rw [pull_cup,pull_cup]
  apply congrArg G.cupClass
  apply Subtype.ext
  exact pull_involution hp ht hd hu z.val

theorem class_torus (t : TorusPoints K F.rank) (x : G.H) :
    pullClass hp ht hd hu (G.cupAction.act (F.T.τ t) x) =
      G.cupAction.act (F.T.τ (t⁻¹)) (pullClass hp ht hd hu x) := by
  obtain ⟨z,rfl⟩ := G.cupClass_surjective x
  rw [AlgebraAction.Equivariant.on_act G.cup_equivariant,pull_cup,pull_cup,
    AlgebraAction.Equivariant.on_act G.cup_equivariant]
  apply congrArg G.cupClass
  apply Subtype.ext
  change pull hp ht hd hu (G.polyD.cycles.val (G.cycleAction.act _ _)) =
    G.polyD.cycles.val (G.cycleAction.act _ _)
  rw [← AlgebraAction.Equivariant.on_act G.cycle_equivariant,
    ← AlgebraAction.Equivariant.on_act G.cycle_equivariant]
  exact pull_torus hp ht hd hu _ _

theorem class_degree {q : ℕ} {x : G.H} (hx : x ∈ G.Hq q) :
    pullClass hp ht hd hu x ∈ G.Hq q := by
  obtain ⟨z,hz,he⟩ := G.polyD.mem_piece.mp ((G.comparison_mem_iff q x).mpr hx)
  have he' : G.cupClass z = x := G.comparison.injective ((G.cupClass_compare z).trans he)
  rw [←he',pull_cup,←G.comparison_mem_iff,cupClass_compare]
  exact G.polyD.mem_piece.mpr ⟨pullCycles hp ht hd hu z,RestrictedLie.pullQ_homogeneous (equiv hp ht hd hu).toHom
    G.lieBasis G.lieBasis hz,rfl⟩


end Opposition

end
end PhaseTwo.ManuscriptDegrees
