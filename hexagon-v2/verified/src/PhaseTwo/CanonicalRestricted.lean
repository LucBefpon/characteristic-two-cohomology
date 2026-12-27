import PhaseTwo.CanonicalExtract
import PhaseTwo.CanonicalAdvance

/-!
# Restriction of the full resolution

After restricting the scalars to the small algebra, each coinduced
term is injective again. Evaluation at 1 and linear extension over the
small field give a direct proof of Baer's criterion.
-/
namespace PhaseTwo.CanonicalField
noncomputable section
open CharTwo CharTwo.Canonical CharTwo.Bar
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K L R S : Type} [Field K] [Field L] [Algebra K L]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra L S]
    {e : R →+* S} (h : Scalar.Extends K L e)

include h in
theorem restricted_injective (n : ℕ) :
    let _ : Module R (I L S (n+1)) := Module.compHom _ e
    IsInjectiveModule R (I L S (n+1)) := by
  let _ : Module R (I L S (n+1)) := Module.compHom _ e
  let _ : Module K (I L S n) := Module.compHom _ (algebraMap K L)
  apply Vertex.Injective.baer_iff.mp
  intro J f
  let F : (J.restrictScalars K) →ₗ[K] I L S n := {
    toFun a := atArg L S n (f a) 1
    map_add' a b := congrArg (fun z => atArg L S n z 1) (f.map_add a b)
    map_smul' c a := by
      have he : f (c • a) = (algebraMap K L c) • f a := by
        change f ((c • (show J from a))) = _
        rw [← IsScalarTower.algebraMap_smul R,map_smul]
        change e (algebraMap K R c) • f a = _
        rw [h.scalar,IsScalarTower.algebraMap_smul S]
      rw [he,at_scalar]
      rfl }
  obtain ⟨g,hg⟩ := LinearMap.exists_extend F
  let u : R →ₛₗ[algebraMap K L] I L S n :=
    ⟨g.toAddMonoidHom,fun c a => g.map_smul c a⟩
  refine ⟨Coind.ofLin (prolong h u),fun a => ?_⟩
  apply up_ext h
  intro b
  change atArg L S n (f a) (e b) = prolong h u (e b * e a.val)
  rw [← map_mul e,prolong_base]
  have he := LinearMap.congr_fun hg (b • a)
  change g (b*a.val) = atArg L S n (f (b • a)) 1 at he
  rw [map_smul] at he
  change g (b*a.val) = atArg L S n (e b • f a) 1 at he
  rw [at_smul,one_mul] at he
  exact he.symm

end
end PhaseTwo.CanonicalField
