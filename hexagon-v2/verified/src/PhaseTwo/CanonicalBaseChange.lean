import PhaseTwo.CanonicalCohomology

/-!
# Base change of graded local cohomology

The change-of-field map is detected by all linear coefficients. Every
class is a finite linear combination of classes defined over the
ground field, by truncating a cycle modulo homogeneous boundaries.
-/
namespace PhaseTwo.CanonicalField
noncomputable section
open CharTwo CharTwo.Canonical CharTwo.Bar
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K L R S : Type} [Field K] [Field L] [Algebra K L]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra L S]
    {e : R →+* S} {h : Scalar.Extends K L e}
variable {U : IndexedAlgebra K R ℤ} {V : IndexedAlgebra L S ℤ}
    {n m : ℕ} {i j : ℤ}
variable (p : Compatible h U V)


section Linear
variable {M N : Type} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module L N]

def linearize (L : Type) [Field L] [Algebra K L] [Module L N]
    (f : M →+ N) (hs : ∀ (c : K) x, f (c • x) = algebraMap K L c • f x) :
    L ⊗[K] M →ₗ[L] N :=
  let _ : Module K N := Module.compHom N (algebraMap K L)
  let _ : IsScalarTower K L N := IsScalarTower.of_compHom K L N
  LinearMap.liftBaseChange L (show M →ₗ[K] N from ⟨f,hs⟩)

theorem linearize_tmul (f : M →+ N) (hs : ∀ (c : K) x, f (c • x) = algebraMap K L c • f x)
    (c : L) (x : M) : linearize L f hs (c ⊗ₜ[K] x) = c • f x := by
  let _ : Module K N := Module.compHom N (algebraMap K L)
  let _ : IsScalarTower K L N := IsScalarTower.of_compHom K L N
  exact LinearMap.liftBaseChange_tmul L (show M →ₗ[K] N from ⟨f,hs⟩) c x
end Linear

def Compatible.change (n : ℕ) (j : ℤ) :
    L ⊗[K] LocalCohomology U n j →ₗ[L] LocalCohomology V n j :=
  linearize L (p.localUp n j) p.up_smul

theorem Compatible.change_tmul (c : L) (x : LocalCohomology U n j) :
    p.change n j (c ⊗ₜ[K] x) = c • p.localUp n j x :=
  linearize_tmul _ _ _ _

theorem Compatible.change_slice (u : Module.Dual K L) (x : L ⊗[K] LocalCohomology U n j) :
    p.localDown u n j (p.change n j x) = slice u x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add]
  | tmul c x => rw [p.change_tmul,p.down_up,slice_tmul]

theorem Compatible.change_inj (n : ℕ) (j : ℤ) : Function.Injective (p.change n j) := by
  intro x y he
  exact slice_ext fun u => by rw [← p.change_slice,← p.change_slice,he]

variable [CharP L 2] [IsNoetherianRing R] (T : Internal V)
include T

theorem Compatible.expansion (x : LocalCohomology V n j) :
    ∃ s : Finset (Scalar.Idx K L),
      ∑ i ∈ s, Scalar.basis K L i • p.localUp n j
        (p.localDown ((Scalar.basis K L).coord i) n j x) = x := by
  obtain ⟨x,rfl⟩ := cls_surjective V n j x
  obtain ⟨s,y,hy,he⟩ := p.truncate T x
  let v := fun i => p.cycleUp n j (p.cycleDown ((Scalar.basis K L).coord i) n j x)
  let z := ∑ i ∈ s, Scalar.basis K L i • v i
  have hz : z.val = cut h s (n+1) x.val := by
    unfold z cut
    rw [Submodule.coe_sum]
    exact Finset.sum_congr rfl fun _ _ => rfl
  have eq : cls V n j (x-z) = 0 := by
    apply (cls_zero_iff V _).mpr
    exact ⟨y,hy,by rw [he,← hz];rfl⟩
  rw [map_sub,sub_eq_zero] at eq
  refine ⟨s,Eq.trans ?_ eq.symm⟩
  unfold z
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [p.down_cls,p.up_cls,map_smul]

theorem Compatible.change_bijective (n : ℕ) (j : ℤ) :
    Function.Bijective (p.change n j) := by
  refine ⟨p.change_inj n j,fun x => ?_⟩
  obtain ⟨s,hs⟩ := p.expansion T x
  refine ⟨∑ i ∈ s, Scalar.basis K L i ⊗ₜ[K] p.localDown ((Scalar.basis K L).coord i) n j x,?_⟩
  rw [map_sum]
  exact (Finset.sum_congr rfl fun _ _ => p.change_tmul _ _).trans hs

def Compatible.localEquiv (T : Internal V) (n : ℕ) (j : ℤ) :
    L ⊗[K] LocalCohomology U n j ≃ₗ[L] LocalCohomology V n j :=
  LinearEquiv.ofBijective _ (p.change_bijective T n j)

end
end PhaseTwo.CanonicalField
