import PhaseTwo.ManuscriptPicardLocusAction
import PhaseTwo.RepDScalarDescent
import PhaseTwo.ManuscriptLateConstantRank

/-!
# Translation identifies every geometric fiber with the kernel

The inverse morphism is obtained from the difference at the universal
point of the fiber. Freeness is checked on the universal point of the
group, so this is an isomorphism of the entire fiber rings.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000

open CharTwo CharTwo.AffineGroup Algebra.TensorProduct

variable {K L A B R T D : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] [CommRing T] [Algebra K T] [CommRing D] [Algebra K D]
    {N : AffineGroup K B}

open OrbitOpen Rep

namespace Action

variable {M : Action N A} {f : R →ₐ[K] A}

section

variable [Algebra L T] [IsScalarTower K L T]

def orbit (M : Action N A) (x : A →ₐ[K] L) (z : N.Point T) : A →ₐ[K] T :=
  M.act z ((IsScalarTower.toAlgHom K L T).comp x)

theorem orbit_over (ho : M.Over f) (x : A →ₐ[K] L) (z : N.Point T) :
    (M.orbit x z).comp f = (IsScalarTower.toAlgHom K L T).comp (x.comp f) :=
  AlgHom.ext fun r => ho T z _ r

theorem orbit_injective (hf : M.Free) (x : A →ₐ[K] L) :
    Function.Injective (M.orbit (T := T) x) := fun _ _ he => hf _ _ _ _ he

theorem orbit_extend [Algebra L D] [IsScalarTower K L D] (M : Action N A)
    (x : A →ₐ[K] L) (z : N.Point T) (g : T →ₐ[L] D) :
    (g.restrictScalars K).comp (M.orbit x z) = M.orbit x (Point.extend (g.restrictScalars K) z) := by
  rw [orbit,M.natural,orbit]
  exact congrArg (M.act _) (AlgHom.ext fun a => g.commutes (x a))

end

abbrev Fiber (f : R →ₐ[K] A) (y : L ⊗[K] R →ₐ[L] L) :=
  fiberRing (extensionMap L f) y

def member (f : R →ₐ[K] A) (y : L ⊗[K] R →ₐ[L] L) : A →ₐ[K] Fiber f y :=
  Scalar.restrict L (fiberQuot (extensionMap L f) y)

theorem member_over (y : L ⊗[K] R →ₐ[L] L) :
    (member f y).comp f = (IsScalarTower.toAlgHom K L _).comp (Scalar.restrict L y) := by
  apply AlgHom.ext
  intro r
  change fiberQuot (extensionMap L f) y ((1:L) ⊗ₜ[K] f r) =
    algebraMap L _ (y ((1:L) ⊗ₜ[K] r))
  rw [← extensionMap_right L f,fiberQuot_apply]

theorem member_ext [Algebra L T] [IsScalarTower K L T] {y : L ⊗[K] R →ₐ[L] L}
    (g h : Fiber f y →ₐ[L] T)
    (he : (g.restrictScalars K).comp (member f y) = (h.restrictScalars K).comp (member f y)) :
    g = h := by
  let q := fiberQuot (extensionMap L f) y
  have hh : g.comp q = h.comp q := Scalar.ext L (fun a => DFunLike.congr_fun he a)
  apply AlgHom.ext
  intro x
  obtain ⟨a,rfl⟩ := fiberQuot_surjective _ _ x
  exact DFunLike.congr_fun hh a

theorem member_lift [Algebra L T] [IsScalarTower K L T]
    {y : L ⊗[K] R →ₐ[L] L} {x : A →ₐ[K] T}
    (he : x.comp f = (IsScalarTower.toAlgHom K L T).comp (Scalar.restrict L y)) :
    ∃ g : Fiber f y →ₐ[L] T, (g.restrictScalars K).comp (member f y) = x := by
  have h : (Algebra.ofId L T).comp y = (Scalar.extend L x).comp (extensionMap L f) := by
    apply Scalar.ext L
    intro r
    rw [AlgHom.comp_apply,AlgHom.comp_apply,extensionMap_right,Scalar.extend_one]
    exact DFunLike.congr_fun he.symm r
  obtain ⟨g,⟨_,hg⟩,_⟩ := (fiberCartesian (extensionMap L f) y).lift _ _ h
  refine ⟨g,AlgHom.ext fun a => ?_⟩
  exact (DFunLike.congr_fun hg ((1:L) ⊗ₜ[K] a)).trans (Scalar.extend_one L x a)

theorem fiber_iso (ho : M.Over f) (ht : M.Fibers f) (hf : M.Free)
    {y : L ⊗[K] R →ₐ[L] L} {x : A →ₐ[K] L} (hx : x.comp f = Scalar.restrict L y) :
    Nonempty (Fiber f y ≃ₐ[L] L ⊗[K] B) := by
  let D := Fiber f y
  let E := L ⊗[K] B
  let z : N.Point E := ⟨up L⟩
  let g := (IsScalarTower.toAlgHom K L D).comp x
  have hg : g.comp f = (member f y).comp f := by
    rw [member_over,← hx]
    rfl
  obtain ⟨t,ht⟩ := ht D g (member f y) (fun r => DFunLike.congr_fun hg r)
  change M.orbit x t = member f y at ht
  obtain ⟨φ,hφ⟩ := member_lift (y := y) ((orbit_over ho x z).trans (by rw [hx]))
  let ψ := Scalar.extend L t.eval
  have hψ : Point.extend (ψ.restrictScalars K) z = t :=
    Point.ext (AlgHom.ext fun b => Scalar.extend_one L t.eval b)
  have hψφ : ψ.comp φ = AlgHom.id L D := by
    apply member_ext
    change (ψ.restrictScalars K).comp ((φ.restrictScalars K).comp (member f y)) = member f y
    rw [hφ,M.orbit_extend,hψ,ht]
  have hφψ : φ.comp ψ = AlgHom.id L E := by
    have he : Point.extend (φ.restrictScalars K) t = z := by
      apply orbit_injective hf x
      rw [← M.orbit_extend,ht,hφ]
    apply Scalar.ext L
    intro b
    change φ (Scalar.extend L t.eval ((1:L) ⊗ₜ[K] b)) = _
    rw [Scalar.extend_one]
    exact congrArg (fun u => u.eval b) he
  exact ⟨AlgEquiv.ofAlgHom φ ψ hφψ hψφ⟩

end Action
end PhaseTwo.ManuscriptPicard.Unipotent
