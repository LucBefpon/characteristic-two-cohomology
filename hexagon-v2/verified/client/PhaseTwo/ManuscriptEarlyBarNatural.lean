import PhaseTwo.ManuscriptEarlyBarUniversal
import PhaseTwo.ManuscriptEarlyBarComparison
import CharTwo.BarNaturality

/-! # Naturality in Lemma 4.1 for arbitrary restricted Lie homomorphisms -/

namespace PhaseTwo.Manuscript.Bar
noncomputable section
open CharTwo CharTwo.G2SL4
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K W : Type} [Field K] [CharP K 2] [AddCommGroup W] [Module K W]
  {n : ℕ} (P : RestrictedLie K W) (e : Module.Basis (Fin n) K W)

open CharTwo.Bar MvPolynomial

variable {W' : Type} [AddCommGroup W'] [Module K W'] {m : ℕ}
  (Q : RestrictedLie K W') (e' : Module.Basis (Fin m) K W') (f : P.Hom Q)

def envelopingMap : U P e →ₐ[K] U Q e' :=
  universal P e ((gen Q e').comp f.toLinearMap) (fun x =>
    (gen_square Q e' (f x)).trans (congrArg (gen Q e') (f.map_rsq x).symm))

theorem envelopingMap_gen (x : W) :
    envelopingMap P e Q e' f (gen P e x) = gen Q e' (f x) :=
  extend_gen P e ((gen Q e').comp f.toLinearMap) x

theorem envelopingMap_aug (a : U P e) :
    aug Q e' (envelopingMap P e Q e' f a) = aug P e a := by
  have he : (aug Q e').comp (envelopingMap P e Q e' f) = aug P e := by
    apply alg_ext
    intro x
    rw [AlgHom.comp_apply,envelopingMap_gen,aug_gen,aug_gen]
  exact DFunLike.congr_fun he a

def idealMap : I P e →ₙₐ[K] I Q e' :=
  augmentationMap (envelopingMap P e Q e' f) (envelopingMap_aug P e Q e' f)

def matrix (i : Fin n) (j : Fin m) := e'.repr (f (e i)) j

theorem matrix_eval (x : W) (p : MvPolynomial (Fin m) K) :
    (law P e).atVector x (substitute (matrix P e Q e' f) p) =
      (law Q e').atVector (f x) p :=
  (law P e).pull_eval (law Q e') f.toLinearMap x p

theorem idealMap_basis (i : Fin n) :
    idealMap P e Q e' f ((restricted P e).v i) =
      ∑ j, matrix P e Q e' f i j • (restricted Q e').v j := by
  have h : idealMap P e Q e' f ((restricted P e).v i) = incl Q e' (f (e i)) :=
    Subtype.ext (envelopingMap_gen P e Q e' f (e i))
  rw [h]
  conv => lhs; rw [← e'.sum_repr (f (e i)),map_sum]
  simp only [map_smul]
  rfl

theorem chain (p : MvPolynomial (Fin m) K) :
    (law P e).D.d (substitute (matrix P e Q e' f) p) =
      substitute (matrix P e Q e' f) ((law Q e').D.d p) :=
  substitute_chain (restricted P e).v (restricted Q e').v (idealMap P e Q e' f)
    (matrix P e Q e' f) (idealMap_basis P e Q e' f) (law P e).D (law Q e').D
    (restricted P e).squareCompatible (restricted Q e').squareCompatible
    (PBW.diagonal_surjective _ (presentation Q e')) p

theorem lemma4_1_natural (x : Resolution.Ext (aug Q e')) :
    lemma4_1 P e (Resolution.restrictExt (envelopingMap P e Q e' f)
      (envelopingMap_aug P e Q e' f) x) =
    (law Q e').D.map (law P e).D (substitute (matrix P e Q e' f))
      (chain P e Q e' f) (lemma4_1 Q e' x) := by
  obtain ⟨x,rfl⟩ := (Resolution.extEquiv (aug Q e')).surjective x
  rw [Resolution.restrictExt_natural,lemma4_1_extEquiv,lemma4_1_extEquiv]
  exact comparison_natural (restricted P e).v (restricted Q e').v (idealMap P e Q e' f)
    (matrix P e Q e' f) (idealMap_basis P e Q e' f) (law P e).D (law Q e').D
    (restricted P e).squareCompatible (restricted Q e').squareCompatible
    (presentation P e) (presentation Q e') x

end
end PhaseTwo.Manuscript.Bar
