import PhaseTwo.ACQuartic
import PhaseTwo.ACFoldedAction

/-!
# From a square identity of matrices to an actual involution

Normalize the word by its value at zero. The square traces a polynomial
path through the identity, invisible to every detecting coefficient.
Consequently the square is identically one in the group.
-/

namespace CharTwo.PhaseTwo.AC
noncomputable section
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 1000000
open CharTwo.Geometric

variable {K A R U : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} [CommRing R] [Algebra K R] [CommRing U] [Algebra K U]
open Polynomial

def Generators.fold (p : Generators G) (a b α β t u v : R) : G.Point R :=
  p.ratio (folded a b α β t u v) (folded a b α β 0 0 0)

theorem Generators.fold_map (p : Generators G) (e : R →ₐ[K] U) (a b α β t u v : R) :
    Point.extend e (p.fold a b α β t u v) =
      p.fold (e a) (e b) (e α) (e β) (e t) (e u) (e v) := by
  rw [Generators.fold,p.ratio_natural,map_folded,map_folded,map_zero]
  rfl

theorem Generators.fold_zero (p : Generators G) (a b α β : R) :
    p.fold a b α β 0 0 0 = 1 := mul_inv_cancel _

variable {p : Generators G}

theorem Generators.Detects.square [CharP R 2] (h : p.Detects) (a b α β t u v : R) :
    p.fold a b α β t u v ^ 2 = 1 := by
  let w := p.fold (C a) (C b) (C α) (C β) (C t * X) (C u * X) (C v * X)
  have hw : p.Kernel (w ^ 2) :=
    p.ratio_square _ _ (play_zero _ _ _ _) (play_twice _ _ _ _ _ _ _)
  have h₀ : Point.extend (atScalar K (0:R)) (w ^ 2) = 1 := by
    rw [map_pow]
    unfold w
    rw [p.fold_map]
    simp only [atScalar_apply,eval_C,eval_mul,eval_X,mul_zero,p.fold_zero,one_pow]
  have he := congrArg (Point.extend (atScalar K (1:R))) (h.curve hw h₀)
  rw [map_pow,map_one] at he
  unfold w at he
  rw [p.fold_map] at he
  simpa only [atScalar_apply,eval_C,eval_mul,eval_X,mul_one] using he

def Generators.shear (p : Generators G) (a b α β P Q Y Z : R) : G.Point R :=
  p.ratio (shearWord a b α β P Q Y Z) (folded a b α β 0 0 0)

theorem Generators.Detects.shear_square [CharP R 2] (h : p.Detects)
    (a b α β P Q Y Z : R) : p.shear a b α β P Q Y Z ^ 2 = 1 :=
  h.square a b α β _ _ _

theorem Generators.shear_map (p : Generators G) (e : R →ₐ[K] U) (a b α β P Q Y Z : R) :
    Point.extend e (p.shear a b α β P Q Y Z) =
      p.shear (e a) (e b) (e α) (e β) (e P) (e Q) (e Y) (e Z) := by
  rw [Generators.shear,p.ratio_natural,map_shearWord,map_folded,map_zero]
  rfl

theorem evaluate_one {f : Vec A} (hf : evaluate (1 : G.Point K) f = lastVector K) :
    evaluate (1 : G.Point R) f = lastVector R := by
  funext i
  have h : G.ε (f i) = lastVector K i := congrFun hf i
  rw [evaluate,Point.one_eval,h]
  fin_cases i <;> simp [lastVector]

theorem evaluate_extend (e : R →ₐ[K] U) (x : G.Point R) (f : Vec A) :
    evaluate (Point.extend e x) f = fun i => e (evaluate x f i) := rfl

theorem testColumn_map {B : Type} [CommRing B] (e : R →+* B) (a b P Q Y Z : R) :
    (fun i => e (testColumn a b P Q Y Z i)) =
      testColumn (e a) (e b) (e P) (e Q) (e Y) (e Z) := by
  funext i
  fin_cases i <;> simp [testColumn]

end
end CharTwo.PhaseTwo.AC
