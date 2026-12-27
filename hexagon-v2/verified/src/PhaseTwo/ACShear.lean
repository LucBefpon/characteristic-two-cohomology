import PhaseTwo.ACWordPower
import PhaseTwo.ACFolded

/-!
# Descent of the exceptional involution and the threefold test
-/

namespace CharTwo.PhaseTwo.AC
noncomputable section
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 1000000
open CharTwo.Geometric

variable {K A R U : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} [CommRing R] [Algebra K R] [CommRing U] [Algebra K U]
open _root_.PhaseTwo.Parity

variable {p : Generators G} {L : Type} [CommRing L] [Algebra K L]

theorem shear_relation_map {a b P Q Y Z : R}
    (h : P = Z^2+a*b*P^2+b*Q^2+a*Y^2) (e : R →ₐ[K] L) :
    e P = (e Z)^2+e a*e b*(e P)^2+e b*(e Q)^2+e a*(e Y)^2 := by
  simpa only [map_add,map_mul,map_pow] using congrArg e h

theorem Generators.compare_shear [CharP U 2] (p : Generators G)
    {a b P Q Y Z : R} (h : P = Z^2+a*b*P^2+b*Q^2+a*Y^2)
    {e : R →ₐ[K] L} {α β : L} (hα : α^2 = e a) (hβ : β^2 = e b)
    {g g' : L →ₐ[K] U} (hg : g.comp e = g'.comp e) :
    let x := p.shear (e a) (e b) α β (e P) (e Q) (e Y) (e Z)
    p.Kernel (Point.extend g x * (Point.extend g' x)⁻¹) := by
  intro x
  have he (r : R) : g' (e r) = g (e r) := DFunLike.congr_fun hg.symm r
  unfold x
  rw [p.shear_map,p.shear_map]
  simp only [he]
  apply p.ratio_compare _ _ _ _ (play_zero _ _ _ _) (play_zero _ _ _ _)
  exact play_desc (by rw [← map_pow,hα]) (by rw [← map_pow,hβ])
    (by rw [← map_pow,hα,he]) (by rw [← map_pow,hβ,he])
    (shear_relation_map h (g.comp e))

theorem Generators.Column.shear_eval [CharP R 2] {f : Vec A} (hf : p.Column f)
    (he : evaluate (1 : G.Point K) f = lastVector K) {a b α β P Q Y Z : R}
    (hα : α^2 = a) (hβ : β^2 = b) (h : P = Z^2+a*b*P^2+b*Q^2+a*Y^2) :
    evaluate (p.shear a b α β P Q Y Z) f = testColumn a b P Q Y Z := by
  have hx := hf.ratio (shearWord a b α β P Q Y Z) (folded a b α β 0 0 0)
    (play_zero _ _ _ _) 1
  rw [mul_one,evaluate_one he,play_column hα hβ h] at hx
  exact hx

variable [Algebra.FiniteType K A]

theorem Generators.Detects.realize [CharP R 2] (hd : p.Detects)
    {f : Vec A} (hf : p.Column f) (he : evaluate (1 : G.Point K) f = lastVector K)
    {a b P Q Y Z : R} (h : P = Z^2+a*b*P^2+b*Q^2+a*Y^2) :
    ∃ x : G.Point R, x^2 = 1 ∧ evaluate x f = testColumn a b P Q Y Z := by
  obtain ⟨L,_,_,_,e,α,β,s,hα,hβ⟩ := quartic_extension K a b
  let x := p.shear (e a) (e b) α β (e P) (e Q) (e Y) (e Z)
  obtain ⟨y,hy⟩ := hd.descend s x (fun _ _ _ _ _ _ eq => p.compare_shear h hα hβ eq)
  refine ⟨y,?_,?_⟩
  · apply s.point_injective
    rw [map_pow,map_one,hy]
    exact hd.shear_square ..
  have hx : evaluate x f = testColumn (e a) (e b) (e P) (e Q) (e Y) (e Z) :=
    hf.shear_eval he hα hβ (shear_relation_map h e)
  rw [← hy,evaluate_extend] at hx
  have hh := hx.trans (testColumn_map e.toRingHom a b P Q Y Z).symm
  exact funext fun i => s.inj (congrFun hh i)

theorem Generators.Detects.test {F : Type} [Field F] [Algebra K F] [CharP F 2]
    (hd : p.Detects) {f : Vec A} (hf : p.Column f) (he : evaluate (1 : G.Point K) f = lastVector K)
    (hq : form f = 0) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    Nonempty (Test G a b) := by
  by_cases hn : Nontrivial (Three a b)
  · let := CharP.of_ringHom_of_ne_zero (algebraMap F (Three a b)) 2 (by decide)
    obtain ⟨x,hx,hcol⟩ := hd.realize hf he (universal_shear ha hb)
    exact nonempty_test ha hb f hq x hx hcol
  have := not_nontrivial_iff_subsingleton.mp hn
  exact nonempty_test ha hb f hq (1 : G.Point (Three a b)) (one_pow _)
    (funext fun _ => Subsingleton.elim _ _)

theorem Generators.Detects.rationalTest [CharP K 2]
    (hd : p.Detects) {f : Vec A} (hf : p.Column f) (he : evaluate (1 : G.Point K) f = lastVector K)
    (hq : form f = 0) : Nonempty (RationalTest G) := by
  have hn (i : Fin 2) : parameter K i ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin 2) K) (Imperfect K))).mpr
      (MvPolynomial.X_ne_zero i)
  let := CharP.of_ringHom_of_ne_zero (algebraMap K (Imperfect K)) 2 (by decide)
  exact hd.test hf he hq (hn 0) (hn 1)

end
end CharTwo.PhaseTwo.AC
