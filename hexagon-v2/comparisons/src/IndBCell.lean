import CharTwo.SymbolBiaction
import CharTwo.VertexOrbitOpenCartesian
import CharTwo.VertexSchemeHom

/-!
Products of two affine subgroups. The multiplication map is treated
as a map of functors on all test rings. Density and uniqueness of
factorisation will be proved separately for U and B⁻.
-/
noncomputable section
namespace IndB.Cell
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A B C R S : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
  [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
  {G : AffineGroup K A} {U : AffineGroup K C} {D : AffineGroup K B}

/-- Specialise the left factor while keeping the second generic. -/
def atLeft (B : Type) [CommRing B] [Algebra K B] (x : U.Point K) :
    C ⊗[K] B →ₐ[K] B := productMap (base B x).eval (AlgHom.id K B)

theorem both_left (x : U.Point K) (y : D.Point K) (z : C ⊗[K] B) :
    y.eval (atLeft B x z) = productMap x.eval y.eval z := by
  rw [atLeft,product_apply]
  have h : y.eval.comp (base B x).eval = x.eval := AlgHom.ext fun _ => y.eval.commutes _
  rw [h,AlgHom.comp_id]

theorem both_right (x : U.Point K) (y : D.Point K) (z : C ⊗[K] B) :
    x.eval (specialize C y z) = productMap x.eval y.eval z := by
  rw [specialize,product_apply]
  have h : x.eval.comp (base C y).eval = y.eval := AlgHom.ext fun _ => x.eval.commutes _
  rw [h,AlgHom.comp_id]

theorem product_ext (hu : U.separating) (hd : D.separating) {z w : C ⊗[K] B}
    (h : ∀ (x : U.Point K) (y : D.Point K),
      productMap x.eval y.eval z = productMap x.eval y.eval w) : z = w :=
  hd.specialize_ext fun y => hu fun x =>
    (both_right x y z).trans ((h x y).trans (both_right x y w).symm)

theorem product_domain [IsDomain C] [IsDomain B] (hu : U.separating) (hd : D.separating) :
    IsDomain (C ⊗[K] B) := by
  have hne (z : C ⊗[K] B) (hz : z ≠ 0) : ∃ x : U.Point K, atLeft B x z ≠ 0 := by
    by_contra! h
    apply hz
    apply product_ext hu hd
    intro x y
    rw [←both_left,h,map_zero,map_zero]
  refine (isDomain_iff_noZeroDivisors_and_nontrivial _).mpr ⟨⟨?_⟩,⟨⟨0,1,fun e => zero_ne_one (α := B)
    ((map_zero (atLeft B (1 : U.Point K))).symm.trans
      ((congrArg (atLeft B (1 : U.Point K)) e).trans (map_one _)))⟩⟩⟩
  intro z w h
  by_contra! hn
  obtain ⟨x,hx⟩ := hne z hn.1
  obtain ⟨x',hx'⟩ := hne w hn.2
  apply mul_ne_zero hx hx'
  apply hd
  intro y
  rw [map_mul,both_left,both_left,←both_right,←both_right,map_zero]
  have he : specialize C y z * specialize C y w = 0 := by rw [←map_mul,h,map_zero]
  rcases mul_eq_zero.mp he with e | e
  · rw [e,map_zero,zero_mul]
  rw [e,map_zero,mul_zero]

variable (i : U.Hom G) (j : D.Hom G)

def mult (u : U.Point R) (b : D.Point R) := i.point u * j.point b

def pull : A →ₐ[K] C ⊗[K] B :=
  (mult i j (⟨includeLeft⟩ : U.Point (C ⊗[K] B)) ⟨includeRight⟩).eval

theorem mult_ext (u : U.Point R) (b : D.Point R) (f : R →ₐ[K] S) :
    Point.extend f (mult i j u b) = mult i j (Point.extend f u) (Point.extend f b) := by
  rw [mult,map_mul]
  rfl

theorem eval_pull (u : U.Point R) (b : D.Point R) :
    (productMap u.eval b.eval).comp (pull i j) = (mult i j u b).eval := by
  change (Point.extend (productMap u.eval b.eval)
    (mult i j (⟨includeLeft⟩ : U.Point (C ⊗[K] B)) ⟨includeRight⟩)).eval = _
  rw [mult_ext]
  exact congrArg Point.eval (congrArg₂ (mult i j)
    (Point.ext (AlgHom.ext (product_left _ _))) (Point.ext (AlgHom.ext (product_right _ _))))

theorem eval_pull_apply (u : U.Point R) (b : D.Point R) (x : A) :
    productMap u.eval b.eval (pull i j x) = (mult i j u b).eval x :=
  DFunLike.congr_fun (eval_pull i j u b) x

theorem split (f : C ⊗[K] B →ₐ[K] R) :
    ∃ (u : U.Point R) (b : D.Point R), f = productMap u.eval b.eval := by
  refine ⟨⟨f.comp includeLeft⟩,⟨f.comp includeRight⟩,AlgHom.ext ?_⟩
  intro x
  induction x using TensorProduct.inductionOn with
  | add z w hz hw => rw [map_add,map_add,hz,hw]
  | tmul c b =>
    rw [productMap_apply_tmul]
    change f _ = f (c ⊗ₜ[K] (1:B)) * f ((1:C) ⊗ₜ[K] b)
    rw [←map_mul,tmul_mul_tmul,mul_one,one_mul]

def Unique : Prop :=
  ∀ {R : Type} [CommRing R] [Algebra K R] {u v : U.Point R} {b c : D.Point R},
    mult i j u b = mult i j v c → u = v ∧ b = c

theorem mono (h : Unique i j) (f g : C ⊗[K] B →ₐ[K] R)
    (he : f.comp (pull i j) = g.comp (pull i j)) : f = g := by
  obtain ⟨u,b,rfl⟩ := split (U := U) (D := D) f
  obtain ⟨v,c,rfl⟩ := split (U := U) (D := D) g
  rw [eval_pull,eval_pull] at he
  obtain ⟨rfl,rfl⟩ := h (Point.ext he)
  rfl

end IndB.Cell
