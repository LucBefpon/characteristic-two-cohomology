import PhaseTwo.ACLift

/-!
# Descent after freely adjoining two square roots

The quartic algebra need not be reduced. Its two copies in a second
quartic extension enforce descent by comparison of the four coefficients.
The comparison of their points is infinitesimal, so the cotangent test
suffices to descend a group word.
-/

namespace CharTwo.PhaseTwo.AC
noncomputable section
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 1000000
open CharTwo.Geometric

variable {K A R U : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} [CommRing R] [Algebra K R] [CommRing U] [Algebra K U]
open CharTwo.ExtensionA204.ChowObstruction

variable {L : Type} [CommRing L] [Algebra K L]

structure SquareExtension (e : R →ₐ[K] L) : Prop where
  inj : Function.Injective e
  square : ∀ z : L, ∃ r : R, z^2 = e r
  descend : ∀ z : L, (∀ (U : Type) [CommRing U] [Algebra K U] [CharP U 2],
    ∀ g h : L →ₐ[K] U, g.comp e = h.comp e → g z = h z) → ∃ r : R, e r = z

theorem quartic_extension (K : Type) [Field K] [Algebra K R] [CharP R 2] (a b : R) :
    ∃ (L : Type) (_ : CommRing L) (_ : Algebra K L) (_ : CharP L 2) (e : R →ₐ[K] L)
      (α β : L), SquareExtension e ∧ α^2 = e a ∧ β^2 = e b := by
  let L := InsepQuartic R a b
  let r := algebraMap R L
  let : Algebra K L := (r.comp (algebraMap K R)).toAlgebra
  let e : R →ₐ[K] L := { r with commutes' := fun _ => rfl }
  have hi : Function.Injective r := by
    intro x y h
    have := congrArg InsepQuartic.c0 h
    simpa only [r,L,InsepQuartic.algebraMap_apply] using this
  let := charP_of_injective_algebraMap hi 2
  let α : L := ⟨0,1,0,0⟩
  let β : L := ⟨0,0,1,0⟩
  refine ⟨L,inferInstance,inferInstance,inferInstance,e,α,β,⟨hi,?_,?_⟩,?_,?_⟩
  · intro z
    exact ⟨_,InsepQuartic.sq_eq_algebraMap z⟩
  · intro z hz
    let U := InsepQuartic L (r a) (r b)
    let s := algebraMap L U
    let : Algebra K U := (s.comp (algebraMap K L)).toAlgebra
    let g : L →ₐ[K] U := { s with commutes' := fun _ => rfl }
    let t : L →+* U := InsepQuartic.map r
    have ht (x : R) : t (r x) = s (r x) := by
      change InsepQuartic.map r (algebraMap R (InsepQuartic R a b) x) =
        algebraMap L (InsepQuartic L (r a) (r b)) (r x)
      conv_lhs => rw [InsepQuartic.algebraMap_apply (a := a) (b := b) x]
      conv_rhs => rw [InsepQuartic.algebraMap_apply (a := r a) (b := r b) (r x)]
      change (⟨r x,r 0,r 0,r 0⟩ : InsepQuartic L (r a) (r b)) = ⟨r x,0,0,0⟩
      rw [map_zero]
    let h : L →ₐ[K] U := { t with commutes' := fun k => ht (algebraMap K R k) }
    have hi' : Function.Injective s := by
      intro x y hy
      have := congrArg InsepQuartic.c0 hy
      simpa only [s,U,InsepQuartic.algebraMap_apply] using this
    let := charP_of_injective_algebraMap hi' 2
    have he : t z = s z := hz U h g (AlgHom.ext fun x => ht x)
    have he' := congrArg InsepQuartic.c0 he
    change r z.c0 = (algebraMap L (InsepQuartic L (r a) (r b)) z).c0 at he'
    rw [InsepQuartic.algebraMap_apply (a := r a) (b := r b) z] at he'
    exact ⟨z.c0,he'⟩
  · rw [InsepQuartic.sq_eq_algebraMap]
    change algebraMap R L (InsepQuartic.sqMap α) = algebraMap R L a
    simp [α,InsepQuartic.sqMap]
  · rw [InsepQuartic.sq_eq_algebraMap]
    change algebraMap R L (InsepQuartic.sqMap β) = algebraMap R L b
    simp [β,InsepQuartic.sqMap]

variable {e : R →ₐ[K] L}

theorem SquareExtension.point_injective (s : SquareExtension e) :
    Function.Injective (Point.extend e : G.Point R → G.Point L) := by
  intro x y he
  exact Point.ext (AlgHom.ext fun a =>
    s.inj (congrArg (fun p : G.Point L => p.eval a) he))

theorem SquareExtension.point (s : SquareExtension e) (x : G.Point L)
    (hx : ∀ (U : Type) [CommRing U] [Algebra K U] [CharP U 2],
      ∀ g h : L →ₐ[K] U, g.comp e = h.comp e → Point.extend g x = Point.extend h x) :
    ∃ y : G.Point R, Point.extend e y = x := by
  have hd (a : A) : ∃ r : R, e r = x.eval a := by
    apply s.descend
    intro U _ _ _ g h he
    exact congrArg (fun p : G.Point U => p.eval a) (hx U g h he)
  choose y hy using hd
  let f : A →ₐ[K] R :=
    { toFun := y
      map_one' := s.inj (by rw [hy,map_one,map_one])
      map_mul' := fun a b => s.inj (by rw [hy,map_mul,map_mul,hy,hy])
      map_zero' := s.inj (by rw [hy,map_zero,map_zero])
      map_add' := fun a b => s.inj (by rw [hy,map_add,map_add,hy,hy])
      commutes' := fun k => s.inj (by rw [hy,AlgHom.commutes,AlgHom.commutes]) }
  exact ⟨⟨f⟩,Point.ext (AlgHom.ext hy)⟩

theorem SquareExtension.congruent [CharP U 2] (s : SquareExtension e)
    {g h : L →ₐ[K] U} (he : g.comp e = h.comp e) (x : G.Point L) :
    reduce (nilradical U) (Point.extend g x) = reduce (nilradical U) (Point.extend h x) := by
  rw [reduce_eq]
  intro a
  rw [mem_nilradical]
  refine ⟨2,?_⟩
  obtain ⟨r,hr⟩ := s.square (x.eval a)
  rw [Point.extend_eval,Point.extend_eval,sub_pow_char,← map_pow g,← map_pow h,hr]
  exact sub_eq_zero.mpr (DFunLike.congr_fun he r)

theorem Generators.Detects.descend [Algebra.FiniteType K A] {p : Generators G}
    (h : p.Detects) (s : SquareExtension e) (x : G.Point L)
    (hx : ∀ (U : Type) [CommRing U] [Algebra K U] [CharP U 2],
      ∀ g g' : L →ₐ[K] U, g.comp e = g'.comp e →
      p.Kernel (Point.extend g x * (Point.extend g' x)⁻¹)) :
    ∃ y : G.Point R, Point.extend e y = x := by
  apply s.point x
  intro U _ _ _ g g' he
  apply mul_inv_eq_one.mp
  apply h.nil (hx U g g' he)
  rw [map_mul,map_inv,s.congruent he,mul_inv_cancel]

end
end CharTwo.PhaseTwo.AC
