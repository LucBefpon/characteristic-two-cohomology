import PhaseTwo.ParityTest

/-!
# From contraction of involutions to polynomial paths in the ambient group

Contract two involutions at once, take the quotient of their paths,
and translate by the first involution. At one endpoint the common
constant cancels and at the other the two original points are recovered.
-/
namespace PhaseTwo.Parity
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.ExtensionA204.ChowObstruction
open scoped TensorProduct
open Polynomial
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {k A R S : Type} [Field k] [CommRing A] [Algebra k A]
    [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] {G : AffineGroup k A}

abbrev evaluate (k : Type) [Field k] [Algebra k R] (t : R) : R[X] →ₐ[k] R :=
  (aeval t).restrictScalars k

theorem poly_eval_map (f : S →ₐ[k] R) (p : S[X]) (t : S) :
    evaluate k (f t) (mapAlgHom f p) = f (evaluate k t p) :=
  eval_map_apply (p := p) f.toRingHom t

theorem contract_paths (hc : A1Contractible k S) (i : A →ₐ[k] S)
    (f g : S →ₐ[k] R) :
    ∃ z : G.Point R[X], Point.extend (evaluate k (0 : R)) z = ⟨f.comp i⟩ ∧
      Point.extend (evaluate k (1 : R)) z = ⟨g.comp i⟩ := by
  obtain ⟨c,pt,h₁,h₀⟩ := hc
  let p : (S →ₐ[k] R) → G.Point R[X] := fun j => ⟨(mapAlgHom j).comp (c.comp i)⟩
  have he (j : S →ₐ[k] R) :
      Point.extend (evaluate k (1 : R)) (p j) = (⟨j.comp i⟩ : G.Point R) := by
    apply Point.ext
    apply AlgHom.ext
    intro a
    change evaluate k (1 : R) (mapAlgHom j (c (i a))) = j (i a)
    rw [← map_one j,poly_eval_map]
    exact congrArg j (DFunLike.congr_fun h₁ (i a))
  have hz (j : S →ₐ[k] R) :
      Point.extend (evaluate k (0 : R)) (p j) =
        (⟨((Algebra.ofId k R).comp pt).comp i⟩ : G.Point R) := by
    apply Point.ext
    apply AlgHom.ext
    intro a
    change evaluate k (0 : R) (mapAlgHom j (c (i a))) = algebraMap k R (pt (i a))
    rw [← map_zero j,poly_eval_map]
    exact (congrArg j (DFunLike.congr_fun h₀ (i a))).trans (j.commutes _)
  let q : G.Point R[X] := ⟨((Algebra.ofId R R[X]).restrictScalars k).comp (f.comp i)⟩
  have hq (t : R) : Point.extend (evaluate k t) q = (⟨f.comp i⟩ : G.Point R) := by
    apply Point.ext
    apply AlgHom.ext
    intro a
    exact eval_C
  refine ⟨p g * (p f)⁻¹ * q,?_,?_⟩
  · rw [map_mul,map_mul,map_inv,hz,hz,mul_inv_cancel,one_mul,hq]
  rw [map_mul,map_mul,map_inv,he,he,hq,mul_assoc,inv_mul_cancel,mul_one]

theorem join_involutions [IsReduced R] (hc : A1Contractible k G.Involutions)
    (x y : G.Point R) (hx : x^2 = 1) (hy : y^2 = 1) :
    ∃ z : G.Point R[X], Point.extend (evaluate k (0 : R)) z = x ∧
      Point.extend (evaluate k (1 : R)) z = y :=
  contract_paths hc (Inversion.restrict G.σ) (G.involutionPoints.symm ⟨x,hx⟩)
    (G.involutionPoints.symm ⟨y,hy⟩)

variable {F : Type} [Field F] [Algebra k F]
    [Algebra F R] [IsScalarTower k F R] [Algebra F S] [IsScalarTower k F S]

theorem values_extend (x : G.Point R) (f : R →ₐ[F] S) (a : F ⊗[k] A) :
    values F (Point.extend (f.restrictScalars k) x) a = f (values F x a) := by
  induction a using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]
  | tmul u b =>
    rw [values_tmul,values_tmul,Point.extend_eval,map_mul,f.commutes]
    rfl

theorem values_evaluate (x : G.Point R[X]) (t : R) (a : F ⊗[k] A) :
    values F (Point.extend (evaluate k t) x) a = eval t (values F x a) :=
  values_extend x (evaluate F t) a

theorem one_vertex [CharP F 2] (a b : F) :
    ∃ e : Three a b →ₐ[F] Three a b, e (universal a b 0) = 1 := by
  let s : Fin 4 → F := ![1,0,0,0]
  let g := MvPolynomial.aeval (R := F) s
  have hz : g (chowPoly a b 1 0 0 0) = 0 := by
    rw [threefold_polynomial,threefold_map]
    have he : g ∘ MvPolynomial.X = s := funext (MvPolynomial.aeval_X _)
    rw [he]
    simp [threefold,s,CharTwo.add_self_eq_zero]
  have hker : Ideal.span {chowPoly a b 1 0 0 0} ≤ RingHom.ker g :=
    (Ideal.span_singleton_le_iff_mem _).mpr hz
  let e : Three a b →ₐ[F] F := Ideal.Quotient.liftₐ _ g (fun _ hx => hker hx)
  refine ⟨(Algebra.ofId F _).comp e,?_⟩
  have h : e (universal a b 0) = 1 := MvPolynomial.aeval_X s 0
  rw [AlgHom.comp_apply,h,map_one]

end
end PhaseTwo.Parity
