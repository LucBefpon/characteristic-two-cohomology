import PhaseTwo.ManuscriptPicardTransition

/-!
# Pullback to the Springer space and descent along the Borel action

For a Springer presentation, S is the ring of functions on the product
of the simply connected group with the unipotent radical. The contraction
of the second factor need only collapse the functions from the target.
No vanishing theorem for the Picard group of the group is used here.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000

variable {K A S D R L : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing S] [Algebra K S] [CommRing D] [Algebra K D] [CommRing R]
    [Field L] [Algebra R L] [IsFractionRing R L] {I J : Submodule R L}

structure Dilation (p : A →ₐ[K] S) where
  d : S →ₐ[K] S[X]
  one : ∀ s, (d s).eval 1 = s
  zero : ∀ a, ∃ c : K, (d (p a)).eval 0 = algebraMap K S c

variable {p : A →ₐ[K] S} [IsDomain S]

theorem Dilation.constant (d : Dilation p) (hp : Function.Injective p) {a : A}
    (ha : IsUnit a) : ∃ c : K, a = algebraMap K A c := by
  obtain ⟨c,hc⟩ := d.zero a
  exact ⟨c,hp ((contract_unit d.d.toRingHom d.one (ha.map p)).symm.trans
    (hc.trans (p.commutes _).symm))⟩

/-- Evaluating the polynomial factorization at one and pulling it back
gives the same factorization, since a polynomial unit is constant. -/
theorem Dilation.recover (d : Dilation p) (h : I * J = 1) (f : R →+* S)
    {u : I → S[X]} {v : J → S[X]} (he : ∀ i j, d.d (f (pair h i j)) = u i * v j) :
    ∀ i, d.d ((u i).eval 1) = u i := by
  obtain ⟨τ,_,x,y,ht⟩ := traced h (d.d.toRingHom.comp f) (u := u) (v := v) he
  have hp' (i j) : d.d ((u i).eval 1) * d.d ((v j).eval 1) = u i * v j := by
    rw [← map_mul,← eval_mul,← he,d.one]
  obtain ⟨w,hw,_⟩ := unit_ratio (u := u) (v := v)
    (U := fun i => d.d ((u i).eval 1)) (V := fun j => d.d ((v j).eval 1)) hp' ht
  obtain ⟨a,_,ha⟩ := Polynomial.isUnit_iff.mp w.isUnit
  have e : a = 1 := by
    have he' : ∑ i, (u (x i)).eval 1 * (v (y i)).eval 1 = 1 := by
      simpa only [eval_finsetSum,eval_mul,eval_one] using congrArg (eval 1) ht
    refine cancel_frame (u := fun i => (u i).eval 1) (v := fun j => (v j).eval 1)
      (x := x) (y := y) he' (fun i => ?_)
    have hq := congrArg (eval 1) (hw i)
    rw [d.one,← ha,eval_mul,eval_C] at hq
    rw [one_mul]
    exact hq.symm
  intro i
  rw [hw,← ha,e,C_1,one_mul]

variable [IsIntegrallyClosed S]

theorem Dilation.factors (d : Dilation p) (h : I * J = 1) (f : R →+* A) :
    ∃ (u : I → S) (v : J → S), (∀ i j, p (f (pair h i j)) = u i * v j) ∧
      ∃ x, (d.d (u x)).eval 0 = 1 := by
  let ι := p.toRingHom.comp f
  obtain ⟨x,y,he⟩ := pair_nonzero h (((evalRingHom 0).comp d.d.toRingHom).comp ι)
  change (d.d (ι (pair h x y))).eval 0 ≠ 0 at he
  obtain ⟨c,hc⟩ := d.zero (f (pair h x y))
  change (d.d (ι (pair h x y))).eval 0 = _ at hc
  have hn : c ≠ 0 := fun h => he (by rw [hc,h,map_zero])
  let b := algebraMap K S c⁻¹
  let B (i : I) (j : J) := d.d (b * ι (pair h i j))
  have hp : (B x y).eval 0 = 1 := by
    dsimp only [B,b]
    rw [map_mul,d.d.commutes,eval_mul,Polynomial.algebraMap_apply,eval_C,hc,← map_mul,inv_mul_cancel₀ hn,map_one]
  have hr (i : I) (j : J) : B i y * B x j = B x y * B i j := by
    dsimp only [B]
    rw [← map_mul,← map_mul,mul_mul_mul_comm b _ b,mul_mul_mul_comm b _ b,← map_mul ι,← map_mul ι,pair_rank]
  obtain ⟨u,v,hv⟩ := factor B hp hr
  have hn' : (v y).eval 0 * (u x).eval 0 = 1 := by
    rw [mul_comm,← eval_mul,← hv,hp]
  let U i := u i * C ((v y).eval 0)
  let V j := v j * C ((u x).eval 0) * d.d (algebraMap K S c)
  have hf (i j) : d.d (ι (pair h i j)) = U i * V j := by
    dsimp only [U,V]
    rw [← mul_assoc,mul_mul_mul_comm,← C_mul,hn',C_1,mul_one,← hv]
    dsimp only [B,b]
    rw [← map_mul,mul_right_comm,← map_mul,inv_mul_cancel₀ hn,map_one,one_mul]
  refine ⟨fun i => (U i).eval 1,fun j => (V j).eval 1,fun i j => ?_,x,?_⟩
  · rw [← eval_mul,← hf,d.one]; rfl
  rw [d.recover h ι hf]
  dsimp only [U]
  rw [eval_mul,eval_C,← eval_mul,← hv,hp]

/-- The two maps represent projection and the Borel action on the
Springer presentation. Both agree with contraction to the zero section
at the source and target. -/
structure Presentation (p : A →ₐ[K] S) (l r : S →ₐ[K] D) extends Dilation p where
  over : ∀ a, l (p a) = r (p a)
  e : D →ₐ[K] D[X]
  one' : ∀ z, (e z).eval 1 = z
  left : ∀ s, (e (l s)).eval 0 = l ((d s).eval 0)
  right : ∀ s, (e (r s)).eval 0 = r ((d s).eval 0)

variable [IsDomain D] {l r : S →ₐ[K] D}

theorem Presentation.factors (d : Presentation p l r)
    (hp : Function.Injective p) (hs : ∀ s, l s = r s → ∃ a, p a = s)
    (h : I * J = 1) (f : R →+* A) :
    ∃ (u : I → A) (v : J → A), ∀ i j, f (pair h i j) = u i * v j := by
  obtain ⟨u,v,he,x,hx⟩ := d.toDilation.factors h f
  have hr (i j) : r (u i) * r (v j) = l (u i) * l (v j) := by
    rw [← map_mul,← map_mul,← he,d.over]
  obtain ⟨τ,_,x',y',ht⟩ := traced h ((l.comp p).toRingHom.comp f)
    (u := fun i => l (u i)) (v := fun j => l (v j))
    (fun i j => (congrArg l (he i j)).trans (map_mul _ _ _))
  obtain ⟨w,hw,hw'⟩ := unit_ratio (x := x') (y := y')
    (u := fun i => l (u i)) (v := fun j => l (v j))
    (U := fun i => r (u i)) (V := fun j => r (v j)) hr ht
  have hw1 : w = 1 := by
    have hq := congrArg (fun z => (d.e z).eval 0) (hw x)
    rw [d.right,map_mul,eval_mul,d.left,hx,map_one,map_one,mul_one] at hq
    exact Units.ext (hq.trans (contract_unit d.e.toRingHom d.one' w.isUnit)).symm
  subst w
  choose U hU using fun i => hs (u i) (by rw [hw]; exact (one_mul _).symm)
  choose V hV using fun j => hs (v j) (by rw [hw']; exact (one_mul _).symm)
  exact ⟨U,V,fun i j => hp (by rw [map_mul,hU,hV,he])⟩

end PhaseTwo.ManuscriptPicard.Unipotent
