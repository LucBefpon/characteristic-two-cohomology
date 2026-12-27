import PhaseTwo.ManuscriptEarlyStabilizerInjective

/-! # The torus and infinitesimal factors commute scheme-theoretically -/

namespace PhaseTwo.Manuscript.Stabilizer
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

open CharTwo.PhaseTwo.AC Polynomial
variable [CharP K 2] [IsAlgClosed K]

theorem square_zero_point {a : F.P} (p : F.Parameter a) (x : R) (hx : x^2 = 0) :
    (rootElement p x).eval.toLinearMap =
      (1 : G.Point R).eval.toLinearMap + x • G.scalarLie R p.vector := by
  ext b
  change (rootElement p x).eval b =
    (1 : G.Point R).eval b + x * algebraMap K R (p.vector.val.lin b)
  have hI : (Ideal.span ({x} : Set R))^2 = ⊥ := by
    rw [Ideal.span_singleton_pow,hx,Ideal.span_singleton_eq_bot.mpr rfl]
  rw [add_comm,← sub_eq_iff_eq_add]
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro ℓ
  have hℓ (q) (hq : q ∈ (Ideal.span ({x} : Set R))^2) : ℓ q = 0 := by
    rw [hI,Ideal.mem_bot] at hq
    rw [hq,map_zero]
  rw [map_sub,slice_mul,sub_eq_zero]
  exact root_delta hℓ (Ideal.subset_span (Set.mem_singleton x)) p b

theorem root_commutes {a : F.P} (p : F.Parameter a) (x : R) (hx : x^2 = 0)
    (t : (Hull.scheme F.T.τ.range).Point R) (ht : t.eval (F.T.characterCoord a) = 1) :
    Commute ((Hull.incl _).point t) (rootElement p x) := by
  let g := (Hull.incl _).point t
  have ha := torus_action p.vector_weight t
  rw [ht,one_smul] at ha
  change G.adj g⁻¹ (G.scalarLie R p.vector) = _ at ha
  rw [adj,inv_inv] at ha
  change g * rootElement p x = rootElement p x * g
  rw [← mul_inv_eq_iff_eq_mul]
  apply Point.ext_lin
  rw [Point.mul_lin,Point.mul_lin,square_zero_point p x hx,conv_add_right,conv_add_left,
    conv_scaleR,conv_scaleL,conv_one,← Point.mul_lin,mul_inv_cancel,ha]

variable (r : d.CascadeParameters)
theorem commute {c : ↥d.cascade → R} (hc : alphaKernel r c)
    {t : (Hull.scheme F.T.τ.range).Point R} (ht : annihilates d t) :
    Commute ((Hull.incl _).point t) (upper r c) :=
  OrderedProduct.commute (fun i _ => root_commutes (r.root i).plus (c i) (hc.1 i) t (ht i))

end
end PhaseTwo.Manuscript.Stabilizer
