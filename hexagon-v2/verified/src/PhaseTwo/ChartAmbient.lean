import PhaseTwo.ChartPoly
import PhaseTwo.ChartComplement

/-!
# The ambient product chart around a torus normalizer

Use the same polynomial motion on the left and on the right. Its
linearization is the two-sided complement computed previously.
-/
namespace PhaseTwo.Chart
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank
open CharTwo.Symbol.Jets CharTwo.AffineGroup.DualTest
open PhaseTwo.Multiplicity PhaseTwo.Rep PhaseTwo.Residual
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A B R D : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] [CommRing D] [Algebra K D] {G : AffineGroup K A} {N : AffineGroup K B}

variable {ι : Type}
open MvPolynomial
variable (u : Motion G ι) (j : N.Hom G) (n : G.Point K)

def chartPoint (b : N.Point R) (x y : ι → R) : G.Point R :=
  u.atR x * j.point b * base R n * (u.atR y)⁻¹

def ambient : A →ₐ[K] MvPolynomial (ι ⊕ ι) B :=
  (chartPoint u j n (⟨constants K (ι ⊕ ι) B⟩ : N.Point (MvPolynomial (ι ⊕ ι) B))
    (fun i => X (Sum.inl i)) (fun i => X (Sum.inr i))).eval

theorem extend_chart (b : N.Point R) (x y : ι → R) (f : R →ₐ[K] D) :
    Point.extend f (chartPoint u j n b x y) =
      chartPoint u j n (Point.extend f b) (f ∘ x) (f ∘ y) := by
  simp only [chartPoint,map_mul,map_inv,Motion.extend_atR,extend_base]
  rfl

theorem ambient_at (b : N.Point R) (x y : ι → R) :
    (parcel b x y).comp (ambient u j n) = (chartPoint u j n b x y).eval := by
  change (Point.extend (parcel b x y) (chartPoint u j n _ _ _)).eval = _
  rw [extend_chart]
  have he : Point.extend (parcel b x y)
      (⟨constants K (ι ⊕ ι) B⟩ : N.Point (MvPolynomial (ι ⊕ ι) B)) = b :=
    Point.ext (poly_constants _ _)
  have hx : parcel b x y ∘ (fun i => X (Sum.inl i)) = x :=
    funext fun i => poly_X _ _ _
  have hy : parcel b x y ∘ (fun i => X (Sum.inr i)) = y :=
    funext fun i => poly_X _ _ _
  rw [he,hx,hy]

def center (N : AffineGroup K B) (ι : Type) : MvPolynomial (ι ⊕ ι) B →ₐ[K] K :=
  parcel (1 : N.Point K) (0 : ι → K) 0

theorem chart_center : chartPoint u j n (1 : N.Point K) 0 0 = n := by
  rw [chartPoint,map_one,show u.atR (0 : ι → K) = 1 from u.zero,inv_one,
    one_mul,one_mul,mul_one]
  rfl

theorem ambient_center : (center N ι).comp (ambient u j n) = n.eval := by
  rw [center,ambient_at,chart_center]

abbrev directions (N : AffineGroup K B) (ι : Type) := (ι → K) × N.lie × (ι → K)

def eps (c : ι → K) (i : ι) := term 0 (c i)

def vec (z : directions N ι) : MvPolynomial (ι ⊕ ι) B →ₐ[K] Trunc K 2 :=
  parcel (step z.2.1) (eps z.1) (eps z.2.2)

theorem eps_res (c : ι → K) : (res K) ∘ eps c = 0 := funext fun _ => res_term _ _

theorem vec_res (z : directions N ι) : (res K).comp (vec z) = center N ι := by
  rw [vec,comp_parcel,step_res,eps_res,eps_res]
  rfl

theorem as_eps {x : ι → Trunc K 2} (hx : (res K) ∘ x = 0) : ∃ c, x = eps c := by
  refine ⟨(vel K) ∘ x,funext fun i => first_ext ?_ ?_⟩
  · exact (congrFun hx i).trans (res_term _ _).symm
  · exact (vel_term _ _).symm

theorem as_vec (b : MvPolynomial (ι ⊕ ι) B →ₐ[K] Trunc K 2)
    (hb : (res K).comp b = center N ι) : ∃ z : directions N ι, b = vec z := by
  obtain ⟨p,x,y,rfl⟩ := as_parcel N b
  rw [comp_parcel,center,parcel_eq] at hb
  obtain ⟨v,hv⟩ := step_surjective p hb.1
  obtain ⟨c,hc⟩ := as_eps hb.2.1
  obtain ⟨d,hd⟩ := as_eps hb.2.2
  exact ⟨(c,v,d),by rw [hc,hd,← hv]; rfl⟩

theorem ambient_vec (z : directions N ι) :
    (vec z).comp (ambient u j n) =
      (step (joined u j n z) * base (Trunc K 2) n).eval := by
  rw [vec,ambient_at,chartPoint]
  change ((u.atR (eps z.1) * j.point (step z.2.1) * base (Trunc K 2) n) *
    (u.atR (eps z.2.2))⁻¹).eval =
    (step (u.linear z.1 + j.tangent z.2.1 - localAd n (u.linear z.2.2)) *
      base (Trunc K 2) n).eval
  rw [show u.atR (eps z.1) = step (u.linear z.1) from u.first _,
    show u.atR (eps z.2.2) = step (u.linear z.2.2) from u.first _,
    show j.point (step z.2.1) = step (j.tangent z.2.1) from dual_map j _,
    sub_eq_add_neg,step_add,step_add,step_neg,step_ad]
  congr 1
  group

theorem ambient_jet (h : N.Smooth) (ht : Function.Bijective (joined u j n)) :
    JetAt (ambient u j n) (center N ι) := by
  apply smooth_jet (poly_smooth _ h)
  intro a ha
  rw [ambient_center] at ha
  obtain ⟨v,hv⟩ := translated (⟨a⟩ : G.Point (Trunc K 2)) n (Point.ext ha)
  obtain ⟨z,hz⟩ := ht.surjective v
  refine ⟨vec z,⟨vec_res _,by rw [ambient_vec,hz,hv]⟩,?_⟩
  rintro b ⟨hb,hb'⟩
  obtain ⟨w,rfl⟩ := as_vec b hb
  apply congrArg vec
  apply ht.injective
  apply step_injective
  apply mul_right_cancel (b := base (Trunc K 2) n)
  rw [hz,hv]
  exact Point.ext ((ambient_vec u j n w).symm.trans hb')

end
end PhaseTwo.Chart
