import CharTwo.LocalSmoothGeneric

/-!
# Clearing the denominators of a generic correction

First scale the differences on the finitely many generators of a
polynomial algebra. Then a second common denominator makes the
resulting relations hold before localization.
-/

namespace CharTwo.Local.Thickening
noncomputable section
set_option autoImplicit false
open MvPolynomial
variable {K R A ι : Type} [Field K] [CommRing R] [Algebra K R] [CommRing A] [Algebra K A]
    [IsDomain A] {p : R →ₐ[K] A}

theorem toGen_apply (a : R) : toGen p a = algebraMap R (Generic p) a := rfl

theorem reduction_gen (a : R) :
    reduction p (toGen p a) = algebraMap A (FractionRing A) (p a) := reduction_base p a

theorem interpolate [Finite ι] (hz : Small p) (q : MvPolynomial ι K →ₐ[K] R)
    (w : A →ₐ[K] Generic p) (hw : ∀ a, reduction p (w a) = algebraMap A (FractionRing A) a) :
    ∃ (u : Den p) (g : MvPolynomial ι K →ₐ[K] R), (∀ a, p (g a) = p (q a)) ∧
      ∀ a, toGen p (g a) = toGen p (q a) + toGen p u * (w (p (q a)) - toGen p (q a)) := by
  let f := (toGen p).comp q
  let t := w.comp (p.comp q)
  have ht (a) : reduction p (t a) = reduction p (f a) :=
    (hw _).trans (reduction_gen _).symm
  obtain ⟨u,hu⟩ := IsLocalization.exist_integer_multiples_of_finite (Den p)
    (fun i => t (X i) - f (X i))
  have hv (i : ι) : ∃ r, toGen p r = toGen p u * (t (X i) - f (X i)) := by
    obtain ⟨r,hr⟩ := hu i
    exact ⟨r,by rw [Algebra.smul_def] at hr;exact hr⟩
  choose r hr using hv
  let g : MvPolynomial ι K →ₐ[K] R := aeval (fun i => q (X i) + r i)
  let s := affine (reduction_small p hz) f t f ht (fun _ => rfl) (toGen p u)
  have he : (toGen p).comp g = s := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,show g = _ from rfl,aeval_X,map_add,hr]
    rfl
  refine ⟨u,g,fun a => ?_,fun a => DFunLike.congr_fun he a⟩
  apply IsFractionRing.injective A (FractionRing A)
  rw [← reduction_gen,← reduction_gen]
  change reduction p (((toGen p).comp g) a) = _
  rw [he]
  exact affine_mod (reduction_small p hz) f t f ht (fun _ => rfl) _ _

theorem kill_generators (f : R → R) (J : Ideal R) [IsNoetherianRing R]
    (h : ∀ a ∈ J, toGen p (f a) = 0) (ha : ∀ x y, f (x+y) = f x + f y)
    (hz : f 0 = 0) (hm : ∀ c x, x ∈ J → f (c*x) = c*f x) :
    ∃ v : Den p, ∀ a ∈ J, (v : R)*f a = 0 := by
  classical
  obtain ⟨S,hS⟩ := Ideal.fg_of_isNoetherianRing J
  have h₁ (x : ↥S) : ∃ d : Den p, d.val * f x.val = 0 := by
    have hx := h x.val (hS ▸ (Submodule.subset_span x.property : x.val ∈ Submodule.span R (S : Set R)))
    rw [toGen_apply,← map_zero (algebraMap R (Generic p)),IsLocalization.eq_iff_exists (Den p)] at hx
    simpa only [mul_zero] using hx
  choose u hu using h₁
  let v := ∏ x : ↥S, u x
  refine ⟨v,?_⟩
  intro a hp
  rw [← hS] at hp
  induction hp using Submodule.span_induction with
  | mem x hx =>
    let i : ↥S := ⟨x,hx⟩
    obtain ⟨w,hw⟩ := Finset.dvd_prod_of_mem u (Finset.mem_univ i)
    have he : v.val = (u i).val*w.val := congrArg Subtype.val hw
    rw [he,mul_comm _ w.val,mul_assoc,show (u i).val * f x = 0 from hu i,mul_zero]
  | zero => rw [hz,mul_zero]
  | add x y hx hy ix iy => rw [ha,mul_add,ix,iy,zero_add]
  | smul c x hx ix =>
    rw [smul_eq_mul,hm c x (hS ▸ hx),mul_left_comm,ix,mul_zero]

theorem improve [IsNoetherianRing R] (hz : Small p) (u : Den p) (g : R →ₐ[K] R)
    (hg : ∀ a, p (g a) = p a)
    (hk : ∀ a, p a = 0 → toGen p (g a) = toGen p ((1-u.val)*a)) :
    ∃ r ∈ good hz, p r ≠ 0 := by
  obtain ⟨v,hv⟩ := kill_generators (p := p) (fun a => g a - (1-u.val)*a) (RingHom.ker p)
    (fun a ha => by rw [map_sub,hk _ ha,sub_self])
    (fun a b => by rw [map_add,mul_add,add_sub_add_comm]) (by rw [map_zero,mul_zero,sub_self])
    (by
      intro c x hx
      have he := hz (g c-c) (g x) (by rw [map_sub,hg,sub_self]) ((hg _).trans hx)
      rw [sub_mul,sub_eq_zero] at he
      rw [map_mul,he,mul_sub,mul_left_comm (1-u.val)])
  let t := AlgHom.id K R
  refine ⟨v.val*u.val,⟨affine hz t g t hg (fun _ => rfl) v.val,fun a =>
    affine_mod _ _ _ _ _ _ _ _,?_⟩,by rw [map_mul];exact mul_ne_zero (den_ne p v) (den_ne p u)⟩
  intro a ha
  have he := hv a ha
  rw [mul_sub,sub_eq_zero] at he
  change a + v.val*(g a-a) = _
  rw [mul_sub,he]
  ring

end
end CharTwo.Local.Thickening
