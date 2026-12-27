import PhaseTwo.BranchKernel
import PhaseTwo.BranchVanish

/-!
# Uniqueness of a branch of maximal dimension

Let g cut out a full-dimensional irreducible closed subvariety of the
chart through the marked point. Its ideal is preserved by the lifted
operators, using generic vanishing. An operator detecting a nonzero
function in the base then makes any element of the ideal vanish near
the marked point.
-/
namespace PhaseTwo.Branch
open CharTwo CharTwo.Local CharTwo.OrbitOpen PhaseTwo.Multiplicity
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K R B : Type} [Field K] [CommRing R] [CommRing B] [Algebra K R] [Algebra K B]

variable {C : Type} [CommRing C] [Algebra K C]
    {f : R →ₐ[K] B} {g : B →ₐ[K] C} {w : C →ₐ[K] K}
    [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K R] [Algebra.FiniteType K B]
    [IsDomain R] [IsDomain C]

theorem Related.maps_zero_of_dim (hf : JetAt f (w.comp g)) (hg : Function.Surjective g)
    (hd : ringKrullDim R ≤ ringKrullDim C) {e : ℕ} {s : R →+ R}
    (hs : Operator e s) {a b : B} (h : Related f (w.comp g) s a b)
    (ha : g a = 0) : g b = 0 := by
  let := Algebra.FiniteType.isNoetherianRing K R
  let := Algebra.FiniteType.isNoetherianRing K B
  let := CharP.of_ringHom_of_ne_zero (algebraMap K R) 2 (by decide)
  obtain ⟨n,t,ht,he⟩ := annihilator (approx_of_jet hf) hg hd ha
  have hn : n ≠ 0 := by
    rintro rfl
    rw [pow_zero,one_mul] at he
    exact ht ((congrArg g he).trans (map_zero _))
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (mul_ne_zero (pow_ne_zero e
    (by decide : (2:ℕ) ≠ 0)) hn)
  have hnil : (t^(2^e)*a)^n = 0 := by
    rw [mul_pow,← pow_mul,hm,pow_succ,mul_assoc,mul_comm t,he,mul_zero]
  have hz : Vanish (w.comp g) (t^(2^e)*a) :=
    Vanish.radical hf (e := n) (by rw [hnil]; exact Vanish.zero _)
  have hv : Vanish (w.comp g) (t^2*b) :=
    (h.scale hs (approx_of_jet hf) t).vanish hs hf hz
  have ht' := hv.maps
  rw [map_mul,map_pow] at ht'
  exact (mul_eq_zero.mp ht').resolve_left (pow_ne_zero _ ht)

variable [Algebra.FiniteType K C]

theorem kernel_vanish (hf : JetAt f (w.comp g)) (hg : Function.Surjective g)
    (hd : ringKrullDim R ≤ ringKrullDim C) (hR : Detects R)
    {x : B} (hx : g x = 0) : Vanish (w.comp g) x := by
  let := Algebra.FiniteType.isNoetherianRing K R
  let := CharP.of_ringHom_of_ne_zero (algebraMap K R) 2 (by decide)
  let : Nontrivial B := g.toRingHom.domain_nontrivial
  let := CharP.of_ringHom_of_ne_zero (algebraMap K B) 2 (by decide)
  let v := w.comp g
  have happ := approx_of_jet hf
  obtain ⟨c,u,n,hc,_,hu,hcu⟩ := kernel_relation happ hg hd hx
  obtain ⟨e,s,hs,hsc⟩ := hR c hc
  obtain ⟨d,hd',hspan⟩ := happ.near e
  obtain ⟨z,hz⟩ := related_span hs happ _ (hspan (f c-u))
  change Related f v s (d^(2^e)*(f c-u)) z at hz
  have hgz : g z = 0 :=
    hz.maps_zero_of_dim hf hg hd hs (by rw [map_mul,hcu,mul_zero])
  have hrel := ((relates f v s c).scale hs happ d).sub hz
  rw [← mul_sub,sub_sub_cancel,hsc,map_one,mul_one] at hrel
  have hunit : v (d^2-z) ≠ 0 := by
    have hv : v z = 0 := by change w (g z) = 0; rw [hgz,map_zero]
    rw [map_sub,hv,sub_zero,map_pow,show v d = 1 from hd',one_pow]
    exact one_ne_zero
  have hrel' := hrel.scale hs happ (x^n)
  have hzero : (x^n)^(2^e)*(d^(2^e)*u) = 0 := by
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero e (by decide : (2:ℕ) ≠ 0))
    rw [mul_left_comm,hm,pow_succ (x^n),mul_assoc ((x^n)^m),hu,mul_zero,mul_zero]
  have hvan : Vanish v ((x^n)^2*(d^2-z)) :=
    hrel'.vanish hs hf (by rw [hzero]; exact Vanish.zero _)
  rw [mul_comm] at hvan
  exact Vanish.radical hf (Vanish.radical hf (hvan.cancel hunit))

end
end PhaseTwo.Branch

