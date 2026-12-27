import PhaseTwo.RepJetTangent

/-!
# Correcting an arbitrary lift over a small extension
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K R S A B : Type} [Field K] [CommRing R] [CommRing S]
    [CommRing A] [CommRing B] [Algebra K R] [Algebra K S] [Algebra K A] [Algebra K B]
open CharTwo.AffineGroup.OrbitRank
variable {f : R →ₐ[K] S} {u : S →ₐ[K] K}


theorem small_lift {p : A →ₐ[K] B} {z : B →ₐ[K] K}
    (hf : Function.Bijective (differential f u))
    (hp : ∀ a b, p a = 0 → z (p b) = 0 → a * b = 0)
    {b : S →ₐ[K] A} {a : R →ₐ[K] A} (hb : z.comp (p.comp b) = u)
    (he : p.comp a = p.comp (b.comp f)) :
    ∃ c : S →ₐ[K] A, p.comp c = p.comp b ∧ c.comp f = a := by
  have ha : z.comp (p.comp a) = u.comp f := by
    rw [he,← hb]
    rfl
  obtain ⟨r,hr⟩ := tangent_first hf.1
  let e (s : S) := a (r s) - b (f (r s))
  have he₀ (s : S) : p (e s) = 0 :=
    (map_sub p _ _).trans (sub_eq_zero.mpr (DFunLike.congr_fun he (r s)))
  have hd (l : A →ₗ[K] K) : ∃ d : tangentSpace u, (∀ s, l (e s) = d.val s) ∧
      ∀ x : R, d.val (f x) = l (a x - b (f x)) := by
    obtain ⟨d,hd⟩ := hf.2 ⟨_,small_tangent hp ha he l⟩
    have ht (x : R) : d.val (f x) = l (a x - b (f x)) :=
      congrArg (fun t : tangentSpace (u.comp f) => t.val x) hd
    exact ⟨d,fun s => (ht _).symm.trans (hr s d).symm,ht⟩
  have hC (k : K) : e (algebraMap K S k) = 0 := by
    apply AffineGroup.Representation.dual_ext (K := K)
    intro l
    obtain ⟨d,hd,_⟩ := hd l
    have h₁ : d.val 1 = 0 := by
      have h := d.property 1 1
      rw [one_mul,map_one u,one_mul,eq_comm,add_eq_left] at h
      exact h
    rw [hd,Algebra.algebraMap_eq_smul_one,map_smul,h₁,smul_zero,map_zero]
  have hAdd (s t : S) : e (s + t) = e s + e t := by
    apply AffineGroup.Representation.dual_ext (K := K)
    intro l
    obtain ⟨d,hd,_⟩ := hd l
    rw [map_add,hd,hd,hd,map_add]
  have hMul (s t : S) : e (s*t) = e t * b s + e s * b t := by
    rw [small_scalar hp (he₀ t),small_scalar hp (he₀ s),
      show z (p (b s)) = u s from DFunLike.congr_fun hb s,
      show z (p (b t)) = u t from DFunLike.congr_fun hb t]
    apply AffineGroup.Representation.dual_ext (K := K)
    intro l
    obtain ⟨d,hd,_⟩ := hd l
    rw [map_add,map_smul,map_smul,hd,hd,hd,d.property,smul_eq_mul,smul_eq_mul]
  let c : S →ₐ[K] A :=
    { toFun s := b s + e s
      map_zero' := by rw [map_zero,← map_zero (algebraMap K S),hC,add_zero]
      map_one' := by rw [map_one,← map_one (algebraMap K S),hC,add_zero]
      map_add' s t := by rw [map_add,hAdd]; abel
      map_mul' s t := by
        have hz : e s * e t = 0 := hp _ _ (he₀ s) (by rw [he₀,map_zero])
        rw [map_mul,hMul,add_mul,mul_add,mul_add,hz]
        ring
      commutes' k := by rw [hC,add_zero,b.commutes] }
  refine ⟨c,?_,?_⟩
  · apply AlgHom.ext
    intro s
    change p (b s + e s) = p (b s)
    rw [map_add,he₀,add_zero]
  apply AlgHom.ext
  intro x
  apply AffineGroup.Representation.dual_ext (K := K)
  intro l
  obtain ⟨d,hd,hd'⟩ := hd l
  change l (b (f x) + e (f x)) = l (a x)
  rw [map_add,hd,hd',map_sub,add_sub_cancel]


end PhaseTwo.Rep
