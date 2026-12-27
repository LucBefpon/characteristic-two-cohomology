import PhaseTwo.MultiplicityLocalPowers
import CharTwo.VertexOrbitRankTangent
import CharTwo.FrobeniusFactors
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Linear approximation by functions from the target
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

/-- A general algebra version of `AffineGroup.Smooth`. -/
def InfSmooth (K S : Type) [Field K] [CommRing S] [Algebra K S] : Prop :=
  ∀ {A B : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B] (p : A →ₐ[K] B),
    Function.Surjective p → (∀ x y : A, p x = 0 → p y = 0 → x * y = 0) →
    ∀ b : S →ₐ[K] B, ∃ c : S →ₐ[K] A, p.comp c = b

theorem tangent_first (hf : Function.Injective (differential f u)) :
    ∃ r : S → R, ∀ (s : S) (d : tangentSpace u), d.val s = d.val (f (r s)) := by
  let I := RingHom.ker u
  let P := f.toLinearMap.range ⊔ (I^2).restrictScalars K
  have hp (s : S) : s ∈ P := by
    by_contra hn
    obtain ⟨l,hl,hlp⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
    have hz (a : S) (ha : a ∈ P) : l a = 0 := by
      have hm : l a ∈ P.map l := ⟨_,ha,rfl⟩
      rwa [hlp,Submodule.mem_bot] at hm
    have h₀ (a : R) : l (f a) = 0 :=
      hz _ (Submodule.mem_sup_left (show f a ∈ f.toLinearMap.range from ⟨a,rfl⟩))
    have h₁ : l 1 = 0 := by simpa only [map_one] using h₀ 1
    have hmem (a : S) : a - algebraMap K S (u a) ∈ I := by
      change u _ = 0
      rw [map_sub,u.commutes,Algebra.algebraMap_self_apply,sub_self]
    have htan : l ∈ tangentSpace u := by
      intro a b
      have hz' := hz _ (Submodule.mem_sup_right (show
          (a - algebraMap K S (u a)) * (b - algebraMap K S (u b)) ∈
          (I^2).restrictScalars K from show _ ∈ I^2 by
            rw [sq]
            exact Ideal.mul_mem_mul (hmem a) (hmem b)))
      have he : a*b = (a - algebraMap K S (u a))*(b - algebraMap K S (u b)) +
          u a • b + u b • a - (u a*u b) • (1 : S) := by
        simp only [Algebra.smul_def,map_mul]
        ring
      rw [he,map_sub,map_add,map_add,hz',map_smul,map_smul,map_smul,h₁,smul_zero,
        zero_add,sub_zero,smul_eq_mul,smul_eq_mul]
    let d : tangentSpace u := ⟨l,htan⟩
    have hd : d = 0 := hf (Subtype.ext (LinearMap.ext h₀))
    exact hl (congrArg (fun t : tangentSpace u => t.val s) hd)
  have he (s : S) : ∃ a : R, ∀ d : tangentSpace u, d.val s = d.val (f a) := by
    obtain ⟨_,⟨a,rfl⟩,t,ht,he⟩ := Submodule.mem_sup.mp (hp s)
    refine ⟨a,fun d => ?_⟩
    have hzero : d.val t = 0 := by
      change t ∈ I^2 at ht
      rw [sq] at ht
      refine Submodule.mul_induction_on ht ?_ ?_
      · intro x hx y hy
        rw [d.property,show u x = 0 from hx,show u y = 0 from hy,zero_mul,zero_mul,zero_add]
      intro x y hx hy
      rw [map_add,hx,hy,zero_add]
    rw [← he,map_add,hzero,add_zero]
    rfl
  choose r hr using he
  exact ⟨r,hr⟩


variable {p : A →ₐ[K] B} {z : B →ₐ[K] K}

theorem small_scalar (hp : ∀ a b, p a = 0 → z (p b) = 0 → a * b = 0)
    {t : A} (ht : p t = 0) (a : A) : t * a = z (p a) • t := by
  have he := hp t (a - algebraMap K A (z (p a))) ht (by
    rw [map_sub,p.commutes,map_sub,z.commutes,Algebra.algebraMap_self_apply,sub_self])
  rw [mul_sub,sub_eq_zero,mul_comm t (algebraMap _ _ _)] at he
  exact he.trans (Algebra.smul_def _ _).symm

theorem small_tangent (hp : ∀ a b, p a = 0 → z (p b) = 0 → a * b = 0)
    {a b : R →ₐ[K] A} {v : R →ₐ[K] K} (ha : z.comp (p.comp a) = v)
    (he : p.comp a = p.comp b) (l : A →ₗ[K] K) :
    l.comp (a.toLinearMap - b.toLinearMap) ∈ tangentSpace v := by
  have hd (x : R) : p (a x - b x) = 0 :=
    (map_sub p _ _).trans (sub_eq_zero.mpr (DFunLike.congr_fun he x))
  intro x y
  have he₁ : z (p (a x)) = v x := DFunLike.congr_fun ha x
  have he₂ : z (p (b y)) = v y := DFunLike.congr_fun
    ((congrArg (z.comp ·) he.symm).trans ha) y
  have hm : a (x*y) - b (x*y) = v x • (a y - b y) + v y • (a x - b x) := by
    rw [map_mul,map_mul,← he₁,← he₂,← small_scalar hp (hd y),← small_scalar hp (hd x)]
    ring
  change l (a (x*y) - b (x*y)) = v x * l (a y - b y) + v y * l (a x - b x)
  rw [hm,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]

theorem small_unique (hf : Function.Injective (differential f u))
    (hp : ∀ a b, p a = 0 → z (p b) = 0 → a * b = 0)
    {b c : S →ₐ[K] A} (hb : z.comp (p.comp b) = u) (he : p.comp b = p.comp c)
    (h : b.comp f = c.comp f) : b = c := by
  apply AlgHom.ext
  intro s
  apply AffineGroup.Representation.dual_ext (K := K)
  intro l
  let t : tangentSpace u := ⟨_,small_tangent hp hb he l⟩
  have ht : differential f u t = 0 := by
    apply Subtype.ext
    apply LinearMap.ext
    intro a
    change l (b (f a) - c (f a)) = 0
    rw [show b (f a) = c (f a) from DFunLike.congr_fun h a,sub_self,map_zero]
  have hz : t = 0 := hf (ht.trans (map_zero _).symm)
  have hz' : l (b s - c s) = 0 := congrArg (fun t : tangentSpace u => t.val s) hz
  rwa [map_sub,sub_eq_zero] at hz'

end PhaseTwo.Rep
