import CharTwo.SymbolSchemeTorus
import PhaseTwo.RegularLiftPrimitive

/-!
# A regular torus normalization of scalar cocycles

Only the Laurent coefficient of weight zero is used. The extension to
all functions is immaterial and serves to interchange two finite sums.
-/
noncomputable section
namespace SpringerCocycle
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open Algebra.TensorProduct
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {r : ℕ} {T : G.Torus r}
    {c : G.Point K → G.Point K → K}

structure Regular (c : G.Point K → G.Point K → K) : Prop where
  tensor : ∃ z : A ⊗[K] A, ∀ x y, c x y = productMap x.eval y.eval z
  law : ∀ x y z, c x y + c (x*y) z = c x (y*z) + c y z

structure Normalized (T : G.Torus r) (c : G.Point K → G.Point K → K) : Prop
    extends Regular c where
  left : ∀ t x, c (T.τ t) x = 0
  right : ∀ x t, c x (T.τ t) = 0

def correct (c : G.Point K → G.Point K → K) (a : A) (x y : G.Point K) : K :=
  c x y - (x.eval a + y.eval a - (x*y).eval a)

theorem Regular.corrected (h : Regular c) (a : A) : Regular (correct c a) := by
  constructor
  · obtain ⟨z,hz⟩ := h.tensor
    refine ⟨z - (a ⊗ₜ[K] (1 : A) + (1 : A) ⊗ₜ[K] a - G.Δ a),fun x y => ?_⟩
    rw [correct,hz,map_sub,map_sub,map_add,productMap_apply_tmul,productMap_apply_tmul,
      map_one,map_one,mul_one,one_mul,Point.mul_eval]
  intro x y z
  simp only [correct,mul_assoc]
  linear_combination h.law x y z

theorem Regular.slice (h : Regular c) (y : G.Point K) :
    ∃ a : A, ∀ x, c x y = x.eval a := by
  obtain ⟨z,hz⟩ := h.tensor
  simp_rw [hz]
  clear hz
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    exact ⟨a+b,fun t => by rw [map_add,map_add,ha,hb]⟩
  | tmul a b =>
    exact ⟨y.eval b • a,fun t => by rw [productMap_apply_tmul,map_smul,smul_eq_mul,mul_comm]⟩

variable [Infinite K]

theorem mean (T : G.Torus r) : ∃ m : (TorusPoints K r → K) →ₗ[K] K,
    (∀ k, m (fun _ => k) = k) ∧
    ∀ (a : A) (s : TorusPoints K r),
      m (fun t => (T.τ (t*s)).eval a) = m (fun t => (T.τ t).eval a) := by
  let ev : SplitMap.Laurent K r →ₗ[K] (TorusPoints K r → K) :=
    LinearMap.pi fun t => (SplitMap.eval K t).toLinearMap
  have inj : Function.Injective ev := fun _ _ h => SplitMap.laurent_ext (congrFun h)
  obtain ⟨w,hw⟩ := ev.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  have hw' (z) : w (ev z) = z := LinearMap.congr_fun hw z
  let cf : SplitMap.Laurent K r →ₗ[K] K :=
    { toFun := fun x => x.coeff 0
      map_add' := fun a b => by simp
      map_smul' := fun a b => by simp }
  let m := cf.comp w
  have mc (i : Lattice r) : m (fun t => (character i t : K)) = if i = 0 then 1 else 0 := by
    have e : (fun t : TorusPoints K r => (character i t : K)) =
        ev (AddMonoidAlgebra.single i 1) := by
      funext t
      change _ = SplitMap.eval K t _
      rw [SplitMap.eval_single,one_smul]
      rfl
    rw [e,show m = cf.comp w from rfl,LinearMap.comp_apply,hw']
    change (AddMonoidAlgebra.single i (1 : K)).coeff 0 = _
    rw [AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
  refine ⟨m,?_,?_⟩
  · intro k
    have e : (fun _ : TorusPoints K r => k) = k • (fun t => (character 0 t : K)) := by
      funext t
      simp
    rw [e,map_smul,mc]; simp
  intro a s
  obtain ⟨S,v,hv⟩ := T.regular a
  let χ (i : Lattice r) := fun t : TorusPoints K r => (character i t : K)
  have e (s : TorusPoints K r) : (fun t => (T.τ (t*s)).eval a) =
      ∑ i ∈ S, (v i * (character i s : K)) • χ i := by
    funext t
    rw [hv,Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [character_mul,Units.val_mul,Pi.smul_apply,smul_eq_mul]
    dsimp [χ]
    ring
  have e1 := e 1
  simp only [mul_one] at e1
  rw [e,e1,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_smul,χ,mc]
  by_cases hi : i = 0
  · simp [hi]
  simp [hi]

omit [Infinite K] in
theorem averages (T : G.Torus r) (h : Regular c)
    (m : (TorusPoints K r → K) →ₗ[K] K)
    (tr : ∀ (a : A) (s : TorusPoints K r),
      m (fun t => (T.τ (t*s)).eval a) = m (fun t => (T.τ t).eval a)) :
    ∃ a b : A, ∀ (x : G.Point K) (s : TorusPoints K r),
      m (fun t => c (T.τ (t*s)) x) = x.eval a ∧
      m (fun t => c x (T.τ (t*s))) = x.eval b := by
  obtain ⟨z,hz⟩ := h.tensor
  simp_rw [hz]
  clear hz
  induction z using TensorProduct.inductionOn with
  | add z v hz hv =>
    obtain ⟨a,b,hab⟩ := hz
    obtain ⟨d,e,hde⟩ := hv
    refine ⟨a+d,b+e,fun x s => ?_⟩
    simp only [map_add,← Pi.add_def,(hab x s).1,(hab x s).2,(hde x s).1,(hde x s).2,and_self]
  | tmul a b =>
    refine ⟨m (fun t => (T.τ t).eval a) • b,m (fun t => (T.τ t).eval b) • a,fun x s => ?_⟩
    have e : (fun t => productMap (T.τ (t*s)).eval x.eval (a ⊗ₜ[K] b)) =
        x.eval b • (fun t => (T.τ (t*s)).eval a) := by
      funext t
      rw [productMap_apply_tmul,Pi.smul_apply,smul_eq_mul,mul_comm]
    have f : (fun t => productMap x.eval (T.τ (t*s)).eval (a ⊗ₜ[K] b)) =
        x.eval a • (fun t => (T.τ (t*s)).eval b) := by
      funext t
      rw [productMap_apply_tmul,Pi.smul_apply,smul_eq_mul]
    rw [e,f,map_smul,map_smul,map_smul,map_smul,tr,tr]
    exact ⟨mul_comm _ _,mul_comm _ _⟩

theorem normalize (T : G.Torus r) (h : Regular c) : ∃ a : A, Normalized T (correct c a) := by
  obtain ⟨m,hk,ht⟩ := mean T
  obtain ⟨a,_,ha⟩ := averages T h m ht
  have ha₀ (x : G.Point K) : m (fun t => c (T.τ t) x) = x.eval a := by
    simpa only [mul_one] using (ha x 1).1
  let d := correct c a
  have hd := h.corrected a
  have hl (s : TorusPoints K r) (x : G.Point K) : d (T.τ s) x = 0 := by
    have e : (fun t => c (T.τ t) (T.τ s)) + (fun t => c (T.τ (t*s)) x) =
        (fun t => c (T.τ t) (T.τ s * x)) + (fun _ => c (T.τ s) x) := by
      funext t
      rw [Pi.add_apply,Pi.add_apply,map_mul,h.law]
    have f := congrArg m e
    rw [map_add,map_add,ha₀,(ha x s).1,ha₀,hk] at f
    dsimp only [d,correct]
    linear_combination -f
  obtain ⟨_,b,hb⟩ := averages T hd m ht
  have hb₀ (x : G.Point K) : m (fun t => d x (T.τ t)) = x.eval b := by
    simpa only [mul_one] using (hb x 1).2
  have E : correct c (a+b) = correct d b := by
    funext x y
    simp only [correct,d,map_add]
    ring
  refine ⟨a+b,?_⟩
  rw [E]
  refine ⟨hd.corrected b,?_,?_⟩
  · intro s x
    have eq : (fun t => d (T.τ s * x) (T.τ t)) = fun t => d x (T.τ t) := by
      funext t
      have e : d (T.τ s) x + d (T.τ s * x) (T.τ t) =
          d (T.τ s) (x * T.τ t) + d x (T.τ t) := hd.law _ _ _
      simpa only [hl,zero_add] using e
    have ez : (fun t => d (T.τ s) (T.τ t)) = fun _ => 0 := funext fun _ => hl _ _
    rw [correct,hl,←hb₀ (T.τ s),ez,hk,←hb₀ (T.τ s*x),eq,hb₀,zero_add,sub_self,sub_self]
  intro x s
  have e : (fun _ : TorusPoints K r => d x (T.τ s)) +
      (fun t => d (x * T.τ s) (T.τ t)) =
      (fun t => d x (T.τ (t*s))) + (fun t => d (T.τ s) (T.τ t)) := by
    funext t
    rw [Pi.add_apply,Pi.add_apply,mul_comm t,map_mul]
    exact hd.law _ _ _
  have f := congrArg m e
  have hb' : m (fun t => d x (T.τ (t*s))) = x.eval b := (hb x s).2
  rw [map_add,map_add,hk,hb₀,hb',hb₀] at f
  rw [correct]
  linear_combination f

#print axioms Regular.slice
#print axioms normalize
end SpringerCocycle
