import PhaseTwo.ManuscriptEarlyKoszulSpecialize

/-! # Injectivity from the value of a matrix at the identity -/

namespace PhaseTwo.Manuscript.Koszul
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {I K A : Type} [Field K] [CommRing A] [Algebra K A]

variable {J L : Type} [Fintype J] [Fintype L] (ε : A →ₐ[K] K)

def scalarLift (A : Type) [CommRing A] [Algebra K A]
    (p : (L → K) →ₗ[K] (J → K)) : (L → A) →ₗ[A] (J → A) :=
  action (fun i j => algebraMap K A (p (Pi.single i 1) j)) A

omit [Fintype J] in
theorem scalarLift_eval (p : (L → K) →ₗ[K] (J → K)) (x : L → A) :
    ε ∘ scalarLift A p x = p (ε ∘ x) := by
  rw [← action_vec p (ε ∘ x)]
  funext j
  simp only [Function.comp_apply,scalarLift,action_apply,smul_eq_mul,map_sum,map_mul,
    AlgHom.commutes,Algebra.algebraMap_self_apply]

variable [IsDomain A]

theorem eval_identity_inj (D : (J → A) →ₗ[A] (J → A))
    (h : ∀ x, ε ∘ D x = ε ∘ x) {x} (hx : D x = 0) : x = 0 := by
  let M : Matrix J J A := Matrix.of fun i j => D (Pi.single j 1) i
  have he : ε.mapMatrix M = 1 := by
    ext i j
    have hi := congrFun (h (Pi.single j 1)) i
    change ε (D (Pi.single j 1) i) = ε ((Pi.single j 1 : J → A) i) at hi
    change ε (D (Pi.single j 1) i) = _
    rw [hi,Matrix.one_apply]
    by_cases e : i = j
    · subst i;rw [Pi.single_eq_same,map_one,ite_eq_left rfl]
    · rw [Pi.single_eq_of_ne e,map_zero,ite_eq_right e]
  have hn : M.det ≠ 0 := by
    intro hz
    have hh := ε.map_det M
    rw [he,Matrix.det_one,hz,map_zero] at hh
    exact zero_ne_one hh
  exact Matrix.eq_zero_of_mulVec_eq_zero hn ((action_vec D x).trans hx)

def eraseMap (B : Type) [CommRing B] (s : Finset J) : (J → B) →ₗ[B] (J → B) where
  toFun x := fun i => if i ∈ s then 0 else x i
  map_add' x y := by funext i;by_cases h : i ∈ s <;> simp [h]
  map_smul' c x := by funext i;by_cases h : i ∈ s <;> simp [h]

omit [IsDomain A] [Fintype J] in
theorem eraseMap_zero {B : Type} [CommRing B] {s : Finset J} {x : J → B} :
    eraseMap B s x = 0 ↔ ∀ i, i ∉ s → x i = 0 := by
  refine ⟨fun h i hi => ?_,fun h => ?_⟩
  · simpa [eraseMap,hi] using congrFun h i
  · funext i
    by_cases hi : i ∈ s
    · simp [eraseMap,hi]
    · simp [eraseMap,hi,h i hi]

theorem scalar_inj (f : (J → A) →ₗ[A] (L → A)) (g : (J → K) →ₗ[K] (L → K))
    (he : ∀ x, ε ∘ f x = g (ε ∘ x)) (s : Finset J)
    (hi : ∀ x, (∀ i, i ∉ s → x i = 0) → g x = 0 → x = 0)
    {x} (hs : ∀ i, i ∉ s → x i = 0) (hx : f x = 0) : x = 0 := by
  have hk : LinearMap.ker (g.prod (eraseMap K s)) = ⊥ := by
    apply eq_bot_iff.mpr
    intro y hy
    rw [Submodule.mem_bot]
    exact hi y (eraseMap_zero.mp (congrArg Prod.snd (LinearMap.mem_ker.mp hy)))
      (congrArg Prod.fst (LinearMap.mem_ker.mp hy))
  obtain ⟨p,hp⟩ := LinearMap.exists_leftInverse_of_injective _ hk
  let u := p.comp (LinearMap.inl K (L → K) (J → K))
  let v := p.comp (LinearMap.inr K (L → K) (J → K))
  let D := (scalarLift A u).comp f + (scalarLift A v).comp (eraseMap A s)
  refine eval_identity_inj ε D ?_ ?_
  · intro y
    have hm : ε ∘ eraseMap A s y = eraseMap K s (ε ∘ y) := by
      funext i;by_cases h : i ∈ s <;> simp [eraseMap,h]
    change ε ∘ (scalarLift A u (f y) + scalarLift A v (eraseMap A s y)) = _
    have hh (a b : J → A) : ε ∘ (a+b) = ε ∘ a + ε ∘ b := by funext i;exact map_add ε _ _
    rw [hh,scalarLift_eval,scalarLift_eval,he,hm]
    change p (g (ε ∘ y),0) + p (0,eraseMap K s (ε ∘ y)) = _
    rw [← map_add,Prod.mk_add_mk,add_zero,zero_add]
    exact DFunLike.congr_fun hp (ε ∘ y)
  · simp [D,hx,eraseMap_zero.mpr hs]

end
end PhaseTwo.Manuscript.Koszul
