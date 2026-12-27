import CharTwo.BarAlternateProduct

/-!
# Resolution comparisons under change of the acting algebra

A map A → B preserving the two augmentations restricts a resolution
over B to an exact complex over A. Its terms need not be injective
over A. Only injectivity over A of the *target* terms will be used.
-/

namespace CharTwo.Bar.Alternate.Restriction
noncomputable section
open Resolution
set_option autoImplicit false

variable {K A B : Type} [Field K] [Ring A] [Algebra K A] [Ring B] [Algebra K B]
  {ε : A →ₐ[K] K} {θ : B →ₐ[K] K} (F : A →ₐ[K] B)
  (R : Model θ) (S : Model ε)

section

variable {U W V : Type} [AddCommGroup U] [Module K U] [Module B U]
  [AddCommGroup W] [Module K W] [Module B W] [IsScalarTower K B W]
  [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower K A V]

def Linear (t : U →ₗ[K] V) : Prop := ∀ a x, t (F a • x) = a • t x

theorem extend (inj : IsInjectiveModule A V) (j : U →ₗ[B] W)
    (t : U →ₗ[K] V) (ht : Linear F t) (hj : ∀ x, j x = 0 → t x = 0) :
    ∃ g : W →ₗ[K] V, Linear F g ∧ ∀ x, g (j x) = t x := by
  let : Module A U := Module.compHom U F.toRingHom
  let : Module A W := Module.compHom W F.toRingHom
  let : IsScalarTower K A W := IsScalarTower.of_algebraMap_smul fun c w => by
    change F (algebraMap K A c) • w = c • w
    rw [F.commutes,algebraMap_smul]
  let J : U →ₗ[A] W := {
    toFun := j
    map_add' := map_add j
    map_smul' := fun a x => map_smul j (F a) x }
  let T : U →ₗ[A] V := {
    toFun := t
    map_add' := map_add t
    map_smul' := ht }
  obtain ⟨g,hg⟩ := extend_map inj J T hj
  exact ⟨g.restrictScalars K,fun a x => map_smul g a x,hg⟩

end

open scoped DirectSum

variable {V : Type} [AddCommGroup V] [Module K V]

def assemble (f : ∀ n, R.term n →ₗ[K] V) : R.space →ₗ[K] V :=
  (DirectSum.toModule K ℕ V f).comp (R.collapse.symm.toLinearMap.restrictScalars K)

theorem assemble_apply (f : ∀ n, R.term n →ₗ[K] V) (n : ℕ) {x : R.space} (hx : x ∈ R.term n) :
    assemble R f x = f n ⟨x,hx⟩ := by
  change DirectSum.toModule K ℕ V f (R.collapse.symm (⟨x,hx⟩ : R.term n).val) = _
  rw [R.decompose_term]
  exact DirectSum.toModule_lof K (φ := f) n ⟨x,hx⟩

theorem total_ext {f g : R.space →ₗ[K] V}
    (h : ∀ n, ∀ x ∈ R.term n, f x = g x) (x : R.space) : f x = g x := by
  obtain ⟨z,rfl⟩ := R.collapse.surjective x
  induction z using DirectSum.induction_on with
  | zero => simp
  | add _ _ h k => rw [map_add,map_add,map_add,h,k]
  | of n y =>
    apply h n
    change R.collapse (DirectSum.lof B ℕ (fun i => ↥(R.term i)) n y) ∈ R.term n
    rw [← R.decompose_term,LinearEquiv.apply_symm_apply]
    exact y.property

theorem assemble_linear [Module A V] (f : ∀ n, R.term n →ₗ[K] V)
    (hf : ∀ n, Linear F (f n)) : Linear F (assemble R f) := by
  intro a x
  obtain ⟨z,rfl⟩ := R.collapse.surjective x
  induction z using DirectSum.induction_on with
  | zero => simp
  | add _ _ h k => rw [map_add,smul_add,map_add,map_add,h,k,smul_add]
  | of n y =>
    have hy : R.collapse (DirectSum.lof B ℕ (fun i => ↥(R.term i)) n y) = y.val :=
      (congrArg R.collapse (R.decompose_term y)).symm.trans (R.collapse.apply_symm_apply _)
    change assemble R f (F a • R.collapse (DirectSum.lof B ℕ (fun i => ↥(R.term i)) n y)) =
      a • assemble R f (R.collapse (DirectSum.lof B ℕ (fun i => ↥(R.term i)) n y))
    rw [hy,assemble_apply R f n y.property,assemble_apply R f n ((R.term n).smul_mem (F a) y.property)]
    exact hf n a y

abbrev Map := R.space →ₗ[K] S.space

def Raises (t : Map R S) (q : ℕ) : Prop :=
  ∀ n, ∀ x ∈ R.term n, t x ∈ S.term (n+q)

def Chain (t : Map R S) : Prop := ∀ x, S.d (t x) = t (R.d x)

structure Comparison where
  map : Map R S
  linear : Linear F map
  chain : Chain R S map
  degree : Raises R S map 0
  start : ∀ c : K, map (R.start (c : Ground θ)) = S.start (c : Ground ε)

def HomotopyDegree (h : Map R S) (q : ℕ) : Prop :=
  (∀ x ∈ R.term 0, q = 0 → h x = 0) ∧
  (∀ x ∈ R.term 0, h x ∈ S.term (q-1)) ∧
  ∀ n, ∀ x ∈ R.term (n+1), h x ∈ S.term (n+q)

def GradedHomotopic (q : ℕ) (f g : Map R S) : Prop :=
  ∃ h : Map R S, Linear F h ∧ HomotopyDegree R S h q ∧
    ∀ x, S.d (h x) + h (R.d x) = f x - g x

def Base (f : Map R S) : Prop :=
  ∃ w : S.Cochain, ∀ c : K, S.d (w (c : Ground ε)) = f (R.start (c : Ground θ))


end
end CharTwo.Bar.Alternate.Restriction
