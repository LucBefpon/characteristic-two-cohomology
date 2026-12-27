import CharTwo.SymbolWeights

/-!
# Simultaneous eigenspace projections

The operators here need only have a spanning family of simultaneous eigenvectors.
They will be infinitesimal right translations by a toral subspace. Characters of
the torus need not stay distinct on this infinitesimal subspace.
-/

namespace PhaseTwo.DefectGood

noncomputable section
set_option autoImplicit false

variable {K V I : Type} [Field K] [AddCommGroup V] [Module K V]
    {P : I → Module.End K V} {a b : I → K} {x : V}

def Eigen (P : I → Module.End K V) (a : I → K) (x : V) : Prop :=
  ∀ i, P i x = a i • x

/-- Every vector admits a finite weight decomposition. -/
def Diagonal (P : I → Module.End K V) : Prop :=
  ∀ x : V, ∃ (s : Finset (I → K)) (f : (I → K) → V),
    (∀ a, Eigen P a (f a)) ∧ (∀ a ∉ s, f a = 0) ∧ ∑ a ∈ s, f a = x

namespace Diagonal

variable (P)
open Classical in
def elementary (a b : I → K) : Module.End K V :=
  if h : ∃ i, a i ≠ b i then
    let i := h.choose
    (a i - b i)⁻¹ • (P i - b i • LinearMap.id)
  else LinearMap.id

def extract (a : I → K) : List (I → K) → Module.End K V
  | [] => LinearMap.id
  | b :: l => (elementary P a b).comp (extract a l)

variable {P}

theorem elementary_eigen (a b : I → K) {c : I → K} (hx : Eigen P c x) :
    ∃ r : K, elementary P a b x = r • x ∧ (c = a → r = 1) ∧ (c = b → a ≠ b → r = 0) := by
  unfold elementary
  split
  · next h =>
    let i := h.choose
    have hi : a i ≠ b i := h.choose_spec
    refine ⟨(a i - b i)⁻¹ * (c i - b i),?_,?_,?_⟩
    · simp only [LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.id_apply,hx _,mul_smul,
        sub_smul,i]
    · rintro rfl
      exact inv_mul_cancel₀ (sub_ne_zero.mpr hi)
    · rintro rfl _
      rw [sub_self,mul_zero]
  · next h =>
    refine ⟨1,(one_smul K x).symm,fun _ => rfl,fun _ hn => ?_⟩
    exact (h (Function.ne_iff.mp hn)).elim

theorem extract_scalar (a : I → K) (l : List (I → K)) (hx : Eigen P b x) :
    ∃ r : K, extract P a l x = r • x ∧ (b = a → r = 1) ∧ (b ∈ l → a ≠ b → r = 0) := by
  induction l with
  | nil => exact ⟨1,(one_smul K x).symm,fun _ => rfl,fun h => (List.not_mem_nil h).elim⟩
  | cons c l ih =>
    obtain ⟨u,hu,hua,hul⟩ := ih
    obtain ⟨r,hr,hra,hrc⟩ := elementary_eigen a c hx
    refine ⟨u*r,by rw [extract,LinearMap.comp_apply,hu,map_smul,hr,mul_smul],
      fun h => by rw [hua h,hra h,one_mul],fun hb hn => ?_⟩
    rcases List.mem_cons.mp hb with rfl | h
    · rw [hrc rfl hn,mul_zero]
    · rw [hul h hn,zero_mul]

theorem extract_same (l : List (I → K)) (hx : Eigen P a x) : extract P a l x = x := by
  obtain ⟨_,h,h',_⟩ := extract_scalar a l hx
  rw [h,h' rfl,one_smul]

theorem extract_other (l : List (I → K)) (hx : Eigen P b x) (hb : b ∈ l) (hn : a ≠ b) :
    extract P a l x = 0 := by
  obtain ⟨_,h,_,h'⟩ := extract_scalar a l hx
  rw [h,h' hb hn,zero_smul]

theorem extract_mem (a : I → K) (l : List (I → K)) {S : Submodule K V}
    (hS : ∀ i, ∀ y ∈ S, P i y ∈ S) (hx : x ∈ S) : extract P a l x ∈ S := by
  induction l with
  | nil => exact hx
  | cons b l ih =>
    rw [extract,LinearMap.comp_apply]
    unfold elementary
    split
    · exact S.smul_mem _ (S.sub_mem (hS _ _ ih) (S.smul_mem _ ih))
    · exact ih

variable (d : Diagonal P)

def support (d : Diagonal P) (x : V) : Finset (I → K) := (d x).choose

def components (d : Diagonal P) (x : V) : (I → K) → V := (d x).choose_spec.choose

theorem weight (x : V) (a : I → K) : Eigen P a (d.components x a) :=
  (d x).choose_spec.choose_spec.1 a

theorem zero_outside (h : a ∉ d.support x) : d.components x a = 0 :=
  (d x).choose_spec.choose_spec.2.1 a h

theorem total (x : V) : ∑ a ∈ d.support x, d.components x a = x :=
  (d x).choose_spec.choose_spec.2.2

theorem extract_eq (a : I → K) (l : List (I → K)) (hs : ∀ b ∈ d.support x, b ∈ l) :
    extract P a l x = d.components x a := by
  classical
  conv_lhs => rw [← d.total x,map_sum]
  rw [Finset.sum_eq_single a]
  · exact extract_same l (d.weight x a)
  · exact fun b hb hne => extract_other l (d.weight x b) (hs b hb) hne.symm
  · intro ha
    rw [d.zero_outside ha,map_zero]

def proj (d : Diagonal P) (a : I → K) : Module.End K V where
  toFun x := d.components x a
  map_add' x y := by
    let l := (d.support x).toList ++ (d.support y).toList ++ (d.support (x+y)).toList
    rw [← d.extract_eq a l (x := x+y) (fun b hb => by simp [l,hb]),← d.extract_eq a l (x := x) (fun b hb => by simp [l,hb]),
      ← d.extract_eq a l (x := y) (fun b hb => by simp [l,hb]),map_add]
  map_smul' k x := by
    let l := (d.support x).toList ++ (d.support (k • x)).toList
    rw [← d.extract_eq a l (x := k • x) (fun b hb => by simp [l,hb]), ← d.extract_eq a l (x := x) (fun b hb => by simp [l,hb]),
      map_smul]
    rfl

theorem weight_proj (a : I → K) (x : V) : Eigen P a (d.proj a x) := d.weight x a

theorem sum_proj (x : V) : ∑ a ∈ d.support x, d.proj a x = x := d.total x

theorem proj_mem (a : I → K) {S : Submodule K V} (hS : ∀ i, ∀ y ∈ S, P i y ∈ S)
    (hx : x ∈ S) : d.proj a x ∈ S := by
  rw [show d.proj a x = d.components x a from rfl,← d.extract_eq a (d.support x).toList
    (fun _ ha => Finset.mem_toList.mpr ha)]
  exact extract_mem _ _ hS hx

theorem proj_same (hx : Eigen P a x) : d.proj a x = x :=
  (d.extract_eq a (d.support x).toList (fun _ ha => Finset.mem_toList.mpr ha)).symm.trans
    (extract_same _ hx)

theorem proj_other (hx : Eigen P b x) (hn : a ≠ b) : d.proj a x = 0 :=
  (d.extract_eq a (b :: (d.support x).toList)
    (fun _ ha => List.mem_cons_of_mem _ (Finset.mem_toList.mpr ha))).symm.trans
    (extract_other _ hx (List.mem_cons_self ..) hn)

theorem shift (M : Module.End K V) (b : I → K)
    (h : ∀ a y, Eigen P a y → Eigen P (a+b) (M y)) (a : I → K) (x : V) :
    M (d.proj a x) = d.proj (a+b) (M x) := by
  rw [← d.sum_proj x,map_sum,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hca : c = a
  · subst c
    rw [d.proj_same (d.weight_proj _ _),d.proj_same (h _ _ (d.weight_proj _ _))]
  rw [d.proj_other (d.weight_proj _ _) (Ne.symm hca),map_zero,
    d.proj_other (h _ _ (d.weight_proj _ _)) (fun he => hca (add_right_cancel he.symm))]

theorem commute (M : Module.End K V) (h : ∀ i y, P i (M y) = M (P i y)) (a : I → K) (x : V) :
    M (d.proj a x) = d.proj a (M x) := by
  have he : ∀ b y, Eigen P b y → Eigen P (b+0) (M y) := by
    intro b y hy i
    rw [h,hy i,map_smul,add_zero]
  simpa only [add_zero] using d.shift M 0 he a x

theorem apply_operator (i : I) (a : I → K) (x : V) :
    d.proj a (P i x) = a i • d.proj a x := by
  rw [← d.sum_proj x,map_sum,map_sum,map_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [d.weight_proj b x i,map_smul]
  by_cases h : a = b
  · rw [h]
  rw [d.proj_other (d.weight_proj _ _) h,smul_zero,smul_zero]

end Diagonal
end
end PhaseTwo.DefectGood

