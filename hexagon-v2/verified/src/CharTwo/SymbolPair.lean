import CharTwo.SymbolHeight

/-!
# Weights of a product action

The two torus decompositions can be combined by composing the
individual character projections. This gives a split product action
without any assumptions on the dimension of the ambient representation.
-/
namespace CharTwo.Symbol.Weights
noncomputable section
set_option autoImplicit false

variable {K Γ Λ V M : Type} [Field K] [Group Γ] [AddCommGroup V] [Module K V]
  [AddCommGroup M] [Module K M]
  (W : Weights K Γ Λ) (ρ π : Action K Γ V)

/-- Vectors which admit a finite decomposition by torus labels. -/
def splitPart : Submodule K V where
  carrier := {x | ∃ (s : Finset Λ) (v : Λ → V), (∀ i, v i ∈ W.eig ρ i) ∧
    (∀ i ∉ s, v i = 0) ∧ ∑ i ∈ s, v i = x}
  zero_mem' := ⟨∅,fun _ => 0,fun _ => Submodule.zero_mem _,fun _ _ => rfl,Finset.sum_empty⟩
  add_mem' := by
    classical
    rintro _ _ ⟨s,v,hv,hvs,rfl⟩ ⟨t,w,hw,hwt,rfl⟩
    refine ⟨s∪t,fun i => v i + w i,fun i => Submodule.add_mem _ (hv i) (hw i),?_,?_⟩
    · intro i hi
      change v i + w i = 0
      rw [hvs i (fun h => hi (Finset.mem_union_left _ h)),
        hwt i (fun h => hi (Finset.mem_union_right _ h)),add_zero]
    · rw [Finset.sum_add_distrib,
        ← Finset.sum_subset (Finset.subset_union_left (s₁ := s) (s₂ := t)) (fun i _ => hvs i),
        ← Finset.sum_subset (Finset.subset_union_right (s₁ := s) (s₂ := t)) (fun i _ => hwt i)]
  smul_mem' := by
    rintro c _ ⟨s,v,hv,hout,rfl⟩
    exact ⟨s,fun i => c • v i,fun i => Submodule.smul_mem _ _ (hv i),
      fun i hi => by change c • v i = 0; rw [hout _ hi,smul_zero],(Finset.smul_sum ..).symm⟩

variable {W ρ π}

theorem eig_splitPart {x : V} {i : Λ} (hx : x ∈ W.eig ρ i) : x ∈ W.splitPart ρ := by
  classical
  refine ⟨{i},fun j => if j = i then x else 0,?_,?_,by simp⟩
  · intro j
    by_cases he : j = i
    · subst j; simpa using hx
    · simp [he]
  · intro j hj
    simp only [Finset.mem_singleton] at hj
    exact ite_eq_right hj

/-- Image splitting with the same character labels. -/
theorem Split.image {τ : Action K Γ M} (d : W.Split ρ) (f : V →ₗ[K] M)
    (hf : ∀ t ∈ W.torus, ∀ x, f (ρ t x) = τ t (f x))
    (hs : Function.Surjective f) : W.Split τ := by
  intro y
  obtain ⟨x,rfl⟩ := hs y
  rw [← d.sum_proj x, map_sum]
  apply (W.splitPart τ).sum_mem
  intro i _
  apply eig_splitPart (i := i)
  intro t ht
  rw [← hf t ht, (W.mem_eig _).mp (d.weight_proj _ _) t ht,map_smul]

/-- Unit laws needed for separating the two product characters. -/
structure UnitLaws (W : Weights K Γ Λ) : Prop where
  torus : 1 ∈ W.torus
  upper : 1 ∈ W.upper
  lower : 1 ∈ W.lower
  χ : ∀ i, W.χ i 1 = 1

def pair (h : W.UnitLaws) : Weights K (Γ × Γ) (Λ × Λ) where
  torus := W.torus ×ˢ W.torus
  upper := W.upper ×ˢ W.upper
  lower := W.lower ×ˢ W.lower
  χ i t := W.χ i.1 t.1 * W.χ i.2 t.2
  ht i := W.ht i.1 + W.ht i.2
  separate := by
    intro i j hne
    by_cases he : i.1 = j.1
    · obtain ⟨t,ht,hχ⟩ := W.separate (show i.2 ≠ j.2 from fun h => hne (Prod.ext he h))
      exact ⟨(1,t),⟨h.torus,ht⟩,by simp only [h.χ,one_mul]; exact hχ⟩
    · obtain ⟨t,ht,hχ⟩ := W.separate he
      exact ⟨(t,1),⟨ht,h.torus⟩,by simp only [h.χ,mul_one]; exact hχ⟩

def Commutes (ρ π : Action K Γ V) : Prop := ∀ g h x, ρ g (π h x) = π h (ρ g x)

namespace Commutes
variable (c : Commutes ρ π) (h : W.UnitLaws)

theorem rev (c : Commutes ρ π) : Commutes π ρ := fun g h x => (c h g x).symm

def both (c : Commutes ρ π) : Action K (Γ × Γ) V where
  toFun p := ρ p.1 * π p.2
  map_one' := by simp
  map_mul' x y := by
    apply LinearMap.ext
    intro v
    simp only [Prod.fst_mul,Prod.snd_mul,map_mul,mul_apply_eq_comp]
    rw [c y.1 x.2]

theorem both_apply (x : V) (g h : Γ) : c.both (g,h) x = ρ g (π h x) := rfl

theorem eig_iff {x : V} {i : Λ × Λ} :
    x ∈ (pair h).eig c.both i ↔ x ∈ W.eig ρ i.1 ∧ x ∈ W.eig π i.2 := by
  constructor
  · intro hx
    refine ⟨fun t ht => ?_,fun t ht => ?_⟩
    · have he := (mem_eig _ _).mp hx (t,1) ⟨ht,h.torus⟩
      change ρ t (π 1 x) = (W.χ i.1 t * W.χ i.2 1) • x at he
      rwa [h.χ,mul_one,map_one,one_apply_eq_self] at he
    · have he := (mem_eig _ _).mp hx (1,t) ⟨h.torus,ht⟩
      change ρ 1 (π t x) = (W.χ i.1 1 * W.χ i.2 t) • x at he
      rwa [h.χ,one_mul,map_one,one_apply_eq_self] at he
  · rintro ⟨hl,hr⟩ ⟨t,u⟩ ⟨ht,hu⟩
    change ρ t (π u x) = (W.χ i.1 t * W.χ i.2 u) • x
    rw [c t u, (mem_eig _ _).mp hl t ht, map_smul,(mem_eig _ _).mp hr u hu,smul_smul]

variable (d : W.Split ρ) (b : W.Split π)

include c in
theorem proj_other (i : Λ) (g : Γ) (x : V) :
    ρ g (b.proj i x) = b.proj i (ρ g x) :=
  b.natural b (ρ g) (fun t _ => c g t) i x

include c in
theorem proj_both (i j : Λ) (x : V) : d.proj i (b.proj j x) = b.proj j (d.proj i x) :=
  b.natural b (d.proj i) (fun t _ y => (c.rev.proj_other d _ t y).symm) j x

theorem split (d : W.Split ρ) (b : W.Split π) : (pair h).Split c.both := by
  intro x
  rw [← b.sum_proj x]
  apply ((pair h).splitPart c.both).sum_mem
  intro j _
  rw [← d.sum_proj (b.proj j x)]
  apply ((pair h).splitPart c.both).sum_mem
  intro i _
  apply eig_splitPart (i := (i,j))
  rw [c.eig_iff h]
  exact ⟨d.weight_proj _ _,(c.proj_both d b i j x).symm ▸ b.weight_proj _ _⟩

theorem proj_apply (i : Λ × Λ) (x : V) :
    (c.split h d b).proj i x = d.proj i.1 (b.proj i.2 x) := by
  rw [← (c.split h d b).sum_proj x,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  let z := (c.split h d b).proj j x
  have hz : z ∈ (pair h).eig c.both j := (c.split h d b).weight_proj _ _
  obtain ⟨hl,hr⟩ := (c.eig_iff h).mp hz
  by_cases he : i = j
  · subst j
    rw [(c.split h d b).proj_same hz,b.proj_same hr,d.proj_same hl]
  · rw [(c.split h d b).proj_other he hz]
    by_cases hu : i.2 = j.2
    · rw [hu,b.proj_same hr,d.proj_other (fun hh => he (Prod.ext hh hu)) hl]
    · rw [b.proj_other hu hr,map_zero]

end Commutes
end
end CharTwo.Symbol.Weights
