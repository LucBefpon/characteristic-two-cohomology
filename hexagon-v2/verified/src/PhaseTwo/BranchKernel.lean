import PhaseTwo.BranchRank

/-!
# A full-dimensional integral quotient through a marked point

The kernel is minimal. Multiplying a kernel element by a function
from the base gives a useful annihilator after a power. The base
function is nonzero, but may vanish at the marked point.
-/
namespace PhaseTwo.Branch
open CharTwo CharTwo.Local CharTwo.OrbitOpen PhaseTwo.Multiplicity
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K R B : Type} [Field K] [CommRing R] [CommRing B] [Algebra K R] [Algebra K B]

variable {C : Type} [CommRing C] [Algebra K C]
    {f : R →ₐ[K] B} {g : B →ₐ[K] C} {w : C →ₐ[K] K}

def awayPow (x : B) (g : B →ₐ[K] C) [IsDomain C] : Submonoid B where
  carrier := {b | ∃ (n : ℕ) (u : B), g u ≠ 0 ∧ x^n*u = b}
  one_mem' := ⟨0,1,by simp,by simp⟩
  mul_mem' := by
    rintro _ _ ⟨n,u,hu,rfl⟩ ⟨m,v,hv,rfl⟩
    exact ⟨n+m,u*v,by rw [map_mul]; exact mul_ne_zero hu hv,by rw [pow_add,mul_mul_mul_comm]⟩

variable [IsAlgClosed K] [Algebra.FiniteType K R] [Algebra.FiniteType K C] [IsDomain C]

theorem meets_base [IsDomain R] {i : R →ₐ[K] C} (hd : ringKrullDim C ≤ ringKrullDim R)
    {u : C} (hu : u ≠ 0) : ∃ (c : R) (z : C), c ≠ 0 ∧ i c = u*z := by
  let I := Ideal.span ({u} : Set C)
  let M := (nonZeroDivisors R).map i.toMonoidHom
  by_contra hn
  have hdis : Disjoint (↑I : Set C) (↑M : Set C) := by
    rw [Set.disjoint_left]
    rintro _ h ⟨c,hc,rfl⟩
    obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp h
    exact hn ⟨c,z,nonZeroDivisors.ne_zero hc,hz⟩
  obtain ⟨Q,hQ,hIQ,hQM⟩ := Ideal.exists_le_prime_disjoint I M hdis
  let p := Ideal.Quotient.mkₐ K Q
  have hi : Function.Injective (p.comp i) := by
    rw [RingHom.injective_iff_ker_eq_bot]
    apply bot_unique
    intro c hc
    by_contra hn'
    have hq : i c ∈ Q := Ideal.Quotient.eq_zero_iff_mem.mp hc
    exact Set.disjoint_left.mp hQM hq
      ⟨c,mem_nonZeroDivisors_of_ne_zero (show c ≠ 0 from hn'),rfl⟩
  have hp : ¬ Function.Injective p := by
    intro hp
    exact hu (hp ((Ideal.Quotient.eq_zero_iff_mem.mpr
      (hIQ (Ideal.subset_span (Set.mem_singleton u)))).trans (map_zero p).symm))
  exact (dim_drop (f := p) (Ideal.Quotient.mkₐ_surjective _ _) hp).not_ge
    (hd.trans (dim_mono hi))

variable [CharP K 2] [Algebra.FiniteType K B]

omit [Algebra.FiniteType K C] in
theorem annihilator (h : Approx f (w.comp g)) (hg : Function.Surjective g)
    (hd : ringKrullDim R ≤ ringKrullDim C) {x : B} (hx : g x = 0) :
    ∃ (n : ℕ) (u : B), g u ≠ 0 ∧ x^n*u = 0 := by
  by_contra hn
  have hdis : Disjoint (↑(⊥ : Ideal B) : Set B) (awayPow x g) := by
    rw [Set.disjoint_left]
    rintro _ hz ⟨n,u,hu,rfl⟩
    exact hn ⟨n,u,hu,hz⟩
  obtain ⟨Q,hQ,_,hQM⟩ := Ideal.exists_le_prime_disjoint _ _ hdis
  rw [Set.disjoint_left] at hQM
  have hle (a : B) (ha : a ∈ Q) : g a = 0 := by
    by_contra hga
    exact hQM ha ⟨0,a,hga,by rw [pow_zero,one_mul]⟩
  let p := Ideal.Quotient.mkₐ K Q
  let j := Ideal.Quotient.liftₐ Q g hle
  have hj : Function.Surjective j := by
    intro z
    obtain ⟨a,rfl⟩ := hg z
    exact ⟨p a,rfl⟩
  have hj' : ¬ Function.Injective j := by
    intro hi
    have he : p x = 0 := hi (hx.trans (map_zero j).symm)
    exact hQM (Ideal.Quotient.eq_zero_iff_mem.mp he) ⟨1,1,by simp,by simp⟩
  have happ : Approx (p.comp f) (w.comp j) :=
    Approx.quotient (g := p) h (Ideal.Quotient.mkₐ_surjective _ _)
  exact (dim_drop hj hj').not_ge (happ.upper.trans hd)

theorem kernel_relation [IsDomain R] (h : Approx f (w.comp g)) (hg : Function.Surjective g)
    (hd : ringKrullDim R ≤ ringKrullDim C) {x : B} (hx : g x = 0) :
    ∃ (c : R) (u : B) (n : ℕ), c ≠ 0 ∧ g u ≠ 0 ∧ x^n*u = 0 ∧ g (f c - u) = 0 := by
  have h' := h.quotient hg
  obtain ⟨n,t,ht,he⟩ := annihilator h hg hd hx
  obtain ⟨c,z,hc,hz⟩ := meets_base (i := g.comp f) h'.upper ht
  obtain ⟨b,rfl⟩ := hg z
  have hg' : g (t*b) = g (f c) := (map_mul g t b).trans hz.symm
  exact ⟨c,t*b,n,hc,by rw [hg']; exact (map_ne_zero_iff _ (h'.injective hd)).mpr hc,
    by rw [← mul_assoc,he,zero_mul],by rw [map_sub,hg',sub_self]⟩

end
end PhaseTwo.Branch

