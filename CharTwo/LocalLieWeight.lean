import CharTwo.LocalRootVector

/-!
# Lie weight projections and grade estimates for root actions
-/

namespace CharTwo.AffineGroup
open CharTwo.Lattice Symbol
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {a b c : F.P}

def localAction (G : AffineGroup K A) : Action K (G.Point K) G.lie where
  toFun := localAd
  map_one' := LinearMap.ext localAd_one
  map_mul' g h := LinearMap.ext (localAd_mul g h)

variable [Infinite K]

theorem Torus.Weight.unique {r : ℕ} {T : G.Torus r} {a b : Lattice r} {x : G.lie}
    (h : T.Weight a x) (h' : T.Weight b x) (hx : x ≠ 0) : a = b := by
  by_contra hn
  obtain ⟨t,ht⟩ := Lattice.separate (K := K) hn
  exact ht (Units.ext (smul_left_injective K hx ((h t).symm.trans (h' t))))

namespace Flag.Data
variable (d)

theorem adEig {x : G.lie} : x ∈ d.weights.eig G.localAction a ↔ F.T.Weight a x := by
  constructor
  · intro h t
    exact (h _ ⟨t,rfl⟩).trans (congrArg (· • x) (F.T.χ_apply a t))
  · rintro h _ ⟨t,rfl⟩
    exact (h t).trans (congrArg (· • x) (F.T.χ_apply _ _).symm)

theorem adSplit [CharP K 2] [Algebra.FiniteType K A] : d.weights.Split G.localAction := by
  classical
  intro x
  obtain ⟨S,v,hv,he⟩ := F.T.ad_expansion x
  refine ⟨S,fun i => if i ∈ S then v i else 0,fun i => ?_,fun i hi => ite_eq_right hi,?_⟩
  · dsimp only
    split
    · next hi => exact d.adEig.mpr (hv i hi).1
    · exact Submodule.zero_mem _
  exact (Finset.sum_congr rfl (fun i hi => ite_eq_left hi)).trans he

variable [CharP K 2] [Algebra.FiniteType K A]

def weightProj (a : F.P) : G.lie →ₗ[K] G.lie := d.adSplit.proj a

theorem weightProj_same {x : G.lie} (hx : F.T.Weight a x) : d.weightProj a x = x :=
  d.adSplit.proj_same (d.adEig.mpr hx)

theorem weightProj_other {x : G.lie} (hn : b ≠ a) (hx : F.T.Weight a x) : d.weightProj b x = 0 :=
  d.adSplit.proj_other hn (d.adEig.mpr hx)

def grades (a : F.P) (P : ℤ → Prop) : Submodule K G.lie where
  carrier := {v | ∀ b, ¬P (Lattice.pair b (d.coroot a)) → d.weightProj b v = 0}
  zero_mem' _ _ := map_zero _
  add_mem' {v w} hv hw b hn := by rw [map_add,hv b hn,hw b hn,add_zero]
  smul_mem' k v hv b hn := by rw [map_smul,hv b hn,smul_zero]

theorem grade_mem {P : ℤ → Prop} {x : G.lie} (hx : F.T.Weight b x)
    (hb : P (Lattice.pair b (d.coroot a))) : x ∈ d.grades a P :=
  fun _ hn => d.weightProj_other (fun e => hn (e.symm ▸ hb)) hx

theorem grade_map {P : ℤ → Prop} (f : G.lie →ₗ[K] G.lie) (M : Submodule K G.lie)
    (hf : ∀ (b : F.P) (x : G.lie), P (Lattice.pair b (d.coroot a)) →
      F.T.Weight b x → f x ∈ M)
    {y : G.lie} (hy : y ∈ d.grades a P) : f y ∈ M := by
  rw [← d.adSplit.sum_proj y, map_sum]
  refine M.sum_mem (fun b _ => ?_)
  by_cases hb : P (Lattice.pair b (d.coroot a))
  · exact hf b _ hb (d.adEig.mp (d.adSplit.weight_proj b y))
  · rw [show d.adSplit.proj b y = 0 from hy b hb,map_zero]
    exact M.zero_mem

end Flag.Data

namespace Flag.Parameter
variable [CharP K 2] [Algebra.FiniteType K A]
    (p : F.Parameter b) {x : G.lie} {M : Submodule K G.lie}

theorem fixed_of_terms (h : ∀ n : ℕ, 0 < n → p.term x n = 0) (t : K) :
    localAd (p.u t) x = x := by
  obtain ⟨N,hN,he⟩ := p.expansion x
  rw [he,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega)),p.term_zero,pow_zero,
    one_smul]
  intro n _ hn
  rw [h _ (Nat.pos_of_ne_zero hn),smul_zero]

theorem through_one (h : ∀ n : ℕ, 2 ≤ n → p.term x n ∈ M) (t : K) :
    localAd (p.u t) x - (x + t • G.model.ad x p.vector) ∈ M := by
  obtain ⟨N,hN,he⟩ := p.expansion x
  have h₀ : 0 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
  have h₁ : 1 ∈ (Finset.range N).erase 0 :=
    Finset.mem_erase.mpr ⟨one_ne_zero,Finset.mem_range.mpr (by omega)⟩
  rw [he,← Finset.add_sum_erase _ _ h₀,← Finset.add_sum_erase _ _ h₁,
    p.term_zero,p.term_one,pow_zero,one_smul,pow_one,← add_assoc,add_sub_cancel_left]
  apply M.sum_mem
  intro n hn
  obtain ⟨h₁',hn⟩ := Finset.mem_erase.mp hn
  have h₀' := (Finset.mem_erase.mp hn).1
  exact M.smul_mem _ (h n (by omega))

theorem through_zero (h : ∀ n : ℕ, 0 < n → p.term x n ∈ M) (t : K) :
    localAd (p.u t) x - x ∈ M := by
  obtain ⟨N,hN,he⟩ := p.expansion x
  have h₀ : 0 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
  rw [he,← Finset.add_sum_erase _ _ h₀,p.term_zero,pow_zero,one_smul,add_sub_cancel_left]
  exact M.sum_mem fun n hn => M.smul_mem _ (h n (Nat.pos_of_ne_zero (Finset.mem_erase.mp hn).1))

theorem into_grades (d : F.Data) {P Q : ℤ → Prop}
    (hp : ∀ m, P m → ∀ n : ℕ, Q (m + n * Lattice.pair b (d.coroot a)))
    (hx : x ∈ d.grades a P) (t : K) : localAd (p.u t) x ∈ d.grades a Q := by
  apply d.grade_map _ _ _ hx
  intro c y hc hy
  obtain ⟨N,_,he⟩ := p.expansion y
  rw [he]
  apply Submodule.sum_mem
  intro n _
  exact Submodule.smul_mem _ _ (d.grade_mem (p.term_weight hy n) (by
    rw [add_pair,smul_pair];exact hp _ hc _))

end Flag.Parameter
end
end CharTwo.AffineGroup
