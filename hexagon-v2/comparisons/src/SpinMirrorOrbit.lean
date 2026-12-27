import SpinCliffordGeneration

/-!
# Spanning the quotient by the polar radical using products of two symmetries
-/
namespace PhaseTwo.ManuscriptLate.SpinComparison.Direct
noncomputable section
open SO (Space Index End form Tail)
open Minors (Letter e f)
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 140000
open CharTwo CharTwo.AffineGroup CharTwo.ExtensionA204.ConcreteExamples
variable {n : ℕ} {alt : Bool} {K A R S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A}

open Clifford
open SO (Vec)

def topPart : Space n alt K →ₗ[K] Vec n K where
  toFun x := x ∘ Sum.inl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem detects {x : Space n alt K} (hx : topPart x ≠ 0) :
    ∃ i b, B (slot K alt i b) x ≠ 0 := by
  by_contra! he
  apply hx
  funext j
  rcases Minors.letter j with hj|hj
  · rw [hj]
    exact (B_F x _).symm.trans (he _ true)
  rw [hj]
  exact (B_E x _).symm.trans (he _ false)

variable [CharP K 2] {x : Space n alt K}

/-- There is a norm-one symmetry fixing x and a norm-one direction not
orthogonal to x. In odd dimension the former can be the radical direction. -/
theorem directions (hn : alt = true → 2 ≤ n) (hx : topPart x ≠ 0) :
    ∃ y z : Space n alt K, form y = 1 ∧ B y x = 0 ∧ form z = 1 ∧ B z x ≠ 0 := by
  obtain ⟨i,b,hu⟩ := detects hx
  have he (ha : alt = true) : (Finset.univ.erase i).Nonempty := by
    rw [← Finset.card_pos,Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,
      Fintype.card_fin]
    have := hn ha
    omega
  obtain ⟨v,hv,he₁,he₂,_⟩ :=
    spare (K := K) (Finset.univ.erase i) i (Finset.notMem_erase _ _) alt he
  let u := slot K alt i b
  have h : B v u = 0 := by
    unfold u
    cases b
    · exact he₁
    exact he₂
  let y := v + (B v x / B u x) • u
  have h₁ : form y = 1 := by
    rw [show y = _ from rfl,q_add,SO.form_smul,show form u = 0 from q_slot _ _,
      mul_zero,add_zero,B_comm v (_ • u),B_smul,B_comm u v,h,mul_zero,add_zero,hv]
  have h₂ : B y x = 0 := by
    rw [show y = _ from rfl,B_add,B_smul,div_mul_cancel₀ _ (show B u x ≠ 0 from hu),Clifford.twice K]
  have h₃ : B y u = 0 := by
    rw [show y = _ from rfl,B_add,h,B_smul,B_self,mul_zero,add_zero]
  exact ⟨y,y+u,h₁,h₂,by rw [q_add,h₁,show form u = 0 from q_slot _ _,h₃,add_zero,add_zero],
    by rw [B_add,h₂,zero_add]; exact hu⟩

omit [CharP K 2] in
private theorem avoid {a b s : K} (ha : a ≠ 0) (hs : s ≠ -a/b) : a + s*b ≠ 0 := by
  intro e
  by_cases hb : b = 0
  · rw [hb,mul_zero,add_zero] at e
    exact ha e
  exact hs ((eq_div_iff hb).mpr (eq_neg_of_add_eq_zero_left ((add_comm _ _).trans e)))

omit [CharP K 2] in
private theorem remove_scale {f : Module.End K (Vec n K)} {x : Vec n K} {s : K}
    (hs : s ≠ 0) (h : f (s • x) = s • x) : f x = x := by
  rw [map_smul] at h
  have he := congrArg (s⁻¹ • ·) h
  rwa [smul_smul,inv_mul_cancel₀ hs,one_smul,smul_smul,inv_mul_cancel₀ hs,one_smul] at he

variable [IsAlgClosed K]

theorem fixes_spanning_orbit (hn : alt = true → 2 ≤ n) (hx : topPart x ≠ 0)
    (f : Module.End K (Vec n K))
    (hf : ∀ g : End n alt K, SO.Special g → f (topPart (g.mulVec x)) = topPart (g.mulVec x)) :
    f = 1 := by
  classical
  obtain ⟨y,z,hy,hy',hz,hz'⟩ := directions hn hx
  have fx : f (topPart x) = topPart x := by simpa only [Matrix.one_mulVec] using hf _ special_one
  have h (u : Space n alt K) (hu : form u = 1) (hp : B u x ≠ 0) :
      f (topPart u) = topPart u := by
    have ht := hf _ (two_mirrors hu hy)
    rw [← Matrix.mulVec_mulVec,move y x,B_comm x y,hy',mul_zero,zero_smul,add_zero,move,
      B_comm x u,one_mul,map_add,map_smul,map_add,fx] at ht
    exact remove_scale hp (add_left_cancel ht)
  have h' (u : Space n alt K) (hu : form u ≠ 0) (hp : B u x ≠ 0) :
      f (topPart u) = topPart u := by
    obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (form u)⁻¹ (by decide : 0 < 2)
    have ht' : t ≠ 0 := fun e => inv_ne_zero hu
      (ht.symm.trans (by rw [e,zero_pow (by decide : 2 ≠ 0)]))
    have ht'' := h (t • u) (by rw [SO.form_smul,ht,inv_mul_cancel₀ hu])
      (by rw [B_smul]; exact mul_ne_zero ht' hp)
    rw [map_smul] at ht''
    exact remove_scale ht' ht''
  have iso (u : Space n alt K) (hu : form u = 0) : f (topPart u) = topPart u := by
    obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset
      ({0,-form z / B u z,-B z x / B u x} : Finset K)
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at ht
    have hq : form (z+t • u) ≠ 0 := by
      rw [q_add,SO.form_smul,hu,mul_zero,add_zero,B_comm z,B_smul]
      exact avoid (hz ▸ one_ne_zero) ht.2.1
    have hp : B (z+t • u) x ≠ 0 := by rw [B_add,B_smul]; exact avoid hz' ht.2.2
    have ht' := h' _ hq hp
    rw [map_add,map_smul,map_add,h z hz hz'] at ht'
    exact remove_scale ht.1 (add_left_cancel ht')
  apply (Pi.basisFun K (Letter n)).ext
  intro i
  let u : Space n alt K := Pi.single (.inl i) 1
  have hu : form u = 0 := by
    rcases Minors.letter i with hi|hi
    · unfold u; rw [hi]; exact q_E _
    unfold u; rw [hi]; exact q_F _
  have ht : topPart u = Pi.single i (1:K) := by
    funext j
    simp [topPart,u,Pi.single_apply]
  rw [Pi.basisFun_apply,← ht]
  exact iso _ hu

#print axioms fixes_spanning_orbit

end
end PhaseTwo.ManuscriptLate.SpinComparison.Direct
