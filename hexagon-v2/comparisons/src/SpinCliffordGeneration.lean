import SpinCliffordSteps
import PhaseTwo.ManuscriptLateSOClosure

/-!
# Factorization of all the split radical-fixing isometries over an algebraically closed field

Match hyperbolic pairs one at a time. When no auxiliary pair remains,
the even two-dimensional complement is handled directly.
-/
namespace PhaseTwo.ManuscriptLate.SpinComparison.Clifford
noncomputable section
open SO (Space Index End form Tail)
open Minors (Letter e f)
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 140000
variable {K : Type} [Field K] {n : ℕ} {alt : Bool}

def kept (K : Type) [Field K] (alt : Bool) (s : Finset (Fin n)) : Set (Space n alt K) :=
  {z | ∃ j ∉ s, ∃ b, z = slot K alt j b}

def Fixed (s : Finset (Fin n)) (g : End n alt K) : Prop :=
  ∀ z ∈ kept K alt s, g.mulVec z = z

theorem fixed_empty {g : End n alt K} (hg : SO.Orthogonal g) (hf : Fixed ∅ g) : g = 1 := by
  ext i j
  rcases j with j|t
  · have he : g.mulVec (Pi.single (.inl j) 1) = Pi.single (.inl j) (1 : K) := by
      apply hf
      rcases Minors.letter j with hj|hj
      · exact ⟨_,Finset.notMem_empty _,false,by rw [hj]; rfl⟩
      exact ⟨_,Finset.notMem_empty _,true,by rw [hj]; rfl⟩
    rw [Matrix.mulVec_single_one] at he
    exact (congrFun he i).trans (by simp [Pi.single_apply,Matrix.one_apply])
  exact hg.1.fixed i t

theorem slot_ext {x y : Space n true K}
    (h : ∀ j b, B (slot K true j b) x = B (slot K true j b) y) : x = y := by
  funext a
  rcases a with i|t
  · rcases Minors.letter i with he|he
    · rw [he,← B_F x _,← B_F y _]
      exact h _ true
    rw [he,← B_E x _,← B_E y _]
    exact h _ false
  exact Fin.elim0 t

theorem kept_pair {i : Fin n} {s : Finset (Fin n)} (hi : i ∈ s)
    {z : Space n alt K} (hz : z ∈ kept K alt s) (b : Bool) : B (slot K alt i b) z = 0 := by
  obtain ⟨j,hj,c,rfl⟩ := hz
  exact B_diff (show i ≠ j from fun e => hj (e ▸ hi)) b c

variable [CharP K 2] [IsAlgClosed K]

omit [IsAlgClosed K] in
theorem spare (s : Finset (Fin n)) (i : Fin n) (hi : i ∉ s) (alt : Bool)
    (hn : alt = true → s.Nonempty) :
    ∃ v : Space n alt K, form v = 1 ∧ B v (E K alt i) = 0 ∧ B v (F K alt i) = 0 ∧
      ∀ z ∈ kept K alt (insert i s), B v z = 0 := by
  cases alt
  · let v : Space n false K := Z K n ⟨0,by decide⟩
    exact ⟨v,q_Z _,B_Z _ _,B_Z _ _,fun _ _ => B_Z _ _⟩
  obtain ⟨j,hj⟩ := hn rfl
  have e : j ≠ i := fun h => hi (h ▸ hj)
  have h (b : Bool) : B (E K true j + F K true j) (slot K true i b) = 0 := by
    rw [B_add,show B (E K true j) _ = 0 from B_diff e false b,
      show B (F K true j) _ = 0 from B_diff e true b,add_zero]
  refine ⟨E K true j + F K true j,?_,h false,h true,fun z hz => ?_⟩
  · rw [q_add,q_E,q_F,zero_add,zero_add]
    exact B_same j false
  have hm := kept_pair (show j ∈ insert i s from Finset.mem_insert_of_mem hj) hz
  exact (B_add _ _ _).trans ((congrArg₂ (· + ·) (hm false) (hm true)).trans (zero_add _))

theorem match_F (s : Finset (Fin n)) (i : Fin n) (hi : i ∉ s)
    (x : Space n alt K) (hx : form x = 0) (he : B (E K alt i) x = 1)
    (h : ∀ z ∈ kept K alt (insert i s), B x z = 0) :
    Move (insert (E K alt i) (kept K alt (insert i s))) x (F K alt i) := by
  have hu : B (E K alt i) (F K alt i) = 1 := B_same i false
  have hk {z : Space n alt K} (hz : z ∈ kept K alt (insert i s)) := kept_pair (Finset.mem_insert_self i s) hz
  have hp (z) (hz : z ∈ insert (E K alt i) (kept K alt (insert i s))) :
      B x z = B (F K alt i) z ∧ B (E K alt i) z = 0 := by
    rcases Set.mem_insert_iff.mp hz with rfl|hz
    · rw [B_comm x,he,B_comm (F _ _ _),hu,B_self]
      exact ⟨rfl,rfl⟩
    exact ⟨(h _ hz).trans (hk hz true).symm,hk hz false⟩
  by_cases hxy : B x (F K alt i) = 0
  swap
  · exact move_direct hx (q_F i) hxy (fun _ hz => (hp _ hz).1)
  by_cases hn : alt = true → s.Nonempty
  · obtain ⟨v,hv,h₁,h₂,h₃⟩ := spare (K := K) s i hi alt hn
    apply move_second hx (q_F i) (q_E i) he hu hv h₁ h₂
    intro z hz
    exact ⟨(hp _ hz).1,(hp _ hz).2,by
      rcases Set.mem_insert_iff.mp hz with rfl|hz
      · exact h₁
      exact h₃ _ hz⟩
  push Not at hn
  obtain ⟨rfl,hs⟩ := hn
  have eq : x = F K true i := by
    apply slot_ext
    intro j b
    by_cases e : j = i
    · subst j
      cases b
      · exact he.trans hu.symm
      change B (F K true i) x = B (F K true i) (F K true i)
      rw [B_comm _ x,hxy,B_self]
    have hm : slot K true j b ∈ kept K true (insert i s) :=
      ⟨j,by simp [e,hs],b,rfl⟩
    rw [B_comm _ x,h _ hm,B_comm]
    exact (hk hm true).symm
  rw [eq]
  exact Move.same _ _

theorem factor_aux (s : Finset (Fin n)) (g : End n alt K) (hg : SO.Orthogonal g)
    (hf : Fixed s g) : Chain g := by
  induction s using Finset.induction_on generalizing g with
  | empty => rw [fixed_empty hg hf]; exact .one
  | @insert i s hi ih =>
    let S := kept K alt (insert i s)
    let u := E K alt i
    let v := F K alt i
    have h₁ : B v u = 1 := B_same i true
    have h₂ : B u v = 1 := B_same i false
    have hf₀ (b : Bool) (z) (hz : z ∈ S) : B (slot K alt i b) z = 0 :=
      kept_pair (Finset.mem_insert_self i s) hz b
    have hm {k : End n alt K} (hk : SO.Orthogonal k) (hh : Fixed (insert i s) k)
        (b : Bool) (z) (hz : z ∈ S) : B (k.mulVec (slot K alt i b)) z = 0 := by
      rw [← hh z hz]
      exact (hk.1.pair _ _).trans (hf₀ b z hz)
    obtain ⟨a,ha,he,ha'⟩ := move_first (S := S) ((hg.1.norm u).trans (q_E i)) (q_E i)
      ((hg.1.pair v u).trans h₁) h₁ (fun z hz =>
        ⟨hm hg hf false z hz,hf₀ false z hz,hm hg hf true z hz,hf₀ true z hz⟩)
    let k := a*g
    have hk : SO.Orthogonal k := Isom.product ha.orthogonal hg
    have hke : k.mulVec u = u := by unfold k; rw [← Matrix.mulVec_mulVec]; exact he
    have hks : Fixed (insert i s) k := fun z hz => by
      unfold k
      rw [← Matrix.mulVec_mulVec,hf z hz,ha' z hz]
    have hkv : B u (k.mulVec v) = 1 := by rw [← hke]; exact (hk.1.pair _ _).trans h₂
    obtain ⟨b,hb,hv,hb'⟩ := match_F s i hi (k.mulVec v) ((hk.1.norm v).trans (q_F i))
      hkv (hm hk hks true)
    apply ha.cancel
    apply hb.cancel
    apply ih _ (Isom.product hb.orthogonal hk)
    rintro _ ⟨j,hj,c,rfl⟩
    change (b*k).mulVec _ = _
    rw [← Matrix.mulVec_mulVec]
    by_cases e : j = i
    · subst j
      cases c
      · change b.mulVec (k.mulVec u) = u
        rw [hke]
        exact hb' _ (Set.mem_insert _ _)
      exact hv
    have ht : slot K alt j c ∈ S := ⟨j,by simp [e,hj],c,rfl⟩
    rw [hks _ ht,hb' _ (Set.mem_insert_of_mem _ ht)]

theorem factor {g : End n alt K} (hg : SO.Orthogonal g) : Chain g :=
  factor_aux Finset.univ g hg (by rintro _ ⟨j,hj,_⟩; exact (hj (Finset.mem_univ _)).elim)

end
end PhaseTwo.ManuscriptLate.SpinComparison.Clifford
