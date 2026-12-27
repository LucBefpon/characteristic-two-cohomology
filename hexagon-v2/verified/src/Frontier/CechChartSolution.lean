import Frontier.CechGrading
import Frontier.CechLift

/-! # Lifting for the Laurent Čech rows -/

namespace Frontier.Cech
set_option autoImplicit false
variable {K ι : Type} [CommRing K] [DecidableEq ι]

noncomputable def down (f : Coeff K ι) : Coeff K ι := by
  classical
  exact fun e => if hp : ∃ i, 0 ≤ e i then cut hp.choose (f e) else 0

theorem source {f : Coeff K ι} {e : ι → ℤ} {s : Finset ι}
    (h : down f e s ≠ 0) : ∃ i, 0 ≤ e i ∧ i ∉ s ∧ f e (insert i s) ≠ 0 := by
  unfold down at h
  split at h
  · rename_i hp
    by_cases hh : hp.choose ∈ s
    · exact False.elim (h (by rw [cut, ite_eq_left hh]))
    rw [cut, ite_eq_right hh] at h
    exact ⟨hp.choose, hp.choose_spec, hh, h⟩
  exact False.elim (h rfl)

variable [Fintype ι] {p : ℕ} {n : ℤ} {f : Coeff K ι}

theorem down_degree (hf : laurent K ι (p+1) n f) :
    laurent K ι p (n-1) (down f) := by
  obtain ⟨⟨T,hT⟩,df⟩ := hf
  refine ⟨⟨T,?_⟩,?_⟩
  · intro e s hn
    obtain ⟨i,_,_,hi⟩ := source hn
    exact hT e (insert i s) hi
  · intro e s hn
    obtain ⟨i,hi,hs,ha⟩ := source hn
    obtain ⟨hc,ht,he⟩ := df e (insert i s) ha
    rw [Finset.card_insert_of_notMem hs] at hc
    refine ⟨by omega,by omega,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp (he j hj) with eq|mem
    · subst j; omega
    exact mem

theorem down_start (hf : laurent K ι 0 n f) : down f = 0 := by
  funext e s
  change down f e s = 0
  by_contra h
  obtain ⟨i,_,hs,ha⟩ := source h
  have hc := (hf.2 _ _ ha).1
  rw [Finset.card_insert_of_notMem hs] at hc
  omega

variable [CharP K 2]

theorem lift (hn : 0 < n) (hf : laurent K ι p n f)
    (hz : horizontal K ι f = 0) : f = horizontal K ι (down f) := by
  funext e s
  change f e s = up (down f e) s
  have hu : up (f e) = 0 := congrFun hz e
  unfold down
  split
  · rename_i he
    have heq := contract he.choose (f e) s
    rw [hu] at heq
    have hzero : cut he.choose (0 : Finset ι → K) s = 0 := by simp [cut]
    rwa [hzero, zero_add, eq_comm] at heq
  · rename_i he
    have hzero : f e s = 0 := by
      by_contra h
      exact he (positive_has_pivot hf hn h)
    simp [up, hzero]

theorem chartSolution : chartStatement := by
  intro R I _ _ _ _ v vd vv vc
  have g : Grid (Fintype.card I) (laurent R I) (horizontal R I) v :=
    { zero := zero
      sub := sub
      stop := bounded
      horizontal := up_degree
      vertical := fun {p n x} => vd p n x
      hsquare := horizontal_square
      vsquare := vv
      commute := vc
      start := by
        intro n f hn hf hz
        have h := lift hn hf hz
        rwa [down_start hf, map_zero] at h
      exact := by
        intro p n f hn hf hz
        exact ⟨down f, down_degree hf, lift hn hf hz⟩ }
  exact ⟨g, solution (Coeff R I) _ _ _ _ g⟩

end Frontier.Cech
