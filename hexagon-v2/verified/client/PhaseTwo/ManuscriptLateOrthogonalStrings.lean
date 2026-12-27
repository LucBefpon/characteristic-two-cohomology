import PhaseTwo.ManuscriptLateOrthogonalShear

/-! # Theorem 12.6, constructing the vector action from rank-one strings -/
namespace PhaseTwo.ManuscriptLate.Orthogonal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data} {z : Slot n → A} {g : G.Point K} {a b : Slot n}
open CharTwo.PhaseTwo.AC
open CharTwo.Symbol
variable {α : F.P} {r : d.Root α} {p : d.RootGroups} [CharP K 2]

def Handles (r : d.Root α) (z : Slot n → A) : Prop :=
  ∀ t : K, Carries z (r.plus.u t) ∧ Carries z (r.minus.u t)

theorem long (hab : a ≠ b) (ham : a ≠ mate b) (h : StringEdge r 1 (z a) (z b))
    (h' : StringEdge r 1 (z (mate b)) (z (mate a)))
    (h0 : ∀ i, i ≠ a → i ≠ b → i ≠ mate a → i ≠ mate b → Neutral r (z i)) :
    Handles r z := by
  have hbm : b ≠ mate a := fun e => ham ((mate_mate a).symm.trans (congrArg mate e.symm))
  intro t
  constructor
  · apply paired (t := t) hab
    intro i
    by_cases hi : i = b
    · subst i; rw [h.raise,ite_eq_left rfl,ite_eq_right hbm,pow_one,add_zero]
    by_cases hm : i = mate a
    · subst i; rw [h'.raise,ite_eq_left rfl,ite_eq_right hi,pow_one,zero_add]
    rw [ite_eq_right hi,ite_eq_right hm,add_zero,add_zero]
    by_cases hia : i = a
    · subst i; exact h.up t
    by_cases hib : i = mate b
    · subst i; exact h'.up t
    exact (h0 i hia hi hm hib).up t
  apply paired (t := t) hab.symm
  intro i
  by_cases hi : i = a
  · subst i; rw [h.lower,ite_eq_left rfl,ite_eq_right ham,pow_one,add_zero]
  by_cases hm : i = mate b
  · subst i; rw [h'.lower,ite_eq_left rfl,ite_eq_right hi,pow_one,zero_add]
  rw [ite_eq_right hi,ite_eq_right hm,add_zero,add_zero]
  by_cases hib : i = b
  · subst i; exact h.down t
  by_cases hia : i = mate a
  · subst i; exact h'.down t
  exact (h0 i hi hib hia hm).down t

theorem short (h : StringEdge r 2 (z a) (z (mate a)))
    (h0 : ∀ i, i ≠ a → i ≠ mate a → Neutral r (z i)) : Handles r z := by
  intro t
  constructor
  · apply single (a := a) (t := t^2)
    intro i
    by_cases hi : i = mate a
    · subst i; rw [h.raise,ite_eq_left rfl]
    rw [ite_eq_right hi,add_zero]
    by_cases he : i = a
    · subst i; exact h.up t
    exact (h0 i he hi).up t
  apply single (a := mate a) (t := t^2)
  intro i
  rw [mate_mate]
  by_cases hi : i = a
  · subst i; rw [h.lower,ite_eq_left rfl]
  rw [ite_eq_right hi,add_zero]
  by_cases he : i = mate a
  · subst i; exact h.down t
  exact (h0 i hi he).down t

variable [Algebra.FiniteType K A] [IsAlgClosed K]

theorem model (red : G.Reductive) (p : d.RootGroups)
    {μ : Slot n → F.P} {lam : F.P}
    (hi : Function.Injective μ) (hopp : ∀ i, μ (e i) = -μ (f i))
    (hn : ∀ a, -μ a + -μ a ≠ 0) (hr : ∀ a, -μ a + -μ a ∉ d.signedRoots)
    (he : ∀ i, Extreme d lam (μ i) (z i)) (hz : ∀ i, z i ≠ 0)
    (hg : ∀ j, Handles (rootAt p j) z) :
    ∃ M : Model G n, VectorWeights M d μ := by
  have hi' := independent hi (fun i => (he i).eig) hz
  have hG : ∀ g : G.Point K, Carries z g := by
    apply by_simple red p _ (carries_one G z)
    · intro t g hg'
      refine Carries.mul (carries_torus (fun i => (he i).scale t) ?_) hg'
      intro i
      rw [hopp,character_neg]
      exact (character (μ (f i)) t).inv_val
    intro i t g hg'
    exact ⟨(hg i t).1.mul hg',(hg i t).2.mul hg'⟩
  obtain ⟨M,hM⟩ := model_of_sections hi' hG
  refine ⟨M,fun t i => hi' ?_,hn,hr⟩
  rw [← hM,embed_vec,(he i).scale,map_smul,embed_vec]

end
end PhaseTwo.ManuscriptLate.Orthogonal
