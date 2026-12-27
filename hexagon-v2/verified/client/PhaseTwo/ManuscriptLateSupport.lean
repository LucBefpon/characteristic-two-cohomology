import PhaseTwo.ManuscriptLateComponents

/-! # Theorem 12.6, separating the symplectic blocks

The two sets of simple vertices give orthogonal root subsystems.
Reflection descent places each root on one side. Only the complement
of the C blocks is needed for the quadratic obstruction.
-/
namespace PhaseTwo.ManuscriptLate.SymplecticBlocks
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Symbol CharTwo.Lattice CharTwo.PhaseTwo.AC PhaseTwo.Span
open CharTwo.Extension.WeylInvolutions
set_option autoImplicit false
set_option maxHeartbeats 870000
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {i j : Node d} {a b : F.P}

/-- The weight is zero on the coroots outside the C blocks. -/
def Quiet (d : F.Data) (a : F.P) : Prop :=
  ∀ i : Node d, ¬ InC i → Lattice.pair a (d.coroot i.val) = 0

/-- The weight is zero on the coroots inside the C blocks. -/
def Active (d : F.Data) (a : F.P) : Prop :=
  ∀ i : Node d, InC i → Lattice.pair a (d.coroot i.val) = 0

theorem Quiet.neg (h : Quiet d a) : Quiet d (-a) :=
  fun i hi => by rw [neg_pair,h i hi,neg_zero]

theorem Active.neg (h : Active d a) : Active d (-a) :=
  fun i hi => by rw [neg_pair,h i hi,neg_zero]

theorem Quiet.add (h : Quiet d a) (h' : Quiet d b) : Quiet d (a+b) :=
  fun i hi => by rw [add_pair,h i hi,h' i hi,add_zero]

theorem Quiet.smul (h : Quiet d a) (n : ℤ) : Quiet d (n • a) :=
  fun i hi => by rw [smul_pair,h i hi,mul_zero]

theorem Active.add (h : Active d a) (h' : Active d b) : Active d (a+b) :=
  fun i hi => by rw [add_pair,h i hi,h' i hi,add_zero]

theorem Active.smul (h : Active d a) (n : ℤ) : Active d (n • a) :=
  fun i hi => by rw [smul_pair,h i hi,mul_zero]

theorem zero_quiet : Quiet d 0 := fun _ _ => zero_pair _

theorem zero_active : Active d 0 := fun _ _ => zero_pair _

theorem quiet_node (h : Quiet d i.val) : InC i := by
  by_contra hi
  have he := h i hi
  rw [(d.reflection _ (node_root i)).1] at he
  omega

theorem Active.not_quiet (h : Active d a) (he : ¬ EvenWeight d a) : ¬ Quiet d a := by
  intro hq
  apply he
  intro i
  by_cases hi : InC i
  · rw [h i hi]
    exact ⟨0,(zero_add 0).symm⟩
  rw [hq i hi]
  exact ⟨0,(zero_add 0).symm⟩

variable [IsAlgClosed K]

theorem InC.quiet (h : InC i) (hs : d.RootSupport) : Quiet d i.val := by
  intro j hj
  change cartan d i j = 0
  have hne : i ≠ j := fun e => hj (e ▸ h)
  have hz : off d i j = 0 := le_antisymm
    (le_of_not_gt (fun hp => hj (h.neighbor hp))) (off_nonneg hs i j)
  rw [off_entry,ite_eq_right hne,hz,sub_zero]

theorem active_node (h : ¬ InC i) (hs : d.RootSupport) : Active d i.val := by
  intro j hj
  exact (cartan_zero i j).mpr (hj.quiet hs i h)

theorem split_root (hs : d.RootSupport) (hd : d.NoDouble) (ha : a ∈ d.roots) :
    (Quiet d a ∧ ∀ b, Active d b → Lattice.pair b (d.coroot a) = 0) ∨
    (Active d a ∧ ¬ EvenWeight d a ∧ ∀ b, Quiet d b → Lattice.pair b (d.coroot a) = 0) := by
  generalize he : (d.height a).toNat = n
  induction n using Nat.strong_induction_on generalizing a with
  | ind n ih =>
    by_cases h : a ∈ simpleRoots d.roots
    · let i : Node d := ⟨a,h⟩
      by_cases hi : InC i
      · exact .inl ⟨hi.quiet hs,fun _ hb => hb i hi⟩
      exact .inr ⟨active_node hi hs,fun e => hi (even_inC hs hd e),fun _ hb => hb i hi⟩
    obtain ⟨x,hx,hr,hlt⟩ := LeviCheck.Position.shorter hs hd ha h
    let i : Node d := ⟨x,hx⟩
    have hx' : x ∈ d.roots := node_root i
    have hn : (d.height (d.rootReflection x a)).toNat < n := by
      have := hs.positive _ ha
      omega
    have hv : d.rootReflection x (d.rootReflection x a) = a :=
      DFunLike.congr_fun (d.reflection_involution _ hx') _
    have hm : Lattice.pair (d.rootReflection x a) (d.coroot x) ≠ 0 := by
      intro hz
      rw [reflection_apply _ x (d.rootReflection x a),hz,zero_smul,sub_zero] at hv
      exact hlt.ne (congrArg d.height hv)
    have hc := coroot_reflection hx' ha hr
    rcases ih _ hn hr rfl with ⟨hq,hp⟩ | ⟨hq,ho,hp⟩
    · have hi : InC i := Classical.byContradiction fun e => hm (hq i e)
      refine .inl ⟨?_,?_⟩
      · rw [← hv,reflection_apply,sub_eq_add_neg]
        exact hq.add (((hi.quiet hs).smul _).neg)
      intro b hb
      have ht := hp b hb
      have hh : Lattice.pair b (d.coroot x) = 0 := hb i hi
      rwa [hc,pair_sub,pair_smul,hh,mul_zero,sub_zero] at ht
    have hi : ¬ InC i := fun e => hm (hq i e)
    refine .inr ⟨?_,?_,?_⟩
    · rw [← hv,reflection_apply,sub_eq_add_neg]
      exact hq.add (((active_node hi hs).smul _).neg)
    · intro hh
      apply ho
      intro j
      rw [reflection_apply,sub_pair,smul_pair]
      exact (hh j).sub ((hh i).mul_right _)
    intro b hb
    have ht := hp b hb
    have hh : Lattice.pair b (d.coroot x) = 0 := hb i hi
    rwa [hc,pair_sub,pair_smul,hh,mul_zero,sub_zero] at ht

theorem quiet_reflect (hs : d.RootSupport) (hd : d.NoDouble) (ha : a ∈ d.roots) :
    Quiet d (d.rootReflection a b) ↔ Quiet d b := by
  have hf {x : F.P} (h : Quiet d x) : Quiet d (d.rootReflection a x) := by
    rw [reflection_apply]
    rcases split_root hs hd ha with hq|hu
    · rw [sub_eq_add_neg]
      exact h.add ((hq.1.smul _).neg)
    rwa [hu.2.2 _ h,zero_smul,sub_zero]
  exact ⟨fun h => by
    have hv : d.rootReflection a (d.rootReflection a b) = b :=
      DFunLike.congr_fun (d.reflection_involution _ ha) _
    rw [← hv]; exact hf h, hf⟩

theorem terminal {l : List (Node d)} (hc : CartanChain d 2 (i::j::l)) :
    ∃ x ∈ j::l, ∀ y ∈ i::j::l, Even (off d x y) := by
  induction l generalizing i j with
  | nil =>
    cases hc with
    | two _ hb =>
      refine ⟨j,by simp,?_⟩
      intro y hy
      simp at hy
      rcases hy with rfl|rfl
      · exact ⟨1,hb⟩
      exact ⟨0,(off_diag _).trans (zero_add 0).symm⟩
  | cons k l ih =>
    cases hc with
    | cons _ _ hf ht =>
      obtain ⟨x,hx,he⟩ := ih ht
      refine ⟨x,List.mem_cons_of_mem _ hx,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|h
      · exact ⟨0,((off_zero _ _).mp (hf x hx)).trans (zero_add 0).symm⟩
      exact he y h

theorem InC.even (h : InC i) (hs : d.RootSupport) :
    ∃ x : Node d, EvenWeight d x.val := by
  obtain ⟨l,hi,_,hb,hc⟩ := h
  have hh : ∃ x ∈ l, ∀ y ∈ l, Even (off d x y) := by
    match l with
    | [] => simp at hi
    | [x] =>
      refine ⟨x,by simp,?_⟩
      intro y hy
      have h : y = x := by simpa using hy
      exact ⟨0,by rw [h,off_diag,zero_add]⟩
    | x::y::l =>
      obtain ⟨z,hz,he⟩ := terminal hc
      exact ⟨z,List.mem_cons_of_mem _ hz,he⟩
  obtain ⟨x,hx,he⟩ := hh
  refine ⟨x,?_⟩
  intro y
  change Even (cartan d x y)
  rw [off_entry]
  apply Even.sub
  · split
    · exact ⟨1,rfl⟩
    exact ⟨0,(zero_add 0).symm⟩
  by_cases hy : y ∈ l
  · exact he _ hy
  have hh : off d x y = 0 := le_antisymm (le_of_not_gt (fun hp =>
    hy (List.mem_toFinset.mp (hb x (List.mem_toFinset.mpr hx) y (Finset.mem_univ y) hp))))
    (off_nonneg hs x y)
  exact ⟨0,hh.trans (zero_add 0).symm⟩

end
end PhaseTwo.ManuscriptLate.SymplecticBlocks
