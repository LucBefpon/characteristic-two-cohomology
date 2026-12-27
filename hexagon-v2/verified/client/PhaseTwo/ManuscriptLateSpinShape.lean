import PhaseTwo.ManuscriptLateSpinLabels

/-! # Corollaries 12.4 and 12.5, all roots in signed coordinates -/
namespace PhaseTwo.ManuscriptLate.Orthogonal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.PhaseTwo.AC
open CharTwo.Extension.WeylInvolutions CharTwo.ExtensionA204.IntegrationDischarge
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data} {n : ℕ} {alt : Bool} {α β : F.P} {a b : Slot n} {i j : Fin n}
namespace Diagram
variable (c : Diagram d n alt)

theorem adjacent (h : i.val+1 = j.val) (l : Fin n) :
    d.rootReflection (c.s i).val (c.u l) = c.u (Equiv.swap i j l) := by
  rw [reflection_apply,c.eval _ _ h,c.root _ _ h]
  have he : i ≠ j := by omega
  by_cases hi : l = i
  · subst l
    rw [ite_eq_left rfl,ite_eq_right he,sub_zero,one_smul,Equiv.swap_apply_left,sub_sub_cancel]
  by_cases hj : l = j
  · subst l
    rw [ite_eq_left rfl,ite_eq_right hi,zero_sub,neg_smul,one_smul,Equiv.swap_apply_right]
    abel
  rw [ite_eq_right hi,ite_eq_right hj,sub_zero,zero_smul,sub_zero,Equiv.swap_apply_of_ne_of_ne hi hj]

theorem endB (h : alt = false) (l : Fin n) :
    d.rootReflection c.endNode.val (c.u l) =
      if l = last c.size then -c.u l else c.u l := by
  rw [reflection_apply,endNode,(c.B h).endPair,(c.B h).endRoot]
  split
  · rename_i hl
    rw [hl,two_smul];abel
  rw [zero_smul,sub_zero]

theorem endD (h : alt = true) (l : Fin n) :
    d.rootReflection c.endNode.val (c.u l) =
      if l = prev c.size ∨ l = last c.size then
        -c.u (Equiv.swap (prev c.size) (last c.size) l) else
        c.u (Equiv.swap (prev c.size) (last c.size) l) := by
  rw [reflection_apply,endNode,(c.D h).endPair,(c.D h).endRoot]
  have hn := prev_last c.size
  have he : prev c.size ≠ last c.size := by omega
  by_cases hi : l = prev c.size
  · subst l
    simp only [ite_eq_right he,add_zero,one_smul,true_or,ite_true,
      Equiv.swap_apply_left]
    abel
  by_cases hj : l = last c.size
  · subst l
    simp only [ite_eq_right hi,zero_add,one_smul,or_true,ite_true,
      Equiv.swap_apply_right]
    abel
  rw [ite_eq_right hi,ite_eq_right hj,add_zero,zero_smul,sub_zero,
    ite_eq_right (not_or_intro hi hj),Equiv.swap_apply_of_ne_of_ne hi hj]

theorem permutes (s : Node d) :
    ∃ σ : Equiv.Perm (Fin n), ∀ a, ∃ x, x.1 = σ a.1 ∧ d.rootReflection s.val (c.weight a) = c.weight x := by
  suffices ∃ σ : Equiv.Perm (Fin n), ∀ i, ∃ x : Slot n, x.1 = σ i ∧
      d.rootReflection s.val (c.u i) = c.weight x by
    obtain ⟨σ,hσ⟩ := this
    refine ⟨σ,?_⟩
    rintro ⟨i,_|_⟩
    · obtain ⟨x,hx,he⟩ := hσ i
      exact ⟨mate x,hx,by rw [show c.weight (i,false) = -c.u i from rfl,map_neg,he,c.weight_mate]⟩
    exact hσ i
  obtain ⟨k,rfl⟩ := c.s.surjective s
  by_cases hk : k.val+1 < n
  · exact ⟨Equiv.swap k ⟨_,hk⟩,fun i => ⟨f _,rfl,c.adjacent rfl i⟩⟩
  rw [show k = last c.size by apply Fin.ext; simp only [last];omega]
  cases alt
  · refine ⟨Equiv.refl _,fun i => ?_⟩
    rw [show c.s _ = _ from (rfl : c.s (last c.size) = c.endNode),c.endB rfl]
    split
    · exact ⟨e i,rfl,rfl⟩
    exact ⟨f i,rfl,rfl⟩
  refine ⟨Equiv.swap (prev c.size) (last c.size),fun i => ?_⟩
  rw [show c.s _ = _ from (rfl : c.s (last c.size) = c.endNode),c.endD rfl]
  split
  · exact ⟨e _,rfl,rfl⟩
  exact ⟨f _,rfl,rfl⟩

def Shape (α : F.P) : Prop :=
  (∃ a b : Slot n, a.1 ≠ b.1 ∧ α = c.weight a + c.weight b) ∨
  (alt = false ∧ ∃ a, α = c.weight a)

theorem simple (s : Node d) : c.Shape s.val := by
  obtain ⟨k,rfl⟩ := c.s.surjective s
  by_cases hk : k.val+1 < n
  · refine .inl ⟨f k,e ⟨_,hk⟩,by change k ≠ ⟨_,hk⟩;simp [Fin.ext_iff],?_⟩
    rw [c.root _ _ (show k.val + 1 = (⟨_,hk⟩ : Fin n).val from rfl),sub_eq_add_neg]
    rfl
  rw [show k = last c.size by apply Fin.ext; simp only [last];omega]
  cases alt
  · exact .inr ⟨rfl,f _,(c.B rfl).endRoot⟩
  have hp := prev_last c.size
  exact .inl ⟨f (prev c.size),f (last c.size),by change prev c.size ≠ last c.size;omega,(c.D rfl).endRoot⟩

variable [IsAlgClosed K]

theorem shape (hs : d.RootSupport) (hd : d.NoDouble) (ha : α ∈ d.roots) : c.Shape α := by
  suffices ∀ (m : ℕ) (x : F.P), x ∈ d.roots → d.height x ≤ m → c.Shape x from
    this (d.height α).toNat α ha (by omega)
  intro m
  induction m with
  | zero =>
    intro x hx hh
    have := hs.positive _ hx
    omega
  | succ m ih =>
    intro x hx hh
    by_cases he : x ∈ simpleRoots d.roots
    · exact c.simple ⟨x,he⟩
    obtain ⟨s,hs',hr,hlt⟩ := LeviCheck.Position.shorter hs hd hx he
    obtain ⟨σ,hσ⟩ := c.permutes ⟨s,hs'⟩
    have hu : d.rootReflection s (d.rootReflection s x) = x :=
      DFunLike.congr_fun (d.reflection_involution s (mem_simpleRoots.mp hs').1) x
    rw [← hu]
    rcases ih _ hr (by omega) with ⟨a,b,hab,h⟩|⟨ho,a,h⟩
    · obtain ⟨u,hu,hu'⟩ := hσ a
      obtain ⟨v,hv,hv'⟩ := hσ b
      exact .inl ⟨u,v,by rw [hu,hv];exact σ.injective.ne hab,
        by rw [h,map_add];exact congrArg₂ (·+·) hu' hv'⟩
    obtain ⟨u,_,hu⟩ := hσ a
    exact .inr ⟨ho,u,by rw [h];exact hu⟩

end Diagram
end
end PhaseTwo.ManuscriptLate.Orthogonal
