import CharTwo.SymbolSolvableScalar

/-!
# Lie-Kolchin for connected solvable subgroups

Work in a simple subrepresentation. If the commutator of a normal
subgroup N acts by scalars, the commutators of N with the full
connected group centralize the image of N. Indeed, they move any
eigenvector of a fixed element of N within the finite collection
of its eigenspaces. A connected family stays in the eigenspace of
its initial vector. The centrality arguments then make all of N
scalar. Descending along the derived series finishes the proof.
-/
namespace CharTwo.AffineGroup
open Symbol
open scoped commutatorElement
noncomputable section
set_option autoImplicit false

variable {K A V : Type} [Field K] [CommRing A] [Algebra K A]
    [AddCommGroup V] [Module K V] [Module.Finite K V] {G : AffineGroup K A}
    {B : Subgroup (G.Point K)} {π : Action K B V}

theorem RegularOn.commutator (reg : RegularOn π) (x : B) (v : V) :
    RegularVector (fun b : B => π ⁅x,b⁆ v) := by
  intro e
  obtain ⟨a,ha⟩ := reg.conjugate x⁻¹ v (e.comp (π x))
  refine ⟨a,fun b => ?_⟩
  dsimp only
  rw [ha,LinearMap.comp_apply,← mul_apply_eq_comp,← map_mul,commutatorElement_def]
  simp only [mul_assoc]

variable [IsAlgClosed K] [Algebra.FiniteType K A]
    (hc : G.Connected (B : Set (G.Point K))) (reg : RegularOn π) (hs : SimpleAction π)

section
variable [Nontrivial V]
include hc reg

theorem commute_of_scalar (x y : B) (h : ∀ b : B, ScalarAction π ⁅y,⁅x,b⁆⁆) (b : B) :
    Commute (π ⁅x,b⁆) (π y) := by
  obtain ⟨v,c,hv,he⟩ := eigenvector (π y)
  let z (g : B) := π ⁅x,g⁆ v
  have heig (g : B) : ∃ d : K, π y (z g) = d • z g := by
    obtain ⟨d,hd⟩ := (h g).swap
    exact ⟨d*c,by dsimp only [z]; rw [hd,he,map_smul,mul_smul]⟩
  obtain ⟨d,hd⟩ := hc.eigenvalue (reg.commutator x v) (fun _ => action_nonzero π hv _) (π y) heig
  have he' : c = d := by
    have h1 := hd 1
    rw [commutatorElement_one_right,map_one,one_apply_eq_self,he] at h1
    exact smul_left_injective K hv h1
  subst d
  obtain ⟨k,hk⟩ := (h b).swap
  have h1 : k = 1 := by
    have hv' : π y (π ⁅x,b⁆ v) = π ⁅x,b⁆ (π y v) := by
      rw [he,map_smul]
      exact hd b
    apply smul_left_injective K (action_nonzero π (action_nonzero π hv y) ⁅x,b⁆)
    dsimp only; rw [one_smul,← hk,hv']
  exact (LinearMap.ext fun w => by rw [mul_apply_eq_comp,mul_apply_eq_comp,hk,h1,one_smul]).symm

include hs

theorem scalar_normal_step (N : Subgroup B) [N.Normal]
    (h : ∀ z ∈ ⁅N,N⁆, ScalarAction π z) : ∀ x ∈ N, ScalarAction π x := by
  intro x hx
  have hn (b : B) : ⁅x,b⁆ ∈ N := by
    rw [commutatorElement_def,mul_assoc x b,mul_assoc]
    exact N.mul_mem hx (Subgroup.Normal.conj_mem _ (N.inv_mem hx) _)
  apply scalar_of_projective_central hc reg hs
  intro b
  apply scalar_of_central hc reg hs (hn b)
  intro y hy
  exact commute_of_scalar hc reg x y
    (fun c => h _ (Subgroup.commutator_mem_commutator hy (hn c))) b

theorem scalar_solvable (sol : Group.IsSolvable B) : ∀ x : B, ScalarAction π x := by
  obtain ⟨n,hn⟩ := sol.solvable
  have go (m : ℕ) (hm : m ≤ n) : ∀ x ∈ Subgroup.derivedSeries B m, ScalarAction π x := by
    induction hm using Nat.decreasingInduction with
    | self =>
      rw [hn]
      intro x hx
      rw [Subgroup.mem_bot] at hx
      subst x
      exact ⟨1,fun v => by rw [map_one,one_apply_eq_self,one_smul]⟩
    | of_succ k _ ih =>
      let := Subgroup.derivedSeries_normal B k
      exact scalar_normal_step hc reg hs _ ih
  exact fun x => go 0 (Nat.zero_le _) x (Subgroup.mem_top _)

end

theorem SolvableConnected.eigen_on [Nontrivial V] (h : G.SolvableConnected B) (reg : RegularOn π) :
    ∃ v : V, v ≠ 0 ∧ ∀ b : B, ∃ c : K, π b v = c • v := by
  obtain ⟨W,hw,hn,hs⟩ := simple_subaction π
  let : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hn
  obtain ⟨x,hx⟩ := exists_ne (0 : W)
  refine ⟨x.val,fun he => hx (Subtype.ext he),fun b => ?_⟩
  obtain ⟨c,hc⟩ := scalar_solvable h.2.1 (reg.restrict hw) hs h.2.2 b
  exact ⟨c,congrArg Subtype.val (hc x)⟩

theorem SolvableConnected.eigen [Nontrivial V] (h : G.SolvableConnected B)
    {ρ : Action K (G.Point K) V} (reg : Flag.RegularCoefficients ρ) :
    ∃ x : V, x ≠ 0 ∧ ∀ b ∈ B, ∃ c : K, ρ b x = c • x := by
  obtain ⟨v,hv,he⟩ := h.eigen_on (reg.onSubgroup B)
  exact ⟨v,hv,fun b hb => he ⟨b,hb⟩⟩

end
end CharTwo.AffineGroup
