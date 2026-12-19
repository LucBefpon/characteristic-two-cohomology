import CharTwo.TorusA
import CharTwo.SymbolRootDimension

/-!
# Flags and the empty root system

When the embedded torus fills the group, every maximal torus fills
it and both Borels are the whole group. Conversely, when the dimension
bound has no root terms, the torus gives all tangent directions.
-/
namespace CharTwo.AffineGroup
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A} {r : ℕ}

/-- A split torus presented by regular characters and inverse coordinates. -/
def IsSplitTorus (G : AffineGroup K A) : Prop :=
  ∃ r : ℕ, ∃ T : G.Torus r, Function.Surjective T.τ

namespace Torus
variable (T : G.Torus r) (full : Function.Surjective T.τ)
include full

theorem commutes (g h : G.Point K) : g*h = h*g := by
  obtain ⟨s,rfl⟩ := full g
  obtain ⟨t,rfl⟩ := full h
  exact ((Commute.all s t).map T.τ).eq

theorem maximal : T.Maximal := by
  intro l S h
  exact le_antisymm (by rw [MonoidHom.range_eq_top.mpr full]; exact le_top) h

theorem borel (hc : G.Connected (Set.univ : Set (G.Point K))) : G.Borel T.τ.range := by
  refine ⟨⟨T.closed,?_,Group.isSolvable_of_surjective T.τ.rangeRestrict_surjective⟩,
    fun B _ h => le_antisymm ?_ h⟩
  · rw [MonoidHom.range_eq_top.mpr full]
    exact hc
  · rw [MonoidHom.range_eq_top.mpr full]; exact le_top

def flag (hc : G.Connected (Set.univ : Set (G.Point K))) : G.Flag where
  rank := r
  T := T
  maximal := T.maximal full
  plus := T.τ.range
  minus := T.τ.range
  positive := T.borel full hc
  negative := T.borel full hc
  opposite := inf_idem _

end Torus

namespace Flag
variable (F : G.Flag)

/-- A property of the torus of the already chosen flag. -/
def Toral (F : G.Flag) : Prop := Function.Surjective F.T.τ

theorem toral_of_split (h : G.IsSplitTorus) : F.Toral := by
  obtain ⟨r,T,full⟩ := h
  have ht := MonoidHom.range_eq_top.mpr full
  exact MonoidHom.range_eq_top.mp
    ((F.maximal T (by rw [ht]; exact le_top)).symm.trans ht)

namespace Toral
variable {F} (h : F.Toral)
include h

theorem split : G.IsSplitTorus := ⟨_,F.T,h⟩

theorem all_plus (g : G.Point K) : g ∈ F.plus := F.torus_plus (h g)
theorem all_minus (g : G.Point K) : g ∈ F.minus := F.torus_minus (h g)

theorem no_positive [Infinite K] (a : F.P) : ¬ F.PositiveRoot a := by
  rintro ⟨ha,x,hx,hn,hw⟩
  have ht : x ∈ subgroupLie F.T.τ.range :=
    fun b hb => hx b (fun g _ => hb g (h g))
  obtain ⟨t,ht'⟩ := Lattice.separate (K := K) ha
  exact ht' (Units.ext (smul_left_injective K hn ((hw t).symm.trans (F.T.tangent_weight_zero ht t))))

def data [Infinite K] : F.Data where
  roots := ∅
  positive a := iff_of_false (Finset.notMem_empty a) (h.no_positive a)
  coroot := 0
  reflection := fun _ ha => (Finset.notMem_empty _ ha).elim
  w₀ := LinearEquiv.refl ℤ _
  longest := ⟨1, fun g => iff_of_true (h.all_plus _) (h.all_minus _),
    fun t => ⟨t,by simp,fun _ => rfl⟩⟩
  cascade := ∅
  recursion := Cascade.empty

variable (d : F.Data) [Infinite K]

theorem roots : d.roots = ∅ := Finset.eq_empty_of_forall_notMem fun _ ha =>
  h.no_positive _ ((d.positive _).mp ha)

theorem cascade : d.cascade = ∅ := Finset.eq_empty_of_forall_notMem fun _ ha =>
  Finset.notMem_empty _ (h.roots d ▸ d.recursion.subset ha)

theorem longest (a : F.P) : d.w₀ a = a := by
  obtain ⟨n,_,hn⟩ := d.longest
  by_contra he
  obtain ⟨t,ht⟩ := Lattice.separate (K := K) he
  obtain ⟨u,hu,he'⟩ := hn t
  rw [F.T.commutes h n⁻¹ _,mul_assoc,inv_mul_cancel,mul_one] at hu
  exact ht ((he' _).trans (congrArg (character a) (F.T.injective hu).symm))

theorem expansion : d.Expansion := fun a => by
  rw [h.cascade, h.longest, sub_self,Finset.sum_empty]

theorem gamma : d.Γ = ⊥ := by
  refine eq_bot_iff.mpr fun i hi => ?_
  rw [d.mem_Γ,h.longest] at hi
  exact neg_eq_self.mp hi.symm

theorem lambda (i : d.Λ) : i.val = 0 := by
  have hi := i.property.1
  rw [h.gamma,Submodule.mem_bot] at hi
  exact hi

theorem dimension : d.D = 0 := by rw [Data.D,Data.r,Data.N,h.gamma,h.roots,finrank_bot]; rfl

end Toral
end Flag

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem Torus.surjective_of_rank (T : G.Torus r) (red : G.Reductive)
    (he : Module.finrank K G.lie = r) : Function.Surjective T.τ := by
  let := G.finite_lie
  have eq : subgroupLie T.τ.range = ⊤ :=
    Submodule.eq_top_of_finrank_eq (T.lie_rank.trans he.symm)
  have dirs : SubgroupDirections (⊤ : Subgroup (G.Point K)) (T.τ.range : Set (G.Point K)) := by
    refine ⟨fun _ _ => trivial, fun v _ => ?_⟩
    exact ⟨_,T.line_velocity (v := v) (by rw [eq]; trivial),fun _ => ⟨_,rfl⟩⟩
  exact fun g => dirs.subset (red.connected K) T.closed (Set.Subset.refl _) (show g ∈ ⊤ by trivial)

theorem Flag.Data.RootRank.toral {F : G.Flag} {d : F.Data} (rank : d.RootRank)
    (red : G.Reductive) (he : d.roots = ∅) : F.Toral := by
  apply F.T.surjective_of_rank red
  rw [rank.dimension, Data.N, he, Finset.card_empty, mul_zero,add_zero]

namespace IsSplitTorus
variable (h : G.IsSplitTorus)
include h

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem choices (red : G.Reductive) : Nonempty G.Flag ∧ ∀ F : G.Flag, Nonempty F.Data := by
  refine ⟨?_,fun F => ⟨(F.toral_of_split h).data⟩⟩
  obtain ⟨r,T,h⟩ := h
  exact ⟨T.flag h (red.connected K)⟩

theorem theoremA (s : G.Smooth) : G.TheoremAAt s := by
  obtain ⟨r,T,h⟩ := h
  exact T.theoremA h s

end IsSplitTorus
end
end CharTwo.AffineGroup
