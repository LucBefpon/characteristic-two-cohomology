import CharTwo.SymbolPGLDegrees

/-!
# The adjoint rank-one lattice, without an isogeny assumption

A degree-two class produces a dominant self-dual weight. The Lie
dimension forces rank one, and nonvanishing of induced sections rules
out all dominant characters of odd degree.
-/
namespace CharTwo.PGL2
noncomputable section
set_option autoImplicit false
open AffineGroup CharTwo.Lattice

theorem rank_one_pair {r : ℕ} (hr : r = 1) (a x η : Lattice r) :
    Lattice.pair x η • a = Lattice.pair a η • x := by
  subst r
  rw [Lattice.pair,Lattice.pair,Fin.sum_univ_one,Fin.sum_univ_one]
  funext i
  rw [show i = 0 from Subsingleton.elim _ _,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  ring

theorem cancel_double {r : ℕ} (x y : Lattice r) (h : (2 : ℤ) • x = (2 : ℤ) • y) : x = y := by
  funext i
  have he := congrFun h i
  rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul] at he
  omega

attribute [local instance] finite_type
variable {K : Type} [Field K] [CharP K 2] [IsAlgClosed K] {F : (group K).Flag} (d : F.Data)

def α : F.P := (degree_two K d).choose.val

theorem α_mem : α d ∈ d.Λ := (degree_two K d).choose.property
theorem degree_α : d.degree (α d) = 2 := (degree_two K d).choose_spec

theorem cascade_nonempty : d.cascade.Nonempty := by
  by_contra hn
  have he := degree_α d
  rw [d.degree_sum,Finset.not_nonempty_iff_eq_empty.mp hn,Finset.sum_empty] at he
  omega

theorem rank : F.rank = 1 ∧ d.N = 1 := by
  have he := (root_structure K (group K) (reductive K) F d).1.dimension
  rw [dimension] at he
  have hn : 0 < d.N := Finset.card_pos.mpr ((cascade_nonempty d).mono d.recursion.subset)
  omega

theorem coordinates (x : F.P) : d.degree x • α d = (2 : ℤ) • x :=
  (rank_one_pair (rank d).1 (α d) x d.η).trans
    (congrArg (· • x) (degree_α d))

theorem degree_injective : Function.Injective d.degree := by
  intro x y he
  apply cancel_double
  rw [←coordinates d,←coordinates d,he]

theorem cascade_all : d.cascade = d.roots := by
  obtain ⟨a,ha⟩ := cascade_nonempty d
  obtain ⟨b,hb⟩ := Finset.card_eq_one.mp (show d.roots.card = 1 from (rank d).2)
  refine Finset.Subset.antisymm d.recursion.subset ?_
  have he := d.recursion.subset ha
  rw [hb,Finset.mem_singleton] at he
  rwa [hb,Finset.singleton_subset_iff,← he]

theorem roots : d.roots = {α d} := by
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp (show d.roots.card = 1 from (rank d).2)
  have hm : a ∈ d.roots := by rw [ha];exact Finset.mem_singleton_self _
  have he : a = α d := by
    apply degree_injective d
    rw [degree_α,d.degree_sum,cascade_all,ha,Finset.sum_singleton,(d.reflection a hm).1]
  rwa [←he]

theorem positive_root (x : F.P) : F.PositiveRoot x ↔ x = α d := by
  rw [←d.positive,roots d,Finset.mem_singleton]

theorem longest (x : F.P) : d.w₀ x = -x := by
  have he := (d.mem_Γ (α d)).mp (α_mem d).1
  have hw : d.w₀ (α d) = -α d := by
    exact ((congrArg Neg.neg he).trans (neg_neg _)).symm
  apply cancel_double
  rw [←map_smul,←coordinates d x,map_smul,hw,smul_neg,coordinates,smul_neg]

theorem self_dual : d.Γ = ⊤ := by
  apply top_unique
  intro x _
  rw [d.mem_Γ,longest,neg_neg]

theorem η : d.η = d.coroot (α d) := by
  rw [Flag.Data.η,cascade_all,roots d,Finset.sum_singleton]

theorem height (x : F.P) : d.height x = d.degree x := by
  rw [d.height_sum,d.degree_sum,cascade_all]

theorem dominant (x : F.P) : x ∈ d.Λ ↔ 0 ≤ d.degree x := by
  constructor
  · exact fun hx => d.degree_nonneg ⟨x,hx⟩
  intro hx
  refine ⟨by rw [self_dual];exact Submodule.mem_top,fun b hb => ?_⟩
  rw [roots d,Finset.mem_singleton] at hb
  rwa [Flag.Data.degree,η d,←hb] at hx

theorem D_eq : d.D = 2 := by
  rw [Flag.Data.D,(rank d).2,Flag.Data.r,self_dual,finrank_top,Module.finrank_pi,
    Fintype.card_fin,(rank d).1]

end
end CharTwo.PGL2
