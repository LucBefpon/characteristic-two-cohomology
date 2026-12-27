import CharTwo.SymbolSLDegree
import CharTwo.SymbolSLLie

/-!
# The positive root and the degree in every torus chart on SL₂

The Lie dimension forces rank one and one positive root. A degree-one
class yields an integral character pairing to one with the coroot.
The positive root is twice a primitive character. This distinguishes
the isogeny type of SL₂ already in characteristic two.
-/
namespace CharTwo.SL2
noncomputable section
set_option autoImplicit false
open AffineGroup CharTwo.Lattice

theorem pair_rank_one {r : ℕ} (hr : r = 1) {w η : Lattice r}
    (he : Lattice.pair w η = 1) (x : Lattice r) : Lattice.pair x η • w = x := by
  subst r
  rw [Lattice.pair,Fin.sum_univ_one] at he ⊢
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  rw [hi,Pi.smul_apply,smul_eq_mul,mul_assoc,mul_comm (η 0),he,mul_one]

variable {K : Type} [Field K] [CharP K 2] [IsAlgClosed K] {F : (group K).Flag} (d : F.Data)

/-- A dominant character of degree one supplied by the graded height comparison. -/
def ω : F.P := (degree_one K d).choose.val

theorem ω_mem : ω d ∈ d.Λ := (degree_one K d).choose.property

theorem degree_ω : d.degree (ω d) = 1 := (degree_one K d).choose_spec

theorem cascade_nonempty : d.cascade.Nonempty := by
  by_contra hn
  have he := degree_ω d
  rw [d.degree_sum,Finset.not_nonempty_iff_eq_empty.mp hn,Finset.sum_empty] at he
  exact zero_ne_one he

theorem rank : F.rank = 1 ∧ d.N = 1 := by
  have he := (root_structure K (group K) (reductive K) F d).1.dimension
  rw [dimension] at he
  have hn : 0 < d.N := Finset.card_pos.mpr ((cascade_nonempty d).mono d.recursion.subset)
  omega

theorem coordinates_weight (x : F.P) : d.degree x • ω d = x :=
  pair_rank_one (rank d).1 (w := ω d) (η := d.η) (degree_ω d) x

theorem degree_injective : Function.Injective d.degree := by
  intro x y he
  exact (coordinates_weight d x).symm.trans
    ((congrArg (· • ω d) he).trans (coordinates_weight d y))

theorem cascade_all : d.cascade = d.roots := by
  obtain ⟨a,ha⟩ := cascade_nonempty d
  obtain ⟨b,hb⟩ := Finset.card_eq_one.mp (show d.roots.card = 1 from (rank d).2)
  refine Finset.Subset.antisymm d.recursion.subset ?_
  have he := d.recursion.subset ha
  rw [hb,Finset.mem_singleton] at he
  rwa [hb,Finset.singleton_subset_iff,← he]

theorem roots : d.roots = {ω d + ω d} := by
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp (show d.roots.card = 1 from (rank d).2)
  have hm : a ∈ d.roots := by rw [ha];exact Finset.mem_singleton_self _
  have he : a = ω d + ω d := by
    apply degree_injective d
    rw [d.degree_sum,cascade_all,ha,Finset.sum_singleton,(d.reflection a hm).1,
      d.degree_add,degree_ω]
    decide
  rwa [← he]

theorem positive_root (x : F.P) : F.PositiveRoot x ↔ x = ω d + ω d := by
  rw [← d.positive,roots d,Finset.mem_singleton]

theorem longest (x : F.P) : d.w₀ x = -x := by
  have he := (d.mem_Γ (ω d)).mp (ω_mem d).1
  have hw : d.w₀ (ω d) = -ω d := by
    exact ((congrArg Neg.neg he).trans (neg_neg _)).symm
  rw [← coordinates_weight d x,map_smul,hw,smul_neg]

theorem self_dual : d.Γ = ⊤ := by
  apply top_unique
  intro x _
  rw [d.mem_Γ,longest,neg_neg]

theorem η : d.η = d.coroot (ω d + ω d) := by
  rw [Flag.Data.η,cascade_all,roots d,Finset.sum_singleton]

theorem height (x : F.P) : d.height x = d.degree x := by
  rw [d.height_sum,d.degree_sum,cascade_all]

theorem dominant (x : F.P) : x ∈ d.Λ ↔ 0 ≤ d.degree x := by
  constructor
  · exact fun hx => d.degree_nonneg ⟨x,hx⟩
  intro hx
  refine ⟨by rw [self_dual];exact Submodule.mem_top,fun b hb => ?_⟩
  rw [roots d,Finset.mem_singleton] at hb
  rwa [Flag.Data.degree,η d,← hb] at hx

theorem D_eq : d.D = 2 := by
  rw [Flag.Data.D,(rank d).2,Flag.Data.r,self_dual,finrank_top,Module.finrank_pi,
    Fintype.card_fin,(rank d).1]

end
end CharTwo.SL2
