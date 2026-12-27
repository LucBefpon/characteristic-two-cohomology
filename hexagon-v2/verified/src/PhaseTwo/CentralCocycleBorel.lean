import CharTwo.SymbolIndexFlags
import CharTwo.MiddleOrdinary

/-!
# Restriction of a scalar cocycle to the negative Borel

A dominant character cannot support a nonzero additive map on the
opposite unipotent subgroup with that torus weight. This follows
directly from contraction by the negative height cocharacter.
-/

noncomputable section
namespace PhaseTwo.CentralCocycle
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Symbol Algebra.TensorProduct
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

structure BorelLaw (d : F.Data) (i : F.P) (e : G.Point K → K) : Prop where
  regular : ∃ a : A, ∀ g : G.Point K, g.eval a = e g
  unit : e 1 = 0
  lower : ∀ u ∈ F.Uminus, ∀ g, e (u*g) = e u + e g
  torus : ∀ (t : TorusPoints K F.rank) (g : G.Point K),
    e (F.T.τ t * g) = e (F.T.τ t) + (character i t : K) * e g

variable {i : F.P} {e : G.Point K → K}

omit [Algebra.FiniteType K A] in
theorem BorelLaw.torus_split (h : BorelLaw d i e) :
    ∃ c : K, ∀ t, e (F.T.τ t) = (1 - (character i t : K)) * c := by
  by_cases hs : ∃ s : TorusPoints K F.rank, (character i s : K) ≠ 1
  · obtain ⟨s,hs⟩ := hs
    refine ⟨e (F.T.τ s) / (1 - (character i s : K)),fun t => ?_⟩
    have h₁ := h.torus t (F.T.τ s)
    have h₂ := h.torus s (F.T.τ t)
    rw [← map_mul,mul_comm,map_mul,h₂] at h₁
    rw [← mul_div_assoc,eq_div_iff (sub_ne_zero.mpr hs.symm)]
    linear_combination -h₁
  push Not at hs
  refine ⟨0,fun t => ?_⟩
  obtain ⟨x,⟨s,rfl⟩,ht⟩ := F.T.pow_surjective (M := 2) (by decide)
    (show F.T.τ t ∈ F.T.τ.range from ⟨t,rfl⟩)
  rw [mul_zero,← ht,pow_two,h.torus,hs,one_mul,← two_mul,show (2 : K) = 0 from CharP.cast_eq_zero K 2,zero_mul]

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem BorelLaw.conjugate (h : BorelLaw d i e) {u : G.Point K} (hu : u ∈ F.Uminus)
    (t : TorusPoints K F.rank) :
    e (F.T.τ t * u * (F.T.τ t)⁻¹) = (character i t : K) * e u := by
  have he := h.torus t (F.T.τ t)⁻¹
  rw [mul_inv_cancel,h.unit] at he
  rw [mul_assoc,h.torus,h.lower u hu,mul_add,add_left_comm,← he,add_zero]

theorem BorelLaw.lower_zero (red : G.Reductive) (h : BorelLaw d i e) (hi : d.Dominant i)
    {u : G.Point K} (hu : u ∈ F.Uminus) : e u = 0 := by
  obtain ⟨a,ha⟩ := h.regular
  rw [(d.radicals red).2] at hu
  obtain ⟨p,hp,hp'⟩ := (show F.T.Collapses (-d.twiceRho) u from hu) a
  have hz : p.eval 0 = 0 := by
    have h₀ := ha 1
    rw [Point.one_eval,Algebra.algebraMap_self_apply,h.unit] at h₀
    exact hp.trans h₀
  have hn : Lattice.pair i (-d.twiceRho) ≤ 0 := by
    rw [Torus.reverse_pair]
    exact neg_nonpos.mpr hi.nonneg
  apply poly_nonpositive p (e u) hn hz
  intro z
  rw [hp',F.T.flow_eq,ha,h.conjugate (by rw [(d.radicals red).2]; exact hu),
    character_pair,zpow_zero,Units.val_one,one_mul]

end PhaseTwo.CentralCocycle
