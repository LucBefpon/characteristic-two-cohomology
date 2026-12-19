import CharTwo.SymbolSimultaneous
import CharTwo.SymbolRelativeDensity

/-!
# Connected families of eigenvectors

A regular family of nonzero eigenvectors indexed by a connected
subgroup lies in one eigenspace. This applies to ordinary orbits and
to orbits obtained by conjugating a fixed operator.
-/
namespace CharTwo.AffineGroup
open Symbol Module.End
noncomputable section
set_option autoImplicit false

variable {K A V : Type} [Field K] [CommRing A] [Algebra K A]
    [AddCommGroup V] [Module K V] {G : AffineGroup K A} {B : Subgroup (G.Point K)}
    {π : Action K B V} {W : Submodule K V}

def RegularVector (z : B → V) : Prop :=
  ∀ e : V →ₗ[K] K, ∃ a : A, ∀ b : B, b.val.eval a = e (z b)

def RegularOn (π : Action K B V) : Prop :=
  ∀ v : V, RegularVector (fun b => π b v)

theorem Flag.RegularCoefficients.onSubgroup {ρ : Action K (G.Point K) V}
    (h : Flag.RegularCoefficients ρ) (B : Subgroup (G.Point K)) :
    RegularOn (ρ.comp B.subtype) := by
  intro v e
  obtain ⟨a,ha⟩ := h e v
  exact ⟨a,fun b => ha b.val⟩

theorem RegularOn.restrict (h : RegularOn π) (hs : Weights.Stable π W) :
    RegularOn hs.restrict := by
  intro v e
  obtain ⟨f,rfl⟩ := e.exists_extend
  obtain ⟨a,ha⟩ := h v.val f
  exact ⟨a,ha⟩

variable [Module.Finite K V]

theorem RegularOn.conjugate (h : RegularOn π) (g : B) (v : V) :
    RegularVector (fun b : B => π (b*g*b⁻¹) v) := by
  intro e
  let u := Module.finBasis K V
  choose a ha using fun i => h v (u.coord i)
  choose d hd using fun i => h (π g (u i)) e
  refine ⟨∑ i, G.σ (a i)*d i,fun b => ?_⟩
  have he (i) : b.val.eval (G.σ (a i)) = u.repr (π b⁻¹ v) i := by
    rw [← Point.inv_eval]
    exact ha i b⁻¹
  dsimp only
  rw [map_mul,mul_apply_eq_comp,map_mul,mul_apply_eq_comp,← u.sum_repr (π b⁻¹ v)]
  simp only [map_sum,map_mul,he,hd,map_smul,smul_eq_mul]

theorem Connected.eigenvalue [Algebra.FiniteType K A] [Nontrivial V]
    (hc : G.Connected (B : Set (G.Point K))) {z : B → V} (hz : RegularVector z)
    (hn : ∀ b, z b ≠ 0) (T : Module.End K V) (ht : ∀ b, ∃ c : K, T (z b) = c • z b) :
    ∃ c : K, ∀ b, T (z b) = c • z b := by
  classical
  let := Algebra.FiniteType.isNoetherianRing K A
  let I := vanishIdeal (B : Set (G.Point K))
  let : I.IsPrime := hc.prime
  by_contra! h
  have ex (c : T.Eigenvalues) : ∃ a : A, a ∉ I ∧
      ∀ b : B, T (z b) = c.val • z b → b.val.eval a = 0 := by
    obtain ⟨b,hb⟩ := h c.val
    obtain ⟨e,he⟩ := Module.Projective.exists_dual_ne_zero K (sub_ne_zero.mpr hb)
    obtain ⟨a,ha⟩ := hz (e.comp (T - c.val • (1 : Module.End K V)))
    have hv (g : B) : g.val.eval a = e (T (z g) - c.val • z g) := ha g
    refine ⟨a,fun hi => he ((hv b).symm.trans (hi b.val b.property)),fun g hg => ?_⟩
    rw [hv,hg,sub_self,map_zero]
  choose a ha he using ex
  have hh : ∏ c, a c ∈ I := by
    intro b hb
    let g : B := ⟨b,hb⟩
    obtain ⟨c,hc⟩ := ht g
    let i : T.Eigenvalues := ⟨c,hasEigenvalue_of_hasEigenvector
      ⟨mem_eigenspace_iff.mpr hc,hn g⟩⟩
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (he i g hc)
  obtain ⟨c,_,hc⟩ := Ideal.IsPrime.prod_mem_iff.mp hh
  exact ha c hc

end
end CharTwo.AffineGroup
