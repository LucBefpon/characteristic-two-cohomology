import CharTwo.RationalFiltration
import CharTwo.VertexSchemeB

/-!
# Character and cohomological placement on self-Ext

The degree is the shift of an endomorphism of an injective resolution.
The weights are those in the inverse scalar twist of the cohomology
algebra. The eigenspace equation is tested over every commutative
algebra, and the finite index set depends on the degree alone.
-/
namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag}


variable (G)
abbrev extToCup := Untwist.equiv G.barExt.symm

omit [IsAlgClosed K] in
theorem extToCup_mem (q : ℕ) (x : Untwist K G.FirstExt) :
    G.extToCup x ∈ Untwist.sub (G.Hq q) ↔ x ∈ Untwist.sub (G.FirstExtq q) := by
  apply Untwist.equiv_sub
  intro y
  rw [← G.barExt_mem_iff,AlgEquiv.apply_symm_apply]

variable {G}
omit [CharP K 2] [IsAlgClosed K] in
theorem subspace_equiv {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    (e : R ≃ₐ[K] S) {U : Submodule K R} {V : Submodule K S}
    (h : ∀ x, e x ∈ V ↔ x ∈ U) :
    U.map e.toLinearMap = V := by
  ext y
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [h]
  exact ⟨fun ⟨z,hz,he⟩ => e.injective he ▸ hz,fun hx => ⟨x,hx,rfl⟩⟩

def untwistedDegreeEquiv (G : AffineGroup K A) (q : ℕ) :
    Untwist.sub (G.FirstExtq q) ≃ₗ[K] Untwist.sub (G.Hq q) :=
  G.extToCup.toLinearEquiv.ofSubmodules _ _ (subspace_equiv G.extToCup (G.extToCup_mem q))

namespace Flag.Data
variable (d : F.Data) (h : G.Reductive)

abbrev extWeightSpace (q : ℕ) (μ : F.P) :=
  (Untwist.sub (G.FirstExtq q) ⊓ d.schemeWeight (G.extUntwist h.smooth).rep μ : Submodule K _)

abbrev barWeightSpace (q : ℕ) (μ : F.P) :=
  (Untwist.sub (G.Hq q) ⊓ d.schemeWeight (G.cupUntwist h.smooth).rep μ : Submodule K _)

def extToCupWeight (q : ℕ) (μ : F.P) :
    d.extWeightSpace h q μ ≃ₗ[K] d.barWeightSpace h q μ :=
  G.extToCup.toLinearEquiv.ofSubmodules _ _ (subspace_equiv G.extToCup fun x => by
    rw [barWeightSpace,extWeightSpace,Submodule.mem_inf,Submodule.mem_inf,
      schemeWeight_eq,schemeWeight_eq,G.extToCup_mem]
    exact and_congr_right fun _ => (G.untwistBar h.smooth).weight d μ x)

structure ExtCharacter : Prop where
  nonnegative : ∀ i : d.Λ, 0 ≤ d.degree i.val
  finite_sections : ∀ i : d.Λ, Module.Finite K (d.nabla i.val)
  finite_degree : ∀ q, Module.Finite K (Untwist.sub (G.FirstExtq q))
  formula : ∀ q : ℕ, ∃ L : Finset d.Λ, (∀ i, i ∈ L ↔ d.degree i.val = q) ∧
    ∀ μ : F.P, Module.finrank K (d.extWeightSpace h q μ) = ∑ i ∈ L, Module.finrank K
      (d.schemeWeight (Induced.rep (G.separating_of_smooth h.smooth) d.weights i.val) μ)

theorem ext_character : d.ExtCharacter h := by
  have hs := d.schemeTheoremB h
  have t := hs.original.character
  refine ⟨t.nonnegative,t.finite_sections,?_,?_⟩
  · intro q
    let := t.finite_degree q
    exact Module.Finite.equiv (G.untwistedDegreeEquiv q).symm
  intro q
  obtain ⟨L,hL,he⟩ := hs.character q
  exact ⟨L,hL,fun μ => (d.extToCupWeight h q μ).finrank_eq.trans (he μ)⟩

theorem ext_weights : d.SchemeWeights h (G.extUntwist h.smooth) :=
  (d.schemeWeights_iff h _).mpr
    ((G.untwistBar h.smooth).conclusion d (CharTwo.theoremB K G h F d).cohomology_weights)

end Flag.Data
end
end CharTwo.AffineGroup
