import RealizationSpectrum
import RealizationUnipotent
import CharTwo.SymbolTorusCentral

/-! # The identity component of a maximal torus centralizer is solvable

A bounded power of the semisimple part is toral. Conjugation on
the span of the centralizer therefore has bounded finite spectrum.
Connectedness and the invariant flag force solvability.
-/

noncomputable section
namespace PhaseTwo.Manuscript.Forms.Realization
open Module Module.End CharTwo CharTwo.Symbol CharTwo.AffineGroup CharTwo.AffineGroup.Torus
open scoped commutatorElement
set_option autoImplicit false
set_option maxHeartbeats 620000

variable {L V B : Type} [Field L] [CommRing B] [Algebra L B] {G : AffineGroup L B}
  {r : ℕ} {T : G.Torus r} [AddCommGroup V] [Module L V]
  {π : Action L (G.Point L) V} {C : Subgroup (G.Point L)}

theorem endRegular [Module.Finite L V] (reg : Flag.RegularCoefficients π) :
    Flag.RegularCoefficients (endConjugation π) := by
  intro e v
  obtain ⟨a,ha⟩ := (reg.onSubgroup ⊤).endConjugation v e
  exact ⟨a,fun g => ha ⟨g,Subgroup.mem_top _⟩⟩

theorem torusFixesSpan (hc : C ≤ Subgroup.centralizer (T.τ.range : Set (G.Point L)))
    {t : G.Point L} (ht : t ∈ T.τ.range) (v : matrixSpan (π.comp C.subtype)) :
    endConjugation π t v.val = v.val := by
  have hle : matrixSpan (π.comp C.subtype) ≤ (endConjugation π t).eigenspace 1 := by
    apply Submodule.span_le.mpr
    rintro _ ⟨b,rfl⟩
    apply mem_eigenspace_iff.mpr
    rw [one_smul,endConjugation_eq]
    intro w
    change π t (π b.val w) = π b.val (π t w)
    rw [← mul_apply_eq_comp,← mul_apply_eq_comp,← map_mul,← map_mul,
      Subgroup.mem_centralizer_iff.mp (hc b.property) t ht]
  exact (mem_eigenspace_iff.mp (hle v.property)).trans (one_smul _ _)

variable [IsAlgClosed L] [Algebra.FiniteType L B]

theorem semisimplePower (sep : G.separating) (h : T.Maximal) :
    ∃ m : ℕ, 0 < m ∧ ∀ g ∈ Subgroup.centralizer (T.τ.range : Set (G.Point L)),
      (jordanPoint g)^m ∈ T.τ.range := by
  obtain ⟨W,ρ,n,b,⟨M⟩⟩ := MatrixModel.exists_model G sep
  let : Module.Finite L W := Module.Finite.of_basis b
  obtain ⟨m,hm,hp⟩ := M.diagonal_power (T.maximal_iff.mp h)
    (fun _ hx => (hx (Subgroup.mem_top _)).elim)
  refine ⟨m,hm,fun g hg => ?_⟩
  have hc : jordanPoint g ∈ Subgroup.centralizer (T.τ.range : Set (G.Point L)) := by
    apply Subgroup.mem_centralizer_iff.mpr
    intro t ht
    apply M.injective
    rw [map_mul,map_mul]
    exact jordanCommute sep M.reg (Subgroup.mem_centralizer_iff.mp hg t ht)
  obtain ⟨b',w,hw,he⟩ :=
    T.simultaneous_basis M.reg _ hc (jordanSpan sep M.reg g) b
  have hd : ∀ t ∈ T.τ.range, ∃ z, ρ t = diagonal b' z := by
    rintro _ ⟨u,rfl⟩
    exact diagonal_of_eigen b' (fun i => ⟨_,hw i u⟩)
  obtain ⟨e⟩ := inBasis_of hd
  obtain ⟨z,hz⟩ := diagonal_of_eigen b' he
  obtain ⟨t,ht,he⟩ := hp b' e z ⟨_,Subgroup.mem_top _,hz⟩
  have hh : (jordanPoint g)^m = t := M.injective (by rw [map_pow,hz,he,map_pow])
  rwa [hh]

theorem centralRepresentation [CharZero L] [Module.Finite L V] (ρ : Action L (G.Point L) V)
    (reg : Flag.RegularCoefficients ρ) (hi : Function.Injective ρ) (sep : G.separating) (h : T.Maximal)
    (hc : C ≤ Subgroup.centralizer (T.τ.range : Set (G.Point L)))
    (hC : G.Connected (C : Set (G.Point L))) : Group.IsSolvable C := by
  obtain ⟨m,hm,hp⟩ := semisimplePower sep h
  let μ : Action L C V := ρ.comp C.subtype
  let ν := (matrixSpan_stable μ).restrict
  have hr : RegularOn ν := (reg.onSubgroup C).endConjugation.restrict (matrixSpan_stable μ)
  have hu : ∀ g, IsNilpotent (ν g - 1) := by
    apply powerEigen hC hr hm
    intro g a v hv he
    have h' : v.val ∈ (endConjugation ρ g.val).maxGenEigenspace a :=
      eigenspace_le_maxGenEigenspace (mem_eigenspace_iff.mpr (congrArg Subtype.val he))
    have hpow (k : ℕ) : endConjugation ρ ((jordanPoint g.val)^k) v.val = (a^k) • v.val := by
      induction k with
      | zero => rw [pow_zero,map_one,pow_zero,one_smul,one_apply_eq_self]
      | succ k ih =>
        rw [pow_succ,map_mul,mul_apply_eq_comp,jordanAction sep (endRegular reg) h',
          map_smul,ih,smul_smul,pow_succ,mul_comm]
    apply smul_left_injective L (show v.val ≠ 0 from fun h0 => hv (Subtype.ext h0))
    change a^m • v.val = (1:L) • v.val
    rw [← hpow,one_smul]
    exact torusFixesSpan hc (hp g.val (hc g.property)) v
  obtain ⟨U,hu⟩ := unipotentFlag hu
  let n := finrank L (matrixSpan μ)
  have hz : Subgroup.derivedSeries C n ≤ Subgroup.center C := by
    intro g hg
    apply center_of_matrixSpan (π := μ) (hi.comp Subtype.val_injective)
    apply LinearMap.ext
    intro v
    have he := hu.derived n hg 0 v (by rw [hu.start];exact Submodule.mem_top)
    rw [zero_add,hu.finish,Submodule.mem_bot,sub_eq_zero] at he
    exact he
  refine ⟨n+1,bot_unique (Subgroup.commutator_le.mpr fun g hg b _ => ?_)⟩
  rw [Subgroup.mem_bot,commutatorElement_eq_one_iff_mul_comm]
  exact (Subgroup.mem_center_iff.mp (hz hg) b).symm

theorem centralSolvable [CharZero L] (sep : G.separating) (h : T.Maximal)
    (hc : C ≤ Subgroup.centralizer (T.τ.range : Set (G.Point L)))
    (hC : G.Connected (C : Set (G.Point L))) : Group.IsSolvable C := by
  obtain ⟨W,ρ,hW,reg,hi⟩ := G.finite_faithful
  exact centralRepresentation ρ reg hi sep h hc hC

#print axioms semisimplePower
#print axioms centralSolvable
end PhaseTwo.Manuscript.Forms.Realization
