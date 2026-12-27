import PhaseTwo.GroundFiltrationStep

/-! # Strict, exhaustive filtrations by rational ground-field induced modules -/

namespace PhaseTwo.GroundFiltration
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice CharTwo.AffineGroup.Flag.Data
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
variable {K A M L N : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] {G : AffineGroup K A} [Field L] [Algebra K L]
    [Infinite L] [AddCommGroup N] [Module L N]
    {V : G.frobeniusTwist.Representation M} {Z : (G.extendField L).Representation N}
    {F : (G.extendField L).Flag} {d : F.Data}
    {σ : (splitTorus K F.rank).Hom G.frobeniusTwist}
open GroundSection HeightKernel
variable {P Q T : Submodule K M} {μ : F.P}


/-- A good filtration over K relative to the given geometric Borel and
a split torus on the twist. The chain is strict until it reaches T. -/
structure Filtration (d : F.Data) (V : G.frobeniusTwist.Representation M)
    (T : Submodule K M) where
  stage : ℕ → Submodule K M
  zero : stage 0 = ⊥
  mono : Monotone stage
  le : ∀ n, stage n ≤ T
  exhaustive : ∀ x ∈ T, ∃ n, x ∈ stage n
  strict : LeviCheck.StrictStages T stage
  stable : ∀ n, V.CoeffStable (stage n)
  factor : ∀ n, stage n = stage (n+1) ∨
    ∃ μ, Nonempty (Factor d V (stage n) (stage (n+1)) μ)

def Good (d : F.Data) (V : G.frobeniusTwist.Representation M) (T : Submodule K M) :=
  Nonempty (Filtration d V T)

theorem Series.bounded (h : Series d V P Q) (hle : Q ≤ T) (hf : Module.Finite K Q) :
    CharTwo.Chain (fun X Y => Link d V X Y ∧ Y ≤ T ∧ Module.Finite K Y) P Q := by
  refine ABDegree.series_induction (C := fun R => R ≤ T → Module.Finite K R →
    CharTwo.Chain (fun X Y => Link d V X Y ∧ Y ≤ T ∧ Module.Finite K Y) P R) h
    (fun _ _ => CharTwo.Chain.refl _) ?_ hle hf
  intro X Y _ ih hs hy hfin
  have hx := Module.Finite.of_injective (Submodule.inclusion hs.1) (Submodule.inclusion_injective _)
  exact (ih (le_trans hs.1 hy) hx).snoc ⟨hs,hy,hfin⟩

theorem stable_bot (V : G.frobeniusTwist.Representation M) : V.CoeffStable ⊥ := by
  intro u x hx
  rw [(Submodule.mem_bot K).mp hx,map_zero]
  exact Submodule.zero_mem _

theorem join {R : ℕ → Submodule K M} (h₀ : R 0 = ⊥) (hs : ∀ n, V.CoeffStable (R n))
    (hf : ∀ n, Module.Finite K (R n)) (hl : ∀ n, R n ≤ T)
    (he : ∀ x ∈ T, ∃ n, x ∈ R n) (hc : ∀ n, Series d V (R n) (R (n+1))) :
    ∃ J : Filtration d V T, ∀ n, ∃ i, J.stage i = R n := by
  obtain ⟨f,hz,ha,hb⟩ := CharTwo.Chain.join R
    (fun n => (hc n).bounded (hl _) (hf _))
    (fun n => ⟨⟨le_rfl,hs _,Or.inl rfl⟩,hl _,hf _⟩)
  have hm : Monotone f := monotone_nat_of_le_succ (fun n => (ha n).1.1)
  have hle (n : ℕ) : f n ≤ T := by
    cases n with
    | zero => exact hz ▸ hl 0
    | succ n => exact (ha n).2.1
  have hfin (n : ℕ) : Module.Finite K (f n) := by
    cases n with
    | zero => exact hz ▸ hf 0
    | succ n => exact (ha n).2.2
  have hstable (n : ℕ) : V.CoeffStable (f n) := by
    cases n with
    | zero => exact hz ▸ hs 0
    | succ n => exact (ha n).1.2.1
  have hex (x : M) (hx : x ∈ T) : ∃ n, x ∈ f n := by
    obtain ⟨n,hn⟩ := he x hx
    obtain ⟨i,hi⟩ := hb n
    exact ⟨i,hi.ge hn⟩
  obtain ⟨j,hj,hmono,hstrict,hstep,hr⟩ := LeviCheck.reindex f hm hle hex hfin (fun n => (ha n).1)
  have hR (n : ℕ) : ∃ i, f (j i) = R n := by
    obtain ⟨i,hi⟩ := hb n
    obtain ⟨l,hl⟩ := hr i
    exact ⟨l,hl.trans hi⟩
  refine ⟨⟨f ∘ j,by simp only [Function.comp_apply,hj,hz,h₀],hm.comp hmono.monotone,
    fun _ => hle _,?_,hstrict,fun _ => hstable _,fun n => (hstep n).2.2⟩,hR⟩
  intro x hx
  obtain ⟨n,hn⟩ := he x hx
  obtain ⟨i,hi⟩ := hR n
  exact ⟨i,hi.ge hn⟩

end
end PhaseTwo.GroundFiltration
