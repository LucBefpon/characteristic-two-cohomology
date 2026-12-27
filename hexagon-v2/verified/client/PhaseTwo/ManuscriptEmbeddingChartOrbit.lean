import PhaseTwo.ManuscriptEmbeddingChartEnvelope

/-!
# An invariant finite bound for coordinates with a common denominator
-/
namespace PhaseTwo.ManuscriptEmbedding.ChartModel
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.Vertex.FRegular _root_.PhaseTwo.Trace
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 170000

variable {K A R S E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [Field E] [Algebra K E]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction S} {j : R →ₐ[K] A} {C : R →+ R}

variable [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]

theorem common_scalar [IsDomain R] (s : Finset E) :
    ∃ b : E, b ≠ 0 ∧ ∀ x ∈ s, x*b ∈ ordinary K R E := by
  let U := ordinary K R E
  induction s using Finset.induction_on with
  | empty => exact ⟨1,one_ne_zero,fun x hx => (Finset.notMem_empty x hx).elim⟩
  | @insert x s _ ih =>
    obtain ⟨b,hb,h⟩ := ih
    obtain ⟨a,u,hu,he⟩ := IsFractionRing.div_surjective R (x*b)
    have hn := (map_ne_zero_iff _ (IsFractionRing.injective R E)).mpr (nonZeroDivisors.ne_zero hu)
    refine ⟨b*algebraMap R E u,mul_ne_zero hb hn,fun y hy => ?_⟩
    rw [←mul_assoc]
    rcases Finset.mem_insert.mp hy with rfl|hy
    · rw [← (div_eq_iff hn).mp he]
      exact ⟨_,rfl⟩
    exact U.mul_mem (h y hy) ⟨_,rfl⟩

theorem finite_translates (X : G.AlgebraAction R) (b : E) (s : Finset E)
    (h : ∀ x ∈ s, x*b ∈ ordinary K R E) :
    ∃ M : Submodule K E, M.FG ∧ ∀ x ∈ s, ∀ g, translate X E g (x*b) ∈ M := by
  induction s using Finset.induction_on with
  | empty => exact ⟨⊥,Submodule.fg_bot,fun x hx => (Finset.notMem_empty x hx).elim⟩
  | @insert x s _ ih =>
    obtain ⟨M,hm,he⟩ := ih (fun z hz => h z (Finset.mem_insert_of_mem hz))
    obtain ⟨a,ha⟩ := h x (Finset.mem_insert_self ..)
    obtain ⟨U,_,hu,hv⟩ := HeightKernel.finite_orbit X.rep a
    let i := (IsScalarTower.toAlgHom K R E).toLinearMap
    refine ⟨M ⊔ U.map i,hm.sup ((Module.Finite.iff_fg.mp inferInstance).map i),fun y hy g => ?_⟩
    rcases Finset.mem_insert.mp hy with rfl|hy
    · apply Submodule.mem_sup_right
      refine ⟨_,hu g _ hv,?_⟩
      rw [X.act_rep,←ha]
      exact (translate_base g a).symm
    exact Submodule.mem_sup_left (he y hy g)

theorem orbit_envelope [IsDomain R] [CharP K 2] [IsAlgClosed K] [IsIntegrallyClosed R]
    [Algebra.FiniteType K R] (X : G.AlgebraAction R)
    (T : Subalgebra K E) [IsFractionRing T E] [Algebra.FiniteType K T] (s : Finset E) :
    ∃ (L : Submodule K E) (b : E), Envelope X L ∧ b ≠ 0 ∧ ∀ x ∈ s, x*b ∈ L := by
  obtain ⟨b,hb,h⟩ := common_scalar (K := K) (R := R) s
  obtain ⟨M,hm,hM⟩ := finite_translates X b s h
  obtain ⟨L,hl,hL,hg⟩ := enlarge_gaussian T M hm
  refine ⟨_,b,inside_envelope hl hg,hb,fun x hx g => ⟨hL (hM x hx g),?_⟩⟩
  obtain ⟨a,ha⟩ := h x hx
  rw [← ha]
  exact ⟨X.act g a,(translate_base g a).symm⟩

end
end PhaseTwo.ManuscriptEmbedding.ChartModel
