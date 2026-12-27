import PhaseTwo.GaloisLayerData

/-! # Inverse images of partial layer sums and their exact endpoints -/

noncomputable section
namespace PhaseTwo.GaloisLayer
open CharTwo CharTwo.AffineGroup HeightKernel GaloisFiltration
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {K A M : Type} [Field K] [CommRing A] [Algebra K A] [AddCommGroup M] [Module K M]
    {H : AffineGroup K A} {V : H.Representation M} {T P Q : Submodule K M}
    {D : ℕ → Submodule K M} {R : ℕ → ℤ → Submodule K M}

variable (d : Decomposition V P Q)

def Decomposition.partSum (S : Finset d.I) := S.sup d.space

theorem Decomposition.partSum_stable (S : Finset d.I) : d.pair.layer.CoeffStable (d.partSum S) := by
  unfold partSum
  induction S using Finset.induction_on with
  | empty => rw [Finset.sup_empty]; exact stable_bot _
  | insert i S _ ih => rw [Finset.sup_insert]; exact stable_sup (d.stable i) ih

theorem Decomposition.partSum_disjoint {i : d.I} {S : Finset d.I} (hi : i ∉ S) :
    Disjoint (d.space i) (d.partSum S) := by
  refine (d.indep i).mono_right (Finset.sup_le fun j hj => ?_)
  exact le_iSup_of_le j (le_iSup_of_le (show j ≠ i from fun e => hi (e ▸ hj)) le_rfl)

def Decomposition.cut (S : Finset d.I) : Submodule K M where
  carrier := {x | ∃ hx : x ∈ Q, project P Q ⟨x,hx⟩ ∈ d.partSum S}
  zero_mem' := ⟨Q.zero_mem,by
    change project P Q 0 ∈ _
    rw [map_zero]
    exact Submodule.zero_mem _⟩
  add_mem' := by
    rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    refine ⟨Q.add_mem hx hy,?_⟩
    change project P Q (⟨x,hx⟩ + ⟨y,hy⟩) ∈ _
    rw [map_add]
    exact Submodule.add_mem _ hx' hy'
  smul_mem' := by
    rintro c x ⟨hx,hx'⟩
    refine ⟨Q.smul_mem c hx,?_⟩
    change project P Q (c • (⟨x,hx⟩ : Q)) ∈ _
    rw [map_smul]
    exact Submodule.smul_mem _ _ hx'

theorem Decomposition.cut_le (S : Finset d.I) : d.cut S ≤ Q := fun _ hx => hx.choose

theorem Decomposition.cut_mono {S U : Finset d.I} (h : S ⊆ U) : d.cut S ≤ d.cut U := by
  rintro x ⟨hx,hz⟩
  exact ⟨hx,(show d.partSum S ≤ d.partSum U from Finset.sup_mono h) hz⟩

theorem Decomposition.cut_empty (h : P ≤ Q) : d.cut ∅ = P := by
  have hz : d.partSum ∅ = ⊥ := Finset.sup_empty
  ext x
  constructor
  · rintro ⟨hx,he⟩
    rw [hz,Submodule.mem_bot] at he
    exact (project_zero _).mp he
  intro hx
  exact ⟨h hx,by rw [(project_zero _).mpr hx]; exact Submodule.zero_mem _⟩

theorem Decomposition.cut_all [Fintype d.I] : d.cut Finset.univ = Q := by
  have ht : d.partSum Finset.univ = ⊤ := by
    refine top_unique ?_
    rw [← d.full]
    exact iSup_le fun i => Finset.le_sup (f := d.space) (Finset.mem_univ i)
  refine le_antisymm (d.cut_le _) fun x hx => ⟨hx,?_⟩
  rw [ht]
  exact Submodule.mem_top

theorem Decomposition.cut_stable (S : Finset d.I) : V.CoeffStable (d.cut S) := by
  rintro u x ⟨hx,hm⟩
  let t : Q := ⟨x,hx⟩
  rw [← d.pair.act_level u t]
  refine ⟨(d.pair.level.action u t).property,?_⟩
  change project P Q (d.pair.level.action u t) ∈ _
  rw [← d.pair.act_project]
  exact d.partSum_stable S u _ hm

end PhaseTwo.GaloisLayer
