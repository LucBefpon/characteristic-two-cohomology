import PhaseTwo.ABDegreeProject

/-! # Direct summands of finite good filtrations -/

namespace PhaseTwo.ABDegree
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Symbol CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.AffineGroup.Flag
open CharTwo.ExtensionA204.OrbitAndOrdinary
open LeviCheck
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A M : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] {L : AffineGroup K A} {F : L.Flag}
    {d : F.Data} {V : L.Representation M}
    {P Q S T U : Submodule K M} {μ : F.P}


variable {e : M →ₗ[K] M}

/-- Cut out one maximal costandard quotient, arranging that the kernel
is preserved by the given projector. The same cut on the summand gives
either an isomorphic costandard quotient or an equality. -/
theorem Retracts.descend (r : Retracts V e S U) (h : Series d V ⊥ U)
    [Module.Finite K U] (hn : U ≠ ⊥)
    (cell : BigCell d.weights) (con : d.ContractsBoth) :
    ∃ U' < U, Series d V ⊥ U' ∧ ∃ S', Retracts V e S' U' ∧ Link d V S' S := by
  obtain ⟨up,down⟩ := con.rational V
  obtain ⟨μ,hU,v,hv,hv0,hh⟩ := top_weight d V U h.stable hn up
  obtain ⟨P,Q,c₁,hpq,c₂,hp,hq⟩ := first_step h (μ := μ) ⟨v,hv,hv0,hh.1⟩
  have hQ := le_trans c₂.le hU
  obtain ⟨s⟩ := section_exists cell up hpq hQ hp hq
  obtain ⟨y,hy,he⟩ := s.normalized cell up hQ hp hq
  have hn : y.val ≠ 0 := by
    intro hz
    have hz' : y = 0 := Subtype.ext hz
    rw [hz',map_zero] at he
    exact zero_ne_one he
  obtain ⟨f,hf,ha⟩ := r.functional hn
  let m := (d.split V).matrix f μ
  have hext (x : Q) : m x.val = (s.q x).val :=
    s.extend_matrix cell up hQ hp y hy he f hf x
  have ho (z : d.nabla μ) : ∃ x ∈ Q, m x = z.val := by
    obtain ⟨x,rfl⟩ := s.onto z
    exact ⟨_,x.property,hext x⟩
  have hk : Q ⊓ LinearMap.ker m = P := by
    apply le_antisymm
    · intro x hx
      exact (s.ker ⟨x,hx.1⟩).mp (Subtype.ext
        ((hext ⟨x,hx.1⟩).symm.trans (LinearMap.mem_ker.mp hx.2)))
    intro x hx
    have hx' := s.le hx
    refine ⟨hx',LinearMap.mem_ker.mpr ?_⟩
    rw [hext ⟨x,hx'⟩,(s.ker _).mpr hx]
    rfl
  have hlt : U ⊓ LinearMap.ker m < U := by
    refine lt_of_le_of_ne inf_le_left fun e' => ?_
    have hle : U ≤ LinearMap.ker m := inf_eq_left.mp e'
    have eq : Q = P := (inf_eq_left.mpr (le_trans c₂.le hle)).symm.trans hk
    exact hp (eq ▸ hq)
  have hec := r.adapted d μ ha
  refine ⟨_,hlt,c₁.cut c₂ (stable_kernel d V μ f) hk ?_,_,r.intersect hec,
    r.link h.stable down hU s.dominant hec ?_⟩
  · intro x hx
    obtain ⟨z,hz,hzx⟩ := ho ⟨m x,Full.matrix_mem down f (hU hx)⟩
    exact ⟨z,hz,LinearMap.mem_ker.mpr ((map_sub m _ _).trans (sub_eq_zero.mpr hzx.symm))⟩
  intro z
  obtain ⟨x,hx,e'⟩ := ho z
  exact ⟨x,c₂.le hx,e'⟩

/-- A finite-dimensional retract of a module with a finite good
filtration has a finite good filtration. -/
theorem Retracts.series (r : Retracts V e S U) (h : Series d V ⊥ U)
    [Module.Finite K U] (cell : BigCell d.weights) (con : d.ContractsBoth) :
    Series d V ⊥ S := by
  suffices aux : ∀ n, ∀ (W : Submodule K M), Module.Finite K W → Module.finrank K W ≤ n →
      Series d V ⊥ W → ∀ T, Retracts V e T W → Series d V ⊥ T from
    aux _ U inferInstance le_rfl h S r
  intro n
  induction n with
  | zero =>
    intro W hfin hw _ T ht
    have he : W = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hw)
    rw [eq_bot_iff.mpr (le_trans ht.le he.le)]
    exact CharTwo.Chain.refl _
  | succ n ih =>
    intro W hfin hw c T ht
    by_cases hn : W = ⊥
    · rw [eq_bot_iff.mpr (le_trans ht.le hn.le)]
      exact CharTwo.Chain.refl _
    obtain ⟨W',hle,c',T',ht',hs⟩ := ht.descend c hn cell con
    have hfin' : Module.Finite K W' :=
      Module.Finite.of_injective (Submodule.inclusion hle.le) (Submodule.inclusion_injective _)
    have hw' := Submodule.finrank_lt_finrank_of_lt hle
    exact (ih W' hfin' (by omega) c' T' ht').snoc hs


end
end PhaseTwo.ABDegree
