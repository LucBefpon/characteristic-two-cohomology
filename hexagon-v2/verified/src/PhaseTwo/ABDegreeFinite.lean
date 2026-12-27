import PhaseTwo.ABDegreeRetract

/-! # Passing between finite chains and exhaustive filtrations -/

namespace PhaseTwo.ABDegree
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Symbol CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.AffineGroup.Flag
open CharTwo.ExtensionA204.OrbitAndOrdinary
open LeviCheck
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A M : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] {L : AffineGroup K A} {F : L.Flag}
    {d : F.Data} {V : L.Representation M}
    {P Q S T U : Submodule K M} {μ : F.P}


/-- Finite-dimensional subspaces are contained in one stage. -/
theorem common_stage (J : GoodFiltrationSub d V U) [Module.Finite K S]
    (h : S ≤ U) : ∃ n, S ≤ J.stage n := by
  let b := Module.finBasis K S
  choose n hn using fun i => J.exhaustive (b i).val (h (b i).property)
  refine ⟨Finset.univ.sup n,?_⟩
  intro x hx
  let y : S := ⟨x,hx⟩
  have he : ∑ i, (b.repr y) i • (b i).val = x := by
    simpa only [Submodule.coe_sum,Submodule.coe_smul] using
      congrArg Subtype.val (b.sum_repr y)
  rw [← he]
  exact Submodule.sum_mem _ (fun i hi => Submodule.smul_mem _ _
    (J.mono (Finset.le_sup (f := n) hi) (hn i)))

theorem stage_series (J : GoodFiltrationSub d V U) (n : ℕ) : Series d V ⊥ (J.stage n) :=
  ⟨n,J.stage,J.zero,rfl,fun i _ => ⟨J.mono (Nat.le_succ i),J.stable _,J.factor _⟩⟩

theorem Series.filtration (h : Series d V ⊥ S) :
    ∃ J : GoodFiltrationSub d V S, ∃ n, J.stage n = S := by
  obtain ⟨n,f,h₀,hn,hs⟩ := h
  let p (i : ℕ) := f (min i n)
  have hp : Monotone p := by
    apply monotone_nat_of_le_succ
    intro i
    unfold p
    rcases lt_or_ge i n with hi | hi
    · rw [min_eq_left hi.le,min_eq_left hi]
      exact (hs i hi).1
    rw [min_eq_right hi,min_eq_right (by omega : n ≤ i + 1)]
  have hz : p 0 = ⊥ := by simpa only [p,min_eq_left (Nat.zero_le n)] using h₀
  have he : p n = S := by simpa only [p,min_self] using hn
  have hu (i : ℕ) : p i ≤ S := by
    have hi := hp (le_max_left i n)
    have hem : p (max i n) = S := by
      unfold p
      rw [min_eq_right (le_max_right _ _),hn]
    exact le_trans hi hem.le
  have hst (i : ℕ) : Weights.Stable V.onPoints (p i) :=
    Series.stable (d := d) ⟨min i n,f,h₀,rfl,fun j hj => hs j (by omega)⟩
  refine ⟨⟨p,hz,hp,hu,fun x hx => ⟨n,he.ge hx⟩,hst,?_⟩,n,he⟩
  intro i
  rcases lt_or_ge i n with hi | hi
  · have step : Link d V (p i) (p (i+1)) := by
      unfold p
      rw [min_eq_left hi.le,min_eq_left hi]
      exact hs i hi
    exact step.2.choose_spec
  refine Or.inl ?_
  unfold p
  rw [min_eq_right hi,min_eq_right (by omega : n ≤ i+1)]

/-- View an algebra filtration as a filtration of the full representation. -/
theorem algebra_sub {C : Type} [CommRing C] [Algebra K C]
    {X : L.AlgebraAction C} (J : d.GoodFiltration X) :
    Nonempty (GoodFiltrationSub d X.rep ⊤) := by
  have hs (n : ℕ) : Weights.Stable X.rep.onPoints (J.stage n) := by
    intro g x hx
    rw [X.act_rep]
    exact J.stable n g _ hx
  refine ⟨⟨J.stage,J.zero,J.mono,fun _ => le_top,fun x _ => J.exhaustive x,hs,?_⟩⟩
  intro i
  rcases J.factor i with he | ⟨a,ha,p,hp,hk,ht⟩
  · exact Or.inl he
  refine Or.inr ⟨a,ha,p,hp,hk,fun g x => ?_⟩
  exact (congrArg p (Subtype.ext (X.act_rep g x.val))).trans (ht g x)


end
end PhaseTwo.ABDegree
