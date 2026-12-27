import IndBChartComparison
import IndBOrdinary
import IndBApplications

/-!
A good-filtration test using just subspaces, literal quotient spaces,
regular functions on the finite charts and scalar change-of-frame formulas.
No assumption on the weights or the dimension of any stage is needed.
-/
noncomputable section
namespace IndB.Borel
open CharTwo CharTwo.AffineGroup CharTwo.ExtensionA204.OrbitAndOrdinary Cell.Atlas LeviCheck
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A M : Type} [Field K] [IsAlgClosed K] [CharP K 2]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  [AddCommGroup M] [Module K M] {G : AffineGroup K A} {F : G.Flag}
  (d : F.Data) (red : G.Reductive)
  (V : G.Representation M) (W : Submodule K M) (s : ℕ → Submodule K M)

/-- Finite sequences are extended by their last term. At actual steps,
the inducing weight may be any integral weight. -/
structure ChartFiltration : Prop where
  zero : s 0 = ⊥
  mono : Monotone s
  union_eq : ∀ x, x ∈ W ↔ ∃ n, x ∈ s n
  stable : ∀ n (g : G.Point K), ∀ x ∈ s n, V.onPoints g x ∈ s n
  step : ∀ n, s n ≠ W → s n < s (n+1) ∧
    ∃ (a : F.P) (e : (s (n+1) ⧸ (Submodule.inclusion (mono (Nat.le_succ n))).range)
      ≃ₗ[K] ChartSpace d red a K), ∀ (g : G.Point K) (x : s (n+1)),
        Transports g (e (Submodule.Quotient.mk x))
          (e (Submodule.Quotient.mk ⟨V.onPoints g x.val,stable (n+1) g x.val x.property⟩))

variable {d red V W s}

theorem step_dominant {P Q : Submodule K M} (h : P < Q) {a : F.P}
    (e : (Q ⧸ (Submodule.inclusion h.le).range) ≃ₗ[K] ChartSpace d red a K) :
    d.Dominant a := by
  obtain ⟨x,hx,hn⟩ := IsConcreteLE.exists_of_lt h
  apply (chart_nonzero d red a).mp
  refine ⟨e (Submodule.Quotient.mk ⟨x,hx⟩),0,e.map_ne_zero_iff.mpr ?_⟩
  rw [Ne,Submodule.Quotient.mk_eq_zero,Submodule.range_inclusion]
  exact hn

theorem chart_iff : ChartFiltration d red V W s ↔ Ordinary d red V W s := by
  constructor
  · intro J
    refine ⟨J.zero,J.mono,J.union_eq,J.stable,?_⟩
    intro n hn
    obtain ⟨hlt,a,e,he⟩ := J.step n hn
    let E := (charts d red).chartLinear (d.lowerCharacter red a) K
    refine ⟨hlt,a,step_dominant hlt e,e.trans E.symm,?_⟩
    intro g x
    apply (transport_read g _ _ (charts d red)).mp
    change Transports g (E (E.symm (e (Submodule.Quotient.mk x))))
      (E (E.symm (e (Submodule.Quotient.mk ⟨V.onPoints g x.val,J.stable (n+1) g x.val x.property⟩))))
    rw [E.apply_symm_apply,E.apply_symm_apply]
    exact he g x
  intro J
  refine ⟨J.zero,J.mono,J.union_eq,J.stable,?_⟩
  intro n hn
  obtain ⟨hlt,a,_,e,he⟩ := J.step n hn
  refine ⟨hlt,a,e.trans ((charts d red).chartLinear _ _),?_⟩
  intro g x
  exact (transport_read g _ _ (charts d red)).mpr (he g x)

theorem chart_series :
    ChartFiltration d red V W s ↔ ∃ H : Series d red V W, H.stage = s :=
  chart_iff.trans ordinary_iff

theorem chart_submodule (d : F.Data) (red : G.Reductive) (V : G.Representation M)
    (W : Submodule K M) :
    Nonempty (GoodFiltrationSub d V W) ↔ ∃ s, ChartFiltration d red V W s :=
  (ordinary_submodule d red V W).trans (exists_congr fun _ => chart_iff.symm)

theorem chart_algebra {B : Type} [CommRing B] [Algebra K B]
    (d : F.Data) (red : G.Reductive) (X : G.AlgebraAction B) :
    Nonempty (d.GoodFiltration X) ↔ ∃ s, ChartFiltration d red X.rep ⊤ s :=
  (ordinary_algebra d red X).trans (exists_congr fun _ => chart_iff.symm)

theorem theoremB_chart_filtrations (d : F.Data) (red : G.Reductive) :
    (∃ s, ChartFiltration d red (G.extUntwist red.smooth).rep ⊤ s) ∧
    (∃ s, ChartFiltration d red (G.tateUntwist red.smooth).rep ⊤ s) := by
  obtain ⟨⟨J⟩,⟨I⟩⟩ := theoremB_filtrations d red
  exact ⟨⟨J.stage,chart_series.mpr ⟨J,rfl⟩⟩,⟨I.stage,chart_series.mpr ⟨I,rfl⟩⟩⟩

open scoped TensorProduct in
theorem Restriction.chart_kernel {B C : Type} [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] {X : G.AlgebraAction B} {Y : G.AlgebraAction C}
    {f : B →ₐ[K] C} (h : Restriction d red X Y f) :
    ∃ s, ChartFiltration d red X.rep (LinearMap.ker f.toLinearMap) s ∧
      ∀ (R : Type) [CommRing R] [Algebra K R] (x : R ⊗[K] B),
        (∃ n, x ∈ ((s n).subtype.baseChange R).range) ↔
          x ∈ LinearMap.ker (f.toLinearMap.baseChange R) := by
  obtain ⟨H,hH⟩ := h.kernel
  exact ⟨H.stage,chart_series.mpr ⟨H,rfl⟩,hH⟩

#print axioms step_dominant
#print axioms chart_series
#print axioms chart_submodule
#print axioms chart_algebra
#print axioms theoremB_chart_filtrations
#print axioms Restriction.chart_kernel
end IndB.Borel
