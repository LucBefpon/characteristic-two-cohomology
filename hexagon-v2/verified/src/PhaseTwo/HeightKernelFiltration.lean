import PhaseTwo.HeightKernelPure

/-! # Strict rational filtrations with pure successive quotients -/

namespace PhaseTwo.HeightKernel
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Symbol CharTwo.AffineGroup.Flag.Data
open CharTwo.ExtensionA204.OrbitAndOrdinary
open LeviCheck _root_.PhaseTwo.ABDegree
set_option autoImplicit false
set_option maxHeartbeats 720000
variable {K A M N : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {L : AffineGroup K A} {F : L.Flag} {d : F.Data}
    {V : L.Representation M} {Z : L.Representation N}
    {P Q S T U : Submodule K M} {α μ : F.P} {m : ℤ} {x y : M}


open CharTwo.AffineGroup.Flag LeviCheck.SubStages

/-- Every strict step has an exact sequence with an induced factor of
height `m`, equivariantly over every test algebra. -/
structure PureRational (J : GoodFiltrationSub d V S) (sep : L.separating) (m : ℤ) : Prop where
  strict : StrictStages S J.stage
  rational : RationalSub J sep
  factors : ∀ n, J.stage n = J.stage (n+1) ∨
    ∃ a : F.P, d.Dominant a ∧ d.height a = m ∧ ∃ p : J.stage (n+1) →ₗ[K] d.nabla a,
      Function.Surjective p ∧ Function.Exact (step J n) p ∧
      Representation.TestMap (rep J sep (n+1)) (Induced.rep sep d.weights a) p ∧
      ∀ (R : Type) [CommRing R] [Algebra K R],
        Function.Injective ((step J n).baseChange R) ∧
        Function.Exact ((step J n).baseChange R) (p.baseChange R) ∧
        Function.Surjective (p.baseChange R)

theorem rational_pure (sep : L.separating) (J : GoodFiltrationSub d V S)
    (hs : StrictStages S J.stage) (hp : ∀ n, Pure d V m (J.stage n) (J.stage (n+1))) :
    PureRational J sep m := by
  refine ⟨hs,rational_sub J sep,fun n => ?_⟩
  rcases hp n with he | ⟨a,ha,⟨s⟩⟩
  · exact Or.inl he
  have ex : Function.Exact (step J n) s.q := by
    apply LinearMap.exact_iff.mpr
    rw [step,Submodule.range_inclusion]
    exact Submodule.ext fun x => s.ker x
  have hi : (rep J sep (n+1)).Intertwines (Induced.rep sep d.weights a) s.q := by
    apply (Representation.intertwines_points sep _ _ _).mpr
    intro g x
    rw [points,Induced.onPoints]
    exact (s.act g x).symm
  exact Or.inr ⟨a,s.dominant,ha,s.q,s.onto,ex,(Representation.intertwines_test _ _ _).mp hi,
    fun R _ _ => ⟨Representation.injective_test R (Submodule.inclusion_injective _),
      Representation.exact_test R ex s.onto,LinearMap.baseChange_surjective R s.onto⟩⟩

variable [CharP K 2] [Algebra.FiniteType K A]

theorem strict_pure (red : L.Reductive) (J : GoodFiltrationSub d V S)
    (hp : ∀ n, Pure d V m (J.stage n) (J.stage (n+1))) :
    ∃ I : GoodFiltrationSub d V S, PureRational I (L.separating_of_smooth red.smooth) m := by
  have hs (n : ℕ) : Link d V (J.stage n) (J.stage (n+1)) :=
    ⟨J.mono (Nat.le_succ n),J.stable _,J.factor n⟩
  obtain ⟨j,h₀,hj,hstrict,hstep,hr⟩ :=
    reindex J.stage J.mono J.le J.exhaustive (LeviCheck.finite_stage red d _ _ J.zero hs) hp
  have ht (n : ℕ) : Link d V (J.stage (j n)) (J.stage (j (n+1))) := by
    rcases hstep n with he | ⟨_,_,⟨s⟩⟩
    · exact ⟨he.le,J.stable _,Or.inl he⟩
    exact s.link
  have hex : ∀ x ∈ S, ∃ n, x ∈ J.stage (j n) := by
    intro x hx
    obtain ⟨n,hn⟩ := J.exhaustive x hx
    obtain ⟨k,hk⟩ := hr n
    exact ⟨k,hk.ge hn⟩
  let I : GoodFiltrationSub d V S :=
    ⟨J.stage ∘ j,by simp only [Function.comp_apply,h₀,J.zero],J.mono.comp hj.monotone,
      fun n => J.le (j n),hex,fun n => J.stable (j n),fun n => (ht n).2.choose_spec⟩
  exact ⟨I,rational_pure _ I hstrict hstep⟩

theorem layer_good (red : L.Reductive) (J : GoodFiltrationSub d V S) (m : ℤ) :
    ∃ Z : L.Representation (Layer d V S m), IsLayer d V S m Z ∧
      ∃ I : GoodFiltrationSub d Z ⊤, PureRational I (L.separating_of_smooth red.smooth) m := by
  have hs : Weights.Stable V.onPoints S := by
    intro g x hx
    obtain ⟨n,hn⟩ := J.exhaustive x hx
    exact J.le _ (J.stable _ g _ hn)
  obtain ⟨Z,hz,⟨u⟩⟩ := layer_exists (L.separating_of_smooth red.smooth) hs d m
  let o := d.orderSectionData red
  exact ⟨Z,hz,strict_pure red (u.filtration o.big (o.parameters.contracts o.positive) J)
    (u.steps o.big (o.parameters.contracts o.positive) J)⟩

theorem level_good (red : L.Reductive) (J : GoodFiltrationSub d V S) (m : ℤ) :
    ∃ I : GoodFiltrationSub d V (S ⊓ d.W V m), StrictStages (S ⊓ d.W V m) I.stage ∧
      RationalSub I (L.separating_of_smooth red.smooth) := by
  let o := d.orderSectionData red
  obtain ⟨I,hi,_⟩ := strict_sub red (cut o.big (o.parameters.contracts o.positive) J m)
  exact ⟨I,hi,rational_sub I _⟩


end
end PhaseTwo.HeightKernel
