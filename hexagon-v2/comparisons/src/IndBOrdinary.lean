import IndBFiltration

/-!
The ordinary good-filtration test over the given algebraically closed
field. Only stability and the actual quotient isomorphisms at K-points
are inputs. The result recovers finite stages, coactions and exact
compatible comparisons on every test ring, with unchanged subspaces.
-/
noncomputable section
namespace IndB.Borel
open CharTwo CharTwo.AffineGroup CharTwo.ExtensionA204.OrbitAndOrdinary LeviCheck
set_option autoImplicit false
set_option maxHeartbeats 950000

variable {K A M N : Type} [Field K] [IsAlgClosed K] [CharP K 2]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {G : AffineGroup K A} {F : G.Flag} (d : F.Data) (red : G.Reductive)
  (V : G.Representation M) (W : Submodule K M) (s : ℕ → Submodule K M)
local notation "sep" => G.separating_of_smooth red.smooth

/-- A finite sequence is padded at its last term. At every genuine step
the sole comparison datum is the equivariant K-linear isomorphism. -/
structure Ordinary : Prop where
  zero : s 0 = ⊥
  mono : Monotone s
  union_eq : ∀ x, x ∈ W ↔ ∃ n, x ∈ s n
  stable : ∀ n (g : G.Point K), ∀ x ∈ s n, V.onPoints g x ∈ s n
  step : ∀ n, s n ≠ W → s n < s (n+1) ∧
    ∃ a : F.P, d.Dominant a ∧
      ∃ e : (s (n+1) ⧸ (Submodule.inclusion (mono (Nat.le_succ n))).range) ≃ₗ[K]
        Sections d red a K, ∀ (g : G.Point K) (x : s (n+1)),
        e (Submodule.Quotient.mk ⟨V.onPoints g x.val, stable (n+1) g x.val x.property⟩) =
          H0.translate g (e (Submodule.Quotient.mk x))

variable {d red V W s}

theorem Series.ordinary (H : Series d red V W) : Ordinary d red V W H.stage where
  zero := H.zero
  mono := H.mono
  union_eq x := ⟨H.exhaust x,by rintro ⟨n,hn⟩; exact H.le n hn⟩
  stable := H.stable
  step n hn := by
    obtain ⟨a,ha,⟨e⟩⟩ := H.factor n hn
    refine ⟨(H.strict n).2.resolve_left hn,a,ha,e.iso,?_⟩
    intro g x
    have h : (⟨V.onPoints g x.val,H.stable (n+1) g x.val x.property⟩ : H.stage (n+1)) =
        (H.rep (n+1)).onPoints g x := Subtype.ext (H.points _ g x)
    rw [h]
    exact e.action g x

def Ordinary.release (h : Ordinary d red V W s) : GoodFiltrationSub d V W where
  stage := s
  zero := h.zero
  mono := h.mono
  le n x hx := (h.union_eq x).mpr ⟨n,hx⟩
  exhaustive x := (h.union_eq x).mp
  stable := h.stable
  factor n := by
    by_cases hn : s n = W
    · refine Or.inl (le_antisymm (h.mono (Nat.le_succ n)) ?_)
      intro x hx
      rw [hn]
      exact (h.union_eq x).mpr ⟨_,hx⟩
    obtain ⟨_,a,ha,e,he⟩ := h.step n hn
    let j := Submodule.inclusion (h.mono (Nat.le_succ n))
    let p := (ground d red a).symm.toLinearMap.comp (e.toLinearMap.comp j.range.mkQ)
    refine Or.inr ⟨a,ha,p,(ground d red a).symm.surjective.comp
      (e.surjective.comp j.range.mkQ_surjective),?_,?_⟩
    · intro x
      change (ground d red a).symm (e (j.range.mkQ x)) = 0 ↔ _
      rw [(ground d red a).symm.map_eq_zero_iff,e.map_eq_zero_iff]
      change Submodule.Quotient.mk x = (0 : _ ⧸ j.range) ↔ _
      rw [Submodule.Quotient.mk_eq_zero]
      unfold j
      rw [Submodule.range_inclusion]
      rfl
    intro g x
    apply (ground d red a).injective
    have hc : inducedAct d.weights a g (p x) = (d.costandard red a).onPoints g (p x) := by
      rw [Flag.Data.costandard,Induced.onPoints]
    rw [hc]
    change ground d red a ((ground d red a).symm (e (Submodule.Quotient.mk ⟨V.onPoints g x.val,h.stable (n+1) g x.val x.property⟩))) =
      ground d red a ((d.costandard red a).onPoints g
        ((ground d red a).symm (e (Submodule.Quotient.mk x))))
    rw [ground_action,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,he]
    rfl

theorem Ordinary.strict (h : Ordinary d red V W s) : StrictStages W s := by
  let J := h.release
  have hf := finite_stage red d (fun g => V.onPoints g) J.stage J.zero
    (fun n => ⟨J.mono (Nat.le_succ _),J.stable _,J.factor n⟩)
  intro n
  exact ⟨hf n,or_iff_not_imp_left.mpr fun hn => (h.step n hn).1⟩

def Ordinary.series (h : Ordinary d red V W s) : Series d red V W :=
  Series.ofSub red h.release h.strict (rational_sub h.release sep)

theorem ordinary_iff : Ordinary d red V W s ↔ ∃ H : Series d red V W, H.stage = s := by
  constructor
  · exact fun h => ⟨h.series,rfl⟩
  rintro ⟨H,rfl⟩
  exact H.ordinary

theorem ordinary_submodule (d : F.Data) (red : G.Reductive) (V : G.Representation M)
    (W : Submodule K M) : Nonempty (GoodFiltrationSub d V W) ↔
      ∃ s, Ordinary d red V W s := by
  rw [submodule_iff d red V W]
  exact ⟨fun ⟨H⟩ => ⟨H.stage,H.ordinary⟩,fun ⟨_,h⟩ => ⟨h.series⟩⟩

theorem ordinary_algebra {B : Type} [CommRing B] [Algebra K B]
    (d : F.Data) (red : G.Reductive) (X : G.AlgebraAction B) :
    Nonempty (d.GoodFiltration X) ↔ ∃ s, Ordinary d red X.rep ⊤ s := by
  rw [algebra_iff d red X]
  exact ⟨fun ⟨H⟩ => ⟨H.stage,H.ordinary⟩,fun ⟨_,h⟩ => ⟨h.series⟩⟩

#print axioms ordinary_iff
#print axioms ordinary_submodule
#print axioms ordinary_algebra
end IndB.Borel
