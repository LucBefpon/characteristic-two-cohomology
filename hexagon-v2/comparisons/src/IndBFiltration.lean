import IndBFactors
import LeviCheck.Rational
import LeviCheck.Strict
import PhaseTwo.RepDStrict

/-!
A good filtration expressed using the geometric factors. It is defined
on an actual rational representation and a specified submodule, with a
finite sequence padded only after exhaustion, or a countable strict one.
The comparison in each direction preserves the stages of a strict tower.
-/
noncomputable section
namespace IndB.Borel
open CharTwo CharTwo.AffineGroup CharTwo.ExtensionA204.OrbitAndOrdinary
open LeviCheck
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 950000

variable {K A B M R : Type} [Field K] [IsAlgClosed K] [CharP K 2]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  [CommRing B] [Algebra K B] [AddCommGroup M] [Module K M]
  [CommRing R] [Algebra K R]
  {G : AffineGroup K A} {F : G.Flag} (d : F.Data) (red : G.Reductive)
  (V : G.Representation M) (W : Submodule K M)
local notation "sep" => G.separating_of_smooth red.smooth

/-- No reference to a release good filtration or to a map to an induced
module occurs in these fields. -/
structure Series where
  stage : ℕ → Submodule K M
  zero : stage 0 = ⊥
  mono : Monotone stage
  le : ∀ n, stage n ≤ W
  exhaust : ∀ x ∈ W, ∃ n, x ∈ stage n
  strict : StrictStages W stage
  rep : ∀ n, G.Representation (stage n)
  ambient : ∀ n, (rep n).Intertwines V (stage n).subtype
  factor : ∀ n, stage n ≠ W → ∃ a : F.P, d.Dominant a ∧
    Nonempty (Factor d red a (Submodule.inclusion (mono (Nat.le_succ n))) (rep (n+1)))

namespace Series
variable {d V W} {X : G.AlgebraAction B}

/-- Apply the geometric comparison to the given kernel stages verbatim. -/
def ofSub (J : GoodFiltrationSub d V W) (h : StrictStages W J.stage)
    (hJ : RationalSub J sep) : Series d red V W where
  stage := J.stage
  zero := J.zero
  mono := J.mono
  le := J.le
  exhaust := J.exhaustive
  strict := h
  rep := SubStages.rep J sep
  ambient := hJ.ambient
  factor n hn := by
    have hlt := (h n).2.resolve_left hn
    obtain ⟨a,ha,p,hp,he,hi,_⟩ := (hJ.factor n).resolve_left hlt.ne
    exact ⟨a,ha,⟨toFactor _ d red a _ p he hp hi⟩⟩

/-- The same stage-by-stage construction for either algebra of Theorem B. -/
def ofAlgebra (J : d.GoodFiltration X) (h : PhaseTwo.Rep.StrictToEnd J)
    (hJ : J.Rational sep) : Series d red X.rep ⊤ where
  stage := J.stage
  zero := J.zero
  mono := J.mono
  le _ := le_top
  exhaust x _ := J.exhaustive x
  strict n := ⟨finite_stage red d (fun g => X.act g) J.stage J.zero
    (fun k => ⟨J.mono (Nat.le_succ _),J.stable _,J.factor k⟩) n,h n⟩
  rep := J.rep sep
  ambient := hJ.ambient
  factor n hn := by
    have hlt := (h n).resolve_left hn
    obtain ⟨a,ha,p,hp,he,hi,_⟩ := (hJ.factor n).resolve_left hlt.ne
    exact ⟨a,ha,⟨toFactor _ d red a _ p he hp hi⟩⟩

variable {red} (H : Series d red V W)

theorem points (n : ℕ) (g : G.Point K) (x : H.stage n) :
    V.onPoints g x.val = ((H.rep n).onPoints g x).val :=
  (Representation.intertwines_points sep _ _ _).mp (H.ambient n) g x

theorem stable (n : ℕ) (g : G.Point K) (x : M) (hx : x ∈ H.stage n) :
    V.onPoints g x ∈ H.stage n := by
  rw [H.points n g ⟨x,hx⟩]
  exact Subtype.property _

def toSub : GoodFiltrationSub d V W where
  stage := H.stage
  zero := H.zero
  mono := H.mono
  le := H.le
  exhaustive := H.exhaust
  stable := H.stable
  factor n := by
    by_cases h : H.stage n = W
    · exact Or.inl (le_antisymm (H.mono (Nat.le_succ n)) (h.symm ▸ H.le (n+1)))
    obtain ⟨a,ha,he⟩ := H.factor n h
    obtain ⟨p,hp,hk,hi⟩ := (factor_iff _ d red a _).mp he
    refine Or.inr ⟨a,ha,p,hp,?_,?_⟩
    · intro x
      have hc := LinearMap.exact_iff.mp hk
      rw [Submodule.range_inclusion] at hc
      exact (LinearMap.mem_ker.symm.trans (Iff.of_eq (congrArg (x ∈ ·) hc)))
    intro g x
    have hg := (Representation.intertwines_points sep _ _ _).mp hi g x
    rw [CharTwo.AffineGroup.Flag.Data.costandard,Induced.onPoints] at hg
    exact (congrArg p (Subtype.ext (H.points (n+1) g x))).trans hg.symm

/-- The geometric and release towers have exactly the same submodules. -/
theorem toSub_stage : H.toSub.stage = H.stage := rfl

def toAlgebra (J : Series d red X.rep ⊤) : d.GoodFiltration X where
  stage := J.stage
  zero := J.zero
  mono := J.mono
  exhaustive x := J.exhaust x trivial
  stable n g x hx := (X.act_rep g x) ▸ J.stable n g x hx
  factor n := by
    rcases J.toSub.factor n with h | ⟨a,ha,p,hp,hk,he⟩
    · exact Or.inl h
    refine Or.inr ⟨a,ha,p,hp,hk,fun g x => ?_⟩
    exact (congrArg p (Subtype.ext (X.act_rep g x.val).symm)).trans (he g x)

def stageOver (R : Type) [CommRing R] [Algebra K R] (n : ℕ) :
    Submodule R (R ⊗[K] M) := ((H.stage n).subtype.baseChange R).range

theorem stable_over (n : ℕ) (g : G.Point R) (x : R ⊗[K] M) (hx : x ∈ H.stageOver R n) :
    V.onTest R g x ∈ H.stageOver R n :=
  SubStages.over_stable H.toSub sep R n g x hx

theorem union_over (x : R ⊗[K] M) :
    (∃ n, x ∈ H.stageOver R n) ↔ x ∈ (W.subtype.baseChange R).range :=
  SubStages.over_union H.toSub R x

end Series

/-- Both directions, without any choice of a preferred filtration. -/
theorem submodule_iff :
    Nonempty (GoodFiltrationSub d V W) ↔ Nonempty (Series d red V W) := by
  constructor
  · rintro ⟨J⟩
    obtain ⟨I,hI,_⟩ := strict_sub red J
    exact ⟨Series.ofSub red I hI (rational_sub I sep)⟩
  rintro ⟨H⟩
  exact ⟨H.toSub⟩

theorem algebra_iff (X : G.AlgebraAction B) :
    Nonempty (d.GoodFiltration X) ↔ Nonempty (Series d red X.rep ⊤) := by
  constructor
  · intro h
    obtain ⟨J,hs,hJ⟩ := (PhaseTwo.Rep.strict_good_iff sep).mp h
    exact ⟨Series.ofAlgebra red J hs hJ⟩
  rintro ⟨H⟩
  exact ⟨H.toAlgebra⟩

#print axioms Series.ofSub
#print axioms Series.ofAlgebra
#print axioms Series.stable_over
#print axioms Series.union_over
#print axioms submodule_iff
#print axioms algebra_iff

end IndB.Borel
