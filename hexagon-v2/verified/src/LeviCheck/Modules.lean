import LeviCheck.AllFlags
import LeviCheck.Rational
import CharTwo.VertexMatrixRestriction

/-!
# Levi restriction for good filtrations of rational representations

The module can be a specified subspace of an arbitrary rational
representation. Keeping the upper bound on the subspace at every step
ensures that splicing finite chains does not enlarge the union.
-/
namespace LeviCheck
open CharTwo CharTwo.AffineGroup CharTwo.AstraSprint.Levi
open CharTwo.ExtensionA204.OrbitAndOrdinary
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

variable {K A B M : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [AddCommGroup M] [Module K M]
  {L : AffineGroup K A} {G : AffineGroup K B} {FL : L.Flag} {FG : G.Flag}
  {S : Submodule K M}

/-- Evaluation of the pullback comodule at a rational point. -/
theorem restrict_points (V : G.Representation M) (ι : L.Hom G) (g : L.Point K) (x : M) :
    (V.pullAlong ι).onPoints g x = V.onPoints (ι.point g) x :=
  V.pull_slice ι (L.pointDual g) x

/-- Retain the subspace bound while preparing a chain for splicing. -/
theorem bounded_chain {R : Submodule K M → Submodule K M → Prop} {U W : Submodule K M}
    (mono : ∀ {P Q}, R P Q → P ≤ Q) (c : Chain R U W) (hw : W ≤ S) :
    Chain (fun P Q => R P Q ∧ Q ≤ S) U W := by
  obtain ⟨n,f,h₀,hn,h⟩ := c
  have inc (i j : ℕ) (hij : i ≤ j) (hj : j ≤ n) : f i ≤ f j := by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact le_trans (ih (by omega)) (mono (h j hj))
  refine ⟨n,f,h₀,hn,fun i hi => ⟨h i hi,le_trans (inc _ _ hi le_rfl) ?_⟩⟩
  exact hn.symm ▸ hw

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B]

/-- Restriction theorem for every finite or countably filtered rational
module. There is no boundedness, finite multiplicity, or algebra hypothesis
on the representation. Take S = ⊤ for a filtration of the whole module. -/
theorem levi_refine_module (redL : L.Reductive) (redG : G.Reductive)
    (ι : L.Hom G) (hι : IsLevi ι) (dG : FG.Data) (dL : FL.Data)
    (V : G.Representation M) (J : GoodFiltrationSub dG V S) :
    ∃ J' : GoodFiltrationSub dL (V.pullAlong ι) S,
      RationalSub J' (L.separating_of_smooth redL.smooth) ∧ StrictStages S J'.stage ∧
      ∀ n, ∃ m, J'.stage m = J.stage n := by
  let R := Refine.Step dL (fun g => (V.pullAlong ι).onPoints g)
  have c (n : ℕ) : Chain (fun P Q => R P Q ∧ Q ≤ S) (J.stage n) (J.stage (n+1)) := by
    apply bounded_chain (R := R) (fun h => h.1) _ (J.le _)
    exact Refine.restrict_step (G.separating_of_smooth redG.smooth) ι dG dL
      (fun g => V.onPoints g) (fun g => (V.pullAlong ι).onPoints g) (restrict_points V ι)
      (fun i _ => levi_induced_chain redL redG ι hι dG dL i)
      ⟨J.mono (Nat.le_succ n),J.stable _,J.factor n⟩
  have stay (n : ℕ) : R (J.stage n) (J.stage n) ∧ J.stage n ≤ S := by
    refine ⟨⟨le_rfl,fun g x hx => ?_,Or.inl rfl⟩,J.le n⟩
    change (V.pullAlong ι).onPoints g x ∈ J.stage n
    rw [restrict_points]
    exact J.stable n _ _ hx
  obtain ⟨f,h₀,hf,hr⟩ := Chain.join J.stage c stay
  have hf' (n : ℕ) : R (f n) (f n) ∧ f n ≤ S := by
    cases n with
    | zero => rw [h₀]; exact stay 0
    | succ i => exact ⟨⟨le_rfl,(hf i).1.2.choose,Or.inl rfl⟩,(hf i).2⟩
  have ex : ∀ x ∈ S, ∃ n, x ∈ f n := by
    intro x hx
    obtain ⟨n,hn⟩ := J.exhaustive x hx
    obtain ⟨m,hm⟩ := hr n
    exact ⟨m,hm ▸ hn⟩
  let I : GoodFiltrationSub dL (V.pullAlong ι) S :=
    ⟨f,h₀.trans J.zero,monotone_nat_of_le_succ (fun n => (hf n).1.1),
      fun n => (hf' n).2,ex,fun n => (hf' n).1.2.choose,fun n => (hf n).1.2.choose_spec⟩
  obtain ⟨J',hs,hI⟩ := strict_sub redL I
  refine ⟨J',rational_sub _ _,hs,fun n => ?_⟩
  obtain ⟨k,hk⟩ := hr n
  obtain ⟨m,hm⟩ := hI k
  exact ⟨m,hm.trans hk⟩

end
end LeviCheck
