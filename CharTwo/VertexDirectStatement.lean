import CharTwo.VertexDirectOrdinaryAction
import CharTwo.VertexDirectZero
import CharTwo.VertexDirectRational

/-!
# Local cohomology via ordinary Ext in each internal degree

The entire statement is derived from a Noetherian ring with an internal
grading and an action preserving it. The universal property admits target
spaces in arbitrary universes. The dual identification itself holds
without Noetherianity.
-/
namespace CharTwo.Canonical.Direct
noncomputable section
set_option autoImplicit false
universe v
variable {K R A : Type} [Field K] [CommRing R] [Algebra K R] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {U : IndexedAlgebra K R ℤ} {X : G.AlgebraAction R}
    (L : Internal U) (h : Graded U X)

theorem degreeRepresent {n : ℕ} {j : ℤ} (x : LocalCohomology U n j) :
    ∃ m, ∃ z : Degree U m n j, degreeInclusion L m n j z = x := by
  obtain ⟨m,y,rfl⟩ := represent x
  exact ⟨m,ordinaryEquiv L m n j y,degreeInclusion_apply L y⟩

theorem degreeEventual {m k n : ℕ} {j : ℤ} (x : Degree U m n j) (y : Degree U k n j) :
    degreeInclusion L m n j x = degreeInclusion L k n j y ↔
      ∃ l, ∃ b : m ≤ l, ∃ e : k ≤ l, degreeMap U b n j x = degreeMap U e n j y := by
  obtain ⟨u,rfl⟩ := (ordinaryEquiv L m n j).surjective x
  obtain ⟨v,rfl⟩ := (ordinaryEquiv L k n j).surjective y
  rw [degreeInclusion_apply,degreeInclusion_apply,eventual_eq]
  simp only [ordinaryEquiv_transition,EmbeddingLike.apply_eq_iff_eq]

structure Computation (L : Internal U) (h : Graded U X) : Prop where
  exact : ∀ n, (differential K R n).range = (differential K R (n+1)).ker
  augmented : Function.Injective (differential K R 0)
  injectives : ∀ n, Bar.IsInjectiveModule R (I K R (n+1))
  graded_source : ∀ m, Nonempty (Internal (grading U m))
  independent : ∀ m n, iSupIndep (fun j => (forget U m n j).range)
  exhaustive : ∀ m n, (⨆ j, (forget U m n j).range) = ⊤
  zero : ∀ m j, B U m 0 j = ⊥
  pullback : ∀ {m k n} (b : m ≤ k) (z : AllZ U m n),
    allTransition U b n (allClass U m n z) = allClass U k n (allPull U b n z)
  evaluation : ∀ {m n j} (z : Z U m n j),
    degreeInclusion L m n j (ordinaryEquiv L m n j (ofCycle U m n j z)) =
      cls U n j (evaluate U m n j z)
  compatible : ∀ {m k n j} (b : m ≤ k) (x : Degree U m n j),
    degreeInclusion L k n j (degreeMap U b n j x) = degreeInclusion L m n j x
  represent : ∀ {n j} (x : LocalCohomology U n j),
    ∃ m, ∃ z : Degree U m n j, degreeInclusion L m n j z = x
  eventual : ∀ {m k n j} (x : Degree U m n j) (y : Degree U k n j),
    degreeInclusion L m n j x = degreeInclusion L k n j y ↔
      ∃ l, ∃ b : m ≤ l, ∃ e : k ≤ l, degreeMap U b n j x = degreeMap U e n j y
  universal : ∀ (n : ℕ) (j : ℤ) {W : Type v} [AddCommGroup W] [Module K W]
    (f : ∀ m, Degree U m n j →ₗ[K] W),
    (∀ {m k} (b : m ≤ k) x, f k (degreeMap U b n j x) = f m x) →
    ∃! g : LocalCohomology U n j →ₗ[K] W, ∀ m, g.comp (degreeInclusion L m n j) = f m
  multiplication : ∀ {i j m n} (a : U.space i) (x : Degree U m n j),
    degreeInclusion L m n (i+j) ⟨a.val • x.val,degree_smul a.property x.property⟩ =
      localMul n a rfl (degreeInclusion L m n j x)
  equivariant : ∀ g {j m n} (x : Degree U m n j),
    degreeInclusion L m n j ⟨allAct h m n g x.val,degree_act h g x.property⟩ =
      h.localAction g n j (degreeInclusion L m n j x)

theorem computation [CharP K 2] [IsNoetherianRing R] : Computation L h where
  exact := Canonical.exact K R
  augmented := start_injective K R
  injectives := injective K R
  graded_source m := ⟨internal L m⟩
  independent := independent L
  exhaustive := exhaustive L
  zero := B_zero U
  pullback := allTransition_allClass
  evaluation := degreeInclusion_evaluate L
  compatible := degreeCompatible L
  represent := degreeRepresent L
  eventual := degreeEventual L
  universal := degreeColimit L
  multiplication := degreeInclusion_mul L
  equivariant g := degreeInclusion_act h g L

end
end CharTwo.Canonical.Direct
