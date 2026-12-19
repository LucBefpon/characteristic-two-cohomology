import CharTwo.BarStabilizerChart
import CharTwo.BarStabilizerDescent
import CharTwo.VertexOrbitRankMap

/-!
# Coordinates on a dense orbit

Translate the open tangent test to the chosen point. At full rank the
orbit differential maps onto the space of its coordinate values. In
particular the ensuing lifting result has no dimension or smoothness
hypothesis on the stabilizer.
-/

namespace CharTwo
noncomputable section
set_option autoImplicit false

variable {K A B ι : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]

namespace Stabilizer

variable {x : ι → B} {z : B →ₐ[K] K}

def testMap (x : ι → B) (W : Submodule K (Module.Dual K B)) : W →ₗ[K] (ι → K) :=
  (LinearMap.pi (fun i => Module.Dual.eval K B (x i))).comp W.subtype

theorem Determines.injective (h : Determines z x) (W : Submodule K (Module.Dual K B))
    (hw : ∀ d ∈ W, Tangent z d) : Function.Injective (testMap x W) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro d hd
  exact Subtype.ext (h K d.val (hw _ d.property) (fun i => congrFun hd i))

theorem onto_of_card {M : Type} [AddCommGroup M] [Module K M] [Fintype ι]
    (W : Submodule K M) (f : W →ₗ[K] (ι → K)) (hi : Function.Injective f)
    (hr : Fintype.card ι ≤ Module.finrank K W) : Function.Surjective f := by
  have := Module.Finite.of_injective f hi
  have he : Module.finrank K W = Module.finrank K (ι → K) := by
    apply Nat.le_antisymm (LinearMap.finrank_le_finrank_of_injective hi)
    rwa [Module.finrank_pi]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hi

theorem Determines.onto [Fintype ι] (h : Determines z x)
    (W : Submodule K (Module.Dual K B)) (hw : ∀ d ∈ W, Tangent z d)
    (hr : Fintype.card ι ≤ Module.finrank K W) : Function.Surjective (testMap x W) := by
  exact onto_of_card W (testMap x W) (h.injective W hw) hr

end Stabilizer

namespace AffineGroup.AlgebraAction

open CharTwo.Stabilizer
variable {G : AffineGroup K A} {X : G.AlgebraAction B} {y : B →ₐ[K] K} {F : G.Flag} {D : ℕ}

theorem orbit_test_onto [Fintype ι] {x : ι → B} (h : Determines y x)
    (hr : Fintype.card ι ≤ Module.finrank K (LinearMap.range (X.orbitDifferential y)))
    (c : ι → K) : ∃ v : G.lie, ∀ i, X.orbitDifferential y v (x i) = c i := by
  have hw : ∀ d ∈ LinearMap.range (X.orbitDifferential y), Tangent y d := by
    rintro d ⟨v, rfl⟩
    exact X.orbitDifferential_mul y v
  obtain ⟨⟨_, v, rfl⟩, hv⟩ := h.onto _ hw hr c
  exact ⟨v, fun i => congrFun hv i⟩

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K B] [IsDomain B]

theorem tangent_test_of_dense (dense : ∀ b, (∀ g : G.Point K, g.eval (X.orbitAt y b) = 0) → b = 0)
    (hd : ringKrullDim B = D) :
    ∃ (s : Finset B) (x : s → B), Fintype.card s ≤ D ∧ Determines y x := by
  obtain ⟨s, a, hs, ha, hdet⟩ := chart K hd
  obtain ⟨g, hg⟩ : ∃ g : G.Point K, g.eval (X.orbitAt y a) ≠ 0 := by
    by_contra! hn
    exact ha (dense a hn)
  rw [X.orbitAt_eval] at hg
  have hs' : Function.Surjective (X.act g⁻¹) := by
    intro b
    exact ⟨X.act g b, by rw [← AlgHom.comp_apply, ← X.act_mul, inv_mul_cancel, X.act_one]; rfl⟩
  exact ⟨s, X.act g⁻¹ ∘ Subtype.val, by simpa using hs,
    (hdet (y.comp (X.act g⁻¹)) hg).pull hs'⟩

theorem BorelDetects.tangent_test (h : X.BorelDetects y F) (hd : ringKrullDim B = D) :
    ∃ (s : Finset B) (x : s → B), Fintype.card s ≤ D ∧ Determines y x :=
  tangent_test_of_dense (X := X) (y := y) (fun b hb => h b (fun g _ => hb g)) hd

theorem tangent_coordinates_of_dense
    (dense : ∀ b, (∀ g : G.Point K, g.eval (X.orbitAt y b) = 0) → b = 0)
    (hd : ringKrullDim B = D)
    (hr : Module.finrank K (LinearMap.range (X.orbitDifferential y)) = D) :
    ∃ (s : Finset B) (x : s → B), Determines y x ∧
      ∀ c : s → K, ∃ v : G.lie, ∀ i, X.orbitDifferential y v (x i) = c i := by
  obtain ⟨s, x, hs, hx⟩ := tangent_test_of_dense dense hd
  exact ⟨s, x, hx, orbit_test_onto hx (hr.symm ▸ hs)⟩

omit [IsDomain B] in
theorem OrbitRow.tangent_coordinates {C : Type} [CommRing C] [Algebra K C]
    {f : C →ₐ[K] X.firstInvariants} (h : X.OrbitRow y f F D)
    (hr : Module.finrank K (LinearMap.range (X.orbitDifferential y)) = D) :
    ∃ (s : Finset B) (x : s → B), Determines y x ∧
      ∀ c : s → K, ∃ v : G.lie, ∀ i, X.orbitDifferential y v (x i) = c i := by
  let := h.domain
  exact tangent_coordinates_of_dense (fun b hb => h.detects b (fun g _ => hb g)) h.dimension hr

end AffineGroup.AlgebraAction

end

end CharTwo
