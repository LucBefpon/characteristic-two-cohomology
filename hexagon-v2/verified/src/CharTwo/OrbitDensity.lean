import CharTwo.FiberDescent
import CharTwo.OrbitImages
import CharTwo.HeightFiltration
import CharTwo.SymbolDominance

/-!
# Density on the stabilizer invariant ring

Invariance under the stabilizer on geometric points says that a
function is constant on fibers of the orbit map. Rational descent
therefore carries the Borel density test to the entire invariant ring.
This argument does not require the stabilizer scheme to be smooth.
-/
namespace CharTwo.AffineGroup
open Symbol CharTwo.Lattice
noncomputable section
set_option autoImplicit false
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  {G : AffineGroup K A} {F : G.Flag}

theorem rightInvariants_stable (J : Subgroup (G.Point K)) :
    Weights.Stable G.regularL (G.rightInvariants J).toSubmodule := by
  intro g a ha j hj
  change G.regularR j (G.regularL g a) = _
  rw [← G.commutesLR, show G.regularR j a = a from ha j hj]

theorem rightInvariants_base {Λ : Type} (W : Weights K (G.Point K) Λ)
    (J : Subgroup (G.Point K)) (t : G.Point K) (ht : t ∈ W.torus) (hj : t ∈ J) :
    t ∈ baseTorus W (G.rightInvariants J).toSubmodule := by
  refine ⟨ht,fun a ha => ?_⟩
  rw [← one_mul t⁻¹, ← G.regular_right, show G.regularR t⁻¹ a = a from ha _ (J.inv_mem hj),
    G.regular_one]

namespace AlgebraAction
variable (X : G.AlgebraAction B) (y : B →ₐ[K] K)

theorem fiber_stabilizer (g h : G.Point K) (he : g.eval.comp (X.orbitAt y) =
    h.eval.comp (X.orbitAt y)) : g⁻¹*h ∈ X.stabilizer y := by
  have he' : y.comp (X.act g⁻¹) = y.comp (X.act h⁻¹) := by
    apply AlgHom.ext
    intro b
    rw [AlgHom.comp_apply,AlgHom.comp_apply,← X.orbitAt_eval,← X.orbitAt_eval]
    exact DFunLike.congr_fun he b
  rw [mem_stabilizer, X.act_mul, ← AlgHom.comp_assoc, he', AlgHom.comp_assoc,
    ← X.act_mul, inv_mul_cancel, X.act_one]
  rfl

theorem fiber_constant {a : A} (ha : a ∈ G.rightInvariants (X.stabilizer y)) :
    Fiber.Constant (X.orbitAt y) a := by
  intro p q he
  let g : G.Point K := ⟨p⟩
  let h : G.Point K := ⟨q⟩
  have hmem := X.fiber_stabilizer y g h he
  have hr := G.regular_right a (g⁻¹*h) g
  rw [show G.regularR (g⁻¹*h) a = a from ha _ hmem, mul_inv_cancel_left] at hr
  exact hr

/-- Test just the Borel translates of y on the given affine variety. -/
def BorelOrbit (F : G.Flag) : Prop :=
  ∀ b : B, (∀ u ∈ F.U, ∀ t ∈ F.T.τ.range, G.regular (X.orbitAt y b) (u⁻¹*t⁻¹) = 0) → b = 0

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [IsDomain A]

theorem BorelOrbit.invariants {X : G.AlgebraAction B} {y : B →ₐ[K] K}
    (h : X.BorelOrbit y F) (d : F.Data) :
    BorelDense d.weights (G.rightInvariants (X.stabilizer y)).toSubmodule := by
  let S : Set (A →ₐ[K] K) := {p | ∃ u ∈ F.U, ∃ t ∈ F.T.τ.range, p = (u⁻¹*t⁻¹).eval}
  intro a ha hz
  apply Fiber.detect (X.orbitAt y) a S _ (X.fiber_constant y ha)
  · rintro _ ⟨u,hu,t,ht,rfl⟩
    exact hz u hu t ht
  · exact fun b hb => h b fun u hu t ht => hb _ ⟨u,hu,t,ht,rfl⟩

end AlgebraAction

namespace Flag.Data
variable (d : F.Data)

/-- A subgroup contains all points of the form t times its longest-element
translate. This is all that is needed to force self-duality. -/
def FixesNorm (J : Subgroup (G.Point K)) : Prop :=
  ∀ t : TorusPoints K F.rank, ∃ t', (∀ a, character (d.w₀ a) t = character a t') ∧
    F.T.τ (t*t') ∈ J

def Annihilates (t : TorusPoints K F.rank) : Prop :=
  ∀ a ∈ d.Γ, character a t = 1

theorem fixesNorm_of_annihilator (J : Subgroup (G.Point K))
    (h : ∀ t, d.Annihilates t → F.T.τ t ∈ J) : d.FixesNorm J := by
  intro t
  obtain ⟨_,_,hs⟩ := d.longest
  obtain ⟨u,_,hu⟩ := hs t
  refine ⟨u,hu,h _ fun a ha => ?_⟩
  rw [character_mul, ← hu, ← character_add, show a + d.w₀ a = 0 from ha, character_zero]

variable {d} [Infinite K]

theorem FixesNorm.selfdual {J : Subgroup (G.Point K)} (h : d.FixesNorm J) {i : F.P}
    (hi : ∀ t ∈ baseTorus d.weights (G.rightInvariants J).toSubmodule, d.weights.χ i t = 1) :
    i ∈ d.Γ := by
  change i + d.w₀ i = 0
  by_contra hn
  obtain ⟨t,ht⟩ := Lattice.separate (K := K) hn
  obtain ⟨u,hu,hj⟩ := h t
  have he := hi _ (rightInvariants_base d.weights J _ ⟨t*u,rfl⟩ hj)
  change F.T.χ i (F.T.τ _) = 1 at he
  rw [Torus.χ_apply] at he
  apply ht
  rw [character_add, hu, ← character_mul, character_zero]
  exact Units.ext he

/-- Group and orbit input to the two height estimates. -/
structure OrbitData (d : F.Data) (J : Subgroup (G.Point K)) : Prop where
  expansion : d.Expansion
  roots : Nonempty d.RootGroups
  positive : d.PositiveHeights
  dense : BorelDense d.weights (G.rightInvariants J).toSubmodule
  fixes : d.FixesNorm J

namespace OrbitData
variable {J : Subgroup (G.Point K)} (h : d.OrbitData J)
include h

theorem contracts : d.ContractsBoth := h.roots.some.contracts h.positive

theorem test {a : A} (ha : a ∈ G.rightInvariants J) (hn : a ≠ 0) {i : F.P}
    (hi : d.weights.Highest G.regularL i a) : G.ε a ≠ 0 ∧ i ∈ d.Λ := by
  have hv := h.dense.nonzero ha hn hi
  exact ⟨hv,h.fixes.selfdual (highest_trivial ha hi hv),h.roots.some.dominant_regular hi hn⟩

theorem peaks (X : G.AlgebraAction B) (f : B →ₐ[K] A) (inj : Function.Injective f)
    (inv : ∀ x, f x ∈ G.rightInvariants J)
    (act : ∀ g x, f (X.act g x) = G.regularL g (f x)) :
    d.Peaks X (G.ε.comp f) := by
  have hcon := h.contracts.rational X.rep
  refine ⟨h.expansion,hcon.1,hcon.2,fun i x hn hi => ?_⟩
  apply h.test (inv x) ((map_ne_zero_iff f inj).mpr hn)
  refine ⟨fun t ht => ?_,fun u hu => ?_⟩
  · rw [← act, ← X.act_rep, (d.weights.mem_eig _).mp hi.1 t ht,map_smul]
  · rw [← act, ← X.act_rep, hi.2 u hu]

end OrbitData
end Flag.Data
end
end CharTwo.AffineGroup
