import EveCartierResult
import EveCartierCoefficient

/-!
# Exact, unsquared comparison in FromFrob

coordinateCartier is the squarefree coefficient operator defined without
any choice of a splitting. At dx = a ω the Cartier coefficient relative
to ω is a times its coefficient relative to dx. Dividing that map by
its value at one recovers exactly the source morphism of JointEightDense.
-/
noncomputable section
namespace EveCartier
open TopologicalSpace Char2Atlas QuotAtlas TargetBridge FrobBridge FrobBridge.Space
open CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen CharTwo.AffineGroup.Flag
open PhaseTwo.ManuscriptVolume JointEight
open PhaseTwo.ManuscriptPicard (canonical)
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 190000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {B : G.Flag} {d : B.Data}
    (E : Type) [Field E] [CharP E 2] [Algebra K E] [Algebra (Untwist K G.T) E]
    [IsScalarTower K (Untwist K G.T) E] [IsFractionRing (Untwist K G.T) E]

omit [Algebra K E] [IsScalarTower K (Untwist K G.T) E] in
theorem dense_rank (red : G.Reductive) (d : B.Data) :
    Module.finrank (squares E) E = 2 ^ d.D := by
  let : IsDomain (Untwist K G.T) := ((CharTwo.theoremA K).at_group G red).tate_ring.domain
  let := tate_char red
  let := PhaseTwo.Trace.finite_untwist_tate red (d.orderSectionData red).parameters
  rw [square_rank,Degree.frobenius_rank K E (dimension red d)]

/-- Unnormalized Cartier on every section. Its constant b is independent
of coordinates and of the open, and is its value at one. -/
theorem cartier_value (red : G.Reductive) (q : d.RootGroups) (hn : q.n^2 = 1)
    (ω : canonical K (Fin d.D) (Untwist K G.T))
    (hω : Function.Bijective (fun a : Untwist K G.T => a • ω)) :
    let ι := algebraMap (Untwist K G.T) E
    let w := ι (multiplier red q)
    let U := zariski (charts (tateRoot red hn))
    let ψ := marked (denseSource red q hn)
    ∃ b : K, b ≠ 0 ∧ ∀ (x : Fin d.D → Untwist K G.T) a, dx K x = a • ω → a ≠ 0 →
      (∃ δ : Fin d.D → E →ₗ[squares E] E, Dual (ι ∘ x) δ) ∧
      ∀ (δ : Fin d.D → E →ₗ[squares E] E) (hδ : Dual (ι ∘ x) δ),
        let L := coordinateCartier (dense_rank E red d) hδ
        ι a * L (w / ι a) = algebraMap K E b ∧
        ∀ (W : Opens U) (s : (openSpec K U).obj W) (r : W),
          ι a * L (w * value K E W s r / ι a) =
            algebraMap K E b * value K E W (sectionsOf ψ W s) r := by
  intro ι w U ψ
  obtain ⟨b,hb,h⟩ := cartier_dense E red q hn ω hω
  refine ⟨b,hb,fun x a hx ha => ?_⟩
  obtain ⟨he,hh⟩ := h x a hx ha
  refine ⟨he,fun δ hδ => ?_⟩
  obtain ⟨h₁,hs⟩ := hh δ hδ
  have ha₀ : ι a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (Untwist K G.T) E)).mpr ha
  have cancel (z y : E) (e : top δ z = (y / ι a)^2) :
      ι a * coordinateCartier (dense_rank E red d) hδ z = y := by
    have ht : coordinateCartier (dense_rank E red d) hδ z = y / ι a :=
      frobenius_inj E 2 ((coordinate_square _ _ _).trans e)
    rw [ht,mul_div_cancel₀ _ ha₀]
  exact ⟨cancel _ _ h₁,fun W s r => cancel _ _ (hs W s r)⟩

/-- A criterion for equality of actual sheaf morphisms, using only
the literal product and the normalized Cartier formula on local sections. -/
theorem cartier_iff (red : G.Reductive) (q : d.RootGroups) (hn : q.n^2 = 1)
    (i : d.Λ) (hi : i.val + i.val = d.rootSum)
    (ω : canonical K (Fin d.D) (Untwist K G.T))
    (hω : Function.Bijective (fun a : Untwist K G.T => a • ω))
    (x : Fin d.D → Untwist K G.T) (a : Untwist K G.T) (hx : dx K x = a • ω) (ha : a ≠ 0) :
    let ι := algebraMap (Untwist K G.T) E
    let w := ι (product red q i)
    let U := zariski (charts (tateRoot red hn))
    (∃ δ : Fin d.D → E →ₗ[squares E] E, Dual (ι ∘ x) δ) ∧
    ∀ (δ : Fin d.D → E →ₗ[squares E] E) (hδ : Dual (ι ∘ x) δ),
      let L := coordinateCartier (dense_rank E red d) hδ
      L (w/ι a) ≠ 0 ∧ ∀ φ : (absoluteSpace (openSpec K U)).FromFrob,
        (∀ (W : Opens U) (s : (openSpec K U).obj W) (r : W),
          L (w * value K E W s r / ι a) / L (w/ι a) =
            value K E W (sectionsOf φ W s) r) ↔ φ = marked (coordinatedSource red q hn) := by
  intro ι w U
  obtain ⟨he,h⟩ := cartier_product E red q hn i hi ω hω x a hx ha
  refine ⟨he,fun δ hδ => ?_⟩
  intro L
  obtain ⟨h₁,hs⟩ := h δ hδ
  have hL (z : E) : (L z)^2 = top δ z := coordinate_square _ _ _
  have formula (W : Opens U) (s : (openSpec K U).obj W) (r : W) :
      L (w * value K E W s r / ι a) / L (w/ι a) =
        value K E W (sectionsOf (marked (coordinatedSource red q hn)) W s) r := by
    apply frobenius_inj E 2
    rw [frobenius_def,frobenius_def,div_pow,hL,hL]
    exact hs W s r
  refine ⟨fun hz => h₁ (by rw [← hL,hz,zero_pow (by decide : 2 ≠ 0)]),fun φ => ?_⟩
  constructor
  · intro hφ
    apply Modules.ext
    intro W s
    change Opens U at W
    change (openSpec K U).obj W at s
    apply (openCompare K E (U := charts (tateRoot red hn)) W).injective
    apply sec_ext
    exact fun r => (hφ W s r).symm.trans (formula W s r)
  rintro rfl
  exact formula

#print axioms dense_rank
#print axioms cartier_value
#print axioms cartier_iff
end EveCartier
end
