import CharTwo.BarStabilizerMotion

/-!
# Full orbit rank implies smoothness of the scheme stabilizer

Start with an arbitrary lift to the ambient smooth group. Correct its
defect on the base point by an infinitesimal group element. This gives
a lift to the scheme stabilizer itself. The proof uses all square-zero
surjections of test algebras in the definition of smoothness.
-/

namespace CharTwo
noncomputable section
set_option autoImplicit false

namespace AffineGroup

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] {G : AffineGroup K A}

theorem SubgroupEquations.smooth_of_lifts (U : G.SubgroupEquations)
    (hl : ∀ {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
      (p : R →ₐ[K] S), Function.Surjective p →
      (∀ a b, p a = 0 → p b = 0 → a * b = 0) →
      ∀ z ∈ U.points S, ∃ w ∈ U.points R, Point.extend p w = z) :
    U.scheme.Smooth := by
  intro R S _ _ _ _ p hp hs f
  let z : U.scheme.Point S := ⟨f⟩
  have hz : U.incl.point z ∈ U.points S := by
    rw [← U.range]
    exact ⟨z, rfl⟩
  obtain ⟨w, hw, he⟩ := hl p hp hs _ hz
  rw [← U.range] at hw
  obtain ⟨u, rfl⟩ := hw
  refine ⟨u.eval, ?_⟩
  apply AlgHom.ext
  intro b
  obtain ⟨a, rfl⟩ := U.immersion b
  exact congrArg (fun g : G.Point S => g.eval a) he

namespace AlgebraAction

open CharTwo.Stabilizer
variable {X : G.AlgebraAction B} {y : B →ₐ[K] K} {D : ℕ}

/-- A general infinitesimal orbit criterion for smoothness of the
scheme-theoretic stabilizer. -/
theorem smooth_of_motion (s : G.Smooth)
    (motion : ∀ {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
      (p : R →ₐ[K] S), (∀ a b, p a = 0 → p b = 0 → a * b = 0) →
      ∀ u : B →ₐ[K] R, p.comp u = constant S y →
      ∃ w : G.Point R, Point.extend p w = 1 ∧ X.point (constant R y) w = u) :
    (X.schemeStabilizer y).scheme.Smooth := by
  apply SubgroupEquations.smooth_of_lifts
  intro R S _ _ _ _ p hp hs z hz
  obtain ⟨q, hq⟩ := s p hp hs z.eval
  let g : G.Point R := ⟨q⟩
  have hg : Point.extend p g = z := Point.ext hq
  have hu : p.comp (X.point (constant R y) g⁻¹) = constant S y := by
    rw [X.point_extend, constant_comp, map_inv, hg]
    exact hz
  obtain ⟨w, hw, he⟩ := motion p hs _ hu
  refine ⟨w * g, ?_, by rw [map_mul, hw, one_mul, hg]⟩
  rw [← Subgroup.inv_mem_iff]
  change X.point (constant R y) (w * g)⁻¹⁻¹ = constant R y
  rw [inv_inv, X.point_mul, he, ← X.point_mul, inv_mul_cancel, X.point_one]

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K B]

/-- Full rank on an arbitrary dense orbit of an affine variety. -/
theorem smooth_of_full_rank [IsDomain B] (s : G.Smooth)
    (dense : ∀ b, (∀ g : G.Point K, g.eval (X.orbitAt y b) = 0) → b = 0)
    (hd : ringKrullDim B = D)
    (hr : Module.finrank K (LinearMap.range (X.orbitDifferential y)) = D) :
    (X.schemeStabilizer y).scheme.Smooth := by
  apply smooth_of_motion s
  intro R S _ _ _ _ p hs u hu
  exact motion_of_full_rank dense hd hr hs hu

theorem BorelDetects.smooth_of_full_rank [IsDomain B] {F : G.Flag}
    (h : X.BorelDetects y F) (s : G.Smooth) (hd : ringKrullDim B = D)
    (hr : Module.finrank K (LinearMap.range (X.orbitDifferential y)) = D) :
    (X.schemeStabilizer y).scheme.Smooth :=
  AlgebraAction.smooth_of_full_rank s (fun b hb => h b (fun g _ => hb g)) hd hr

/-- The full-rank direction specialized to the two rows of the manuscript. -/
theorem OrbitRow.smooth_of_full_rank {f : C →ₐ[K] X.firstInvariants} {F : G.Flag}
    (h : X.OrbitRow y f F D) (s : G.Smooth)
    (hr : Module.finrank K (LinearMap.range (X.orbitDifferential y)) = D) :
    (X.schemeStabilizer y).scheme.Smooth := by
  let : IsDomain B := h.domain
  intro R S _ _ _ _ p
  exact BorelDetects.smooth_of_full_rank (X := X) (y := y) (F := F) h.detects s h.dimension hr p

end AlgebraAction
end AffineGroup

end

end CharTwo
