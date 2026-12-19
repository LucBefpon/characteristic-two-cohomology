import CharTwo.BarStabilizerDifferential
import CharTwo.BarStabilizerLift

/-!
# Infinitesimal motion along the group orbit

A tuple of Lie vectors with coefficients in a square-zero ideal gives
an actual test point of the acting group. At full rank this action
reaches every lift of the given field point.
-/

namespace CharTwo
noncomputable section
set_option autoImplicit false

namespace AffineGroup.AlgebraAction

open CharTwo.Stabilizer
variable {K A B R S ι : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] {G : AffineGroup K A}
    (X : G.AlgebraAction B) (y : B →ₐ[K] K) {p : R →ₐ[K] S}

theorem point_constant (w : G.Point R) (b : B) :
    X.point (constant R y) w b = w.eval (G.σ (X.orbitAt y b)) := by
  have h := X.orbitAt_comp y w⁻¹
  rw [inv_inv] at h
  exact DFunLike.congr_fun h.symm b

theorem counit_orbit (b : B) : G.ε (G.σ (X.orbitAt y b)) = y b := by
  have h := X.point_constant y (1 : G.Point K) b
  rw [X.point_one] at h
  exact h.symm

theorem infinitesimal_motion [Fintype ι]
    (hs : ∀ a b, p a = 0 → p b = 0 → a * b = 0) (v : ι → G.lie)
    (c : ι → R) (hc : ∀ i, p (c i) = 0) :
    ∃ w : G.Point R, Point.extend p w = 1 ∧
      ∀ b, X.point (constant R y) w b =
        constant R y b + ∑ i, X.orbitDifferential y (v i) b • c i := by
  let u : ι → A →ₗ[K] K := fun i => (v i).val.lin
  have hu : ∀ i, Tangent G.ε (u i) := fun i => (v i).property
  have ht := tangent_combine hu c
  have hp := combine_zero u hc
  refine ⟨⟨perturb ht p hs hp⟩, Point.ext (perturb_comp ht hs hp), ?_⟩
  intro b
  rw [X.point_constant]
  change perturb ht p hs hp (G.σ (X.orbitAt y b)) = _
  rw [perturb_apply, constant_apply, X.counit_orbit, constant_apply, combine_apply]
  simp only [X.orbitDifferential_inverse, u]

variable {X y}

theorem motion_of_coordinates [Fintype ι] {x : ι → B} (hx : Determines y x)
    (onto : ∀ c : ι → K, ∃ v : G.lie, ∀ i, X.orbitDifferential y v (x i) = c i)
    (hs : ∀ a b, p a = 0 → p b = 0 → a * b = 0)
    {u : B →ₐ[K] R} (hu : p.comp u = constant S y) :
    ∃ w : G.Point R, Point.extend p w = 1 ∧ X.point (constant R y) w = u := by
  classical
  choose v hv using fun i : ι => onto (fun j => if j = i then 1 else 0)
  let c : ι → R := fun i => deviation y u (x i)
  obtain ⟨w, hw, he⟩ := X.infinitesimal_motion y hs v c (fun i => deviation_zero hu (x i))
  refine ⟨w, hw, hx.eq hs ?_ hu ?_⟩
  · rw [X.point_extend, constant_comp, hw, X.point_one]
  · intro j
    rw [he]
    suffices h : (∑ i, X.orbitDifferential y (v i) (x j) • c i) = c j by
      rw [h, show c j = u (x j) - constant R y (x j) from rfl]
      abel
    rw [Finset.sum_eq_single j]
    · rw [hv, ite_eq_left rfl, one_smul]
    · intro i _ hi
      rw [hv, ite_eq_right (Ne.symm hi), zero_smul]
    · intro hn
      exact (hn (Finset.mem_univ j)).elim

theorem motion_of_full_rank [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K B] [IsDomain B]
    {D : ℕ} (dense : ∀ b, (∀ g : G.Point K, g.eval (X.orbitAt y b) = 0) → b = 0)
    (hd : ringKrullDim B = D)
    (hr : Module.finrank K (LinearMap.range (X.orbitDifferential y)) = D)
    (hs : ∀ a b, p a = 0 → p b = 0 → a * b = 0)
    {u : B →ₐ[K] R} (hu : p.comp u = constant S y) :
    ∃ w : G.Point R, Point.extend p w = 1 ∧ X.point (constant R y) w = u := by
  obtain ⟨_, _, hx, ho⟩ := tangent_coordinates_of_dense dense hd hr
  exact motion_of_coordinates hx ho hs hu

end AffineGroup.AlgebraAction

end

end CharTwo
