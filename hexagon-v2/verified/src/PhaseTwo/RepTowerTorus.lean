import PhaseTwo.IntervalBasis

/-!
# The direct inverted torus is the preimage of the residual one
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.WeylInvolutions
open _root_.PhaseTwo.Residual _root_.PhaseTwo.Interval
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A B C E : Type} [Field K] [CommRing A] [CommRing B] [CommRing C] [CommRing E]
    [Algebra K A] [Algebra K B] [Algebra K C] [Algebra K E]
    {G : AffineGroup K A} {Q : AffineGroup K B} {N : AffineGroup K C} {M : AffineGroup K E}
    {r s t : ℕ}
variable [IsAlgClosed K]
    {F : G.Flag} {d : F.Data} {V : Q.Flag} {dQ : V.Data}
    {w v : F.P ≃ₗ[ℤ] F.P} {u : V.P ≃ₗ[ℤ] V.P} {j : V.P →ₗ[ℤ] F.P}
    {n y : G.Point K} {z : Q.Point K}
    {π : F.P →ₗ[ℤ] CharTwo.Lattice s} {hs : Function.Surjective π}
    {τ : F.P →ₗ[ℤ] CharTwo.Lattice r} {hr : Function.Surjective τ}
    {δ : V.P →ₗ[ℤ] CharTwo.Lattice t} {ht : Function.Surjective δ}
local notation "S₁" => subtorus F.T hs
local notation "S₂" => subtorus V.T ht
local notation "S₀" => subtorus F.T hr

omit [IsAlgClosed K] in
theorem subtorus_membership {π : CharTwo.Lattice r →ₗ[ℤ] CharTwo.Lattice s}
    (U : G.Torus r) (hs : Function.Surjective π) (t : TorusPoints K r) :
    U.τ t ∈ (subtorus U hs).τ.range ↔ ∀ b, π b = 0 → character b t = 1 := by
  constructor
  · rintro ⟨u,hu⟩ b hb
    rw [subtorus_at] at hu
    rw [← U.injective hu,character_pull,hb,character_zero]
  intro h
  obtain ⟨k,hk⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  refine ⟨pullPoints K k t,?_⟩
  rw [subtorus_at]
  apply congrArg U.τ
  apply character_separates_points
  intro b
  have he : π (k (π b)) = π b := DFunLike.congr_fun hk _
  have hf := h (k (π b) + -b) (by rw [map_add,map_neg,he,add_neg_cancel])
  rw [character_add,character_neg] at hf
  rw [character_pull,character_pull]
  exact mul_inv_eq_one.mp hf

theorem nested_fixed (hw : WeylInvolution d w) (hv : WeylInvolution d v)
    (h : ∀ b, w b = -b → v b = -b) {b : F.P} (hb : v b = b) : w b = b := by
  let c := b - w b
  have hc : w c = -c := by unfold c; rw [map_sub,hw.involutive,neg_sub]
  have he := hv.metric_eq b c
  rw [hb,h c hc,metric_neg_right] at he
  have hf := hw.metric_eq b c
  rw [hc,metric_neg_right] at hf
  have hg : d.metric c c = 0 := by
    change d.metric (b - w b) c = 0
    rw [d.metric_sub]
    omega
  exact (sub_eq_zero.mp ((metric_eq_zero_iff d c).mp hg)).symm

theorem tower_torus (hw : WeylInvolution d w) (hv : WeylInvolution d v)
    (pr : Projected d w dQ j) (hn : ∀ b, w b = -b → v b = -b)
    (hj : ∀ b, j (u b) = v (j b))
    (h₁ : Anti F w n hs) (h₂ : Anti V u z ht) (h₀ : Anti F v y hr) :
    (S₁).τ.range ≤ (S₀).τ.range ∧
      ∀ a, F.T.τ a ∈ (S₀).τ.range ↔ V.T.τ (pullPoints K j a) ∈ (S₂).τ.range := by
  have h (b) (hb : τ b = 0) : w b = b :=
    nested_fixed hw hv hn ((h₀.kernel _).mp hb)
  constructor
  · rintro _ ⟨a,rfl⟩
    rw [subtorus_at,subtorus_membership]
    intro b hb
    rw [character_pull,(h₁.kernel b).mpr (h b hb),character_zero]
  intro a
  rw [subtorus_membership,subtorus_membership]
  constructor
  · intro he b hb
    rw [character_pull]
    exact he _ ((h₀.kernel _).mpr (by rw [← hj,(h₂.kernel _).mp hb]))
  intro he b hb
  obtain ⟨c,rfl⟩ := (pr.image b).mpr (h b hb)
  have hc := (h₂.kernel c).mpr (pr.injective ((hj c).trans ((h₀.kernel _).mp hb)))
  exact (character_pull j a c).symm.trans (he _ hc)


end PhaseTwo.Rep
