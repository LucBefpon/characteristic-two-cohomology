import PhaseTwo.RepTowerProjection

/-!
# Compatibility of iterated residual groups, with the common torus map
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
variable [IsAlgClosed K] [CharP K 2]
    {F : G.Flag} {d : F.Data} {w v : F.P ≃ₗ[ℤ] F.P}
    {n y : G.Point K}
    {π : F.P →ₗ[ℤ] CharTwo.Lattice s} {hs : Function.Surjective π}
    {τ : F.P →ₗ[ℤ] CharTwo.Lattice r} {hr : Function.Surjective τ}
    {θ : (Hull.scheme (transverse (subtorus F.T hs))).Hom
      (Hull.scheme (transverse (subtorus F.T hs)))}
    {V : (residual (subtorus F.T hs)).Flag} {dQ : V.Data}
    {u : V.P ≃ₗ[ℤ] V.P} {j : V.P →ₗ[ℤ] F.P}
    {z : (residual (subtorus F.T hs)).Point K}
    {δ : V.P →ₗ[ℤ] CharTwo.Lattice t} {ht : Function.Surjective δ}
local notation "S₁" => subtorus F.T hs
local notation "S₂" => subtorus V.T ht
local notation "S₀" => subtorus F.T hr
local notation "T₁" => Hull.torus (transverse (subtorus F.T hs)) F.T (torus_subcentral F.T hs)
local notation "T₂" => Hull.torus (transverse (subtorus V.T ht)) V.T (torus_subcentral V.T ht)
local notation "T₀" => Hull.torus (transverse (subtorus F.T hr)) F.T (torus_subcentral F.T hr)

theorem residual_iteration (hw : WeylInvolution d w) (hv : WeylInvolution d v)
    (h₁ : Anti F w n hs) (f : Factors (fixed θ) (inner S₁) θ)
    (pr : Projected d w dQ j) (hn : ∀ b, w b = -b → v b = -b)
    (hp : ∀ b, j (u b) = v (j b))
    (hj : ∀ a, (residualMap S₁).point ((T₁).τ a) = V.T.τ (pullPoints K j a))
    (hV : V.T.τ.range = (T₁).τ.range.map (residualMap S₁).point)
    (h₂ : Anti V u z ht) (h₀ : Anti F v y hr) :
    ∃ i : (residual S₀).Isomorphism (residual S₂), ∀ a : TorusPoints K F.rank,
      i.hom.point ((residualMap S₀).point ((T₀).τ a)) =
        (residualMap S₂).point ((T₂).τ (pullPoints K j a)) := by
  obtain ⟨hsub,hpre⟩ := tower_torus hw hv pr hn hp h₁ h₂ h₀
  let sep := Hull.separating (transverse S₁)
  have H : Tower S₁ S₀ S₂ (residualMap S₁) (Hull.incl (fixed θ)) := by
    refine ⟨?_,f.bijective sep,f.squares sep,hsub,inverted_image hj hV hpre⟩
    intro x
    have he := fibre sep (inner_central S₁) x
    rwa [(inner S₁).splitMap_ground] at he
  obtain ⟨r₀,i,he,hi⟩ := H.quotient (fun b hb => ⟨⟨b,hb⟩,rfl⟩)
  exact ⟨i,projected_tori H hj he hi⟩


end PhaseTwo.Rep
