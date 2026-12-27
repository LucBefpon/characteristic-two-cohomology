import PhaseTwo.RepTowerQuotient

/-!
# The maps on maximal tori of successive central quotients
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
variable {q : (Hull.scheme (transverse (subtorus F.T hs))).Hom Q}
local notation "T₁" => Hull.torus (transverse (subtorus F.T hs)) F.T (torus_subcentral F.T hs)
local notation "T₂" => Hull.torus (transverse (subtorus V.T ht)) V.T (torus_subcentral V.T ht)
local notation "T₀" => Hull.torus (transverse (subtorus F.T hr)) F.T (torus_subcentral F.T hr)

theorem inverted_image
    (hj : ∀ a, q.point ((T₁).τ a) = V.T.τ (pullPoints K j a))
    (hV : V.T.τ.range = (T₁).τ.range.map q.point)
    (h : ∀ a, F.T.τ a ∈ (S₀).τ.range ↔ V.T.τ (pullPoints K j a) ∈ (S₂).τ.range) :
    (Hull.pre (transverse S₁) (S₀).τ.range).map q.point = (S₂).τ.range := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    change (Hull.incl (transverse S₁)).point x ∈ (S₀).τ.range at hx
    obtain ⟨t,ht⟩ := hx
    let a := pullPoints K τ t
    have he : (T₁).τ a = x := Hull.point_inj _ ht
    rw [← he,hj]
    exact (h a).mp ⟨t,rfl⟩
  intro y hy
  have hy' : y ∈ V.T.τ.range := by
    obtain ⟨t,rfl⟩ := hy
    exact ⟨_,rfl⟩
  rw [hV] at hy'
  obtain ⟨_,⟨a,rfl⟩,rfl⟩ := hy'
  rw [hj] at hy
  exact ⟨(T₁).τ a,(h a).mpr hy,rfl⟩

theorem projected_tori {k : M.Hom (Hull.scheme (transverse S₁))}
    (h : Tower S₁ S₀ S₂ q k)
    (hj : ∀ a, q.point ((T₁).τ a) = V.T.τ (pullPoints K j a))
    {r₀ : (Hull.scheme (transverse S₀)).Hom (Hull.scheme (transverse S₂))}
    {i : (residual S₀).Isomorphism (residual S₂)}
    (he : (Hull.incl (transverse S₂)).comp r₀ = q.comp (Hull.along h.le))
    (hi : i.hom.comp (residualMap S₀) = (residualMap S₂).comp r₀)
    (a : TorusPoints K F.rank) :
    i.hom.point ((residualMap S₀).point ((T₀).τ a)) =
      (residualMap S₂).point ((T₂).τ (pullPoints K j a)) := by
  have hu : (Hull.along h.le).point ((T₀).τ a) = (T₁).τ a := Hull.point_inj _ rfl
  have hv : r₀.point ((T₀).τ a) = (T₂).τ (pullPoints K j a) := by
    apply Hull.point_inj
    rw [h.restricted_point he,hu,hj]
    rfl
  change (i.hom.comp (residualMap S₀)).point ((T₀).τ a) = _
  rw [hi]
  exact congrArg (residualMap S₂).point hv


end PhaseTwo.Rep
