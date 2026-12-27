import PhaseTwo.RepTowerIteration
import PhaseTwo.RepTowerIdentity

/-!
# Comparing normalizer labels via the original torus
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
variable {F : G.Flag} {d : F.Data} {V : Q.Flag} {dQ : V.Data}
    {W : N.Flag} {dN : W.Data}
    {w v : F.P ≃ₗ[ℤ] F.P} {u : V.P ≃ₗ[ℤ] V.P} {u' : W.P ≃ₗ[ℤ] W.P}
    {j : V.P →ₗ[ℤ] F.P} {j' : W.P →ₗ[ℤ] F.P}
    {n : G.Point K} {y : Q.Point K} {z : N.Point K}
    {π : F.P →ₗ[ℤ] CharTwo.Lattice s} {hs : Function.Surjective π}

theorem projected_surj (h : Anti F w n hs) (pr : Projected d w dQ j) :
    Function.Surjective (pullPoints K j) := by
  obtain ⟨l,hl⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  let f : F.P →ₗ[ℤ] F.P := LinearMap.id - l.comp π
  have hf (a) : f a ∈ LinearMap.range j := by
    apply (pr.image _).mpr
    apply (h.kernel _).mp
    change π (a - l (π a)) = 0
    rw [map_sub,show π (l (π a)) = π a from DFunLike.congr_fun hl _,sub_self]
  let e := LinearEquiv.ofInjective j pr.injective
  let p := e.symm.toLinearMap.comp (f.codRestrict _ hf)
  have hp (a) : p (j a) = a := by
    apply pr.injective
    have he : j (p (j a)) = f (j a) := congrArg Subtype.val (e.apply_symm_apply _)
    rw [he]
    change j a - l (π (j a)) = j a
    rw [(h.kernel _).mpr (pr.fixed _),map_zero,sub_zero]
  intro t
  refine ⟨pullPoints K p t,?_⟩
  apply character_separates_points
  intro a
  rw [character_pull,character_pull,hp]

theorem through_label (hy : V.Implements y u.toLinearMap)
    (hp : ∀ a, j (u a) = v (j a)) (t : TorusPoints K F.rank) :
    y⁻¹ * V.T.τ (pullPoints K j t) * y =
      V.T.τ (pullPoints K j (pullPoints K v.toLinearMap t)) := by
  obtain ⟨x,hx,he⟩ := hy (pullPoints K j t)
  rw [hx]
  apply congrArg V.T.τ
  apply character_separates_points
  intro a
  rw [← he,character_pull,character_pull,character_pull]
  exact congrArg (fun b => character b t) (hp a)

theorem transport_label (h : Anti F w n hs) (pr : Projected d w dN j')
    (hy : V.Implements y u.toLinearMap) (hz : W.Implements z u'.toLinearMap)
    (hp : ∀ a, j (u a) = v (j a)) (hp' : ∀ a, j' (u' a) = v (j' a))
    (i : Q.Hom N)
    (hi : ∀ t, i.point (V.T.τ (pullPoints K j t)) = W.T.τ (pullPoints K j' t)) :
    W.Implements (i.point y) u'.toLinearMap := by
  intro t
  obtain ⟨a,rfl⟩ := projected_surj h pr t
  obtain ⟨b,hb,hb'⟩ := hz (pullPoints K j' a)
  refine ⟨b,?_,hb'⟩
  rw [← hb,through_label hz hp',← hi,← map_inv,← map_mul,← map_mul,through_label hy hp,hi]


end PhaseTwo.Rep
