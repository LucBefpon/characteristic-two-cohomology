import PhaseTwo.GroupInterval

/-!
# A square-zero lift supported on the larger moving Levi

The larger fixed torus projects into the stabilizer of the residual
normalizer. Equivariance of integration and uniqueness of the null lift
turn this into a support statement in the Lie algebra.
-/
namespace PhaseTwo.Interval
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Orbit
open CharTwo.Extension.Integration CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.Chart _root_.PhaseTwo.Residual
open _root_.PhaseTwo.Span _root_.PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {w : F.P ≃ₗ[ℤ] F.P}
    {n y : G.Point K} {x : Null G} {red : G.Reductive}


variable {v : F.P ≃ₗ[ℤ] F.P} {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
    {hs : Function.Surjective π}
    {θ : (Hull.scheme (transverse (subtorus F.T hs))).Hom
      (Hull.scheme (transverse (subtorus F.T hs)))}
    {k : GroupCoord red x →ₐ[K] K}

open CharTwo.Lattice
variable {r : ℕ} {τ : F.P →ₗ[ℤ] CharTwo.Lattice r} {hτ : Function.Surjective τ}
    [Algebra.FiniteType K C] {Q : AffineGroup K C} {V : Q.Flag} {dQ : V.Data}
    {redQ : Q.Reductive} {z : Null Q} {u : V.P ≃ₗ[ℤ] V.P} {j : V.P →ₗ[ℤ] F.P}

theorem central_of_ad (red : G.Reductive) (T : G.Torus r) (b : G.lie)
    (h : ∀ t, localAd (T.τ t) b = b) :
    b ∈ subgroupLie (transverse T) := by
  have hcl : G.Closed ((⊤ : Subgroup (G.Point K)) : Set (G.Point K)) :=
    fun _ h => (h (Subgroup.mem_top _)).elim
  apply (T.central_lie hcl (red.connected K) le_top).mpr
  constructor
  · intro a ha
    have he : a = 0 := G.separating_of_smooth red.smooth fun g => by
      rw [ha g (Subgroup.mem_top _),map_zero]
    rw [he,map_zero]
  intro t
  rw [character_zero,Units.val_one,one_smul,h]

omit [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K C] [IsAlgClosed K] in
theorem fixed_projection {b : Q.Point K} (p : Plus F v y hτ)
    (h : ∀ a, j (u a) = v (j a)) (hb : V.Implements b u.toLinearMap)
    (t : TorusPoints K r) :
    let a := V.T.τ (pullPoints K j (pullPoints K τ t))
    a * b * a⁻¹ = b := by
  intro a
  obtain ⟨l,hl,hl'⟩ := hb (pullPoints K j (pullPoints K τ t))
  have he : l = pullPoints K j (pullPoints K τ t) := by
    apply character_separates_points
    intro c
    rw [← hl',LinearEquiv.coe_coe,character_pull,character_pull,character_pull,character_pull,
      h,p.restrict]
  rw [he] at hl
  have hc : a * b = b * a := by
    simpa only [mul_inv_cancel_left,← mul_assoc,mul_inv_cancel,one_mul] using congrArg (b * ·) hl
  rw [hc,mul_inv_cancel_right]

omit [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K C] in
theorem lift_fixed {N : AffineGroup K A} {q : N.Hom Q} (hinj : Function.Injective (lieImage q))
    {b : Null N} (hb : q.tangent b.val = z.val) (a : N.Point K)
    (ha : localAd (q.point a) z.val = z.val) : localAd a b.val = b.val := by
  have h : lieImage q (tr b a) = lieImage q b := by
    apply Subtype.ext
    change q.tangent (localAd a b.val) = q.tangent b.val
    rw [Hom.adjoint_map,hb,ha]
  exact congrArg Subtype.val (hinj h)

theorem supported_lift (red : G.Reductive) (p : Plus F v y hτ)
    (h : ∀ a, j (u a) = v (j a)) (hb : V.Implements (expPoint redQ z).val u.toLinearMap)
    {J : Subgroup (G.Point K)} {q : (Hull.scheme J).Hom Q}
    (hl : Function.Bijective (lieImage q))
    {U : (Hull.scheme J).Torus F.rank} (hU : ∀ t, (Hull.incl J).point (U.τ t) = F.T.τ t)
    (hj : ∀ t, q.point (U.τ t) = V.T.τ (pullPoints K j t)) :
    ∃ Y : (Hull.scheme J).lie, (Hull.scheme J).rsq Y = 0 ∧ q.tangent Y = z.val ∧
      (Hull.incl J).tangent Y ∈ subgroupLie (transverse (subtorus F.T hτ)) := by
  obtain ⟨b,hb'⟩ := hl.surjective z
  have he : q.tangent b.val = z.val := congrArg Subtype.val hb'
  refine ⟨b.val,b.property,he,central_of_ad red _ _ ?_⟩
  intro t
  rw [subtorus_at,← hU,← Hom.adjoint_map]
  apply congrArg (Hull.incl J).tangent
  apply lift_fixed hl.injective he
  rw [hj]
  exact (stabilizer_expPoint_eq redQ z _).mp (fixed_projection p h hb t)

end
end PhaseTwo.Interval
