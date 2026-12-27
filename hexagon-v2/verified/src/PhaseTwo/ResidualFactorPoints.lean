import PhaseTwo.ResidualFactorCoordinates

/-!
# Factorization on rational points and radiciality
-/
namespace PhaseTwo.Residual
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice _root_.PhaseTwo.Rep CharTwo.Extension.Rigidity
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
set_option autoImplicit false
set_option maxHeartbeats 680000

variable {K A : Type} [Field K]
    [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K}
    {s r : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
    {ρ : F.P →ₗ[ℤ] CharTwo.Lattice r}
 
open Module

variable {B R R' : Type} [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
    [CommRing R'] [Algebra K R'] {N : AffineGroup K B} {U : N.Torus F.rank}
    {S : N.Torus s} {θ : N.Hom N} {hs : Function.Surjective π} {hρ : Function.Surjective ρ}

variable {H : Subgroup (N.Point K)}

variable [Infinite K] {c : CocharacterForm F w π ρ}

omit [Infinite K] in
theorem Factors.conj_member (f : Factors H S θ) {x : N.Point K} (hx : x ∈ H)
    (y : N.Point K) : y⁻¹*x*y ∈ H := by
  obtain ⟨u,hu,v,hv,hy⟩ := f.product y
  have hc := Subgroup.mem_center_iff.mp (f.central hv) (u⁻¹*x*u)
  rw [hy]
  suffices (u*v)⁻¹*x*(u*v) = u⁻¹*x*u by
    rw [this]
    exact H.mul_mem (H.mul_mem (H.inv_mem hu) hx) hu
  calc
    _ = v⁻¹ * ((u⁻¹*x*u) * v) := by group
    _ = u⁻¹*x*u := by rw [hc,inv_mul_cancel_left]

theorem TorusPosition.factor_torus (z : TorusPosition F w π U S θ)
    (c : CocharacterForm F w π ρ) (a : Fin (a_w w) → Rˣ) (b : Fin (s-a_w w) → Rˣ) :
    torusPoint U c.A a * (θ.point (torusPoint U c.A a))⁻¹ * torusPoint U c.B b =
      S.splitMap.hom R ((c.splitUnits R).symm (a,b)) := by
  rw [torusPoint,torusPoint,z.conjugates_test,z.place_test,← map_inv,← map_mul,← map_mul,
    c.first_units,c.split_embed]

theorem CocharacterForm.factor_surjective (c : CocharacterForm F w π ρ)
    (z : TorusPosition F w π U S θ) (f : Factors (fixed θ) S θ) :
    Function.Surjective (fun x : (Fin (a_w w) → Kˣ) × (Fin (s-a_w w) → Kˣ) ×
      (Hull.scheme (fixed θ)).Point K => c.factor U θ x.1 x.2.1 x.2.2) := by
  intro y
  obtain ⟨x,hx,t,⟨u,rfl⟩,rfl⟩ := f.product y
  obtain ⟨⟨a,b⟩,rfl⟩ := (c.splitUnits K).symm.surjective u
  refine ⟨(a,b,Hull.member _ (f.conj_member hx (torusPoint U c.A a))),?_⟩
  change c.factor U θ a b _ = _
  rw [factor,Hull.incl_member,← S.splitMap_ground,← z.factor_torus c a b]
  group

theorem FactorUnits.injective [CharP R 2] [IsReduced R]
    (d : FactorUnits c (fixed θ) S) (sep : N.separating) (z : TorusPosition F w π U S θ) :
    Function.Injective (fun x : (Fin (a_w w) → Rˣ) × (Fin (s-a_w w) → Rˣ) ×
      (Hull.scheme (fixed θ)).Point R => c.factor U θ x.1 x.2.1 x.2.2) := by
  rintro ⟨a,b,m⟩ ⟨a',b',m'⟩ he
  change c.factor U θ a b m = c.factor U θ a' b' m' at he
  obtain ⟨ha,hb⟩ := d.recover sep z a b m
  rw [he,(d.recover sep z a' b' m').1] at ha
  rw [he,(d.recover sep z a' b' m').2] at hb
  have ea : a' = a := by
    funext i
    apply Units.ext
    apply frobenius_inj R 2
    change (a' i : R)^2 = (a i : R)^2
    rw [← Units.val_pow_eq_pow_val,← Units.val_pow_eq_pow_val]
    exact congrArg Units.val (congrFun ha i)
  subst a' b'
  rw [CocharacterForm.factor,CocharacterForm.factor] at he
  have em := Hull.point_inj (fixed θ) (mul_left_cancel (mul_right_cancel (mul_right_cancel he)))
  rw [em]

theorem FactorUnits.bijective [CharP K 2] (d : FactorUnits c (fixed θ) S)
    (sep : N.separating) (z : TorusPosition F w π U S θ) (f : Factors (fixed θ) S θ) :
    Function.Bijective (fun x : (Fin (a_w w) → Kˣ) × (Fin (s-a_w w) → Kˣ) ×
      (Hull.scheme (fixed θ)).Point K => c.factor U θ x.1 x.2.1 x.2.2) :=
  ⟨d.injective sep z,c.factor_surjective z f⟩

end
end PhaseTwo.Residual

