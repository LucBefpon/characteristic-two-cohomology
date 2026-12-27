import PhaseTwo.RepDInfinitesimal

/-!
# Toral lifting through arbitrary nilpotent quotients
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 780000

variable {K A R S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] {G : AffineGroup K A}
    {r : ℕ} {T : G.Torus r} {x : G.Point R}

open _root_.PhaseTwo.Etale
variable [Infinite K]

theorem torus_points_iff (x : G.Point R) :
    x ∈ (T.splitMap.hom R).range ↔ InSubgroup T.τ.range x := by
  rw [T.splitMap_range,Hull.points]

theorem split_ground (T : G.Torus r) (R : Type) [CommRing R] [Algebra K R]
    (t : TorusPoints K r) :
    base R (T.τ t) ∈ (T.splitMap.hom R).range := by
  rw [base,← T.splitMap_ground,T.splitMap.natural]
  exact ⟨_,rfl⟩

theorem commutes_of_torus (hx : x ∈ (T.splitMap.hom R).range) : TorusCommutes T x := by
  obtain ⟨a,rfl⟩ := hx
  intro t
  obtain ⟨b,hb⟩ := split_ground T R t
  rw [← hb,← map_mul,← map_mul,mul_comm]

theorem torus_lift {z : R →ₐ[K] S} (hz : Function.Surjective z)
    (hn : IsNilpotent (RingHom.ker z)) {v : G.Point S}
    (hv : v ∈ (T.splitMap.hom S).range) :
    ∃ u ∈ (T.splitMap.hom R).range, Point.extend z u = v := by
  obtain ⟨a,rfl⟩ := hv
  have hu (i : Fin r) : ∃ b : Rˣ, Units.map z.toRingHom.toMonoidHom b = a i := by
    obtain ⟨b,hb⟩ := hz (a i).val
    have h : IsUnit (z b) := hb.symm ▸ (a i).isUnit
    exact ⟨(lift_unit hz hn h).unit,Units.ext hb⟩
  choose b hb using hu
  refine ⟨_,⟨b,rfl⟩,?_⟩
  rw [T.splitMap.natural,funext hb]

theorem torus_square_step (ht : T.SelfCentralizing) (hc : TorusCommutes T x)
    {z : R →ₐ[K] S} (hz : Function.Surjective z) (hn : (RingHom.ker z)^2 = ⊥)
    (hx : Point.extend z x ∈ (T.splitMap.hom S).range) :
    x ∈ (T.splitMap.hom R).range := by
  obtain ⟨u,hu,he⟩ := torus_lift hz ⟨2,hn⟩ hx
  have hu' := commutes_of_torus ((T.splitMap.hom R).range.inv_mem hu)
  have hc' : TorusCommutes T (x * u⁻¹) := fun t => by
    rw [mul_assoc,hu',← mul_assoc,hc,mul_assoc]
  have h := torus_inf ht hc' hn (by rw [map_mul,map_inv,he,mul_inv_cancel])
  have hm := (T.splitMap.hom R).range.mul_mem ((torus_points_iff _).mpr h) hu
  rwa [inv_mul_cancel_right] at hm

theorem torus_lift_order (ht : T.SelfCentralizing) (n : ℕ) :
    ∀ {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
      {z : R →ₐ[K] S} {x : G.Point R}, TorusCommutes T x → Function.Surjective z →
      (RingHom.ker z)^(n+1) = ⊥ → Point.extend z x ∈ (T.splitMap.hom S).range →
      x ∈ (T.splitMap.hom R).range := by
  induction n with
  | zero =>
    intro R S _ _ _ _ z x hc hz hn
    apply torus_square_step ht hc hz
    rw [pow_one] at hn
    rw [hn,sq,Ideal.bot_mul]
  | succ n ih =>
    intro R S _ _ _ _ z x hc hz hn hx
    obtain ⟨D,_,_,p,y,he,hp,hy,hp',hy'⟩ := peel hz hn
    subst z
    exact torus_square_step ht hc hp hp' (ih (hc.extend p) hy hy' hx)

theorem torus_nil_step (ht : T.SelfCentralizing) (hc : TorusCommutes T x)
    {z : R →ₐ[K] S} (hz : Function.Surjective z) (hn : IsNilpotent (RingHom.ker z))
    (hx : Point.extend z x ∈ (T.splitMap.hom S).range) :
    x ∈ (T.splitMap.hom R).range := by
  obtain ⟨n,hn⟩ := hn
  exact torus_lift_order ht n hc hz (by rw [pow_succ,hn,zero_mul]; rfl) hx

end PhaseTwo.Rep
