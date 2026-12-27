import PhaseTwo.RepDParamLift

/-!
# Lifting a coroot word

Evaluate the two opposite root parameters at the invertible Laurent
coordinate and its inverse. The rank-one Gauss identity isolates the
coroot in the quotient.
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.PhaseTwo.AC CharTwo.Symbol
open CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge
open _root_.PhaseTwo.Derived
open scoped commutatorElement
set_option autoImplicit false
set_option maxHeartbeats 910000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {a : F.P} {Y : AffineGroup K B}
    {ρ : Y.Hom (Hull.scheme (_root_.commutator (G.Point K)))}

open Polynomial
variable {R : Type} [CommRing R] [Algebra K R]

def liftEval (ρ : Y.Hom (Hull.scheme (_root_.commutator (G.Point K)))) (f : R →ₐ[K] K) :
    Y.Point R →* G.Point K :=
  (Hull.incl _).point.comp (ρ.point.comp (Point.extend f))

theorem liftEval_polynomial (f : R →ₐ[K] K) (q : R) (x : Y.Point K[X])
    {u : K → G.Point K} (h : ∀ t : K, (Hull.incl _).point (ρ.point (Point.extend (aeval t) x)) = u t) :
    liftEval ρ f (Point.extend (aeval q) x) = u (f q) := by
  change (Hull.incl _).point (ρ.point (Point.extend (f.comp (aeval q)) x)) = _
  rw [← aeval_algHom,h]

variable [IsAlgClosed K] [CharP K 2]

theorem coroot_value (r : d.Root a) (ha : a ∈ d.roots) :
    ∃ s : TorusPoints K F.rank, F.T.τ s ∈ _root_.commutator (G.Point K) ∧
      character a s ≠ 1 ∧ character (-a) s ≠ 1 := by
  classical
  obtain ⟨x,hx⟩ := Infinite.exists_notMem_finset ({0,1} : Finset K)
  have h0 : x ≠ 0 := fun h => hx (Finset.mem_insert.mpr (Or.inl h))
  let z := Units.mk0 x h0
  have hn : z ≠ 1 := fun h => hx (Finset.mem_insert.mpr
    (Or.inr (Finset.mem_singleton.mpr (congrArg Units.val h))))
  have ht : character a (cocharacter (d.coroot a) z) ≠ 1 := by
    rw [character_pair,(d.reflection a ha).1]
    intro h
    have h2 : (z : K) ^ 2 = (1 : K) ^ 2 := by
      have he : z ^ (2 : ℕ) = (1 : Kˣ) ^ (2 : ℕ) := by simpa using h
      simpa only [Units.val_pow_eq_pow_val,Units.val_one] using congrArg Units.val he
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with e | e
    · exact hn (Units.ext e)
    rw [CharTwo.neg_eq] at e
    exact hn (Units.ext e)
  exact ⟨_,coroot_mem r ha z,ht,by rw [character_neg]; exact inv_ne_one.mpr ht⟩

variable [Algebra.FiniteType K B]

theorem coroot_lift (hρ : CentralIsogeny ρ) (r : d.Root a) (ha : a ∈ d.roots) (z : Rˣ) :
    ∃ x : Y.Point R, ∀ f : R →ₐ[K] K,
      liftEval ρ f x = F.T.τ (cocharacter (d.coroot a) (Units.map f.toRingHom.toMonoidHom z)) := by
  obtain ⟨s,hs,hp,hm⟩ := coroot_value r ha
  obtain ⟨p,hp'⟩ := parameter_lift hρ r.plus hs hp
  obtain ⟨m,hm'⟩ := parameter_lift hρ r.minus hs hm
  have hn : r.n ∈ _root_.commutator (G.Point K) := by
    rw [r.representative]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (root_mem r ha _).1 (root_mem r ha _).2)
      (root_mem r ha _).1
  have he : r.n ∈ (Hull.embed (_root_.commutator (G.Point K))).range := by
    rw [Hull.embed_range]
    exact Hull.le _ hn
  obtain ⟨n,he⟩ := he
  obtain ⟨y,rfl⟩ := hρ.point_surjective n
  let P := Point.extend (aeval (↑(z⁻¹) : R)) p
  let M := Point.extend (aeval (z : R)) m
  refine ⟨(P * base R y)⁻¹ * M * P⁻¹,fun f => ?_⟩
  let w := Units.map f.toRingHom.toMonoidHom z
  have hP : liftEval ρ f P = r.plus.u (↑(w⁻¹) : K) := by
    rw [show w⁻¹ = Units.map f.toRingHom.toMonoidHom z⁻¹ from (map_inv _ _).symm]
    exact liftEval_polynomial f _ p hp'
  have hM : liftEval ρ f M = r.minus.u w := liftEval_polynomial f _ m hm'
  have hN : liftEval ρ f (base R y) = r.n := by
    change (Hull.incl _).point (ρ.point (Point.extend f (base R y))) = _
    rw [extend_base]
    exact he
  rw [map_mul,map_mul,map_inv,map_mul,map_inv,hP,hM,hN,r.gauss w,
    ← mul_assoc,inv_mul_cancel_left,mul_inv_cancel_right]

end PhaseTwo.Rep
