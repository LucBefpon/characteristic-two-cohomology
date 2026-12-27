import PhaseTwo.RepJetOpen

/-!
# Lifting through arbitrary square-zero extensions

Relative Frobenius has a regular inverse around the given point. The
square of any lift through a square-zero extension is independent of
the lift. These facts give unique lifting even when the target algebra
has no ground-field augmentation.
-/
namespace PhaseTwo.Etale
noncomputable section
open CharTwo PhaseTwo.Multiplicity PhaseTwo.Rep
set_option autoImplicit false
set_option maxHeartbeats 680000

variable {K R S T D E : Type} [Field K] [CommRing R] [CommRing S] [CommRing T]
    [CommRing D] [CommRing E] [Algebra K R] [Algebra K S] [Algebra K T]
    [Algebra K D] [Algebra K E]
    {f : R →ₐ[K] S} {i : R →ₐ[K] T} {j : S →+* T} {h : T →ₐ[K] S}
    {t : T} {x : S →ₐ[K] K} {z : D →ₐ[K] E}

theorem lift_unit (hz : Function.Surjective z) (hn : IsNilpotent (RingHom.ker z))
    {a : D} (ha : IsUnit (z a)) : IsUnit a := by
  obtain ⟨b,hb⟩ := hz (↑ha.unit⁻¹)
  have he : 1 - a*b ∈ RingHom.ker z := by
    rw [RingHom.mem_ker,map_sub,map_one,map_mul,hb,ha.mul_val_inv,sub_self]
  obtain ⟨n,hn⟩ := hn
  change (RingHom.ker z)^n = ⊥ at hn
  have hu : IsNilpotent (1 - a*b) :=
    ⟨n,Ideal.mem_bot.mp (hn ▸ Ideal.pow_mem_pow he n)⟩
  have hv : IsUnit (a*b) := by simpa using hu.isUnit_one_sub
  exact isUnit_of_mul_isUnit_left hv

variable [CharP K 2]

theorem square_map (hz : Function.Surjective z) (hn : (RingHom.ker z)^2 = ⊥) :
    ∃ q : E →+* D, (∀ a, q (z a) = a^2) ∧ ∀ u, z (q u) = u^2 := by
  let l : D →+* D :=
    { toFun := fun a => a^2
      map_zero' := zero_pow (by decide : 2 ≠ 0)
      map_one' := one_pow _
      map_add' := AffineGroup.add_sq K
      map_mul' := fun _ _ => mul_pow _ _ _ }
  have h : RingHom.ker z.toRingHom ≤ RingHom.ker l := by
    intro a ha
    change a^2 = 0
    have hm : a^2 ∈ (RingHom.ker z)^2 := Ideal.pow_mem_pow ha 2
    rwa [hn,Ideal.mem_bot] at hm
  let q := z.toRingHom.liftOfSurjective hz ⟨l,h⟩
  have he (a : D) : q (z a) = a^2 :=
    z.toRingHom.liftOfSurjective_comp_apply hz ⟨l,h⟩ a
  refine ⟨q,he,?_⟩
  intro u
  obtain ⟨a,rfl⟩ := hz u
  rw [he,map_pow]

theorem square_lift (P : FrobSquare f i j h) (Q : InverseAt h t)
    (hz : Function.Surjective z) (hn : (RingHom.ker z)^2 = ⊥)
    (a : R →ₐ[K] D) (u : S →ₐ[K] E) (ha : z.comp a = u.comp f)
    (hu : IsUnit (u (h t))) :
    ∃! b : S →ₐ[K] D, z.comp b = u ∧ b.comp f = a := by
  obtain ⟨q,hq,hq'⟩ := square_map hz hn
  have hqf (r : R) : (q.comp u.toRingHom) (f r) = (a r)^2 := by
    change q ((u.comp f) r) = _
    rw [← ha,AlgHom.comp_apply,hq]
  obtain ⟨w,hl,hr⟩ := P.lift a (q.comp u.toRingHom) hqf
  have hw : z.comp w = u.comp h := by
    apply P.ext
    · intro r
      rw [AlgHom.comp_apply,AlgHom.comp_apply,hl,P.left]
      exact DFunLike.congr_fun ha r
    intro s
    rw [AlgHom.comp_apply,AlgHom.comp_apply,hr,P.right,map_pow]
    exact hq' _
  have ht : IsUnit (w t) := by
    apply lift_unit hz ⟨2,hn⟩
    rw [← AlgHom.comp_apply,hw,AlgHom.comp_apply]
    exact hu
  obtain ⟨b,hb,hb'⟩ := Q.lift ht
  have hbz : z.comp b = u := by
    have hu' : IsUnit ((u.comp h) t) := hu
    obtain ⟨_,_,uniq⟩ := Q.lift hu'
    exact (uniq (z.comp b) (by dsimp only; rw [AlgHom.comp_assoc,hb,hw])).trans (uniq u rfl).symm
  refine ⟨b,⟨hbz,?_⟩,?_⟩
  · apply AlgHom.ext
    intro r
    rw [AlgHom.comp_apply,← P.left]
    exact (DFunLike.congr_fun hb (i r)).trans (hl r)
  rintro c ⟨hc,hc'⟩
  apply hb'
  apply P.ext
  · intro r
    rw [AlgHom.comp_apply,P.left,hl]
    exact DFunLike.congr_fun hc' r
  intro s
  rw [AlgHom.comp_apply,P.right,map_pow,hr]
  change (c s)^2 = q (u s)
  rw [← hc,AlgHom.comp_apply,hq]

end
end PhaseTwo.Etale

