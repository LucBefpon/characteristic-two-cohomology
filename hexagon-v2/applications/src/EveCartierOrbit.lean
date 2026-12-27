import EveCartierLocal
import PhaseTwo.RepLifts

/-!
# The original open under a central isogeny

The marks can be chosen independently. Transport the cascade and use
torus conjugacy to compare it to the given representative. The square
root orbit maps then commute up to a right translation on the group.
-/
noncomputable section
namespace EveCartier.Central
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.OrbitOpen
open PrimeSpectrum QuotAtlas PhaseTwo.Rep
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 170000

variable {K A B : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    {H : AffineGroup K A} {G : AffineGroup K B}
    {π : H.Hom G} {F : H.Flag}
    (redH : H.Reductive) (redG : G.Reductive) (hπ : CentralIsogeny π)
    {d : F.Data} {u : (hπ.pushFlag redH redG F).Data}

include redH redG hπ in
theorem pull_inj : Function.Injective (Untwist.extend π.pullT) :=
  (Untwist.of K H.T).injective.comp
    ((hπ.pullT_injective redH redG).comp (Untwist.of K G.T).symm.injective)

include redH redG hπ in
theorem pull_squares : Local.Squares (Untwist.extend π.pullT).toRingHom := by
  intro x
  apply (AlgHom.mem_range _).mp
  rw [hπ.pullT_untwist_range redH redG]
  exact square_fixed redH hπ x

include redH redG hπ in
theorem pull_bijective : Function.Bijective (comap (Untwist.extend π.pullT).toRingHom) :=
  (pull_squares redH redG hπ).bijective
    (((RingHom.injective_iff_ker_eq_bot (Untwist.extend π.pullT).toRingHom).mp (pull_inj redH redG hπ)).le.trans bot_le)

private theorem marks (q : d.RootGroups) (p : u.RootGroups) (hq : q.n^2 = 1) (hp : p.n^2 = 1) :
    ∃ t : G.Point K, t * p.n * t⁻¹ = π.point q.n := by
  let r : d.CascadeParameters := ⟨q.member⟩
  let s := hπ.pushCascade redH redG d u r
  let l : u.CascadeParameters := ⟨p.member⟩
  have e : s.n = π.point q.n := hπ.pushCascade_n redH redG d u r
  have hi : s.n⁻¹ = s.n := inv_eq_of_mul_eq_one_right (by rw [←sq,e,←map_pow,hq,map_one])
  have hj : l.n⁻¹ = l.n := inv_eq_of_mul_eq_one_right (by rw [←sq]; exact hp)
  obtain ⟨t,_,ht⟩ := conjugate_lifts_by_torus redG u (cascade_implements redG s)
    (cascade_implements redG l) hi hj
  exact ⟨t,ht.trans e⟩

omit [IsAlgClosed K] in
private theorem orbit_eval {n : G.Point K} (hn : n^2 = 1) (g : G.Point K) (b : B) :
    (g.eval.comp ((G.involutionAction redG.smooth).orbitAt (involutionEval n hn)))
      (Inversion.restrict G.σ b) = (g*n*g⁻¹).eval b := by
  have h := DFunLike.congr_fun (involution_orbit_test n hn redG.smooth g) b
  have hb : base K n = n := Point.ext (AlgHom.ext fun _ => Algebra.algebraMap_self_apply _)
  rw [hb] at h
  exact h

/-- Naturality of the specified square-root orbit chart, up to the change of mark. -/
theorem orbit_square (q : d.RootGroups) (p : u.RootGroups) (hq : q.n^2 = 1) (hp : p.n^2 = 1) :
    ∃ t : G.Point K, ∀ x : Untwist K G.T,
      tateRoot redH hq (Untwist.extend π.pullT x) = π.pull (G.rightPull t (tateRoot redG hp x)) := by
  obtain ⟨t,ht⟩ := marks redH redG hπ q p hq hp
  refine ⟨t,fun x => ?_⟩
  apply H.separating_of_smooth redH.smooth
  intro g
  apply frobenius_inj K 2
  have hr (b : B) : (π.point g).eval (G.rightPull t b) = (π.point g * t).eval b :=
    G.regular_right b t (π.point g)
  rw [frobenius_def,frobenius_def,← Hom.point_eval π g,hr,tate_square,tate_square]
  have hnat : H.evalT (π.pullT x.val) = π.pullI (G.evalT x.val) :=
    congrArg Subtype.val ((Direct.natural redH redG π (Direct.maps redH) (Direct.maps redG)).tate x.val)
  change (g.eval.comp _) (H.evalT (π.pullT x.val)) = _
  rw [hnat]
  obtain ⟨b,hb⟩ := Inversion.restrict_surjective G.σ (G.evalT x.val)
  rw [← hb,Hom.pullI_restrict,orbit_eval redH,orbit_eval redG,← Hom.point_eval,map_mul,map_mul,map_inv,← ht,
    mul_inv_rev]
  simp only [mul_assoc]

include hπ in
omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
private theorem group_surjective (t : G.Point K) :
    Function.Surjective (comap (π.pull.comp (G.rightPull t)).toRingHom) := by
  intro Q
  let : Algebra B A := π.pull.toRingHom.toAlgebra
  let : Module.Finite B A := hπ.finite
  let : Algebra.IsIntegral B A := Algebra.IsIntegral.of_finite B A
  let M := (comap (G.rightPull t⁻¹).toRingHom Q).asIdeal
  have hk : Ideal.comap π.pull.toRingHom ⊥ ≤ M := by
    rw [← RingHom.ker_eq_comap_bot,(RingHom.injective_iff_ker_eq_bot π.pull.toRingHom).mp hπ.pull_injective]
    exact bot_le
  obtain ⟨P,_,hp,e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral M (⊥ : Ideal A) hk
  refine ⟨⟨P,hp⟩,PrimeSpectrum.ext ?_⟩
  ext b
  change G.rightPull t b ∈ Ideal.comap π.pull.toRingHom P ↔ _
  rw [show Ideal.comap π.pull.toRingHom P = M from e]
  change G.rightPull t⁻¹ (G.rightPull t b) ∈ Q.asIdeal ↔ _
  rw [← AlgHom.comp_apply,← G.rightPull_mul,inv_mul_cancel,G.rightPull_one]
  rfl

/-- The full inverse image of each requested dense open, at all primes. -/
theorem open_preimage (q : d.RootGroups) (p : u.RootGroups) (hq : q.n^2 = 1) (hp : p.n^2 = 1)
    (x : PrimeSpectrum (Untwist K H.T)) :
    comap (Untwist.extend π.pullT).toRingHom x ∈ zariski (charts (tateRoot redG hp)) ↔
      x ∈ zariski (charts (tateRoot redH hq)) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hH,_⟩ := (tate_quotient redH q).choose_spec.2.2.2
  obtain ⟨_,_,_,_,_,_,_,_,_,hG,_⟩ := (tate_quotient redG p).choose_spec.2.2.2
  obtain ⟨t,ht⟩ := orbit_square redH redG hπ q p hq hp
  let f := (π.pull.comp (G.rightPull t)).toRingHom
  have comm (P : PrimeSpectrum A) :
      comap (tateRoot redG hp).toRingHom (comap f P) =
        comap (Untwist.extend π.pullT).toRingHom (comap (tateRoot redH hq).toRingHom P) := by
    apply PrimeSpectrum.ext
    ext r
    change π.pull (G.rightPull t (tateRoot redG hp r)) ∈ P.asIdeal ↔
      tateRoot redH hq (Untwist.extend π.pullT r) ∈ P.asIdeal
    rw [ht]
  constructor
  · intro hx
    obtain ⟨Q,hQ⟩ := hG.symm.subset hx
    obtain ⟨P,rfl⟩ := group_surjective hπ t Q
    exact hH.subset ⟨P,(pull_bijective redH redG hπ).1 ((comm P).symm.trans hQ)⟩
  intro hx
  obtain ⟨P,rfl⟩ := hH.symm.subset hx
  exact hG.subset ⟨comap f P,comm P⟩

#print axioms pull_squares
#print axioms pull_bijective
#print axioms orbit_square
#print axioms open_preimage
end EveCartier.Central
end
