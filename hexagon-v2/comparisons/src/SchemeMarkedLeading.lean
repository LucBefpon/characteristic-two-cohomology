import SchemeMarkedProductCone

/-!
# The tangent map is the leading part of the completed product expansion

A representative at the q-th jet determines the whole degree-q term.
Each coefficient on the power series side can use any representative
at the corresponding smaller jet. The equality holds before reduction.
-/
namespace SchemeMarked
noncomputable section

open CharTwo.Symbol PhaseTwo.Multiplicity PhaseTwo.Manuscript.Local
open PhaseTwo.OrbitFieldGradedLocal IsLocalRing MvPolynomial
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K R S : Type} [Field K] [CommRing R] [Algebra K R]
    [CommRing S] [Algebra K S] {x : R →ₐ[K] K} {z : S →ₐ[K] K} {n : ℕ}

private theorem jet_leading {q : ℕ} {a b : Stalk x} (hb : b ∈ maximalIdeal (Stalk x) ^ q)
    (he : jet (Germ.eval x) q a = jet (Germ.eval x) q b) :
    ∃ h : a ∈ maximalIdeal (Stalk x) ^ q,
      term (adic (maximalIdeal (Stalk x))) q a h =
        term (adic (maximalIdeal (Stalk x))) q b hb := by
  have h := (jet_eq _ _ _ _).mp he
  rw [eval_ker] at h
  have ha := Ideal.add_mem _ (Ideal.pow_le_pow_right (Nat.le_succ q) h) hb
  rw [sub_add_cancel] at ha
  exact ⟨ha, (term_eq_iff _ _ _).mpr h⟩

theorem affineCone_coeff {q : ℕ} {p : MvPolynomial (Fin n) S}
    (hp : p ∈ adic (RingHom.ker (origin z n)) q) (d : Fin n →₀ ℕ) (hd : d.degree ≤ q) :
    ((affineCone z n).symm (coneAt (origin z n) (term _ q p hp))).coeff d =
      coneAt z (term (adic (RingHom.ker z)) (q-d.degree) (p.coeff d)
        (Formal.order_coeff hp d)) := by
  let a := (affineSymbols z n).symm (term _ q p hp)
  have he : extendSymbols z n a = term _ q p hp := (affineSymbols z n).apply_symm_apply _
  have hm := affineCone_apply z n a
  rw [he] at hm
  rw [← hm, AlgEquiv.symm_apply_apply, MvPolynomial.mapAlgEquiv_apply, MvPolynomial.coeff_map]
  have ht := extractPiece_apply z n d a
  rw [he, extractPiece_term, ite_eq_left hd] at ht
  rw [← ht]
  rfl

private theorem series_jet (u : completion (origin z n)) {q : ℕ}
    {p : MvPolynomial (Fin n) S} (hp : jet (origin z n) q p = u.val q)
    (d : Fin n →₀ ℕ) (hd : d.degree ≤ q) :
    projectJet (Germ.eval z) (q - d.degree)
        (MvPowerSeries.coeff d (powerCoeffs n (Formal.localIso z) (Formal.seriesIso z n u))) =
      jet (Germ.eval z) (q - d.degree) (Germ.η z (p.coeff d)) := by
  have h := Formal.expand_coeff hp d (q-d.degree) (Nat.sub_add_cancel hd).le
  exact congrArg (Formal.jets (Formal.localArrow z).point (q-d.degree)) h

private theorem representative (F : Arrow (Germ.eval x) (Germ.eval (origin z n)))
    {q : ℕ} (a : Completed x) (b : Stalk x)
    (ha : jet (Germ.eval x) q b = projectJet (Germ.eval x) q a) :
    ∃ p : MvPolynomial (Fin n) S,
      jet (Germ.eval (origin z n)) q (Germ.η (origin z n) p) =
        jet (Germ.eval (origin z n)) q (F.f b) ∧
      ∀ d : Fin n →₀ ℕ, d.degree ≤ q →
        projectJet (Germ.eval z) (q-d.degree) (MvPowerSeries.coeff d (productIso F a)) =
          jet (Germ.eval z) (q-d.degree) (Germ.η z (p.coeff d)) := by
  let w := origin z n
  let u := (Formal.localIso w).symm (Formal.iso F a)
  let p := Formal.reprAt u q
  have hp : jet w q p = u.val q := Formal.reprAt_jet u q
  refine ⟨p, ?_, series_jet u hp⟩
  have h : jet (Germ.eval w) q (Germ.η w p) =
      projectJet (Germ.eval w) q (Formal.localIso w u) :=
    congrArg (Formal.jets (Formal.localArrow w).point q) hp
  rw [show Formal.localIso w u = Formal.iso F a from (Formal.localIso w).apply_symm_apply _] at h
  exact h.trans (congrArg (Formal.jets F.point q) ha.symm)

/-- The filtration test and the cone calculation use the very same chart F.
The conclusion applies to every choice of representatives, also at q = 0. -/
theorem productCone_leading (F : Arrow (Germ.eval x) (Germ.eval (origin z n)))
    {q : ℕ} (a : Completed x) {b : Stalk x} (hb : b ∈ maximalIdeal (Stalk x) ^ q)
    (ha : jet (Germ.eval x) q b = projectJet (Germ.eval x) q a)
    (d : Fin n →₀ ℕ) (hd : d.degree ≤ q) {c : Stalk z}
    (hc : jet (Germ.eval z) (q-d.degree) c =
      projectJet (Germ.eval z) (q-d.degree) (MvPowerSeries.coeff d (productIso F a))) :
    ∃ h : c ∈ maximalIdeal (Stalk z) ^ (q-d.degree),
      (productCone F (term (adic (maximalIdeal (Stalk x))) q b hb)).coeff d =
        term (adic (maximalIdeal (Stalk z))) (q-d.degree) c h := by
  obtain ⟨p, hp, he⟩ := representative F a b ha
  obtain ⟨hf, ht⟩ := productCone_term F hb
  obtain ⟨hu, hu'⟩ := jet_leading hf hp
  have hq := (eta_power (origin z n) q p).mp hu
  have hw : productCone F (term (adic (maximalIdeal (Stalk x))) q b hb) =
      (affineCone z n).symm (coneAt (origin z n) (term (adic (RingHom.ker (origin z n))) q p hq)) := by
    apply (affineCone z n).injective
    rw [ht, AlgEquiv.apply_symm_apply, coneAt_term]
    exact hu'.symm
  have hm := (eta_power z (q-d.degree) (p.coeff d)).mpr (Formal.order_coeff hq d)
  obtain ⟨h, h'⟩ := jet_leading hm (hc.trans (he d hd))
  refine ⟨h, ?_⟩
  rw [hw, affineCone_coeff hq d hd, coneAt_term]
  exact h'.symm

end
end SchemeMarked

#print axioms SchemeMarked.affineCone_coeff
#print axioms SchemeMarked.productCone_leading
