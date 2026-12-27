import PhaseTwo.ParityCurve

/-!
# The singular-vector obstruction on the explicit threefold

A polynomial family of singular vectors over D starting at (s, 1)
cannot end at (1, 1). Only the first coordinate of the endpoint and
of the second summand at the start is needed. The proof takes place
on the affine cone of the quadric and also allows zero vectors.
-/
namespace PhaseTwo.Parity
noncomputable section
open CharTwo.ExtensionA204.ChowObstruction
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {F A : Type} [Field F] [CommRing A] [Algebra F A]

abbrev Three (a b : F) := ChowThreefoldCoord F a b 0 0 0

abbrev universal (a b : F) (i : Fin 4) : Three a b :=
  Ideal.Quotient.mk _ (MvPolynomial.X i)

theorem threefold_polynomial (a b : F) : chowPoly a b 1 0 0 0 =
    threefold a b MvPolynomial.X := by
  simp only [chowPoly,threefold,MvPolynomial.C_eq_algebraMap,map_one,map_zero,
    one_mul,zero_mul,add_zero]

theorem universal_relation (a b : F) : threefold a b (universal a b) = 0 := by
  let g := Ideal.Quotient.mkₐ F (Ideal.span {chowPoly a b 1 0 0 0})
  have hz : g (chowPoly a b 1 0 0 0) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  exact (threefold_map g a b MvPolynomial.X).symm.trans
    ((congrArg g (threefold_polynomial a b).symm).trans hz)

def quad (a b : F) (u v : Fin 4 → A) : A :=
  u 0 * (u 0 + v 0) +
    algebraMap F A a * (u 1 * (u 1 + v 1)) +
    algebraMap F A b * (u 2 * (u 2 + v 2)) +
    algebraMap F A (a*b) * (u 3 * (u 3 + v 3))

theorem quad_map {B : Type} [CommRing B] [Algebra F B] (g : A →ₐ[F] B)
    (a b : F) (u v : Fin 4 → A) :
    g (quad a b u v) = quad a b (g ∘ u) (g ∘ v) := by
  simp only [quad,map_add,map_mul,g.commutes,Function.comp_apply]

theorem incidence_chart (a b : F) :
    ∃ f : Polynomial (Three a b) →ₐ[F] (Source F ⧸ family a b),
      f Polynomial.X = base a b (MvPolynomial.X none) ∧
      ∀ i, f (Polynomial.C (universal a b i)) = base a b (MvPolynomial.X (some i)) := by
  let j := base a b
  let s : Fin 4 → Source F ⧸ family a b := fun i => j (MvPolynomial.X (some i))
  have hd : threefold a b s = 0 := by
    have h : j (eqn a b) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    rw [eqn,threefold_map] at h
    exact h
  let g := MvPolynomial.aeval (R := F) s
  have hz : g (chowPoly a b 1 0 0 0) = 0 := by
    rw [threefold_polynomial,threefold_map]
    have he : g ∘ MvPolynomial.X = s := funext (MvPolynomial.aeval_X _)
    rw [he,hd]
  have hker : Ideal.span {chowPoly a b 1 0 0 0} ≤ RingHom.ker g :=
    (Ideal.span_singleton_le_iff_mem _).mpr hz
  let k : Three a b →ₐ[F] (Source F ⧸ family a b) :=
    Ideal.Quotient.liftₐ _ g (fun _ hx => hker hx)
  let t := j (MvPolynomial.X none)
  refine ⟨Polynomial.eval₂AlgHom k t (fun _ => Commute.all _ _),?_,?_⟩
  · change Polynomial.eval₂ k.toRingHom t Polynomial.X = _
    exact Polynomial.eval₂_X _ _
  intro i
  change Polynomial.eval₂ k.toRingHom t (Polynomial.C _) = _
  rw [Polynomial.eval₂_C]
  exact MvPolynomial.aeval_X _ _

theorem transport_zero {R : Type} [CommRing R] [Algebra F R] (f : Polynomial R →ₐ[F] A)
    (p : Polynomial R) : f Polynomial.X ∣ f p - f (Polynomial.C (p.eval 0)) := by
  have h := map_dvd f (Polynomial.X_sub_C_dvd_sub_C_eval (a := 0) (p := p))
  rwa [map_zero,sub_zero,map_sub] at h

theorem transport_one {R : Type} [CommRing R] [Algebra F R] (f : Polynomial R →ₐ[F] A)
    (p : Polynomial R) : f Polynomial.X - 1 ∣ f p - f (Polynomial.C (p.eval 1)) := by
  have h := map_dvd f (Polynomial.X_sub_C_dvd_sub_C_eval (a := 1) (p := p))
  rwa [map_one,map_sub,map_one,map_sub] at h

theorem exists_challenge {a b : F} (u v : Fin 4 → Polynomial (Three a b))
    (hstart : ∀ i, (u i).eval 0 = universal a b i)
    (hreg : (v 0).eval 0 = 1) (hend : (u 0).eval 1 = 1)
    (hquad : quad a b u v = 0) : Nonempty (Challenge a b) := by
  obtain ⟨f,hf,hs⟩ := incidence_chart a b
  refine ⟨{
    u := f ∘ u
    v := f (v 0)
    start := ?_
    regular := ?_
    stop := ?_
    factor := ?_ }⟩
  · intro i
    have h := transport_zero f (u i)
    rw [hf,hstart,hs] at h
    exact h
  · have h := transport_zero f (v 0)
    rw [hf,hreg,map_one,map_one] at h
    exact h
  · have h := transport_one f (u 0)
    rw [hf,hend,map_one,map_one] at h
    exact h
  intro D _ _ g h₁ h₂ h₃
  have h := (quad_map (g.comp f) a b u v).symm.trans
    ((congrArg (g.comp f) hquad).trans (map_zero _))
  simp only [quad,Function.comp_apply,AlgHom.comp_apply] at h h₁ h₂ h₃ ⊢
  simpa only [h₁,h₂,h₃,zero_mul,mul_zero,add_zero] using h

/-- An elementary obstruction to a polynomial singular-vector homotopy.
No smoothness, nonvanishing or generic-position hypothesis on the
intermediate vectors is required. -/
theorem no_path [CharP F 2] {a b : F} (ha : PurelyInsepQuadFormAniso a b)
    (hF : FinitePowers (Polynomial F)) (u v : Fin 4 → Polynomial (Three a b))
    (hstart : ∀ i, (u i).eval 0 = universal a b i)
    (hreg : (v 0).eval 0 = 1) (hend : (u 0).eval 1 = 1)
    (hquad : quad a b u v = 0) : False :=
  (no_challenge ha hF).false (exists_challenge u v hstart hreg hend hquad).some

end
end PhaseTwo.Parity
