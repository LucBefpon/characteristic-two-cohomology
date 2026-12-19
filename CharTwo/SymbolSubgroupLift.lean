import CharTwo.SymbolJetOrigin

/-!
# Lifting finite jets on connected subgroups over the generic field

Translate a jet at the identity by the generic point. Its reduction
is now injective on the subgroup domain, so it extends to the fraction
field. Lift that field map over the square-zero step and translate
back. No smoothness of a subgroup is assumed.
-/
namespace CharTwo.AffineGroup
open Symbol Symbol.Jets
noncomputable section
set_option autoImplicit false

variable {K A L : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {B : Subgroup (G.Point K)}
  [Field L] [Algebra K L] {n : ℕ}

theorem InSubgroup.lift_generic [hI : (vanishIdeal (B : Set (G.Point K))).IsPrime]
    (hn : 0 < n) {x : G.Point (Trunc L n)} (hx : InSubgroup B x)
    (he : ∀ a, origin K L hn (x.eval a) = 0 ↔ a ∈ vanishIdeal (B : Set (G.Point K))) :
    ∃ y : G.Point (Trunc L (n+1)), InSubgroup B y ∧ Point.extend (truncate K n) y = x := by
  let I := vanishIdeal (B : Set (G.Point K))
  let q := Ideal.Quotient.mkₐ K I
  let R := A ⧸ I
  let f : R →ₐ[K] Trunc L n := Ideal.Quotient.liftₐ I x.eval hx
  have hi : Function.Injective ((origin K L hn).comp f) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro r hr
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mkₐ_surjective K I r
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((he a).mp hr)
  obtain ⟨g,hg⟩ := Jets.extend_generic hn f hi
  obtain ⟨w,hw⟩ := FieldLift.lift (fun c : K => IsAlgClosed.exists_pow_nat_eq c
      (show 0 < 2 by decide)) (truncate_surjective (K := K) n) (truncate_kernel hn) g
  let j := (IsScalarTower.toAlgHom K R (FractionRing R)).comp q
  refine ⟨⟨w.comp j⟩,?_,?_⟩
  · intro a ha
    have hh : q a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
    change w (algebraMap R (FractionRing R) (q a)) = 0
    rw [hh,map_zero,map_zero]
  · apply Point.ext
    apply AlgHom.ext
    intro a
    exact (DFunLike.congr_fun hw (j a)).trans (hg (q a))

theorem InSubgroup.lift_at_one [hI : (vanishIdeal (B : Set (G.Point K))).IsPrime]
    (hn : 0 < n) (η : G.Point L)
    (hη : ∀ a, η.eval a = 0 ↔ a ∈ vanishIdeal (B : Set (G.Point K)))
    {x : G.Point (Trunc L n)} (hx : InSubgroup B x)
    (he : Point.extend (origin K L hn) x = 1) :
    ∃ y : G.Point (Trunc L (n+1)), InSubgroup B y ∧ Point.extend (truncate K n) y = x := by
  have hu : InSubgroup B η := fun a => (hη a).mpr
  let z (m : ℕ) := Point.extend (constant K L m) η
  have h₁ : Point.extend (origin K L hn) (z n * x) = η := by
    rw [map_mul,he,mul_one]
    exact Point.ext (AlgHom.ext fun _ => origin_constant _ hn _)
  have h₂ : Point.extend (truncate K n) (z (n+1)) = z n := rfl
  obtain ⟨y,hy,hy'⟩ := ((hu.extend (constant K L n)).mul hx).lift_generic hn (fun a => by
    change (Point.extend (origin K L hn) (z n*x)).eval a = 0 ↔ _
    rw [h₁,hη])
  refine ⟨(z (n+1))⁻¹*y,(hu.extend (constant K L _)).inv.mul hy,?_⟩
  rw [map_mul,map_inv,h₂,hy']
  exact inv_mul_cancel_left _ _

end
end CharTwo.AffineGroup
