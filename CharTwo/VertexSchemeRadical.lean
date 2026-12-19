import CharTwo.VertexSchemeRetraction

/-!
# Scheme-theoretic kernel of the Borel retraction

The contracted subgroup is the kernel over every algebra, and the
multiplication morphism from the torus times this kernel is a
bijection on every algebra. Both statements hold for either sign of
the cocharacter defining the Borel.
-/
namespace CharTwo.AffineGroup.Torus
noncomputable section
set_option autoImplicit false
variable {K A S : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [CommRing S] [Algebra K S] {G : AffineGroup K A}
    {B : Subgroup (G.Point K)} {r : ℕ} {T : G.Torus r}
    {η : Lattice r} (h : B = T.half η)

def torusInto : (Hull.scheme T.τ.range).Hom (Hull.scheme B) :=
  Hull.along (by rw [h];exact T.torus_half _)

def risingInto : (Hull.scheme (T.rising η)).Hom (Hull.scheme B) :=
  Hull.along (by rw [h];exact T.rising_half _)

omit [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem torusInto_incl (t : (Hull.scheme T.τ.range).Point S) :
    (Hull.incl B).point ((torusInto h).point t) = (Hull.incl T.τ.range).point t := rfl

omit [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem risingInto_incl (u : (Hull.scheme (T.rising η)).Point S) :
    (Hull.incl B).point ((risingInto h).point u) = (Hull.incl (T.rising η)).point u := rfl

theorem schemeProjection_torus (t : (Hull.scheme T.τ.range).Point S) :
    (schemeProjection h).point ((torusInto h).point t) = t :=
  projection_torus h _ t

theorem schemeProjection_rising (u : (Hull.scheme (T.rising η)).Point S) :
    (schemeProjection h).point ((risingInto h).point u) = 1 :=
  projection_rising h _ u

theorem schemeProjection_surjective :
    Function.Surjective ((schemeProjection h).point (R := S)) :=
  fun t => ⟨(torusInto h).point t,schemeProjection_torus h t⟩

theorem schemeProjection_kernel (x : (Hull.scheme B).Point S) :
    (schemeProjection h).point x = 1 ↔
      ∃ u : (Hull.scheme (T.rising η)).Point S, (risingInto h).point u = x := by
  constructor
  · intro he
    have hk := projection_part h x
    rw [he,map_one,inv_one,one_mul] at hk
    exact ⟨Hull.lift _ hk,Hull.point_inj B rfl⟩
  rintro ⟨u,rfl⟩
  exact schemeProjection_rising h u

theorem schemeProjection_exact :
    ((schemeProjection h).point (R := S)).ker = ((risingInto h).point (R := S)).range := by
  apply Subgroup.ext
  intro x
  exact schemeProjection_kernel h x

theorem schemeProjection_split :
    Function.Bijective (fun x : (Hull.scheme T.τ.range).Point S ×
        (Hull.scheme (T.rising η)).Point S =>
      (torusInto h).point x.1 * (risingInto h).point x.2) := by
  constructor
  · rintro ⟨s,u⟩ ⟨t,v⟩ he
    change (torusInto h).point s * (risingInto h).point u =
      (torusInto h).point t * (risingInto h).point v at he
    have e := congrArg (schemeProjection h).point he
    rw [map_mul,map_mul,schemeProjection_torus,schemeProjection_torus,
      schemeProjection_rising,schemeProjection_rising,mul_one,mul_one] at e
    subst t
    have hu : u = v := Hull.point_inj (T.rising η)
      (congrArg (Hull.incl B).point (mul_left_cancel he))
    rw [hu]
  intro x
  let t := (schemeProjection h).point x
  have he : (schemeProjection h).point (((torusInto h).point t)⁻¹ * x) = 1 := by
    rw [map_mul,map_inv,schemeProjection_torus]
    exact inv_mul_cancel t
  obtain ⟨u,hu⟩ := (schemeProjection_kernel h _).mp he
  refine ⟨(t,u),?_⟩
  change (torusInto h).point t * (risingInto h).point u = x
  rw [hu,mul_inv_cancel_left]

end
end CharTwo.AffineGroup.Torus
