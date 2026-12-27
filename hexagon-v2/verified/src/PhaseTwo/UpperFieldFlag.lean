import PhaseTwo.UpperFieldTransport

/-! # Flag transport for semilinear changes of the geometric ambient group -/

noncomputable section
namespace PhaseTwo.UpperField
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 590000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} {H : AffineGroup K B}
    {r : ℕ} {σ : K ≃+* K}
variable (p : Transport σ G H)

def Transport.chart (T : G.Torus r) : TorusPoints K r →* H.Point K :=
  p.points.toMonoidHom.comp (T.τ.comp (tuple σ).symm.toMonoidHom)

theorem Transport.chart_map (T : G.Torus r) (t : TorusPoints K r) :
    p.chart T (tuple σ t) = p.points (T.τ t) := by
  change p.points (T.τ ((tuple σ).symm _)) = _
  rw [MulEquiv.symm_apply_apply]

theorem Transport.chart_range (T : G.Torus r) : (p.chart T).range = p.homeo.sub T.τ.range := by
  apply Subgroup.ext
  intro x
  obtain ⟨g,rfl⟩ := p.points.surjective x
  rw [p.mem_sub]
  constructor
  · rintro ⟨t,ht⟩
    obtain ⟨t,rfl⟩ := (tuple σ).surjective t
    rw [p.chart_map] at ht
    exact ⟨t,p.points.injective ht⟩
  rintro ⟨t,rfl⟩
  exact ⟨_,p.chart_map T t⟩

def Transport.torus (T : G.Torus r) : H.Torus r where
  τ := p.chart T
  closed := by rw [p.chart_range]; exact p.homeo.closed T.closed
  regular b := by
    obtain ⟨a,ha⟩ := p.fromTarget b
    obtain ⟨S,c,h⟩ := T.regular a
    refine ⟨S,σ ∘ c,fun t => ?_⟩
    obtain ⟨t,rfl⟩ := (tuple σ).surjective t
    rw [p.chart_map,ha,h,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul,tuple_character]
    rfl
  coordinates i := by
    obtain ⟨a,ha⟩ := T.coordinates i
    obtain ⟨b,hb⟩ := p.toTarget a
    refine ⟨b,fun t => ?_⟩
    obtain ⟨t,rfl⟩ := (tuple σ).surjective t
    rw [p.chart_map,hb,ha]
    rfl

theorem Transport.torus_range (T : G.Torus r) : (p.torus T).τ.range = p.homeo.sub T.τ.range :=
  p.chart_range T

theorem Transport.maximal {T : G.Torus r} (h : T.Maximal) : (p.torus T).Maximal := by
  intro n S hs
  rw [p.torus_range] at hs ⊢
  have hr : (p.symm.torus S).τ.range = p.homeo.sub.symm S.τ.range :=
    p.symm.torus_range S
  have e := h (p.symm.torus S) (by rw [hr]; exact p.homeo.sub.le_symm_apply.mpr hs)
  rw [← e,hr,OrderIso.apply_symm_apply]

abbrev Transport.flag (F : G.Flag) : H.Flag where
  rank := F.rank
  T := p.torus F.T
  maximal := p.maximal F.maximal
  plus := p.homeo.sub F.plus
  minus := p.homeo.sub F.minus
  positive := p.homeo.borel F.positive
  negative := p.homeo.borel F.negative
  opposite := by rw [← map_inf,F.opposite,p.torus_range]

theorem Transport.flag_chart (F : G.Flag) (t : TorusPoints K F.rank) :
    (p.flag F).T.τ (tuple σ t) = p.points (F.T.τ t) := p.chart_map _ _

theorem Transport.flag_plus (F : G.Flag) (x : G.Point K) :
    p.points x ∈ (p.flag F).plus ↔ x ∈ F.plus := p.mem_sub _ _

theorem Transport.flag_upper (F : G.Flag) (x : G.Point K) :
    p.points x ∈ (p.flag F).U ↔ x ∈ F.U := by
  change (_ ∈ (p.flag F).plus ∧ ∃ n : ℕ, p.points x ^ (2 ^ n : ℕ) = 1) ↔
    (_ ∈ F.plus ∧ ∃ n : ℕ, x ^ (2 ^ n : ℕ) = 1)
  simp only [p.flag_plus,← map_pow,map_eq_one_iff _ p.points.injective]

end PhaseTwo.UpperField
