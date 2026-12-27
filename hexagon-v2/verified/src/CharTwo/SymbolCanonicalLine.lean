import CharTwo.SymbolCanonicalScheme
import CharTwo.VertexCanonicalLine

/-!
# The lowest nonzero piece and the generator line

For a connected nonnegative graded algebra the generator degree of a
free canonical module is forced. Every vector in this degree is a unique
scalar multiple of any chosen generator.
-/
namespace CharTwo.Canonical
noncomputable section
set_option autoImplicit false
variable {K R S : Type} [Field K] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
  {U : IndexedAlgebra K R ℤ} {V : IndexedAlgebra K S ℤ} {D : ℕ} {p q : ℤ}

namespace Generates
variable {w : Omega U D p} (hw : Generates w)
include hw

theorem below (L : Internal U) (hq : q < p) : Subsingleton (Omega U D q) := by
  suffices aux : ∀ i : ℤ, i < 0 → Subsingleton (Omega U D (i+p)) from
    Eq.mp (congrArg (fun j => Subsingleton (Omega U D j)) (sub_add_cancel q p))
      (aux (q-p) (by omega))
  intro i hi
  refine ⟨fun x y => ?_⟩
  obtain ⟨a,rfl⟩ := (hw.equiv i).surjective x
  obtain ⟨b,rfl⟩ := (hw.equiv i).surjective y
  exact congrArg (hw.equiv i) (Subtype.ext
    ((L.positive hi a.property).trans (L.positive hi b.property).symm))

variable [Nontrivial R]

theorem nonzero : w ≠ 0 := by
  intro he
  let a : U.space 0 := ⟨1,U.one⟩
  have hz : hw.equiv 0 a = 0 := by
    change omegaMul a w = 0
    rw [he]
    rfl
  have ha := (hw.equiv 0).injective (hz.trans (map_zero _).symm)
  exact one_ne_zero (congrArg Subtype.val ha)

theorem unique_degree (L : Internal U) {z : Omega U D q} (hz : Generates z) : p = q := by
  rcases lt_trichotomy p q with h | h | h
  · exact (hw.nonzero ((hz.below L h).elim _ _)).elim
  · exact h
  · exact (hz.nonzero ((hw.below L h).elim _ _)).elim

theorem scalar_bijective (h0 : ∀ x ∈ U.space 0, ∃ c : K, x = c • (1 : R)) :
    Function.Bijective (fun c : K => c • w) := by
  obtain ⟨b,hb⟩ := hw.line h0
  obtain ⟨a,ha⟩ := hb w
  have hn : a ≠ 0 := fun hz => hw.nonzero (by rw [ha,hz,zero_smul])
  refine ⟨smul_left_injective K hw.nonzero,fun z => ?_⟩
  obtain ⟨c,hc⟩ := hb z
  exact ⟨c/a,by change (c/a) • w = z; rw [ha,hc,smul_smul,div_mul_cancel₀ _ hn]⟩

theorem dimension_one (h0 : ∀ x ∈ U.space 0, ∃ c : K, x = c • (1 : R)) :
    Module.finrank K (Omega U D p) = 1 := by
  let e := LinearEquiv.ofBijective (LinearMap.toSpanSingleton K (Omega U D p) w)
    (hw.scalar_bijective h0)
  exact e.finrank_eq.symm.trans (Module.finrank_self K)

end Generates

theorem GradingEquiv.degree_zero (d : GradingEquiv U V)
    (h0 : ∀ x ∈ U.space 0, ∃ c : K, x = c • (1 : R)) :
    ∀ y ∈ V.space 0, ∃ c : K, y = c • (1 : S) := by
  intro y hy
  obtain ⟨x,rfl⟩ := d.e.surjective y
  obtain ⟨c,hc⟩ := h0 x ((d.mem 0 _).mp hy)
  exact ⟨c,by rw [hc,map_smul,map_one]⟩

/-- The nonzero degree-p generators form one scalar orbit.
All degrees below p vanish. -/
structure LowestLine (U : IndexedAlgebra K R ℤ) (D : ℕ) (p : ℤ) : Prop where
  below : ∀ q : ℤ, q < p → Subsingleton (Omega U D q)
  dimension : Module.finrank K (Omega U D p) = 1
  degree : ∀ q : ℤ, ∀ z : Omega U D q, Generates z → q = p
  scalars : ∀ w : Omega U D p, Generates w → Function.Bijective (fun c : K => c • w)

theorem Generates.lowest [Nontrivial R] {w : Omega U D p} (hw : Generates w) (L : Internal U)
    (h0 : ∀ x ∈ U.space 0, ∃ c : K, x = c • (1 : R)) : LowestLine U D p :=
  ⟨fun _ h => hw.below L h,hw.dimension_one h0,fun _ _ hz => hz.unique_degree L hw,
    fun _ hz => hz.scalar_bijective h0⟩

theorem GradingEquiv.lowest [Nontrivial R] (d : GradingEquiv U V)
    (L : Internal U) (h0 : ∀ x ∈ U.space 0, ∃ c : K, x = c • (1 : R))
    {w : Omega U D p} (hw : Generates w) : LowestLine V D p := by
  let := d.e.injective.nontrivial
  have := (d.generates hw)
  exact this.lowest (d.internal L) (d.degree_zero h0)

end
end CharTwo.Canonical
