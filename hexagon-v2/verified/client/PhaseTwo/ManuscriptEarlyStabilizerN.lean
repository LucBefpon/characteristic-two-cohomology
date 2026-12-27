import CharTwo.SymbolSchemeOpposite
import CharTwo.HighestStabilizers

/-! # The unreduced Borel stabilizer of the cascade representative in Lemma 2.2 -/

namespace PhaseTwo.Manuscript.Stabilizer
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

abbrev points (H : Subgroup (G.Point K)) (R : Type) [CommRing R] [Algebra K R] :=
  ((Hull.incl H).point (R := R)).range

theorem hull_map {H D : Subgroup (G.Point K)} (f : G.Hom G)
    (h : ∀ g ∈ H, f.point g ∈ D) {x : G.Point R} (hx : x ∈ points H R) :
    f.point x ∈ points D R := by
  rw [points,Hull.points]
  intro a ha
  exact (Hull.points H _).mp hx (f.pull a) (fun y hy => ha (f.point y) (h y hy))

theorem hull_mono {H D : Subgroup (G.Point K)} (h : H ≤ D) :
    points H R ≤ points D R := by
  intro x hx
  rw [points,Hull.points]
  intro a ha
  exact (Hull.points H _).mp hx a (fun y hy => ha y (h hy))

theorem torus_plus (F : G.Flag) : points F.T.τ.range R ≤ points F.plus R :=
  hull_mono (by rw [← F.opposite]; exact inf_le_left)

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    (red : G.Reductive) (r : d.CascadeParameters)
include red

theorem conj_minus {x : G.Point R} (hx : x ∈ points F.plus R) :
    (conjugate r.n).point x ∈ points F.minus R := by
  apply hull_map _ _ hx
  intro y hy
  rw [conjugate_point]
  exact ((r.formulas red).opposite y).mp hy

theorem conj_chart (t : (Hull.scheme F.T.τ.range).Point R) :
    ∃ t' : (Hull.scheme F.T.τ.range).Point R,
      (Hull.incl _).point t' = (conjugate r.n).point ((Hull.incl _).point t) ∧
      ∀ a : F.P, (∏ i, (F.T.chartEquiv R t' i) ^ (a i)) =
        ∏ i, (F.T.chartEquiv R t i) ^ (d.w₀ a i) := by
  let T := F.T.τ.range
  have h : (conjugate r.n).point ((Hull.incl _).point t) ∈ points T R := by
    apply hull_map (H := T) _ _ (show (Hull.incl _).point t ∈ points T R from ⟨_,rfl⟩)
    rintro _ ⟨s,rfl⟩
    rw [conjugate_point]
    obtain ⟨u,hu,_⟩ := (r.formulas red).representative s
    exact ⟨u,hu.symm⟩
  obtain ⟨u,hu⟩ := h
  refine ⟨u,hu,fun a => Units.ext ?_⟩
  obtain ⟨b,hb⟩ := Hull.onto T (F.T.characterCoord a)
  change (Hull.incl T).pull b = F.T.characterCoord a at hb
  have hco : (Hull.incl T).pull ((conjugate r.n).pull b) = F.T.characterCoord (d.w₀ a) := by
    apply F.T.coord_ext
    intro s
    obtain ⟨s',hs',he⟩ := (r.formulas red).representative s
    rw [← Hom.point_eval,← Hom.point_eval,conjugate_point]
    change (r.n⁻¹ * F.T.τ s * r.n).eval b = _
    rw [hs']
    change (F.T.chartPoint s').eval ((Hull.incl T).pull b) = _
    rw [hb,F.T.chartPoint_eval,F.T.chartPoint_eval]
    exact congrArg Units.val (he a).symm
  change ((∏ i, F.T.chartOn R u i ^ a i : Rˣ) : R) =
    ((∏ i, F.T.chartOn R t i ^ d.w₀ a i : Rˣ) : R)
  rw [← F.T.chartOn_eval,← F.T.chartOn_eval,← hb,← hco,← Hom.point_eval,hu,
    Hom.point_eval,Hom.point_eval]

theorem commutes_iff (t : (Hull.scheme F.T.τ.range).Point R) :
    (conjugate r.n).point ((Hull.incl _).point t) = (Hull.incl _).point t ↔
      t ∈ Highest.T_w0_fixed F d R := by
  obtain ⟨u,hu,he⟩ := conj_chart red r t
  rw [← hu,(Hull.point_inj _).eq_iff]
  constructor
  · rintro rfl a
    exact (he a).symm
  intro ht
  apply (F.T.chartEquiv R).injective
  funext i
  have h := (he (Torus.chartIndex i)).trans (ht (Torus.chartIndex i))
  rwa [Torus.chartIndex_eval,Torus.chartIndex_eval] at h

/-- The first scheme equality of Lemma 2.2. The right side is the common
kernel of a − w₀ a for all characters a, evaluated on arbitrary test rings. -/
theorem lemma2_2_n (x : G.Point R) :
    (x ∈ points F.plus R ∧ (base R r.n)⁻¹ * x * base R r.n = x) ↔
      ∃ t ∈ Highest.T_w0_fixed F d R, (Hull.incl _).point t = x := by
  rw [← conjugate_point]
  constructor
  · rintro ⟨hx,he⟩
    have hm := conj_minus red r hx
    rw [he] at hm
    have h : x ∈ points F.T.τ.range R := (d.opposite_scheme red R).le ⟨hx,hm⟩
    obtain ⟨t,rfl⟩ := h
    exact ⟨t,(commutes_iff red r t).mp he,rfl⟩
  rintro ⟨t,ht,rfl⟩
  exact ⟨torus_plus F ⟨t,rfl⟩,(commutes_iff red r t).mpr ht⟩

end
end PhaseTwo.Manuscript.Stabilizer
