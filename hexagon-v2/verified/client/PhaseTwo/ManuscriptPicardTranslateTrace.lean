import PhaseTwo.ManuscriptPicardCentralTrace

/-!
# Central translations preserve every defining trace

Taking a coefficient of the generic central element gives an operator
commuting with the unipotent matrix. Its product with the nilpotent
difference from the identity has zero trace over the reduced base. This
argument retains the nilpotents in the group acting by translation.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000

open CharTwo CharTwo.AffineGroup Algebra.TensorProduct

variable {K L A B C R T : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing T] [Algebra K T]
    {G : AffineGroup K A} {H : AffineGroup K B} {N : AffineGroup K C}
    {π : H.Hom G} {j : N.Hom H} {p : ℕ}

def TraceFiber (x : H.Point T) : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module K V] (ρ : H.Representation V)
    (ι : Type) [Fintype ι] [DecidableEq ι] (d : Module.Basis ι K V),
    (ρ.pointMatrix d T x).trace = (Fintype.card ι : T)

theorem TraceFiber.extend {x : H.Point R} (h : TraceFiber x) (f : R →ₐ[K] T) :
    TraceFiber (Point.extend f x) := by
  intro V _ _ ρ ι _ _ d
  rw [ρ.pointMatrix_extend,← AddMonoidHom.map_trace,h V ρ ι d,map_natCast]

namespace Block

variable {V ι : Type} [AddCommGroup V] [Module K V] [Fintype ι] [DecidableEq ι]
    (ρ : H.Representation V) (d : Module.Basis ι K V)

omit [DecidableEq ι] in
theorem slice_product (μ : C →ₗ[K] K) (Z : Matrix ι ι C) (Y : Matrix ι ι R) :
    CharTwo.slice μ ((Z.map (includeLeft : C →ₐ[K] C ⊗[K] R)) *
      (Y.map (includeRight : R →ₐ[K] C ⊗[K] R))).trace =
      (((Z.map μ).map (algebraMap K R)) * Y).trace := by
  rw [AddMonoidHom.map_trace]
  apply congrArg Matrix.trace
  ext i k
  simp only [Matrix.mul_apply,Matrix.map_apply,includeLeft_apply,includeRight_apply,
    tmul_mul_tmul,mul_one,one_mul,map_sum,slice_tmul,Algebra.smul_def]

variable [Fact p.Prime] [CharP K p]

theorem trace_mul [IsReduced R] (hj : Central j) (μ : C →ₗ[K] K) {x : H.Point R}
    (hx : Power p x) :
    ((((universal ρ d j).map μ).map (algebraMap K R)) * ρ.pointMatrix d R x).trace =
      (((universal ρ d j).map μ).map (algebraMap K R)).trace := by
  let X := ρ.pointMatrix d R x
  let P := ((universal ρ d j).map μ).map (algebraMap K R)
  have hc : Commute P (X - 1) := (show Commute P X from central ρ d hj μ x).sub_right
    (Commute.one_right P)
  obtain ⟨n,hn⟩ := hx
  have hnil : IsNilpotent (X - 1) := by
    refine ⟨p^n,?_⟩
    rw [difference_power (K := K) X n,show X = _ from rfl,← map_pow,hn,map_one,sub_self]
  have he := (Matrix.isNilpotent_trace_of_isNilpotent (hc.isNilpotent_mul_left hnil)).eq_zero
  rwa [mul_sub,mul_one,Matrix.trace_sub,sub_eq_zero] at he

end Block

variable [Fact p.Prime] [CharP K p]

theorem generic_translated [IsReduced R] (hd : H.separating) (hp : Paths H)
    (hj : Central j) (hn : Infinitesimal N) (hs : Diagonal N)
    {x : H.Point R} (hx : Power p x) :
    TraceFiber (j.point (⟨includeLeft⟩ : N.Point (C ⊗[K] R)) * Point.extend includeRight x) := by
  obtain ⟨s⟩ := hs.spectrum
  intro V _ _ ρ ι _ _ d
  rw [map_mul]
  change ((Block.universal ρ d j).map (includeLeft : C →ₐ[K] C ⊗[K] R) *
    (ρ.pointMatrix d R x).map (includeRight : R →ₐ[K] C ⊗[K] R)).trace = _
  apply CharTwo.slice_ext
  intro μ
  rw [Block.slice_product,Block.trace_mul ρ d hj μ hx,← AddMonoidHom.map_trace,
    ← AddMonoidHom.map_trace,Block.trace_central ρ d hd hp hj hn s]
  rw [show (Fintype.card ι : C ⊗[K] R) = (Fintype.card ι : C) ⊗ₜ[K] (1:R) from
    (map_natCast (includeLeft : C →ₐ[K] C ⊗[K] R) _).symm,
    slice_tmul,Algebra.smul_def,mul_one]

theorem translated [IsReduced R] (hd : H.separating) (hp : Paths H)
    (hj : Central j) (hn : Infinitesimal N) (hs : Diagonal N)
    {x : H.Point R} (hx : Power p x) (z : N.Point T) (g : R →ₐ[K] T) :
    TraceFiber (j.point z * Point.extend g x) := by
  let f := productMap z.eval g
  let z' : N.Point (C ⊗[K] R) := ⟨includeLeft⟩
  have he : Point.extend f z' = z := by
    apply Point.ext
    apply AlgHom.ext
    intro c
    change productMap z.eval g (c ⊗ₜ[K] (1:R)) = _
    rw [productMap_apply_tmul,map_one,mul_one]
  have he' : Point.extend f (Point.extend includeRight x) = Point.extend g x := by
    apply Point.ext
    apply AlgHom.ext
    intro b
    change productMap z.eval g ((1:C) ⊗ₜ[K] x.eval b) = _
    rw [productMap_apply_tmul,map_one,one_mul]
    rfl
  have h := (generic_translated hd hp hj hn hs hx).extend f
  rw [map_mul,he',show Point.extend f (j.point z') = j.point z from congrArg j.point he] at h
  exact h

end PhaseTwo.ManuscriptPicard.Unipotent
