import PhaseTwo.ManuscriptPicardMatrix

/-!
# Vanishing of nontrivial central weights in the trace

The compressed determinant is a unit on the group and hence one by
polynomial paths. On the connected kernel this forces the trace of each
nontrivial projector to be zero. This proves the required dimension
divisibility in the ground field without dividing by a group order.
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

def Infinitesimal (N : AffineGroup K C) : Prop :=
  ∀ (L : Type) [Field L] [Algebra K L] [IsAlgClosed L] (x : N.Point L), x = 1

theorem Infinitesimal.nil {b : C} (h : Infinitesimal N) (hb : N.GroupLike b) :
    IsNilpotent (b-1) := by
  apply geometric_nilpotent (K := K)
  intro L _ _ _ f
  have he : f b = 1 := by
    change (⟨f⟩ : N.Point L).eval b = 1
    rw [h L ⟨f⟩,hb.eval_one]
  rw [map_sub,he,map_one,sub_self]

namespace Block

variable {V ι : Type} [AddCommGroup V] [Module K V] [Fintype ι] [DecidableEq ι]
    (ρ : H.Representation V) (d : Module.Basis ι K V)

theorem determinant (hd : H.separating) (hp : Paths H)
    (P : Matrix ι ι K) (hi : P*P = P)
    (hc : P.map (algebraMap K B) * ρ.pointMatrix d B H.generic =
      ρ.pointMatrix d B H.generic * P.map (algebraMap K B)) (g : H.Point T) :
    (compressed (P.map (algebraMap K T)) (ρ.pointMatrix d T g)).det = 1 := by
  let Q := P.map (algebraMap K B)
  let X := ρ.pointMatrix d B H.generic
  let Y := ρ.pointMatrix d B H.generic⁻¹
  let a := (compressed Q X).det
  have hi' : Q * Q = Q := by
    let m : Matrix ι ι K →+* Matrix ι ι B := (algebraMap K B).mapMatrix
    exact (map_mul m P P).symm.trans (congrArg m hi)
  have hx : X * Y = 1 := by rw [show X = _ from rfl,show Y = _ from rfl,← map_mul,mul_inv_cancel,map_one]
  have hu : IsUnit a := by
    have he : a * (compressed Q Y).det = 1 := by
      dsimp only [a]
      rw [← Matrix.det_mul,← compressed_mul hi' hc.symm,hx,compressed_one,Matrix.det_one]
    exact ⟨⟨a,_,he,(mul_comm _ _).trans he⟩,rfl⟩
  have eval (R : Type) [CommRing R] [Algebra K R] (z : H.Point R) :
      z.eval a = (compressed (P.map (algebraMap K R)) (ρ.pointMatrix d R z)).det := by
    have e : z.eval.toRingHom.mapMatrix Q = P.map (algebraMap K R) := by
      ext i k
      exact z.eval.commutes _
    change z.eval.toRingHom _ = _
    dsimp only [a]
    rw [RingHom.map_det,compressed_map,e]
    rfl
  have he : H.ε a = 1 := by
    change (1 : H.Point K).eval a = 1
    rw [eval,map_one,compressed_one,Matrix.det_one]
  rw [← eval,hp.constant hd hu,he,map_one,map_one]

theorem trace_projection (hd : H.separating) (hp : Paths H)
    (hj : Central j) (hn : Infinitesimal N) (s : Spectrum N) {b : C} (hb : b ∈ s.s)
    (hne : b ≠ 1) : ((universal ρ d j).map (s.atWeight b)).trace = 0 := by
  let μ := s.atWeight b
  let P := (universal ρ d j).map μ
  let Q := P.map (algebraMap K C)
  have he : Q * universal ρ d j = b • Q := eigen ρ d s hb
  have hq : compressed Q (universal ρ d j) = 1 + (b-1) • Q := by
    rw [compressed,he,sub_smul,one_smul]
    abel
  refine trace_zero (hn.nil (s.group _ hb)) (sub_ne_zero.mpr hne) P ?_
  rw [← hq]
  exact determinant ρ d hd hp P (projection ρ d s hb) (central ρ d hj μ H.generic)
    (j.point N.generic)

theorem trace_central (hd : H.separating) (hp : Paths H)
    (hj : Central j) (hn : Infinitesimal N) (s : Spectrum N) :
    (universal ρ d j).trace = (Fintype.card ι : C) := by
  have he : (universal ρ d j).trace = algebraMap K C (N.ε (universal ρ d j).trace) := by
    apply s.constant
    intro b hb hne
    rw [AddMonoidHom.map_trace]
    exact trace_projection ρ d hd hp hj hn s hb hne
  have hq : (universal ρ d j).map N.ε = ρ.pointMatrix d K (j.point 1) := by
    have e : Point.extend N.ε N.generic = 1 := rfl
    rw [← e]
    rfl
  conv_lhs => rw [he,AddMonoidHom.map_trace,hq,map_one,map_one,Matrix.trace_one,map_natCast]

end Block
end PhaseTwo.ManuscriptPicard.Unipotent
