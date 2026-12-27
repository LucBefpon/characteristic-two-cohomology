import PhaseTwo.ABComplementScale

/-! # Scheme limits on arbitrary test algebras -/

namespace PhaseTwo.ABComplement
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Canonical
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
open CharTwo.AstraSprint.Levi
open scoped commutatorElement
open Polynomial CharTwo.Lattice Algebra.TensorProduct

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {r : ℕ} {T : G.Torus r} {η : Lattice r} {x y u v : G.Point K}
variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {w w' a b : G.Point R}
open PhaseTwo.Rep
variable {ρ : (splitTorus K 1).Hom G}


def start (ρ : (splitTorus K 1).Hom G) (z : Rˣ) := MulAut.conj (scale ρ R z)

theorem start_mul (ρ : (splitTorus K 1).Hom G) (z t : Rˣ) (w : G.Point R) :
    start ρ (z*t) w = start ρ z (start ρ t w) := by
  rw [start,start,start,map_mul,map_mul]
  rfl

theorem extend_start (ρ : (splitTorus K 1).Hom G) (z : Rˣ) (w : G.Point R) (f : R →ₐ[K] S) :
    Point.extend f (start ρ z w) =
      start ρ (Units.map f.toRingHom.toMonoidHom z) (Point.extend f w) := by
  simp only [start,MulAut.conj_apply,map_mul,map_inv,scale_extend]

/-- A polynomial family over R whose restriction to the punctured
line is conjugation by the cocharacter and whose value at zero is w'.
The identities are tested after every change of parameters. -/
def Path (ρ : (splitTorus K 1).Hom G) (w w' : G.Point R) (p : G.Point R[X]) : Prop :=
  ∀ {S : Type} [CommRing S] [Algebra K S] (f : R[X] →ₐ[K] S),
    (f X = 0 → Point.extend f p = Point.extend (f.comp CAlgHom) w') ∧
    ∀ z : Sˣ, f X = z → Point.extend f p = start ρ z (Point.extend (f.comp CAlgHom) w)

def LimitOver (ρ : (splitTorus K 1).Hom G) (w w' : G.Point R) : Prop :=
  ∃ p, Path ρ w w' p

theorem Path.value {p : G.Point R[X]} (h : Path ρ w w' p) (f : R →ₐ[K] S) (s : Sˣ) :
    Point.extend (atValue f s) p = start ρ s (Point.extend f w) := by
  rw [(h _).2 s (value_X f _),show (atValue f s).comp CAlgHom = f from
    AlgHom.ext (value_C f _)]

theorem Path.zero {p : G.Point R[X]} (h : Path ρ w w' p) :
    Point.extend (atValue (AlgHom.id K R) 0) p = w' := by
  rw [(h _).1 (value_X _ _),show (atValue (AlgHom.id K R) 0).comp CAlgHom = AlgHom.id K R
    from AlgHom.ext (value_C _ _)]
  rfl

theorem Path.unique {p q : G.Point R[X]} (h : Path ρ w w' p) (k : Path ρ w a q) :
    p = q := by
  apply path_ext
  intro S _ _ f s
  rw [h.value,k.value]

theorem LimitOver.unique (h : LimitOver ρ w w') (k : LimitOver ρ w a) : w' = a := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  obtain rfl := hp.unique hq
  exact hp.zero.symm.trans hq.zero

theorem LimitOver.mul (h : LimitOver ρ w w') (k : LimitOver ρ a b) :
    LimitOver ρ (w*a) (w'*b) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  refine ⟨p*q,?_⟩
  intro S _ _ f
  constructor
  · intro hf
    rw [map_mul,map_mul,(hp f).1 hf,(hq f).1 hf]
  intro z hf
  rw [map_mul,(hp f).2 z hf,(hq f).2 z hf,map_mul,map_mul]

theorem LimitOver.inv (h : LimitOver ρ w w') : LimitOver ρ w⁻¹ w'⁻¹ := by
  obtain ⟨p,hp⟩ := h
  refine ⟨p⁻¹,?_⟩
  intro S _ _ f
  constructor
  · intro hf
    rw [map_inv,map_inv,(hp f).1 hf]
  intro z hf
  rw [map_inv,(hp f).2 z hf,map_inv,map_inv]

theorem constant_limit (h : ABReview.Centralizes ρ w) : LimitOver ρ w w := by
  refine ⟨Point.extend CAlgHom w,?_⟩
  intro S _ _ f
  refine ⟨fun _ => rfl,fun z _ => ?_⟩
  rw [start,MulAut.conj_apply,centralizes_scale h,mul_inv_cancel_right]
  rfl

theorem LimitOver.one (ρ : (splitTorus K 1).Hom G) (R : Type) [CommRing R] [Algebra K R] :
    LimitOver ρ (1 : G.Point R) 1 :=
  constant_limit (by intro S _ _ f t; rw [map_one,one_mul,mul_one])

end
end PhaseTwo.ABComplement
