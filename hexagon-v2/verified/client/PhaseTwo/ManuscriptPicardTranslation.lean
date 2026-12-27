import PhaseTwo.ManuscriptPicardUScalar

/-!
# The trace fiber and stability under the connected kernel

Only the implication from the defining trace equations to membership
in the reduced unipotent variety is taken from the geometric theory.
The converse, preservation under the connected kernel, and descent of
the action to the ground field are proved here.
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

def TraceCut (p : ℕ) (H : AffineGroup K B) : Prop :=
  ∀ (T : Type) [CommRing T] [Algebra K T] (x : H.Point T), TraceFiber x → On p x

def Preserves (p : ℕ) (j : N.Hom H) : Prop :=
  ∀ (T : Type) [CommRing T] [Algebra K T] (z : N.Point T) (x : H.Point T),
    On p x → On p (j.point z * x)

theorem Central.base (h : Central j) (L : Type) [Field L] [Algebra K L] :
    Central (j.scalarExtension L) := by
  intro T _ _ z
  let : Algebra K T := Algebra.compHom T (algebraMap K L)
  let : IsScalarTower K L T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  apply Subgroup.mem_center_iff.mpr
  intro g
  apply (H.restrictPoint L T).injective
  rw [map_mul,map_mul,j.scalarExtension_point L]
  exact Subgroup.mem_center_iff.mp (h T _) _

theorem Infinitesimal.base (h : Infinitesimal N) (L : Type) [Field L] [Algebra K L] :
    Infinitesimal (N.extendField L) := by
  intro E _ _ _ x
  let : Algebra K E := Algebra.compHom E (algebraMap K L)
  let : IsScalarTower K L E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  apply (N.restrictPoint L E).injective
  rw [map_one]
  exact h E _

theorem Cover.infinitesimal (h : Cover π) : Infinitesimal (connected π h.finite).scheme := by
  intro L _ _ _ x
  have hl := ((inclusion_range h.finite _).mp
    (show (inclusion π h.finite).point x ∈ ((inclusion π h.finite).point (R := L)).range from
    ⟨x,rfl⟩)).2
  apply (inclusion_closed h.finite).injective
  rw [map_one]
  exact hl L (AlgHom.id K L)

theorem Cover.central_connected (h : Cover π) : Central (inclusion π h.finite) :=
  fun T _ _ z => h.central T _ (inclusion_ker h.finite z)

variable [Fact p.Prime] [CharP K p]

theorem Power.trace [IsReduced T] {x : H.Point T} (h : Power p x) : TraceFiber x := by
  intro V _ _ ρ ι _ _ d
  obtain ⟨n,hn⟩ := h
  have hnil : IsNilpotent (ρ.pointMatrix d T x - 1) := by
    exact ⟨p^n,by rw [difference_power (K := K) (ρ.pointMatrix d T x) n,
      ← map_pow,hn,map_one,sub_self]⟩
  have he := (Matrix.isNilpotent_trace_of_isNilpotent hnil).eq_zero
  rwa [Matrix.trace_sub,Matrix.trace_one,sub_eq_zero] at he

variable [Algebra.FiniteType K B]

theorem On.trace {x : H.Point T} (h : On p x) : TraceFiber x := by
  obtain ⟨g,rfl⟩ := h
  let := coord_reduced p H
  exact (point_power (AlgHom.id K (Coord p H))).trace.extend g

theorem preserves [IsReduced (L ⊗[K] Coord p H)]
    (hc : Central j) (hn : Infinitesimal N) (hs : Diagonal (N.extendField L))
    (hd : (H.extendField L).separating) (hp : Paths (H.extendField L))
    (he : TraceCut p (H.extendField L)) : Preserves p j := by
  intro T _ _ z x hx
  obtain ⟨g,rfl⟩ := hx
  let S := L ⊗[K] T
  let u := up (K := K) (A := T) L
  let z' := (N.restrictPoint L S).symm (Point.extend u z)
  let f := Scalar.extend L (u.comp g)
  let := charP_of_injective_algebraMap (algebraMap K L).injective p
  have h := (he _ _ (translated hd hp (hc.base L) (hn.base L) hs
    (geometric_power (p := p) (G := H) L) z' f)).restrictField (G := H)
  rw [map_mul,j.scalarExtension_point L,show f = _ from rfl,geometric_extend,
    MulEquiv.apply_symm_apply,MulEquiv.apply_symm_apply,
    point_comp] at h
  apply On.reflect (j := u) (up_injective (K := K) L)
  rw [map_mul]
  exact h

theorem Cover.preserves [IsAlgClosed L] [IsReduced (L ⊗[K] B)]
    [IsReduced (L ⊗[K] Coord p H)] (h : Cover π) (hp : Paths (H.extendField L))
    (he : TraceCut p (H.extendField L)) : Preserves p (inclusion π h.finite) :=
  Unipotent.preserves h.central_connected h.infinitesimal (h.diagonal_connected L)
    (H.extendField L).separating_of_reduced hp he

end PhaseTwo.ManuscriptPicard.Unipotent
