import QuotAtlasDiagonal

/-! Separation of the chosen principal atlas, by the equations of the
relative tensor product inside each ordinary product. -/
namespace QuotAtlas
open TopologicalSpace PrimeSpectrum Char2Atlas CharTwo.AffineGroup CharTwo.OrbitOpen
open Algebra.TensorProduct
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 960000

variable {K R E : Type} [Field K] [CommRing R] [Algebra K R] [Field E] [Algebra K E]
    [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
    {T B : Subalgebra K E} [Algebra R T] [IsScalarTower R T E]
    [Algebra R B] [IsScalarTower R B E] {U : Set R} {b c : R}

def differences (R : Type) [CommRing R] (T B : Subalgebra K E) [Algebra R T] [Algebra R B] :
    Set (T ⊗[K] B) :=
  Set.range fun r : R => includeLeft (S := K) (algebraMap R T r) - includeRight (algebraMap R B r)

theorem chart_diagonal (hb : b ∈ U) (hc : c ∈ U)
    [IsLocalization.Away b T] [IsLocalization.Away c B] [IsScalarTower K R T]
    [∀ x, IsLocalRing (openRings K E U x)] :
    (affineChart U b hb T).diagonal (affineChart U c hc B) =
      zeroLocus (differences R T B) := by
  let a := affineChart U b hb T
  let d := affineChart U c hc B
  let L := openRings K E U
  ext q
  constructor
  · rintro ⟨x,hx,hx',rfl⟩ _ ⟨r,rfl⟩
    let i := Subalgebra.inclusion (a.le_at hx)
    let k := Subalgebra.inclusion (d.le_at hx')
    change productMap i k (includeLeft (S := K) (algebraMap R T r) -
      includeRight (algebraMap R B r)) ∈ IsLocalRing.maximalIdeal (L x)
    have e : i (algebraMap R T r) = k (algebraMap R B r) :=
      (included_coord (p := x.val) (a.le_at hx) r).trans
        (included_coord (p := x.val) (d.le_at hx') r).symm
    rw [map_sub,product_left,product_right,e,sub_self]
    exact Ideal.zero_mem _
  intro hq
  let l : T →ₐ[K] T ⊗[K] B := includeLeft
  let r : B →ₐ[K] T ⊗[K] B := includeRight
  let p := comap l.toRingHom q
  let s := comap r.toRingHom q
  have he : a.pt p = d.pt s := by
    apply Subtype.ext
    apply PrimeSpectrum.ext
    ext z
    change l (algebraMap R T z) ∈ q.asIdeal ↔ r (algebraMap R B z) ∈ q.asIdeal
    have h : l (algebraMap R T z) - r (algebraMap R B z) ∈ q.asIdeal := hq ⟨z,rfl⟩
    obtain ⟨M,_,_,v,hv⟩ := residue_test K q
    rw [←hv,map_sub,sub_eq_zero] at h
    rw [←hv,←hv,h]
  have ha := a.mem_domain p
  have hd : a.pt p ∈ d.domain := he.symm ▸ d.mem_domain s
  let := Base.localRings K R E
  refine ⟨a.pt p,ha,hd,?_⟩
  exact diagonal_criterion (p := (a.pt p).val) b c (a.le_at ha) (d.le_at hd) q
    (fun z => hq ⟨z,rfl⟩) (fun _ => Iff.rfl)

theorem chart_closed (hb : b ∈ U) (hc : c ∈ U)
    [IsLocalization.Away b T] [IsLocalization.Away c B] [IsScalarTower K R T]
    [∀ x, IsLocalRing (openRings K E U x)] :
    IsClosed ((affineChart U b hb T).diagonal (affineChart U c hc B)) := by
  rw [chart_diagonal hb hc]
  exact isClosed_zeroLocus _

#print axioms chart_diagonal
#print axioms chart_closed

end
end QuotAtlas
