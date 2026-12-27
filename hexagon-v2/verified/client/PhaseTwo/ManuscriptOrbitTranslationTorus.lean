import PhaseTwo.ManuscriptOrbitCharacters

/-!
# The finite translation characters from the ambient torus

A central point of square one factors through a maximal torus. On the
coordinate ring of the source, the restrictions of its characters
depend only on the lattice modulo two. Their span contains all
restrictions of ambient coordinate functions.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.Translation

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry CharTwo.Vertex
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.ManuscriptStabilizer
open scoped Classical TensorProduct
open Algebra.TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {K A B C R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {Y : AffineGroup K A} {D : AffineGroup K B} {G : AffineGroup K C}
    {z : Y.Point B} {π : Y.Hom G}

theorem MultiplicativePoint.at_one (h : MultiplicativePoint D z) :
    Point.extend D.ε z = 1 := by
  have hm := h K 1 1
  rw [one_mul,eq_comm,mul_eq_right] at hm
  have he : (1 : D.Point K).eval = D.ε :=
    AlgHom.ext fun a => (Point.one_eval a).trans (Algebra.algebraMap_self_apply _)
  rwa [he] at hm

theorem MultiplicativePoint.group (h : MultiplicativePoint D z)
    {a : A} (ha : Y.GroupLike a) : D.GroupLike (z.eval a) := by
  let χ : D.NaturalCharacter := {
    hom R _ _ := {
      toFun u := ha.character R (Point.extend u.eval z)
      map_one' := by
        have hm := h R 1 1
        rw [one_mul,eq_comm,mul_eq_right] at hm
        rw [hm,map_one]
      map_mul' := fun u v => by rw [h R u v,map_mul] }
    natural _ _ := Units.ext rfl }
  exact χ.groupLike_universal

theorem finite_characters {r : ℕ} (t : CharTwo.Lattice r → B)
    (hm : ∀ i j, t (i+j) = t i * t j) (hs : ∀ i, t i * t i = 1) :
    ∃ s : Finset B, ∀ b, b ∈ s ↔ ∃ i, t i = b := by
  choose u hu using (OrbitLattice.reduce_surjective (ι := Fin r))
  refine ⟨Finset.univ.image (fun v => t (u v)),fun b => ?_⟩
  rw [Finset.mem_image]
  constructor
  · rintro ⟨v,_,rfl⟩
    exact ⟨_,rfl⟩
  rintro ⟨i,rfl⟩
  let v := OrbitLattice.reduce i
  refine ⟨v,Finset.mem_univ _,?_⟩
  have he : OrbitLattice.reduce (u v - i) = 0 := by
    funext j
    change ((u v j - i j : ℤ) : ZMod 2) = 0
    rw [Int.cast_sub,sub_eq_zero]
    exact congrFun (hu v) j
  obtain ⟨j,hj⟩ := (OrbitLattice.reduce_zero _).mp he
  obtain h := sub_eq_iff_eq_add.mp hj
  rw [h,hm,hm,hs,one_mul]

theorem torus_weights {r : ℕ} (T : Y.Torus r) (h : MultiplicativePoint D z)
    (hz : z*z = 1) (ht : z ∈ ((Hull.incl T.τ.range).point (R := B)).range) :
    Nonempty (Weights D z) := by
  obtain ⟨v,rfl⟩ := ht
  have hv : MultiplicativePoint D v := by
    intro R _ _ u w
    apply Hull.point_inj T.τ.range
    rw [map_mul]
    exact h R u w
  have hs : v*v = 1 := Hull.point_inj _ (by rw [map_mul,map_one,hz])
  let t := fun i => v.eval (T.characterCoord i)
  have ht (i j) : t (i+j) = t i * t j := by
    rw [show t (i+j) = v.eval (T.characterCoord (i+j)) from rfl,T.characterCoord_add,map_mul]
  have ht₂ (i) : t i * t i = 1 := by
    rw [show t = _ from rfl,← (T.characterCoord_groupLike i).eval_mul,hs,
      (T.characterCoord_groupLike i).eval_one]
  obtain ⟨s,hmem⟩ := finite_characters t ht ht₂
  have h0 : t 0 = 1 := by
    change v.eval (T.characterCoord 0) = _
    rw [T.characterCoord_zero,map_one]
  refine ⟨⟨s,(hmem 1).mpr ⟨0,h0⟩,
    ?_,?_,?_,?_,?_⟩⟩
  · intro b hb
    obtain ⟨i,rfl⟩ := (hmem b).mp hb
    exact hv.group (T.characterCoord_groupLike i)
  · intro b hb
    obtain ⟨i,rfl⟩ := (hmem b).mp hb
    exact ⟨T.charLift i,rfl⟩
  · intro b hb
    obtain ⟨i,rfl⟩ := (hmem b).mp hb
    exact ht₂ i
  · intro a ha b hb
    obtain ⟨i,rfl⟩ := (hmem a).mp ha
    obtain ⟨j,rfl⟩ := (hmem b).mp hb
    exact (hmem _).mpr ⟨i+j,ht i j⟩
  intro a
  obtain ⟨q,hq⟩ := T.laurentMap_surjective (Hull.π T.τ.range a)
  change v.eval (Hull.π T.τ.range a) ∈ _
  have hq' : T.laurentMap q =
      ∑ i ∈ q.coeff.support, q.coeff i • T.characterCoord i := by
    rw [Torus.laurentMap,AddMonoidAlgebra.lift_apply,Finsupp.sum]
    rfl
  rw [← hq,hq',map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ((hmem _).mpr ⟨i,rfl⟩))

theorem central_average [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A]
    (redY : Y.Reductive) (h : MultiplicativePoint D z)
    (hz : z*z = 1) (hc : z ∈ Subgroup.center (Y.Point B)) : Nonempty (Average D z) := by
  obtain ⟨F⟩ := flag_existence K Y redY
  have ht := centralizer_torus redY F.maximal (x := z)
    (fun _ => (Subgroup.mem_center_iff.mp hc _).symm)
  rw [Torus.splitMap_range] at ht
  obtain ⟨w⟩ := torus_weights _ h hz ht
  exact w.average

end PhaseTwo.ManuscriptOrbit.Translation
