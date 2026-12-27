import PhaseTwo.ManuscriptOrbitLieInfFixed

/-!
# Expansion over the joint constants

At each step write a regular function as (a − x Da) + x Da,
where Dx = 1 and D² = 0. Both coefficients belong to ker D.
Commutation keeps the coefficients in all previously imposed kernels.
The resulting generators come from ambient linear coordinates.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.LieTranslation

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


open CharTwo.Lattice CharTwo.Geometric CharTwo.Stabilizer
open _root_.PhaseTwo.Chart _root_.PhaseTwo.Residual
open CharTwo.Extension.WeylInvolutions CharTwo.Symbol CharTwo.Highest

variable {U : Y.SubgroupEquations} {J H : Subgroup (Y.Point K)} {f : Y.Point K}
    {r : ℕ} {T : Y.Torus r} {t : TorusPoints K r}
    {I : Ideal R} {g : Y.Point R} {v : Y.lie}

open CharTwo.Symbol.Jets
open CharTwo.AstraSprint.Levi CharTwo.Extension.Splitting CharTwo.Extension.FaceData
variable {F : Y.Flag} {d : F.Data} {n : Y.Point K} {w : F.P ≃ₗ[ℤ] F.P}
    {FD : D.Flag} {dD : FD.Data} {ι : D.Hom Y} {e : FD.P ≃ₗ[ℤ] F.P}

open _root_.PhaseTwo.ManuscriptLate.ConeDescent
open CharTwo.Extension.FaceCartan CharTwo.Extension Module
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    [Algebra.FiniteType K B] [Algebra.FiniteType K C]
    {redY : Y.Reductive} {red : G.Reductive} {y : Null Y} {x : Null G}
    {J₀ : Finset F.P}

open CharTwo.AstraSprint.TheoremD _root_.PhaseTwo.DefectGood
open CharTwo.OrbitOpen

open CharTwo.AffineGroup.Cartier
variable {L : Subalgebra K A} {q : Frame y (minus π F w)} {a : A}

structure StableRing (q : Frame y (minus π F w)) (redY : Y.Reductive)
    (L : Subalgebra K A) : Prop where
  lower : ordinary redY y ≤ L
  upper : L ≤ normal redY y
  stable : ∀ i, ∀ a ∈ L, field Y (q.lift i) a ∈ L

omit [Algebra.FiniteType K C] in
theorem stable_ordinary (q : Frame y (minus π F w)) (redY : Y.Reductive)
    (hπ : CentralIsogeny π) : StableRing q redY (ordinary redY y) :=
  ⟨le_rfl,ordinary_le redY y,fun i _ => field_ordinary redY hπ (q.mem i).1⟩

omit [Algebra.FiniteType K C] in
theorem stable_normal (q : Frame y (minus π F w)) (redY : Y.Reductive)
    (hπ : CentralIsogeny π) : StableRing q redY (normal redY y) :=
  ⟨ordinary_le redY y,le_rfl,fun i _ => field_normal redY hπ (q.mem i).1⟩

def coeffMap (redY : Y.Reductive) (q : Frame y (minus π F w)) (i : Fin q.size) :
    A →ₗ[K] A :=
  LinearMap.id - (LinearMap.mul K A (linearValue redY y (q.form i))).comp (field Y (q.lift i))

omit [IsAlgClosed K] [Algebra.FiniteType K C] in
theorem coeffMap_apply (redY : Y.Reductive) (q : Frame y (minus π F w)) (i : Fin q.size)
    (a : A) : coeffMap redY q i a =
      a - linearValue redY y (q.form i) * field Y (q.lift i) a := rfl

omit [Algebra.FiniteType K C] in
theorem linear_mem (hL : StableRing q redY L) (f : Module.Dual K Y.lie) :
    linearValue redY y f ∈ L := hL.lower ⟨_,rfl⟩

omit [Algebra.FiniteType K C] in
theorem coeffMap_mem (hL : StableRing q redY L) (i : Fin q.size) (ha : a ∈ L) :
    coeffMap redY q i a ∈ L :=
  L.sub_mem ha (L.mul_mem (linear_mem hL _) (hL.stable i a ha))

omit [Algebra.FiniteType K C] in
theorem split_fixed (hπ : CentralIsogeny π) (hL : StableRing q redY L)
    (i j : Fin q.size) (ha : a ∈ L) (h : j = i ∨ field Y (q.lift j) a = 0) :
    field Y (q.lift j) (coeffMap redY q i a) = 0 ∧
    field Y (q.lift j) (field Y (q.lift i) a) = 0 := by
  have he : field Y (q.lift j) (field Y (q.lift i) a) = 0 := by
    rcases h with rfl|h
    · exact square_normal redY hπ (q.mem _).1 (hL.upper ha)
    rw [field_commute redY hπ (q.mem j).1 (q.mem i).1 (hL.upper ha),h,map_zero]
  refine ⟨?_,he⟩
  rw [coeffMap_apply,map_sub,field_product,he,mul_zero,zero_add,q.delta redY hπ]
  by_cases hij : i = j
  · rw [ite_eq_left hij,hij,mul_one,sub_self]
  rw [ite_eq_right hij,mul_zero,h.resolve_left (Ne.symm hij),sub_self]

omit [Algebra.FiniteType K C] in
theorem expansion (hπ : CentralIsogeny π) (hL : StableRing q redY L) (s : Finset (Fin q.size)) :
    ∃ (I : Type) (_ : Fintype I) (b : I → Y.Cone) (p : I → A →ₗ[K] A),
      (∃ i, p i 1 = 1) ∧ (∀ i, ∀ a ∈ L, p i a ∈ L ∧ ∀ j ∈ s, field Y (q.lift j) (p i a) = 0) ∧
      (∀ i z, (∀ j, field Y (q.lift j) z = 0) → ∀ a, p i (z*a) = z * p i a) ∧
      ∀ a ∈ L, ∑ i, p i a * pull redY y (b i) = a := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨Unit,inferInstance,fun _ => 1,fun _ => LinearMap.id,⟨(),rfl⟩,
      fun _ _ ha => ⟨ha,fun j hj => (Finset.notMem_empty j hj).elim⟩,
      fun _ _ _ _ => rfl,fun _ _ => by simp⟩
  | @insert i s hi ih =>
    obtain ⟨I,fi,b,p,⟨k,hk⟩,hp,hz,he⟩ := ih
    let D := field Y (q.lift i)
    let f := Y.polyD.restrict (Y.model.linear (q.form i))
    let b' : I ⊕ I → Y.Cone := Sum.elim b (fun j => f * b j)
    let p' : I ⊕ I → A →ₗ[K] A := Sum.elim
      (fun j => (coeffMap redY q i).comp (p j)) (fun j => D.comp (p j))
    refine ⟨I ⊕ I,inferInstance,b',p',⟨Sum.inl k,?_⟩,?_,?_,?_⟩
    · change coeffMap redY q i (p k 1) = _
      rw [hk,coeffMap_apply,show field Y (q.lift i) 1 = 0 from
        (Y.rightRegular.deriv _).map_one_eq_zero,mul_zero,sub_zero]
    · have part (t : I) (a) (ha : a ∈ L) (j) (hj : j ∈ insert i s) :=
        split_fixed hπ hL i j (hp t a ha).1 ((Finset.mem_insert.mp hj).imp_right
          ((hp t a ha).2 j))
      rintro (t|t) a ha
      · exact ⟨coeffMap_mem hL i (hp t a ha).1,fun j hj => (part t a ha j hj).1⟩
      exact ⟨hL.stable i _ (hp t a ha).1,fun j hj => (part t a ha j hj).2⟩
    · rintro (t|t) z h a
      · change coeffMap redY q i (p t (z*a)) = z * coeffMap redY q i (p t a)
        rw [hz t z h,coeffMap_apply,coeffMap_apply,field_product,h,mul_zero,add_zero]
        ring
      change field Y (q.lift i) (p t (z*a)) = z * field Y (q.lift i) (p t a)
      rw [hz t z h,field_product,h,mul_zero,add_zero]
    intro a ha
    refine Eq.trans ?_ (he a ha)
    rw [Fintype.sum_sum_type,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    change coeffMap redY q i (p j a) * pull redY y (b j) +
      field Y (q.lift i) (p j a) * pull redY y (f * b j) = _
    rw [map_mul,coeffMap_apply,show pull redY y f = linearValue redY y (q.form i) from rfl]
    ring

end PhaseTwo.ManuscriptOrbit.LieTranslation
