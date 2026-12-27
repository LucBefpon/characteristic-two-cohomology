import PhaseTwo.NormalOrbitSchur

/-! # Simultaneous costandard coordinates on one split height quotient -/

noncomputable section
namespace PhaseTwo.NormalOrbit
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K L A B U : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B] [CommRing U] [Algebra L U]
    {G : AffineGroup K A} {X : G.AlgebraAction B} {Y : (G.extendField L).AlgebraAction U}
    {F : (G.extendField L).Flag} {d : F.Data} {σ : (splitTorus K F.rank).Hom G}
    {f : B →+* U} {hb : Scalar.Extends K L f}
    (hs : ∀ t, (σ.scalarExtension L).point (UpperField.parameter K t) = F.T.τ t)
    [Algebra.FiniteType K A] [CharP L 2] [IsAlgClosed L]
    {red : G.Reductive} {m : ℤ}
open NormalSplit

open HeightField HeightKernel
variable [CharP K 2] (q : Level red X Y d m hb)

abbrev bound (red : G.Reductive) (X : G.AlgebraAction B) (m : ℤ) :=
  (height red X).space m

abbrev Layer (red : G.Reductive) (X : G.AlgebraAction B) (m : ℤ) :=
  Piece (bound red X (m-1)) (bound red X m)

abbrev Cell (q : Level red X Y d m hb) (i : q.labels) := ↥(induced d i.val.val)

def dispatch : bound red X m →ₗ[K] ((i : q.labels) → Fin 1 → Cell q i) :=
  LinearMap.pi fun i => LinearMap.pi fun _ =>
    ((q.map i).comp (bound red X m).subtype).codRestrict _ fun x => q.map_mem i x.property

theorem dispatch_ker (x : bound red X m) :
    dispatch q x = 0 ↔ x.val ∈ bound red X (m-1) := by
  unfold bound
  rw [← q.cut_empty,q.cut_iff]
  constructor
  · intro h
    exact ⟨x.property,fun i _ => congrArg Subtype.val (congrFun (congrFun h i) 0)⟩
  intro h
  exact funext fun i => funext fun _ => Subtype.ext (h.2 i (Finset.notMem_empty _))

theorem dispatch_pure (i : q.labels) (z : Cell q i) :
    ∃ x : bound red X m, (∀ k, dispatch q x i k = z) ∧ ∀ j ≠ i, ∀ k, dispatch q x j k = 0 := by
  classical
  obtain ⟨x,hx,he⟩ := q.lift_ground i {i.val} (Finset.mem_singleton_self _) z
  obtain ⟨hx',hh⟩ := (q.cut_iff _ _).mp hx
  refine ⟨⟨x,hx'⟩,fun _ => Subtype.ext he,fun j h _ =>
    Subtype.ext (hh j (fun hj => h (Subtype.ext (Finset.mem_singleton.mp hj))))⟩

theorem dispatch_onto : Function.Surjective (dispatch q) := by
  classical
  intro y
  choose x h₁ h₂ using fun i => dispatch_pure q i (y i 0)
  refine ⟨∑ i, x i,?_⟩
  funext i k
  rw [map_sum,Finset.sum_apply,Finset.sum_apply,Finset.sum_eq_single_of_mem i
    (Finset.mem_univ _),h₁,Subsingleton.elim k 0]
  exact fun j _ hj => h₂ j i (Ne.symm hj) k

def coordinates : Layer red X m ≃ₗ[K] ((i : q.labels) → Fin 1 → Cell q i) :=
  (Submodule.quotEquivOfEq _ _ (show (bound red X (m-1)).comap (bound red X m).subtype =
      (dispatch q).ker from Submodule.ext fun x => (dispatch_ker q x).symm)).trans
    (LinearMap.quotKerEquivOfSurjective (dispatch q) (dispatch_onto q))

theorem coordinates_project (x : bound red X m) :
    coordinates q (HeightKernel.project (bound red X (m-1)) (bound red X m) x) = dispatch q x := rfl

end PhaseTwo.NormalOrbit
