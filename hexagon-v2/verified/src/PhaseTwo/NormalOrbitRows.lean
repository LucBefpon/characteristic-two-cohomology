import PhaseTwo.NormalOrbitDispatch

/-! # A row decomposition with ordinary split group actions -/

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

open Isotypic

abbrev LayerPair (red : G.Reductive) (X : G.AlgebraAction B) (m : ℤ) :=
  Pair X.rep (bound red X (m-1)) (bound red X m)

def layerPair (red : G.Reductive) (X : G.AlgebraAction B) (m : ℤ) :
    LayerPair red X m :=
  Classical.choice (pair_exists (height_stable red X (m-1)) (height_stable red X m))

theorem act_exists (i : q.labels) :
    ∃ V : G.Representation (Cell q i), V.Intertwines G.leftRegular.rep
      (induced d i.val.val).subtype := by
  let v := q.factor i ∅ (Finset.notMem_empty _)
  apply G.leftRegular.rep.induce _ (Submodule.subtype_injective _)
  intro u x
  rw [Submodule.range_subtype]
  exact v.target u _ x.property

def cellAction (i : q.labels) : G.Representation (Cell q i) := (act_exists q i).choose

theorem cell_test (i : q.labels) :
    (cellAction q i).TestMap G.leftRegular.rep (induced d i.val.val).subtype :=
  (Representation.intertwines_test _ _ _).mp (act_exists q i).choose_spec

variable (v : LayerPair red X m)

theorem coordinates_action (u : G.Dual) (x : Layer red X m) (i : q.labels) (k : Fin 1) :
    coordinates q (v.layer.action u x) i k =
      (cellAction q i).action u (coordinates q x i k) := by
  obtain ⟨x,rfl⟩ := project_onto (bound red X (m-1)) (bound red X m) x
  rw [v.act_project,coordinates_project,coordinates_project]
  apply Subtype.ext
  change q.map i (v.level.action u x).val = _
  rw [v.act_level,q.map_act]
  exact (Bar.FiniteGroup.intertwines_all _ _ _).mp (act_exists q i).choose_spec u
    (dispatch q x i k)

def rows : Rows v.layer (↥q.labels) (Cell q) (fun _ => 1) where
  positive _ := Nat.one_pos
  nontrivial i := nontrivial hs red i.val
  act := cellAction q
  e := coordinates q
  equivariant := coordinates_action q v
  orth i j h := zero hs (cell_test q i) (cell_test q j) red
    ((q.ht i.val i.property).trans (q.ht j.val j.property).symm)
    (fun e => h (Subtype.ext (Subtype.ext e)))
  scalar i := scalar hs (cell_test q i) red

include hs q in
theorem layer_finite : Module.Finite K (Layer red X m) := by
  let : ∀ i : q.labels, Module.Finite K (Cell q i) := fun i => (section_rank hs red d i.val.val).1
  exact Module.Finite.equiv (coordinates q).symm

end PhaseTwo.NormalOrbit
