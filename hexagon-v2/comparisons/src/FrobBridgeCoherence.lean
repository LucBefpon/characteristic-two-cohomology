import FrobBridgeRestriction
import QuotAtlasComposition

/-! Coherence for simultaneous subspaces.  The inclusion is monic and
determines the restriction on closed subspaces, hence all composites. -/
namespace FrobBridge
open CategoryTheory TopologicalSpace Char2Atlas QuotAtlas Space
noncomputable section
set_option autoImplicit false

namespace Space
variable {X Y : Space}

theorem app_heq {f g : X ⟶ Y} (h : f = g) : HEq f.app g.app := by
  subst g
  rfl

theorem LocalLift.mono {f : X ⟶ Y} (hf : LocalLift f) (hi : Function.Injective f.pt) : Mono f := by
  constructor
  rintro T ⟨p,hp,a,ha,la⟩ ⟨q,hq,b,hb,lb⟩ e
  have h : p = q := funext fun t => hi (congrArg (fun j : T ⟶ Y => j.pt t) e)
  subst q
  have happ := app_heq e
  have he := eq_of_heq happ
  apply hom_ext
  · rfl
  apply heq_of_eq
  change a = b
  funext U
  apply RingHom.ext
  intro s
  apply Modules.local_ext T.structureModule (U := preimage hp U)
  intro x
  obtain ⟨V,hv,i,t,ht⟩ := hf U s ⟨p x.val,x.property⟩
  refine ⟨preimage hp (preimage f.cont V),hv,preimage_le hp i,?_⟩
  change T.res (preimage_le hp i) (a U s) = T.res (preimage_le hp i) (b U s)
  rw [ha i, hb i, ht]
  exact DFunLike.congr_fun (congrFun he V) t

#print axioms LocalLift.mono
end Space

namespace Closed

variable {K E Q D Y X T : Type} [Field K] [CharP K 2] [Field E] [Algebra K E]
    [Field Q] [Algebra K Q] [Field D] [Algebra K D]
    [TopologicalSpace Y] [TopologicalSpace X] [TopologicalSpace T]
    {L : Y → Subalgebra K E} {M : X → Subalgebra K Q} {N : T → Subalgebra K D}
    [∀ y, IsLocalRing (L y)] [∀ x, IsLocalRing (M x)] [∀ t, IsLocalRing (N t)]
    {Z : Set Y} {W : Set X} {V : Set T}
    (r : Representatives L) (s : Representatives M) (u : Representatives N)
    (hz : IsClosed Z) (hw : IsClosed W) (hv : IsClosed V)
    (f : RingedMap L M) (g : RingedMap M N)
    (h : Set.MapsTo f.pt W Z) (k : Set.MapsTo g.pt V W)

theorem mono : Mono (embed r hz) := (lifts r hz).mono Subtype.val_injective

theorem restriction_id :
    restriction r r hz hz (unitMap L) (fun _ hx => hx) = 𝟙 (space r hz) := by
  let := mono r hz
  apply (cancel_mono (embed r hz)).mp
  exact restriction_square r r hz hz (unitMap L) (fun _ hx => hx)

theorem restriction_comp :
    restriction s u hw hv g k ≫ restriction r s hz hw f h =
    restriction r u hz hv (compose f g) (h.comp k) := by
  let := mono r hz
  apply (cancel_mono (embed r hz)).mp
  refine Eq.trans ?_ (restriction_square r u hz hv (compose f g) (h.comp k)).symm
  rw [Category.assoc, restriction_square, ← Category.assoc, restriction_square]
  rfl

def subspace {Z' : Set Y} (hz' : IsClosed Z') (i : Z' ⊆ Z) :
    space r hz' ⟶ space r hz :=
  restriction r r hz hz' (unitMap L) (fun _ hx => i hx)

theorem nested {Z' : Set Y} (hz' : IsClosed Z') (i : Z' ⊆ Z) {σ : Operator L 1}
    (hs : Preserves σ Z) (hs' : Preserves σ Z') :
    Along (subspace r hz hz' i) (induced r hz' hs') (induced r hz hs) := by
  apply restriction_along r r hz hz' (unitMap L) _ (induced_along r hz hs)
    (induced_along r hz' hs')
  exact (along_iff _ _ _).mpr fun _ _ => rfl

#print axioms mono
#print axioms restriction_id
#print axioms restriction_comp
#print axioms nested

end Closed
end
end FrobBridge
