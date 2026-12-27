import EvePairCover
import TargetBridgeQuotient

/-!
# One comparison on G × G

The first generic element is a representative, the second acts by inverse
translation. All equalities below are equalities of the released LRS.Hom.
In particular the right hand side uses a group product over the full
tensor algebra, including its possible nilpotents.
-/
namespace EvePair
open CharTwo CharTwo.OrbitOpen QuotAtlas TargetBridge TargetBridge.LRS Algebra.TensorProduct
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000

variable {K R A S Y D : Type} [Field K] [CommRing R] [Algebra K R]
    [CommRing A] [Algebra K A] [CommRing S] [Algebra K S]
    {G : AffineGroup K A} {X : G.AlgebraAction R} {j : R →ₐ[K] A}
    {hc : Covers j (charts j)} {J : G.SubgroupEquations}
    [TopologicalSpace Y] [TopologicalSpace D] {P : LRS K Y} {M : LRS K D}

abbrev representative (G : AffineGroup K A) : G.Point (A ⊗[K] A) := ⟨includeLeft⟩
abbrev actor (G : AffineGroup K A) : G.Point (A ⊗[K] A) := ⟨includeRight⟩

theorem parameter_map (hc : Covers j (charts j)) (x : G.Point S) :
    asMap ((parameter G hc).app x) = (asMap (⟨j,hc⟩ : Test K (charts j) A)).comp (Spec.map x.eval) :=
  (asMap_push (⟨j,hc⟩ : Test K (charts j) A) x.eval).symm

theorem generic_pair_pack (G : AffineGroup K A) (hc : Covers j (charts j)) :
    genericPair G hc = pack ((parameter G hc).app (representative G)) (actor G) := by
  apply Subtype.ext
  change Algebra.TensorProduct.map j (AlgHom.id K A) =
    productMap ((includeLeft (S := K)).comp j) includeRight
  apply Algebra.TensorProduct.ext'
  intro r a
  rw [map_tmul,productMap_apply_tmul,AlgHom.comp_apply,includeLeft_apply,
    includeRight_apply,tmul_mul_tmul,mul_one,one_mul]
  rfl

theorem pair_first (G : AffineGroup K A) (hc : Covers j (charts j)) :
    (OpenProduct.fst G (charts j)).comp (asMap (genericPair G hc)) =
      (asMap (⟨j,hc⟩ : Test K (charts j) A)).comp (Spec.map (representative G).eval) := by
  rw [generic_pair_pack,OpenProduct.fst_pack,parameter_map]

theorem pair_second (G : AffineGroup K A) (hc : Covers j (charts j)) :
    (OpenProduct.snd G (charts j)).comp (asMap (genericPair G hc)) = Spec.map (actor G).eval := by
  rw [generic_pair_pack,OpenProduct.snd_pack]

/-- After q the quotient action really is (x,g) ↦ π(g⁻¹ x). -/
theorem pair_action (m : Homogeneous J (parameter G hc)) (hj : X.Equivariant G.leftRegular j) :
    (OpenProduct.action X (action_preimage m hj)).comp (asMap (genericPair G hc)) =
      (asMap (⟨j,hc⟩ : Test K (charts j) A)).comp (Spec.map ((actor G)⁻¹ * representative G).eval) := by
  rw [generic_pair_pack,OpenProduct.inverse_convention m hj,m.act_map,parameter_map]

local notation "W" => openSpec K (zariski (charts j))
local notation "L" => openSpec K (zariski (overGroup G (charts j)))

variable {b : Binary P (Spec K A) M} {a : Hom M P}
    {i : Hom (openSpec K (zariski (charts j))) P}
    {k : Hom (openSpec K (zariski (overGroup G (charts j)))) M}

local notation "π" => asMap (Subtype.mk j hc : Test K (charts j) A)
local notation "q" => asMap (genericPair G hc)

/-- The two projections on W × G can themselves be checked on one pair.
The reverse direction uses cancellation into P and Spec A separately. -/
theorem projections_iff_pair (m : Homogeneous J (parameter G hc)) :
    (b.fst.comp k = i.comp (OpenProduct.fst G (charts j)) ∧
      b.snd.comp k = OpenProduct.snd G (charts j)) ↔
    k.comp q =
      b.pair ((i.comp π).comp (Spec.map (representative G).eval)) (Spec.map (actor G).eval) := by
  have l := congrArg (Hom.comp i) (pair_first G hc)
  have r := pair_second G hc
  constructor
  · rintro ⟨hl,hr⟩
    apply b.ext
    · exact (congrArg (fun t => Hom.comp t q) hl).trans (l.trans (b.left _ _).symm)
    exact (congrArg (fun t => Hom.comp t q) hr).trans (r.trans (b.right _ _).symm)
  intro e
  constructor
  · apply pair_detects_maps m P
    exact (congrArg (Hom.comp b.fst) e).trans ((b.left _ _).trans l.symm)
  apply pair_detects_maps m (Spec K A)
  exact (congrArg (Hom.comp b.snd) e).trans ((b.right _ _).trans r.symm)

/-- Uniqueness for the non-affine source comes from q and its affine
source. The product hypothesis alone was stated only on affine sources. -/
theorem product_ext (m : Homogeneous J (parameter G hc)) (b : Binary P (Spec K A) M)
    {k k' : Hom L M} (hl : b.fst.comp k = b.fst.comp k') (hr : b.snd.comp k = b.snd.comp k') :
    k = k' := by
  apply pair_detects_maps m M
  exact b.ext (congrArg (fun t => Hom.comp t q) hl) (congrArg (fun t => Hom.comp t q) hr)

theorem square_iff_pair (m : Homogeneous J (parameter G hc)) (hj : X.Equivariant G.leftRegular j)
    (hk : k.comp q =
      b.pair ((i.comp π).comp (Spec.map (representative G).eval)) (Spec.map (actor G).eval)) :
    a.comp k = i.comp (OpenProduct.action X (action_preimage m hj)) ↔
      a.comp (b.pair ((i.comp π).comp (Spec.map (representative G).eval)) (Spec.map (actor G).eval)) =
      (i.comp π).comp (Spec.map ((actor G)⁻¹ * representative G).eval) := by
  have e := congrArg (Hom.comp a) hk
  have d := congrArg (Hom.comp i) (pair_action m hj)
  exact ⟨fun h => e.symm.trans ((congrArg (fun t => Hom.comp t q) h).trans d),
    fun h => pair_detects_maps m P (e.trans (h.trans d.symm))⟩

/-- The exact remaining product obligation, isolated from the single
action check. No product arrow is an input to this equivalence. -/
theorem equivariant_iff_lift_and_pair (m : Homogeneous J (parameter G hc))
    (hj : X.Equivariant G.leftRegular j) (b : Binary P (Spec K A) M) (a : Hom M P) (i : Hom W P) :
    Equivariant X b a i ↔
      let F := i.comp π
      let x := representative G
      let g := actor G
      let H := b.pair (F.comp (Spec.map x.eval)) (Spec.map g.eval)
      (∃! k : Hom L M, k.comp q = H) ∧
      a.comp H = F.comp (Spec.map (g⁻¹ * x).eval) := by
  constructor
  · rintro ⟨_,k,l,r,e⟩
    have hk := (projections_iff_pair m).mp ⟨l,r⟩
    exact ⟨⟨k,hk,fun _ h => pair_detects_maps m M (h.trans hk.symm)⟩,
      (square_iff_pair m hj hk).mp e⟩
  rintro ⟨⟨k,hk,_⟩,e⟩
  obtain ⟨l,r⟩ := (projections_iff_pair m).mpr hk
  exact ⟨action_preimage m hj,k,l,r,(square_iff_pair m hj hk).mpr e⟩

/-- For a supplied product arrow, the original equivariance proposition
is equivalent to one identity between maps from Spec (A ⊗ A). -/
theorem equivariant_iff_universal_pair (m : Homogeneous J (parameter G hc))
    (hj : X.Equivariant G.leftRegular j)
    (l : b.fst.comp k = i.comp (OpenProduct.fst G (charts j)))
    (r : b.snd.comp k = OpenProduct.snd G (charts j)) (a : Hom M P) :
    Equivariant X b a i ↔
      let F := i.comp π
      let x := representative G
      let g := actor G
      a.comp (b.pair (F.comp (Spec.map x.eval)) (Spec.map g.eval)) =
        F.comp (Spec.map (g⁻¹ * x).eval) := by
  have hk := (projections_iff_pair m).mp ⟨l,r⟩
  exact ⟨fun h => ((equivariant_iff_lift_and_pair m hj b a i).mp h).2,
    fun e => ⟨action_preimage m hj,k,l,r,(square_iff_pair m hj hk).mpr e⟩⟩

#print axioms parameter_map
#print axioms generic_pair_pack
#print axioms pair_first
#print axioms pair_second
#print axioms pair_action
#print axioms projections_iff_pair
#print axioms product_ext
#print axioms square_iff_pair
#print axioms equivariant_iff_lift_and_pair
#print axioms equivariant_iff_universal_pair

end
end EvePair
