import CharTwo.BarAlternateRestrictionHomotopy
import CharTwo.BarAlternateGrading
import CharTwo.BarRestriction

/-!
# Existence and canonical restriction along any augmented morphism

The comparison is available between every pair of resolutions. The
induced map on homogeneous classes is independent of this construction
and can be computed with any morphism of the two augmented complexes.
-/

namespace CharTwo.Bar.Alternate.Restriction
noncomputable section
open Resolution
set_option autoImplicit false

variable {K A B : Type} [Field K] [Ring A] [Algebra K A] [Ring B] [Algebra K B]
  {ε : A →ₐ[K] K} {θ : B →ₐ[K] K} (F : A →ₐ[K] B)
  (R : Model θ) (S : Model ε)

namespace Comparison

variable {F R S} {R' : Model θ} {S' : Model ε} (u : Comparison F R S)

def pre (a : R'.Comparison R) : Comparison F R' S where
  map := u.map.comp (a.map.restrictScalars K)
  linear b x := by
    change u.map (a.map (F b • x)) = b • u.map (a.map x)
    rw [map_smul,u.linear b _]
  chain x := (u.chain _).trans (congrArg u.map (a.chain x))
  degree n x hx := u.degree n _ (a.degree n x hx)
  start c := (congrArg u.map (a.start c)).trans (u.start c)

def post (b : S.Comparison S') : Comparison F R S' where
  map := (b.map.restrictScalars K).comp u.map
  linear a x := by
    change b.map (u.map (F a • x)) = a • b.map (u.map x)
    rw [u.linear a _,map_smul]
  chain x := (b.chain _).trans (congrArg b.map (u.chain x))
  degree n x hx := b.degree n _ (u.degree n x hx)
  start c := (congrArg b.map (u.start c)).trans (b.start c)

theorem onCycle_pre (a : R'.Comparison R) (hF : ∀ x, θ (F x) = ε x)
    {q : ℕ} (z : R'.Z q) :
    (u.pre a).onCycle hF z = u.onCycle hF (a.onCycles z) := rfl

theorem onCycle_post (b : S.Comparison S') (hF : ∀ x, θ (F x) = ε x)
    {q : ℕ} (z : R.Z q) :
    (u.post b).onCycle hF z = b.onCycles (u.onCycle hF z) := rfl

end Comparison

variable [CharP K 2] [Module.Finite K A] [Module.Finite K B] (hF : ∀ a, θ (F a) = ε a)

def normalized : Comparison F (standard θ) (standard ε) where
  map := restrictI F hF
  linear a x := restrictI_act F hF x a
  chain x := (restrictI_differential F hF x).symm
  degree n _ hx := restrictI_degree F hF n hx
  start := restrictI_start F hF

def compare : Comparison F R S :=
  ((normalized F hF).pre (R.compare (standard θ))).post ((standard ε).compare S)

def transport : R.Ext →ₐ[K] S.Ext :=
  (derived S).toAlgHom.comp ((restrictExt F hF).comp (derived R).symm.toAlgHom)

theorem transport_derived (x : Ext θ) :
    transport F R S hF (derived R x) = derived S (restrictExt F hF x) := by
  change derived S (restrictExt F hF ((derived R).symm (derived R x))) = _
  rw [AlgEquiv.symm_apply_apply]

theorem transport_bar (x : augmented θ) :
    transport F R S hF (bar R x) = bar S (augmentedMap F hF x) :=
  (transport_derived F R S hF (extEquiv θ x)).trans
    (congrArg (derived S) (restrictExt_natural F hF x))

theorem transport_degree {q : ℕ} {x : R.Ext} (hx : x ∈ R.grade q) :
    transport F R S hF x ∈ S.grade q := by
  rw [← bar_degree] at hx ⊢
  obtain ⟨y,hy,rfl⟩ := hx
  exact ⟨_,map_mem_degree _ hy,(transport_bar F R S hF _).symm⟩

local notation "P" => augmentationMap F hF

theorem normalized_barCycle {q : ℕ} (z : cycles K (V θ)) (hz : z.val ∈ piece K (V θ) q) :
    (normalized F hF).onCycle hF (barCycle z hz) =
      barCycle (mapCycles P z) (cochainMap_mem P hz) := by
  apply Subtype.ext
  ext c
  exact (restrictI_lift F hF z.val (start θ (retag θ c)).val).trans
    (congrArg (lift ε (cochainMap P z.val)) (restrictI_start F hF (val ε c)))

theorem natural (u : Comparison F R S) {q : ℕ} (z : R.Z q) :
    transport F R S hF (R.fromHom q (R.classOf q z)) =
      S.fromHom q (S.classOf q (u.onCycle hF z)) := by
  let a := (standard θ).compare R
  let b := (standard ε).compare S
  obtain ⟨w,hw,he⟩ := cohomology_representative R a (R.classOf q z)
  rw [← he,← u.moves_boundaries hF _ _ he,← u.onCycle_pre,
    (u.pre a).independent ((normalized F hF).post b) hF,Comparison.onCycle_post,
    normalized_barCycle,fromHom_barCycle]
  exact (transport_bar F R S hF _).trans
    (fromHom_barCycle S b (mapCycles P w) (cochainMap_mem P hw)).symm

end
end CharTwo.Bar.Alternate.Restriction
