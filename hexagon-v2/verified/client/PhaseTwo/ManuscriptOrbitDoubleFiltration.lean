import PhaseTwo.ManuscriptOrbitDoubleOrder
import PhaseTwo.ManuscriptOrbitDoubleParameters

/-!
# The representation-theoretic height filtration of a paired closure

Each coefficient of the extended Rees algebra is tested in the height
filtration of the group-side invariant algebra. On the Lie side the
projection to every polynomial degree preserves the same stages.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.Double

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Vertex CharTwo.Vertex.FRegular CharTwo.FamilyFields
open CharTwo.Extension.TangentAndRees CharTwo.Extension.ConstantRees
open CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan CharTwo.Extension.OrbitGeometry
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Clauses
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000

variable {K L R S : Type} [Field K] [Field L] [Algebra K L] [CommRing R] [Algebra K R]
    [CommRing S] [Algebra K S]

variable {A : Type} [CommRing A] [Algebra K A] [CharP K 2] [IsAlgClosed K]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {J : Finset F.P} {red : G.Reductive} {x : Null G}

open _root_.PhaseTwo.Rep

open CharTwo.ExtensionA204.FaceAndDoubleRees CharTwo.AffineGroup.AlgebraAction
open _root_.PhaseTwo.HeightField

abbrev lie (red : G.Reductive) (x : Null G) :=
  firstUntwist (lieAct red x) red.smooth

abbrev group (red : G.Reductive) (x : Null G) :=
  firstUntwist (groupAction red x) red.smooth

theorem proj_act (red : G.Reductive) (x : Null G) (q : ℕ) (g : G.Point K)
    (y : Untwist K (lieRing red x)) :
    (internal red x).proj q ((lie red x).rep.onPoints g y) =
      (lie red x).rep.onPoints g ((internal red x).proj q y) := by
  obtain ⟨a,rfl⟩ := (Untwist.of K _).surjective y
  obtain ⟨v,rfl⟩ := fromExt_surj red x a
  rw [act_rep,act_rep,internal_proj]
  unfold lie firstUntwist
  rw [untwist_act,untwist_act,Untwist.val_of,Untwist.val_of]
  change (internal red x).proj q (Untwist.of K _ ((onLieRing red x).act g (fromExt red x v))) =
    Untwist.of K _ ((onLieRing red x).act g (fromExt red x ((firstExtNatGrading G).proj q v)))
  rw [Equivariant.on_act (fromExt_rational red x),Equivariant.on_act (fromExt_rational red x),internal_proj]
  exact congrArg (fun a => Untwist.of K _ (fromExt red x a)) (extInternal_proj_act g q v)

def stages (red : G.Reductive) (d : F.Data) (x : Null G) : HeightFiltration (internal red x) where
  W m := d.W (lie red x).rep m
  mono _ _ h := d.W_mono _ (Int.ofNat_le.mpr h)
  one_mem := d.W_one (lie red x)
  mul_mem {m n _ _} hx hy := by
    rw [Nat.cast_add]
    exact d.W_mul (lie red x) hx hy
  exhaustive a := by
    obtain ⟨m,hm⟩ := d.W_exhaustive (lie red x).rep a
    exact ⟨m.toNat,d.W_mono _ (Int.self_le_toNat m) hm⟩
  compat _ q _ h := (d.split (lie red x).rep).level_map (d.split (lie red x).rep)
    ((internal red x).proj q) (proj_act red x q) h

theorem stages_eq (red : G.Reductive) (d : F.Data) (x : Null G) :
    (stages red d x).toIncreasing = d.heightFiltration (lie red x) := by
  obtain ⟨_,⟨_,hl,_⟩,_⟩ := paired_face.{0} red d x
  obtain ⟨r⟩ := hl.graded
  apply increasing_ext
  intro m
  by_cases hm : 0 ≤ m
  · obtain ⟨j,rfl⟩ := Int.eq_ofNat_of_zero_le hm
    exact nonneg (stages red d x) j
  change (if 0 ≤ m then (stages red d x).W m.toNat else ⊥) = _
  rw [ite_eq_right hm]
  exact (bot_unique ((d.heightFiltration (lie red x)).mono (show m ≤ -1 by omega)
    |>.trans (le_of_eq r.bottom))).symm

variable {e : lieRing red x ≃ₐ[K] groupRing red x}

theorem equivariant (he : RestrictedSplitting red x e) (g : G.Point K)
    (a : Untwist K (lieRing red x)) :
    twistEquiv e ((lie red x).rep.onPoints g a) = (group red x).rep.onPoints g (twistEquiv e a) := by
  rw [act_rep,act_rep]
  unfold lie group firstUntwist
  rw [untwist_act,untwist_act]
  exact congrArg (Untwist.of K _) (Equivariant.on_act he.equiv g a.val).symm

theorem target (he : RestrictedSplitting red x e) (d : F.Data) (m : ℕ)
    (a : Untwist K (groupRing red x)) :
    a ∈ (stages red d x).onTarget (twistEquiv e) m ↔ a ∈ d.W (group red x).rep m := by
  rw [HeightFiltration.mem_onTarget_iff]
  constructor
  · intro h
    have ht := (d.split (lie red x).rep).level_map (d.split (group red x).rep)
      (twistEquiv e).toLinearMap (equivariant he) (m := m) h
    change twistEquiv e ((twistEquiv e).symm a) ∈ d.W (group red x).rep m at ht
    rwa [AlgEquiv.apply_symm_apply] at ht
  intro h
  apply (d.split (group red x).rep).level_map (d.split (lie red x).rep)
    (twistEquiv e).symm.toLinearMap _ h
  intro g b
  apply (twistEquiv e).injective
  change twistEquiv e ((twistEquiv e).symm _) = twistEquiv e ((lie red x).rep.onPoints g ((twistEquiv e).symm b))
  rw [equivariant he,AlgEquiv.apply_symm_apply,AlgEquiv.apply_symm_apply]

theorem family_height (he : RestrictedSplitting red x e) (d : F.Data) (m : ℕ)
    (p : Family.Rees K ((internal red x).inducedFilt (twistEquiv e))) :
    p ∈ (stages red d x).reesHeight (twistEquiv e) m ↔
      ∀ i : ℤ, p.val.coeff i ∈ d.W (group red x).rep m :=
  forall_congr' fun i => target he d m (p.val.coeff i)

end PhaseTwo.ManuscriptOrbit.Double
