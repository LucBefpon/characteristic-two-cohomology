import PhaseTwo.RepCFacePair
import CharTwo.HighestCycles

/-!
# Recovering the torus stabilizer from a surviving face

At an open Borel representative a highest vector survives precisely when
its value there is nonzero. Its character is then trivial on the stabilizer.
Conversely the surviving characters detect the whole torus stabilizer.
-/

noncomputable section
namespace PhaseTwo.Rep

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Vertex
open CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan CharTwo.Extension.OrbitGeometry
open _root_.PhaseTwo.Orbit
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 150000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data} {J : Finset F.P}

open CharTwo.Extension
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
universe u

open CharTwo.AffineGroup.AlgebraAction CharTwo.Highest
open CharTwo.Extension.Integration CharTwo.Extension.Splitting

variable {red : G.Reductive} {x : Null G} {a : F.P}

theorem highest_evaluation (hb : BorelDenseAt red.smooth F x.property)
    (v : (G.cupUntwist red.smooth).upperFixed F)
    (hv : v.val ∈ d.weight (G.cupUntwist red.smooth).rep a) :
    lieU red x v.val ≠ 0 ↔ coneEval x.val x.property (G.evalH v.val.val) ≠ 0 := by
  have hu := (mem_cupUntwist_upperFixed red.smooth F v.val).mp v.property
  have hw := (mem_cupUntwist_weight red.smooth d a v.val).mp hv
  constructor
  · intro hn he
    apply hn
    change cupL red x v.val.val = 0
    apply Subtype.ext
    rw [cupL_apply,Subalgebra.coe_zero,quotient_orbit_iff red.smooth]
    apply hb
    intro u h t ht
    obtain ⟨s,rfl⟩ := ht
    have hχ := (d.eig_iff G.cupAction.rep).mp hw s
    rw [G.cupAction.act_rep] at hχ
    rw [orbitAt_eval,mul_inv_rev,inv_inv,inv_inv,Equivariant.on_act (G.evalH_rational red.smooth),
      G.cupAction.act_mul,AlgHom.comp_apply,show G.cupAction.act u _ = _ from hu u h,hχ,
      map_smul,map_smul,he,smul_zero]
  intro hn hz
  have e := congrArg (fun z : Untwist K (lieRing red x) => atRep x.property z.val.val) hz
  exact hn (e.trans (map_zero (atRep x.property)))

theorem highest_character (hb : BorelDenseAt red.smooth F x.property)
    (v : (G.cupUntwist red.smooth).upperFixed F)
    (hv : v.val ∈ d.weight (G.cupUntwist red.smooth).rep a) (hn : lieU red x v.val ≠ 0)
    (t : TorusPoints K F.rank) (hf : localAd (F.T.τ t) x.val = x.val) :
    character a t = 1 := by
  have hx := (highest_evaluation (red := red) hb v hv).mp hn
  have hw := (d.eig_iff G.cupAction.rep).mp
    ((mem_cupUntwist_weight red.smooth d a v.val).mp hv) t
  rw [G.cupAction.act_rep,character_add,Units.val_mul] at hw
  have hi : localAd (F.T.τ t)⁻¹ x.val = x.val := by
    calc
      _ = localAd (F.T.τ t)⁻¹ (localAd (F.T.τ t) x.val) := congrArg _ hf.symm
      _ = _ := by rw [← localAd_mul,inv_mul_cancel,localAd_one]
  have e := coneEval_translate red.smooth x.val x.property (F.T.τ t)⁻¹ x.property hi
  have ee := DFunLike.congr_fun e (G.evalH v.val.val)
  rw [inv_inv,AlgHom.comp_apply,Equivariant.on_act (G.evalH_rational red.smooth),
    hw,map_smul,map_smul,smul_eq_mul] at ee
  apply Units.ext
  apply frobenius_inj K 2
  change (character a t : K) ^ 2 = (1 : K)^2
  rw [pow_two,one_pow]
  exact mul_right_cancel₀ hx (ee.symm.trans (one_mul _).symm)

theorem character_stabilizer (d : F.Data) (hb : BorelDenseAt red.smooth F x.property)
    (ht : TorusDetected red.smooth d x.property)
    (u : d.UpperIso (G.cupUntwist red.smooth)) (t : TorusPoints K F.rank) :
    localAd (F.T.τ t) x.val = x.val ↔
      ∀ i : d.Λ, i ∈ survivingWeights u (lieU red x) → character i.val t = 1 := by
  refine ⟨fun h i hi => highest_character (red := red) hb (highestVec u i) (highestVec_weight u i) hi t h,?_⟩
  intro h
  apply ht t
  intro b v hw hn
  have hv := (highest_evaluation (red := red) hb v hw).mpr hn
  let i : d.Λ := ⟨b,upperFixed_weight_mem_Λ u hw (fun h => hv (by rw [h,map_zero]))⟩
  apply h i
  change lieU red x (highestVec u i).val ≠ 0
  intro hz
  exact hv (by
    rw [upperFixed_eq_smul_highestVec u (lam := i) (x := v) hw,Subalgebra.coe_smul,
      map_smul,hz,smul_zero])


end PhaseTwo.Rep
