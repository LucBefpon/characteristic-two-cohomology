import PhaseTwo.RepStationaryJet
import PhaseTwo.RepFixedRoot

/-!
# Stability under root directions for an open normalizer

The rank-one rescaling argument for a negated positive root only
uses the action on that root, so it extends from the longest element
to every involutive normalizer. Fixed roots centralize the element
on the whole root path.
-/

noncomputable section
namespace PhaseTwo.Rep

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.Rigidity

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open CharTwo.Extension.RootWeights CharTwo.Extension.FixedVectorOrbit
open CharTwo.Extension.FixedVector CharTwo.Extension.Splitting
open CharTwo.Extension.Integration

open CharTwo.AstraSprint.Orbit
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open CharTwo.AstraSprint.TheoremD
open CharTwo.AffineGroup.AlgebraAction CharTwo.ExtensionA204.IntegrationDischarge
open _root_.PhaseTwo.Orbit
open Module

variable {B C : Type} [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {X : G.AlgebraAction B} {x : B →ₐ[K] K} {Y : G.AlgebraAction C} {y : C →ₐ[K] K}
open _root_.PhaseTwo.DefectGood
open CharTwo.Local.Jet

variable {p : d.RootGroups} {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K} {a : A}
    {i : F.P} {v : G.lie}

theorem compatible_negated (r : d.RootRank) (hd : d.NoDouble)
    (hn : F.Implements n w.toLinearMap) (hi : n * n = 1)
    (h : i ∈ d.roots) (hw : w i = -i) (q : d.Root i) :
    ∃ q' : d.Root i, Root.NCompatible n q' := by
  let m := Parameter.conjBy q.plus n w.toLinearMap hn hi (show w i = -i from hw)
  have hi' : -i ∈ d.signedRoots := (d.mem_signedRoots _).mpr (Or.inr (by rwa [neg_neg]))
  obtain ⟨c,hc⟩ := Parameter.unique_up_to_scale r.support hd r hi' m q.minus
    (q.minus_vector r.support hd h)
  have hc0 : c ≠ 0 := by
    intro h0
    apply q.plus_nontrivial h
    intro t
    have ht : n * q.plus.u t * n = 1 := by
      change m.u t = 1
      rw [hc,h0,zero_mul,q.minus.zero]
    calc q.plus.u t = (n * n) * q.plus.u t * (n * n) := by rw [hi,one_mul,mul_one]
      _ = n * (n * q.plus.u t * n) * n := by simp only [mul_assoc]
      _ = 1 := by rw [ht,mul_one,hi]
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq c (by decide : 0 < 2)
  have hu0 : u ≠ 0 := fun hz => hc0 (by rw [← hu,hz,zero_pow (by decide)])
  let s := Units.mk0 u hu0
  refine ⟨Root.rescale q s,fun t => ?_⟩
  change m.u ((↑(s⁻¹) : K) * t) = q.minus.u (u*t)
  rw [hc,show (↑(s⁻¹) : K) = u⁻¹ from rfl,← hu,sq,mul_assoc u,← mul_assoc u u⁻¹,
    mul_inv_cancel₀ hu0,one_mul]

theorem negated_stable [IsDomain A] (sep : G.separating) (r : d.RootRank) (hd : d.NoDouble)
    (hn : F.Implements n w.toLinearMap) (hi : n * n = 1)
    (h : i ∈ d.roots) (hw : w i = -i) (hv : F.T.Weight i v) (ha : RightFixed n a) :
    Cartier.field G (diffOp n v) ∈ (toralDiagonal sep d n).stableAt a := by
  obtain ⟨q,hq⟩ := compatible_negated r hd hn hi h hw ((r.rootGroups hd).root i h)
  obtain ⟨c,rfl⟩ := r.spans ((d.positive _).mp h).1 q.plus.vector_weight
    (q.plus_vector r.support hd h) hv
  rw [map_smul,map_smul]
  exact Submodule.smul_mem _ c (opposite_stable sep hi h q hq ha)

theorem fixed_parameter_kills (sep : G.separating) (hs : p.RootSpaces)
    (hd : d.NoDouble) (hn : F.Implements n w.toLinearMap) (hi : n ^ 2 = 1)
    (h : i ∈ fixedRoots d w) (hv : F.T.Weight i v) (ha : RightFixed n a) :
    Cartier.field G v a = 0 := by
  have aux {j : F.P} (hj : j ∈ fixedRoots d w) (q : F.Parameter j) (hq : q.vector ≠ 0)
      (hwt : F.T.Weight j v) : Cartier.field G v a = 0 := by
    obtain ⟨c,rfl⟩ := hs.multiple (d.signedRoot_ne ⟨j,(Finset.mem_filter.mp hj).1⟩)
      q.vector_weight hq hwt
    have hq' := field_kill_velocity sep (parameter_velocity q) (fun t => ha _ (by
      have h' := fixed_parameter_commutes hs hd hn hi hj q t
      rwa [inv_eq_of_mul_eq_one_right (show n * n = 1 by rwa [← sq])] at h'))
    rw [map_smul,LinearMap.smul_apply,hq',smul_zero]
  rcases (d.mem_signedRoots _).mp (Finset.mem_filter.mp h).1 with hp|hm
  · exact aux h (p.root i hp).plus (hs.plus_nonzero hp) hv
  exact aux (j := - -i) (by rwa [neg_neg]) (p.root (-i) hm).minus (hs.minus_nonzero hm)
    (by rwa [neg_neg])

theorem fixed_stable (sep : G.separating) (hs : p.RootSpaces)
    (hd : d.NoDouble) (hn : F.Implements n w.toLinearMap) (hi : n ^ 2 = 1)
    (h : i ∈ fixedRoots d w) (hv : F.T.Weight i v) (ha : RightFixed n a) :
    Cartier.field G v ∈ (toralDiagonal sep d n).stableAt a := by
  apply (toralDiagonal sep d n).stable_shift_zero a _ (toralWeight n i) _
    (fixed_parameter_kills sep hs hd hn hi h hv ha)
  intro b z hz j
  have he := Cartier.bracket j.val v z
  have hj : Cartier.field G j.val z = b j • z := hz j
  rw [F.T.tangent_ad j.property.1 hv,map_smul,LinearMap.smul_apply,hj,map_smul] at he
  change Cartier.field G j.val (Cartier.field G v z) =
    (b j + F.T.dChar i j.val) • Cartier.field G v z
  rw [add_smul,he,add_left_comm,← add_smul,CharTwo.add_self_eq_zero,zero_smul,add_zero]


end PhaseTwo.Rep
