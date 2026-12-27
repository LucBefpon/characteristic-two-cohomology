import PhaseTwo.ChartWord
import PhaseTwo.Residual
import PhaseTwo.RepFixedSum
import PhaseTwo.RepWeyl
import CharTwo.LocalLeviPositive

/-!
# Recovering both outer tangent directions from the product
-/
namespace PhaseTwo.Chart
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank
open CharTwo.Symbol.Jets CharTwo.AffineGroup.DualTest
open PhaseTwo.Multiplicity PhaseTwo.Rep PhaseTwo.Residual
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A B R D : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] [CommRing D] [Algebra K D] {G : AffineGroup K A} {N : AffineGroup K B}

open CharTwo.Lattice CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.Rigidity CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open CharTwo.AstraSprint.Orbit
variable [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K] {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K} {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
    {hs : Function.Surjective π}

variable {ι : Type}

def joined (u : Motion G ι) (j : N.Hom G) (n : G.Point K) :
    ((ι → K) × N.lie × (ι → K)) →ₗ[K] G.lie where
  toFun z := u.linear z.1 + j.tangent z.2.1 - localAd n (u.linear z.2.2)
  map_add' x y := by
    simp only [Prod.fst_add,Prod.snd_add,map_add]
    abel
  map_smul' c x := by
    simp only [Prod.smul_fst,Prod.smul_snd,map_smul,RingHom.id_apply,smul_sub,smul_add]

omit [Algebra.FiniteType K A] [IsAlgClosed K] [CharP K 2] in
theorem moved_ne (i : movedOrbits d w) : w i.val ≠ i.val :=
  (Finset.mem_filter.mp (Finset.mem_filter.mp i.property).1).2

omit [Algebra.FiniteType K A] [IsAlgClosed K] [CharP K 2] in
theorem moved_signed (i : movedOrbits d w) : i.val ∈ d.signedRoots :=
  (Finset.mem_filter.mp (Finset.mem_filter.mp i.property).1).1

omit [Algebra.FiniteType K A] [CharP K 2] in
theorem moved_separate (hw : WeylInvolution d w) (i j : movedOrbits d w) :
    i.val ≠ w j.val := fun e =>
  Finset.disjoint_left.mp (movedOrbits_disjoint_image d hw.involutive) i.property
    (Finset.mem_image.mpr ⟨_,j.property,e.symm⟩)

theorem transverse_projection (h : Anti F w n hs) (d : F.Data)
    {a : F.P} (ha : w a ≠ a) (v : (Hull.scheme (transverse (subtorus F.T hs))).lie) :
    d.weightProj a ((Hull.incl _).tangent v) = 0 := by
  by_contra hv
  let J := transverse (subtorus F.T hs)
  have hm := d.weightProj_subgroup (torus_subcentral F.T hs) ((Hull.tangent J).le ⟨v,rfl⟩) a
  exact ha ((h.kernel a).mp (subcentral_weight _ hs hm (d.weightProj_weight _ _) hv))

variable {u : Motion G (movedOrbits d w)} {v : movedOrbits d w → G.lie}

theorem first_projection (hw : WeylInvolution d w) (hn : F.Implements n w.toLinearMap)
    (hv : ∀ i, F.T.Weight i.val (v i)) (hu : u.linear = combine v)
    (i : movedOrbits d w) (c : movedOrbits d w → K) :
    d.weightProj i.val (u.linear c) = c i • v i ∧
    d.weightProj i.val (localAd n (u.linear c)) = 0 ∧
    d.weightProj (w i.val) (u.linear c) = 0 := by
  rw [hu]
  change d.weightProj i.val (∑ j, c j • v j) = _ ∧
    d.weightProj i.val (localAd n (∑ j, c j • v j)) = _ ∧
    d.weightProj (w i.val) (∑ j, c j • v j) = _
  rw [map_sum,map_sum,map_sum,map_sum]
  refine ⟨?_,?_,?_⟩
  · rw [Finset.sum_eq_single i,map_smul,d.weightProj_same (hv i)]
    · intro j _ hji
      rw [map_smul,d.weightProj_other (fun e => hji (Subtype.ext e.symm)) (hv j),smul_zero]
    · simp
  · refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_smul,map_smul,d.weightProj_other (moved_separate hw i j) (hn.adjoint (hv j)),smul_zero]
  · refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_smul,d.weightProj_other (moved_separate hw j i).symm (hv j),smul_zero]

theorem joined_injective (h : Anti F w n hs) (hw : WeylInvolution d w)
    (hn : F.Implements n w.toLinearMap) (hv : ∀ i, F.T.Weight i.val (v i))
    (hne : ∀ i, v i ≠ 0) (hu : u.linear = combine v) :
    Function.Injective (joined u (Hull.incl (transverse (subtorus F.T hs))) n) := by
  let J := transverse (subtorus F.T hs)
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨c,z,b⟩ he
  change u.linear c + (Hull.incl J).tangent z - localAd n (u.linear b) = 0 at he
  have hc : c = 0 := by
    ext i
    have e := congrArg (d.weightProj i.val) he
    rw [map_sub,map_add,(first_projection hw hn hv hu i c).1,
      transverse_projection h d (moved_ne i),(first_projection hw hn hv hu i b).2.1,
      map_zero,add_zero,sub_zero] at e
    exact (smul_eq_zero.mp e).resolve_right (hne i)
  have hb : b = 0 := by
    ext i
    have e := congrArg (d.weightProj (w i.val)) he
    rw [map_sub,map_add,(first_projection hw hn hv hu i c).2.2,
      transverse_projection h d (fun e => moved_ne i (w.injective e)),normalizer_projection hn,
      (first_projection hw hn hv hu i b).1,map_zero,zero_add,zero_sub,neg_eq_zero] at e
    exact (smul_eq_zero.mp ((localAdEquiv n).map_eq_zero_iff.mp e)).resolve_right (hne i)
  rw [hc,hb,map_zero,map_zero,zero_add,sub_zero] at he
  exact Prod.ext hc (Prod.ext ((Hull.incl J).inj_tangent (Hull.onto J) (he.trans (map_zero _).symm)) hb)

end
end PhaseTwo.Chart
