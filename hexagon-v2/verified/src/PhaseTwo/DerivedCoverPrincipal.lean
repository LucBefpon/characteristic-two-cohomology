import PhaseTwo.DerivedCoverBound

/-!
# A common packet of scaled fundamental minors
-/
namespace PhaseTwo.DerivedCover
noncomputable section
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 690000

variable {K A I : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A}

open CharTwo.Lattice CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Symbol CharTwo.Highest CharTwo.PhaseTwo.AC CharTwo.AffineGroup.Cartier
open _root_.PhaseTwo.Derived

variable {F : G.Flag} {d : F.Data} {a : F.P}

structure Principal (d : F.Data) where
  P : Packet G (Node d)
  weight : Node d → F.P
  basis : ∀ i, restriction d (weight i) = (P.n : ℤ) • (Pi.single i 1 : Node d → ℤ)
  minor : ∀ i, F.Minor (weight i) (P.f i)

theorem coroot_character (d : F.Data) (t : Node d → Kˣ) (a : F.P) :
    character a (corootProduct d K t) = (monomials t (restriction d a)).toMul := by
  let l := monomials (corootProduct d K t)
  let r := (monomials t).comp (restriction d)
  rw [← monomial_eval]
  apply congrArg Additive.toMul
  change l.toAddMonoidHom a = r.toAddMonoidHom a
  rw [free_basis l.toAddMonoidHom a,free_basis r.toAddMonoidHom a]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : l (Pi.single i 1) = r (Pi.single i 1) := by
    dsimp only [l,r,LinearMap.comp_apply]
    rw [monomials_single,corootProduct_eval]
    rfl
  exact congrArg (fun v : Additive Kˣ => a i • v) he

namespace Principal
variable (q : Principal d)

theorem torus (t : Node d → Kˣ) (i : Node d) :
    character (q.weight i) (corootProduct d K t) = (t i)^q.P.n := by
  rw [coroot_character,q.basis,map_zsmul,monomials_single,toMul_zsmul,zpow_natCast]
  rfl

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem exists_of_reductive (red : G.Reductive) (d : F.Data) : Nonempty (Principal d) := by
  let := red.domain
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  let t := (cartanMatrix d).det
  let n := (t^2).toNat
  have hp : 0 < t^2 := sq_pos_of_ne_zero (det_ne_zero rank.support)
  have hn : (n:ℤ) = t^2 := Int.toNat_of_nonneg hp.le
  have hn' : 0 < n := by omega
  have h (i : Node d) : (n:ℤ) • (Pi.single i 1 : Node d → ℤ) ∈ (restriction d).range := by
    rw [hn,sq,mul_smul]
    exact det_smul_mem _
  choose a ha using h
  have he (i j : Node d) : Lattice.pair (a i) (d.coroot j.val) = if j = i then (n:ℤ) else 0 := by
    have e := congrFun (ha i) j
    change restriction d (a i) j = _
    simpa only [Pi.smul_apply,smul_eq_mul,Pi.single_apply,mul_ite,mul_one,mul_zero] using e
  have hd' (i : Node d) : d.Dominant (a i) := by
    refine (d.dominant_iff_simple red _).mpr fun b hb => ?_
    rw [he i ⟨b,hb⟩]
    split <;> omega
  let f (i : Node d) := principalMinor red F d (a i) (hd' i)
  have hm (i : Node d) : F.Minor (a i) (f i) := principalMinor_spec red F d _ _
  choose W hf hw using fun i => root_bound red d (a i) (hd' i)
  refine ⟨⟨⟨n,hn',f,fun i => (hm i).norm,?_,W,hf,fun g i => hw i hn' g⟩,a,ha,hm⟩⟩
  intro g i
  apply Minor.translate_power red hn' (hd' i) (hm i) _ g
  intro b hb
  rw [he i ⟨b,hb⟩]
  split <;> simp

end Principal
end
end PhaseTwo.DerivedCover

