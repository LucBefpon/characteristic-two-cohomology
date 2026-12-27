import EveCartierProjection
import EveCartierOpen
import CharTwo.CentralImages
import PhaseTwo.HeightIsogenyWeight

/-!
# Central projection of the normalized trace product

First compare equivariant Frobenius functionals, before multiplying by
the section. Equivariance forces their ratio in the cyclic dual to be a
global invariant. The dense chart makes that ratio a scalar. Finally
transport the root sum and the chosen representative along the isogeny.
-/
noncomputable section
namespace EveCartier.Central
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.AlgebraAction
open CharTwo.Vertex.FRegular PhaseTwo.ManuscriptEmbedding PhaseTwo.Trace
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 180000

variable {K A B R S : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {H : AffineGroup K A} {G : AffineGroup K B}
    {π : H.Hom G} {F : H.Flag} {L : G.Flag} {d : F.Data} {u : L.Data}

section Abstract
variable {X : G.AlgebraAction R} {Y : H.AlgebraAction S}
    {p : u.RootGroups} {q : d.RootGroups} {j : R →ₐ[K] B} {k : S →ₐ[K] A}
    {C T : R →+ R} {V : S →+ S} {v z : R} {a w : S}

/-- Only the unmultiplied G-equivariant functionals are compared here.
The value on z fixes their scalar. -/
theorem invariant_trace (red : G.Reductive) (f : Frame p X j C v z)
    (hT : FLinear 1 T) (hact : ∀ (g : G.Point K) x, X.act g (T x) = T (X.act g x))
    (h1 : T z = 1) : T = C := by
  obtain ⟨b,hb⟩ := f.dual.spans T hT
  have hi (g : G.Point K) : X.act g b = b := by
    apply f.dual.ext
    intro x
    have h := hact g (X.act g⁻¹ x)
    rw [hb,hb,f.invariant,map_mul,CharTwo.Canonical.act_inv_apply] at h
    exact h
  have h (g : G.Point K) : G.regularR g (j b) = j b := by rw [← f.chart.act,hi]
  have hk := fixed_scalar red (f.chart.fixed b) (fun g _ => h g) (fun t => by
    rw [h,character_zero,Units.val_one,one_smul])
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (G.ε (j b)) (by decide : 0 < 2)
  have he : b = (algebraMap K R c)^2 :=
    f.chart.inj (by rw [map_pow,AlgHom.commutes,← map_pow,hc]; exact hk)
  rw [hb,he,f.dual.linear.square,f.unit,mul_one] at h1
  rw [h1,one_pow] at he
  exact AddMonoidHom.ext fun x => (hb x).trans (by rw [he,one_mul])

private theorem project_product (redH : H.Reductive) (redG : G.Reductive)
    (hπ : CentralIsogeny π) (f : Frame p X j C v z) (g : Frame q Y k V a w)
    (φ : R →ₐ[K] S) (hi : Function.Injective φ) (hr : φ.range = π.kernelFixed Y)
    (he : ∀ h : H.Point K, ∀ x, Y.act h (φ x) = φ (X.act (π.point h) x))
    (hw : ∃ c : K, c ≠ 0 ∧ φ z = c • w) (x : R) :
    project Y redH hπ d (sectionMap V w (φ x)) = φ (sectionMap C z x) := by
  let P := project Y redH hπ d
  obtain ⟨c,hc,hz⟩ := hw
  have hm (r : R) (y : S) : P (φ r * y) = φ r * P y :=
    project_mul Y redH hπ d (show φ r ∈ π.kernelFixed Y by rw [← hr];exact ⟨r,rfl⟩) y
  have hu (r : R) : ∃ t : R, φ t = P (V (c⁻¹ • φ r)) := by
    apply (AlgHom.mem_range _).mp
    rw [hr]
    exact project_mem Y redH hπ d _
  choose t ht using hu
  let T : R →+ R := AddMonoidHom.mk' t (by
    intro r s
    apply hi
    rw [ht,map_add φ,map_add φ,ht,ht,smul_add,map_add,map_add])
  have hT (r : R) : φ (T r) = P (V (c⁻¹ • φ r)) := ht r
  have hlin : FLinear 1 T := by
    intro r s
    change T (r^2*s) = r*T s
    apply hi
    rw [hT,map_mul φ,map_pow,← mul_smul_comm,g.dual.linear.square,hm,map_mul φ,hT]
  have hact (u : G.Point K) (r : R) : X.act u (T r) = T (X.act u r) := by
    obtain ⟨h,rfl⟩ := hπ.point_surjective u
    apply hi
    rw [← he,hT,hT,← he,← map_smul (Y.act h),← g.invariant]
    exact (project_act Y redH hπ d h _).symm
  have h1 : T z = 1 := by
    apply hi
    rw [hT,hz,inv_smul_smul₀ hc,g.unit,map_one φ]
    exact project_fixed Y redH hπ d (Subalgebra.one_mem _)
  have ht' := invariant_trace redG f hlin hact h1
  change P (V (w * φ x)) = φ (C (z*x))
  rw [← ht',hT,map_mul φ,← smul_mul_assoc,hz,inv_smul_smul₀ hc]
end Abstract

section Tate
variable (redH : H.Reductive) (redG : G.Reductive) (hπ : CentralIsogeny π)
    (d : F.Data) (u : (hπ.pushFlag redH redG F).Data)

theorem root_sum_pull : hπ.characterPull redH redG F u.rootSum = d.rootSum := by
  rw [rootSum,rootSum,map_sum,← hπ.roots_image_eq redH redG d u,
    Finset.sum_image (hπ.characterPull_injective redH redG F).injOn]

theorem pull_act (π : H.Hom G) (g : H.Point K) (x : Untwist K G.T) :
    (H.tateUntwist redH.smooth).act g (Untwist.extend π.pullT x) =
      Untwist.extend π.pullT ((G.tateUntwist redG.smooth).act (π.point g) x) := by
  unfold tateUntwist
  rw [untwist_act,untwist_act]
  apply congrArg (Untwist.of K H.T)
  change H.tateAction.act g (π.pullT x.val) = π.pullT (G.tateAction.act (π.point g) x.val)
  rw [← act_rep,← act_rep]
  exact AlgebraAction.over_action.mp π.tate_over (H.pointDual g) x.val

theorem pull_highest {x : Untwist K G.T}
    (hx : u.weights.Highest (G.tateUntwist redG.smooth).rep.onPoints u.rootSum x) :
    d.weights.Highest (H.tateUntwist redH.smooth).rep.onPoints d.rootSum
      (Untwist.extend π.pullT x) := by
  refine ⟨?_,fun g hg => ?_⟩
  · rw [← root_sum_pull redH redG hπ d u]
    apply (d.eig_iff _).mpr
    intro t
    rw [act_rep,pull_act redH redG π,hπ.characterPull_spec redH redG F,← act_rep,
      (u.eig_iff _).mp hx.1,character_pull,map_smul]
  rw [act_rep,pull_act redH redG π,← act_rep,hx.2 _ ((hπ.pushFlag_U_bij redH redG F).mapsTo hg)]

variable {d u} {q : d.RootGroups} {p : u.RootGroups}
    {C : Untwist K G.T →+ Untwist K G.T} {V : Untwist K H.T →+ Untwist K H.T}
    {j : Untwist K G.T →ₐ[K] B} {k : Untwist K H.T →ₐ[K] A}
    {v z : Untwist K G.T} {a w : Untwist K H.T}

/-- The weight-zero projection of the upstairs splitting on invariant
inputs is exactly the downstairs trace-product splitting. -/
theorem descent (f : Frame p (G.tateUntwist redG.smooth) j C v z)
    (g : Frame q (H.tateUntwist redH.smooth) k V a w) (x : Untwist K G.T) :
    project (H.tateUntwist redH.smooth) redH hπ d
      (sectionMap V w (Untwist.extend π.pullT x)) =
        Untwist.extend π.pullT (sectionMap C z x) := by
  let φ := Untwist.extend π.pullT
  have hi : Function.Injective φ :=
    (Untwist.of K H.T).injective.comp
      ((hπ.pullT_injective redH redG).comp (Untwist.of K G.T).symm.injective)
  apply project_product redH redG hπ f g φ hi (hπ.pullT_untwist_range redH redG)
    (pull_act redH redG π) _ x
  let r : d.CascadeParameters := ⟨q.member⟩
  let s := hπ.pushCascade redH redG d u r
  obtain ⟨l,_,hl⟩ := s.extend redG
  have hn : l.n = π.point q.n := (s.realizes hl).1.trans (hπ.pushCascade_n redH redG d u r)
  obtain ⟨hn₀,_⟩ := QuotAtlas.dense_row redG l
  obtain ⟨b,hb⟩ := reframe (red := redG) f l hn₀
  apply section_scalar (red := redH) g q ((map_ne_zero_iff φ hi).mpr hb.nonzero)
    (pull_highest redH redG hπ d u (frame_highest (red := redG) hb))
  rw [← map_pow,hb.square,map_mul,hn,pull_act redH redG π]

#print axioms invariant_trace
#print axioms root_sum_pull
#print axioms pull_highest
#print axioms descent
end Tate
end EveCartier.Central
end
