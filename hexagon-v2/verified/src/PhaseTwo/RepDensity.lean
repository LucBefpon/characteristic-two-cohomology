import PhaseTwo.RepOpen
import PhaseTwo.RepLie
import AstraSprint.OrbitClosure

/-!
# Scaling and density on the paired orbits

The cascade in a Levi realizes scalar dilations by conjugation.
A principal open witness in the group gives a density test also for
a Lie representative paired with it under the exponential.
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

theorem scalable (red : G.Reductive) {x : G.lie} (hx : G.rsq x = 0) :
    Scalable x := by
  obtain ⟨B,hB,aB,fB,L,redL,ι,_,FL,dL,r,g,hg⟩ := lie_representative red ⟨x,hx⟩
  change x = localAd g (ι.tangent r.X) at hg
  intro c
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (c : K) (by decide : 0 < 2)
  have hs' : s ≠ 0 := fun h => c.ne_zero (by rw [← hs,h,zero_pow (by decide : 2 ≠ 0)])
  let z : Kˣ := Units.mk0 s hs'
  let u := (FL.T.τ (cocharacter dL.η z))⁻¹
  have hu : localAd u r.X = (c : K) • r.X := by
    rw [← hs]
    exact (r.formulas redL).scale z
  refine ⟨g * ι.point u * g⁻¹,?_⟩
  rw [hg,← localAd_mul,inv_mul_cancel_right,localAd_mul,← Hom.adjoint_map,hu,
    map_smul,map_smul]

omit [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A] in
theorem conjugation_eval (n : G.Point K) (f : A) :
    ∃ a : A, ∀ g : G.Point K, g.eval a = (g * n * g⁻¹).eval f := by
  let p := G.generic * base A n * G.generic⁻¹
  refine ⟨p.eval f,fun g => ?_⟩
  have he : Point.extend g.eval p = g * n * g⁻¹ := by
    simp only [p,map_mul,map_inv,extend_generic,extend_base]
    rfl
  rw [← he]
  rfl

theorem dense_of_open (red : G.Reductive) {n : G.Point K} (ho : OpenAt F n)
    (a : A) (h : ∀ (g b : G.Point K), b ∈ F.plus →
      b * n * b⁻¹ = g * n * g⁻¹ → g.eval a = 0) :
    ∀ g : G.Point K, g.eval a = 0 := by
  let := red.domain
  obtain ⟨f,hf,hb⟩ := ho
  obtain ⟨c,hc⟩ := conjugation_eval n f
  have hne : c ≠ 0 := by
    intro he
    apply hf
    simpa only [he,map_zero,one_mul,inv_one,mul_one] using (hc 1).symm
  have hz : c * a = 0 := by
    apply G.separating_of_smooth red.smooth
    intro g
    rw [map_mul,hc,map_zero]
    by_cases hfg : (g * n * g⁻¹).eval f = 0
    · rw [hfg,zero_mul]
    obtain ⟨b,hm,he⟩ := hb _ (isConj_iff.mpr ⟨g,rfl⟩) hfg
    rw [h g b hm he,mul_zero]
  intro g
  rw [eq_zero_of_ne_zero_of_mul_left_eq_zero hne hz,map_zero]

theorem group_borel_dense (red : G.Reductive) {n : G.Point K} (ho : OpenAt F n)
    (f : A) (hf : ∀ b ∈ F.plus, (b * n * b⁻¹).eval f = 0) :
    ∀ g : G.Point K, (g * n * g⁻¹).eval f = 0 := by
  obtain ⟨a,ha⟩ := conjugation_eval n f
  intro g
  rw [← ha]
  exact dense_of_open red ho a (fun k b hb he => by rw [ha,← he,hf b hb]) g

theorem tr_pair (red : G.Reductive) (x : Null G) {b g : G.Point K}
    (h : b * (expPoint red x).val * b⁻¹ = g * (expPoint red x).val * g⁻¹) :
    tr x b = tr x g := by
  apply (expEquiv red).injective
  exact Subtype.ext ((expPoint_equivariant red b x).trans
    (h.trans (expPoint_equivariant red g x).symm))

theorem borel_dense (red : G.Reductive) (d : F.Data) (x : Null G)
    (ho : OpenAt F (expPoint red x).val) :
    BorelDenseAt red.smooth F x.property := by
  intro f a h
  apply dense_of_open red ho a
  intro g b hb he
  have ht := tr_pair red x he
  have he' : g.eval a = b.eval a := by
    change g.eval (pull red x f) = b.eval (pull red x f)
    rw [pull_apply,pull_apply,ht]
  rw [he']
  have hi := F.plus.inv_mem hb
  rw [(d.halves red).1] at hi
  obtain ⟨t,ht',u,hu,heq⟩ := F.T.half_mem.mp hi
  have hu' : u ∈ F.U := by rw [(d.radicals red).1]; exact hu
  have heq' : b = u⁻¹ * t⁻¹ := by
    rw [← mul_inv_rev,heq,inv_inv]
  rw [heq']
  exact h u hu' t ht'


end PhaseTwo.Rep
