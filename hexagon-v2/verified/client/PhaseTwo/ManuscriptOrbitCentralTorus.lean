import PhaseTwo.ManuscriptNormalWeights
import PhaseTwo.DerivedCoverCenterBound
import PhaseTwo.RepMotion

/-!
# Central translations of the longest representative

Over a semisimple simply connected group, a longest-element fixed
character has the form b + w₀ b. Hence every central point of square
one kills every such character, even over a nonreduced test algebra.
Lift through 1 − w₀ to realize the translation by conjugation.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit

open CharTwo CharTwo.Symbol CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.AstraSprint.TheoremD
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open CharTwo.Extension.WeylInvolutions CharTwo.PhaseTwo.AC
open _root_.PhaseTwo.DerivedCover _root_.PhaseTwo.Rep
open CharTwo.Extension.FaceData CharTwo.ExtensionA204.IntegrationDischarge

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {K A R : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {n : G.Point K} {z : G.Point R}
    {w : Module.End ℤ F.P} {r : ℕ}

def conjugatedTorus (T : G.SplitMap r) (n : G.Point K) : G.SplitMap r where
  hom S _ _ := (conjugate n).point.comp (T.hom S)
  natural f x := congrArg (conjugate n).point (T.natural f x)

def actedTorus (T : G.SplitMap r) (w : Module.End ℤ (CharTwo.Lattice r)) : G.SplitMap r where
  hom S _ _ := (T.hom S).comp (torusActRing w)
  natural f x := by
    rw [MonoidHom.comp_apply,T.natural,MonoidHom.comp_apply]
    apply congrArg (T.hom _)
    funext i
    exact (ringCharacter_map f.toRingHom (w (unitVector i)) x).symm

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem normalizer_on_rings (hn : F.Implements n w) (t : Fin F.rank → Rˣ) :
    (base R n)⁻¹ * F.T.splitMap.hom R t * base R n =
      F.T.splitMap.hom R (torusActRing w t) := by
  rw [← conjugate_point]
  apply SplitMap.hom_ext (f := conjugatedTorus F.T.splitMap n)
    (g := actedTorus F.T.splitMap w)
  intro u
  change (conjugate n).point (F.T.splitMap.hom K u) =
    F.T.splitMap.hom K (torusActRing w u)
  rw [conjugate_point,F.T.splitMap_ground]
  exact implements_torusAct hn u

theorem fixed_character_sum (hs : Semisimple G) (hc : SimplyConnected G)
    (o : d.Opposes) (p : d.Representative) {a : F.P} (ha : d.w₀ a = a) :
    ∃ b : F.P, a = b + d.w₀ b := by
  have hu := ManuscriptNormal.coordinates hs hc d
  obtain ⟨b,hb⟩ := hu.surjective fun i => max 0 (restriction d a i)
  refine ⟨b,hu.injective ?_⟩
  funext i
  have h₁ := ManuscriptNormal.opposite o p a i
  have h₂ := ManuscriptNormal.opposite o p b i
  rw [ha,map_neg,Pi.neg_apply] at h₁
  rw [map_neg,Pi.neg_apply,hb] at h₂
  rw [map_add,Pi.add_apply,hb]
  dsimp only at h₂ ⊢
  omega

theorem central_in_image (hs : Semisimple G) (hc : SimplyConnected G)
    (o : d.Opposes) (p : d.Representative) (hz : z ∈ SchemeCenter.points G R)
    (h₂ : z^2 = 1) :
    ∃ t ∈ oneSubWTorusScheme d.w₀ R, F.T.splitMap.hom R t = z := by
  have hcen : z ∈ Subgroup.center (G.Point R) := hz R (AlgHom.id K R)
  obtain ⟨t,rfl⟩ := centralizer_torus hs.reductive F.maximal (x := z)
    (fun _ => (Subgroup.mem_center_iff.mp hcen _).symm)
  have he : torusActRing d.w₀.toLinearMap t = t := by
    apply F.T.splitMap_closed.1 R
    rw [← normalizer_on_rings (n := p.n) (w := d.w₀.toLinearMap) p.acts,
      Subgroup.mem_center_iff.mp hcen,inv_mul_cancel_right]
  have ht : t^2 = 1 := (F.T.splitMap_closed.1 R) (by rw [map_pow,h₂,map_one])
  refine ⟨t,?_,rfl⟩
  intro a ha
  obtain ⟨b,rfl⟩ := fixed_character_sum hs hc o p ((mem_fixedLattice _ _).mp ha)
  rw [ringCharacter_add,← show ringCharacter b (torusActRing d.w₀.toLinearMap t) =
    ringCharacter (d.w₀ b) t from ringCharacter_torusActRing _ _ _,he,
    ← ringCharacter_mul,← sq,ht,ringCharacter_one]

theorem central_conjugate (hs : Semisimple G) (hc : SimplyConnected G)
    (o : d.Opposes) (p : d.Representative) (hz : z ∈ SchemeCenter.points G R)
    (h₂ : z^2 = 1) :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra K S) (_ : Algebra R S)
      (_ : IsScalarTower K R S), Function.Injective (algebraMap R S) ∧ Module.Free R S ∧
      ∃ b : G.Point S, Point.extend (IsScalarTower.toAlgHom K R S) z * base S p.n =
        b * base S p.n * b⁻¹ := by
  obtain ⟨t,ht,rfl⟩ := central_in_image hs hc o p hz h₂
  obtain ⟨S,_,_,_,htow,hu,hf,v,hv⟩ := (cor_translations_scheme (K := K) (w := d.w₀) t).mp ht
  refine ⟨S,_,_,_,htow,hu,hf,F.T.splitMap.hom S v,?_⟩
  have hi := normalizer_on_rings (n := p.n) (F := F) (w := d.w₀.toLinearMap) p.acts v
  have hi' : (base S p.n)⁻¹ = base S p.n := by rw [← base_inv,p.inv]
  have he : (F.T.splitMap.hom S (torusActRing d.w₀.toLinearMap v))⁻¹ * base S p.n =
      base S p.n * (F.T.splitMap.hom S v)⁻¹ := by
    have hn : base S p.n * base S p.n = 1 := inv_eq_iff_mul_eq_one.mp hi'
    rw [← hi,mul_inv_rev,mul_inv_rev,inv_inv,mul_assoc,mul_assoc,hn,mul_one,hi']
  rw [F.T.splitMap.natural]
  change F.T.splitMap.hom S (fun i => Units.map (algebraMap R S).toMonoidHom (t i)) * _ = _
  rw [← hv,map_mul,map_inv,mul_assoc,he,mul_assoc]

end PhaseTwo.ManuscriptOrbit
