import PhaseTwo.ManuscriptEmbeddingString

/-!
# B-canonicity of the splitting on the whole affine algebra

The scalar on a Frobenius-linear operator acts on its input. The
root-subgroup condition therefore uses U(t • x), including over fields
with elements outside the prime field.
-/
namespace PhaseTwo.ManuscriptEmbedding
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.Vertex.FRegular _root_.PhaseTwo.Trace
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 170000

variable {K A R S E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [Field E] [Algebra K E]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction S} {j : R →ₐ[K] A} {C : R →+ R}

open CharTwo.Canonical

structure BCanonical (d : F.Data) (X : G.AlgebraAction R) (S : R →+ R) : Prop where
  linear : FLinear 1 S
  one : S 1 = 1
  torus : ∀ (t : TorusPoints K F.rank) (x : R), X.act (F.T.τ t) (S x) = S (X.act (F.T.τ t) x)
  root : ∀ a ∈ simpleRoots d.roots, ∀ r : d.Root a,
    ∃ U : R →+ R, FLinear 1 U ∧ ∀ (t : K) (x : R),
      X.act (r.plus.u t) (S (X.act (r.plus.u t)⁻¹ x)) = S x + U (t • x)

def sectionMap (C : R →+ R) (z : R) := C.comp (AddMonoidHom.mulLeft z)

theorem section_linear (h : FLinear 1 C) (z : R) : FLinear 1 (sectionMap C z) := by
  intro x y
  change C (z*(x^2*y)) = x*C (z*y)
  rw [mul_left_comm,h.square]

variable [CharP K 2] [IsAlgClosed K]

structure Frame (p : d.RootGroups) (X : G.AlgebraAction R) (j : R →ₐ[K] A)
    (C : R →+ R) (v z : R) : Prop where
  roots : p.RootSpaces
  chart : Trace.Chart p X j
  dual : Generator C
  invariant : ∀ (g : G.Point K) x, X.act g (C x) = C (X.act g x)
  unit : C z = 1
  high : Upper F (j v)
  weight : Eigen F d.rootSum (j v)
  square : z^2 = v * X.act p.n v
  fixed : Eigen F 0 (j z)
  trace : ∃ c : K, c ≠ 0 ∧ borel p (j z) = c • j v
  common : Common X (sectionMap C z)

variable {v z : R}

theorem Frame.nonzero (h : Frame p X j C v z) : v ≠ 0 := by
  let := G.ε.toRingHom.domain_nontrivial
  intro hv
  have hu := h.unit
  have hz := h.square
  rw [hv,zero_mul] at hz
  have hi : (1 : R) = 0 := by
    change C z = 1 at hu
    have hs := h.dual.linear.square z z
    rw [hz,zero_mul,map_zero,hu,mul_one] at hs
    rw [←hu,←hs,map_zero]
  exact one_ne_zero (show (1:A) = 0 by rw [←map_one j,hi,map_zero])

theorem Frame.canonical (h : Frame p X j C v z)
    (sep : G.separating) (hs : p.RootSpaces) (hr : d.NoDouble)
    (ho : d.Opposes) (hi : F.Implements p.n d.w₀.toLinearMap) :
    BCanonical d X (sectionMap C z) := by
  refine ⟨h.common.linear,h.common.one,?_,?_⟩
  · intro t x
    have he : X.act (F.T.τ t) z = z := by
      apply h.chart.inj
      rw [h.chart.act,h.fixed,character_zero,Units.val_one,one_smul]
    change X.act _ (C (z*x)) = C (z*_)
    rw [h.invariant,map_mul,he]
  intro a ha r
  let b := X.act (r.plus.u 1) z - z
  have hz : (j z)^2 = j v * G.regularR p.n (j v) := by
    rw [← map_pow,h.square,map_mul,h.chart.act]
  have hb (t : K) : X.act (r.plus.u t) z = z + t • b := by
    apply h.chart.inj
    simp only [b,h.chart.act,map_add,map_smul,map_sub]
    exact affine sep hs hr ho hi ha r h.high h.weight hz t
  refine ⟨sectionMap C b,section_linear h.dual.linear b,fun t x => ?_⟩
  change X.act _ (C (z*X.act _ x)) = C (z*x) + C (b*(t • x))
  rw [h.invariant,map_mul,act_inv_apply,hb,add_mul,smul_mul_assoc,mul_smul_comm,map_add]

variable [Algebra.FiniteType K A]

theorem construct_frame [Algebra.FiniteType K R] (red : G.Reductive) (q : d.SectionData)
    (e : Trace.Chart q.parameters X j) (hs : q.parameters.RootSpaces)
    (hrank : d.RootRank) (hnod : d.NoDouble) (h : Generator C)
    (hc : ∀ (g : G.Point K) x, X.act g (C x) = C (X.act g x)) :
    ∃ (D : R →+ R) (v z : R), Frame q.parameters X j D v z := by
  let := red.domain
  let := Function.Injective.isDomain j e.inj
  have hi := hs.longest hrank.central
  have hw := q.representative.involutive
  obtain ⟨v,hf,hv,he,hu,hwt,hd⟩ := exists_upper red q hs hnod hi
  obtain ⟨v',hv'⟩ := (AlgHom.mem_range _).mp ((e.image v).mpr hf)
  obtain ⟨w,hw',ht⟩ := torus_root red hs hrank q.opposes hi hwt hd
  have hww : w^2 = j (v'*X.act q.parameters.n v') := by rw [map_mul,e.act,hv',hw']
  obtain ⟨z,hz⟩ := e.square red hww
  have hj : j z = w := by
    let := G.coordinate_char
    apply frobenius_inj A 2
    rw [frobenius_def,frobenius_def,← map_pow,hz,hww]
  rw [← hj] at ht hw'
  obtain ⟨c,hn,hp⟩ := gallery red q hs hnod hi hv he hu hwt hw' ht
  have hpne : borel q.parameters (j z) ≠ 0 := by rw [hp];exact smul_ne_zero hn hv
  have hpu : Upper F (borel q.parameters (j z)) := by
    intro u h'
    rw [hp,map_smul,hu u h']
  obtain ⟨b,hb,hz'⟩ := e.normalize red hs hnod hrank q.expansion hw hi h hc ht hpu hpne
  obtain ⟨D,hD,hg,h1⟩ := rescale h hc hb hz'
  refine ⟨D,v',z,hs,e,hD,hg,h1,by rw [hv'];exact hu,by rw [hv'];exact hwt,
    hz,ht,⟨c,hn,by rw [hp,hv']⟩,?_⟩
  have hcv : c • v' ≠ 0 := smul_ne_zero hn (fun h0 => hv (by rw [← hv',h0,map_zero]))
  apply e.common red hs hnod hrank q.expansion hw hi hD hg hcv h1
  · rw [hp,map_smul,hv']
  refine ⟨q.parameters.n,algebraMap K R (c*c)⁻¹,?_⟩
  rw [map_smul,smul_mul_assoc,mul_smul_comm c v',smul_smul,← Algebra.smul_def,
    inv_smul_smul₀ (mul_ne_zero hn hn),hz]

theorem frame (red : G.Reductive) (d : F.Data) :
    ∃ (p : d.RootGroups) (j : Untwist K G.T →ₐ[K] A) (C : Untwist K G.T →+ Untwist K G.T)
      (v z : Untwist K G.T), Frame p (G.tateUntwist red.smooth) j C v z ∧
        BCanonical d (G.tateUntwist red.smooth) (sectionMap C z) := by
  let := red.domain
  obtain ⟨rank,hd⟩ := root_structure K G red _ d
  let q := rank.sectionData hd red
  have hs : q.parameters.RootSpaces := rank.spaces hd
  let := finite_untwist_tate red q.parameters
  obtain ⟨j,hj⟩ := tate_chart red q.parameters
  obtain ⟨C,hC,hc⟩ := invariant_tate red d
  obtain ⟨D,v,z,hf⟩ := construct_frame red q hj hs rank hd hC hc
  exact ⟨_,_,_,_,_,hf,hf.canonical q.separates hs hd q.opposes (hs.longest rank.central)⟩

end
end PhaseTwo.ManuscriptEmbedding
