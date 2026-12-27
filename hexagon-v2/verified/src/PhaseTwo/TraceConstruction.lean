import PhaseTwo.TraceNormalize

/-!
# A common Frobenius splitting of the untwisted algebra

The construction uses any flag, its positive product, and the root-sum
extremal section. The conclusion quantifies over all stable radical ideals
of the whole algebra simultaneously.
-/
namespace PhaseTwo.Trace
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.Vertex.FRegular
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {p : d.RootGroups} {j : R →ₐ[K] A} {X : G.AlgebraAction R} {C : R →+ R}

theorem rescale (h : Generator C)
    (hc : ∀ (g : G.Point K) x, X.act g (C x) = C (X.act g x))
    {z : R} {c : K} (hn : c ≠ 0) (hz : C z = algebraMap K R c) :
    ∃ D : R →+ R, Generator D ∧ (∀ (g : G.Point K) x, X.act g (D x) = D (X.act g x)) ∧
      D z = 1 := by
  let D := c⁻¹ • C
  have he (x : R) : D x = c⁻¹ • C x := rfl
  have h1 : D z = 1 := by rw [he,hz,Algebra.smul_def,← map_mul,inv_mul_cancel₀ hn,map_one]
  refine ⟨D,⟨?_,⟨z,h1⟩,?_⟩,?_,h1⟩
  · intro x y
    rw [he,h.linear,he,mul_smul_comm]
  · intro f hf
    obtain ⟨a,ha⟩ := h.spans f hf
    refine ⟨(algebraMap K R c)^2*a,fun x => ?_⟩
    rw [he,mul_assoc,h.linear.square,← Algebra.smul_def,inv_smul_smul₀ hn,ha]
  intro g x
  rw [he,map_smul,hc,he]

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem Chart.construct [Algebra.FiniteType K R] (red : G.Reductive) (q : d.SectionData)
    (e : Chart q.parameters X j) (hs : q.parameters.RootSpaces)
    (hrank : d.RootRank) (hnod : d.NoDouble) (h : Generator C)
    (hc : ∀ (g : G.Point K) x, X.act g (C x) = C (X.act g x)) :
    ∃ (D : R →+ R) (z : R) (v : A), Generator D ∧
      (∀ (g : G.Point K) x, X.act g (D x) = D (X.act g x)) ∧ D z = 1 ∧
      Upper F v ∧ Eigen F d.rootSum v ∧ (j z)^2 = v*G.regularR q.parameters.n v ∧
      Eigen F 0 (j z) ∧ Common X (D.comp (AddMonoidHom.mulLeft z)) := by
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
  refine ⟨D,z,v,hD,hg,h1,hu,hwt,hw',ht,?_⟩
  have hcv : c • v' ≠ 0 := smul_ne_zero hn (fun h0 => hv (by rw [← hv',h0,map_zero]))
  apply e.common red hs hnod hrank q.expansion hw hi hD hg hcv h1
  · rw [hp,map_smul,hv']
  refine ⟨q.parameters.n,algebraMap K R (c*c)⁻¹,?_⟩
  rw [map_smul,smul_mul_assoc,mul_smul_comm c v',smul_smul,← Algebra.smul_def,
    inv_smul_smul₀ (mul_ne_zero hn hn),hz]

theorem finite_untwist_tate (red : G.Reductive) (p : d.RootGroups) :
    Algebra.FiniteType K (Untwist K G.T) := by
  let := red.domain
  let : Algebra.FiniteType K G.Involutions :=
    Algebra.FiniteType.of_surjective _ (Inversion.restrict_surjective G.σ)
  let r : d.CascadeParameters := ⟨p.member⟩
  obtain ⟨_,_,o,_⟩ := (d.degrees red).both r (r.negative red)
  let := o.group.right_finiteType red.smooth
  let e := o.group.squareRoot red.smooth
  exact Algebra.FiniteType.of_surjective e.symm.toAlgHom e.symm.surjective

theorem untwisted (red : G.Reductive) :
    ∃ S, Common (G.tateUntwist red.smooth) S := by
  let := red.domain
  obtain ⟨F⟩ := flag_existence K G red
  obtain ⟨d⟩ := F.data_exists red
  obtain ⟨hrank,hnod⟩ := root_structure K G red F d
  let q := hrank.sectionData hnod red
  have hs : q.parameters.RootSpaces := hrank.spaces hnod
  let := finite_untwist_tate red q.parameters
  obtain ⟨j,hj⟩ := tate_chart red q.parameters
  obtain ⟨C,hC,hc⟩ := invariant_tate red d
  obtain ⟨D,z,_,_,_,_,_,_,_,_,h⟩ := Chart.construct red q hj hs hrank hnod hC hc
  exact ⟨_,h⟩

end
end PhaseTwo.Trace
