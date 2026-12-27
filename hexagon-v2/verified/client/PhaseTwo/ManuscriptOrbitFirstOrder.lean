import PhaseTwo.ManuscriptOrbitInfinitesimal

/-!
# First order factorization by two subgroup schemes

The ambient infinitesimal displacement is tested by scalar-valued
linear functionals. For a tangent decomposition, each coefficient in
the nilpotent ideal has square zero, so the two linear combinations
are realized by genuine subgroup points before reduction.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit

open CharTwo CharTwo.AffineGroup CharTwo.Geometric CharTwo.Stabilizer

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 140000

variable {K A R ι : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] {G : AffineGroup K A} {I : Ideal R}
    {U V W : G.SubgroupEquations} {v : G.lie} {x y : G.Point R}

def jet (I : Ideal R) (x : G.Point R) : A →ₗ[K] R ⧸ I^2 :=
  deviation G.ε (reduce (I^2) x).eval

theorem jet_apply (I : Ideal R) (x : G.Point R) (a : A) :
    jet I x a = Ideal.Quotient.mkₐ K (I^2) (x.eval a - (1 : G.Point R).eval a) := by
  rw [jet,deviation_apply,map_sub,Point.one_eval,AlgHom.commutes,constant_apply]
  rfl

theorem jet_mul (hx : reduce I x = 1) (hy : reduce I y = 1) (a : A) :
    jet I (x*y) a = jet I x a + jet I y a := by
  rw [jet_apply,jet_apply,jet_apply,← map_add]
  apply Ideal.Quotient.eq.mpr
  convert add_first hx hy a using 1
  ring

theorem jet_derivation (hx : reduce I x = 1) : Tangent G.ε (jet I x) := by
  let p := Ideal.Quotient.factorₐ K (Ideal.pow_le_self (I := I) (by decide : 2 ≠ 0))
  apply tangent_deviation (p := p)
  · intro a b
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mkₐ_surjective K (I^2) a
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mkₐ_surjective K (I^2) b
    intro ha hb
    rw [← map_mul]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [sq]
    exact Ideal.mul_mem_mul (Ideal.Quotient.eq_zero_iff_mem.mp ha)
      (Ideal.Quotient.eq_zero_iff_mem.mp hb)
  · exact congrArg Point.eval hx

theorem jet_functional (hx : reduce I x = 1) (hu : x ∈ U.points R)
    (l : Module.Dual K (R ⧸ I^2)) :
    ∃ v ∈ tangent U, ∀ a, v.val.lin a = l (jet I x a) := by
  let v := Dual.ofLin G (l.comp (jet I x))
  have hv : v ∈ G.lie := by
    intro a b
    change l (jet I x (a*b)) = G.ε a * l (jet I x b) + G.ε b * l (jet I x a)
    rw [jet_derivation hx a b,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  refine ⟨⟨v,hv⟩,?_,fun _ => rfl⟩
  intro a ha
  change l (jet I x a) = 0
  have h (z : G.Point R) (hz : z ∈ U.points R) : z.eval a = 0 :=
    (U.test _ _).mp hz ha
  rw [jet_apply,h x hu,h _ (U.points R).one_mem,sub_self,map_zero,map_zero]

theorem jet_family (hs : ∀ r ∈ I, r^2 = 0) (u : ι → G.lie) (hu : ∀ i, u i ∈ tangent U)
    (c : ι → R) (hc : ∀ i, c i ∈ I) (s : Finset ι) :
    ∃ z ∈ U.points R, reduce I z = 1 ∧
      ∀ a, jet I z a = ∑ i ∈ s, (u i).val.lin a • Ideal.Quotient.mkₐ K (I^2) (c i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨1,(U.points R).one_mem,map_one _,fun a => by
      rw [jet_apply,sub_self,map_zero,Finset.sum_empty]⟩
  | @insert i s hi ih =>
    obtain ⟨z,hz,he,hd⟩ := ih
    obtain ⟨y,hy,hv⟩ := linear_point (hu i) (hs _ (hc i))
    have hy' : reduce I y = 1 := by
      rw [← map_one (reduce (G := G) I),reduce_eq]
      intro a
      rw [hv,Algebra.smul_def]
      exact I.mul_mem_left _ (hc i)
    refine ⟨y*z,(U.points R).mul_mem hy hz,by rw [map_mul,hy',he,one_mul],?_⟩
    intro a
    rw [jet_mul hy' he,hd,jet_apply,hv,map_smul,Finset.sum_insert hi]

variable [CharP K 2] [Algebra.FiniteType K A]

theorem first_order (hs : ∀ r ∈ I, r^2 = 0)
    (ht : tangent U ≤ tangent V ⊔ tangent W) (hx : reduce I x = 1) (hu : x ∈ U.points R) :
    ∃ y ∈ V.points R, ∃ z ∈ W.points R, reduce (I^2) x = reduce (I^2) (y*z) := by
  obtain ⟨n,u,f,hu',hf⟩ := coordinates (tangent U)
  choose v hv w hw he using fun i => Submodule.mem_sup.mp (ht (hu' i))
  let c (i : Fin n) := x.eval (f i) - (1 : G.Point R).eval (f i)
  have hc (i : Fin n) : c i ∈ I := reduce_one hx _
  obtain ⟨y,hy,hy',hvy⟩ := jet_family hs v hv c hc Finset.univ
  obtain ⟨z,hz,hz',hwz⟩ := jet_family hs w hw c hc Finset.univ
  refine ⟨y,hy,z,hz,Point.ext (AlgHom.ext fun a => ?_)⟩
  suffices jet I x a = jet I (y*z) a from sub_left_inj.mp this
  rw [jet_mul hy' hz',hvy,hwz,← Finset.sum_add_distrib]
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro l
  obtain ⟨t,ht',hval⟩ := jet_functional hx hu l
  rw [map_sub,sub_eq_zero,← hval,hf _ ht',map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← he,← add_smul,map_smul,smul_eq_mul,mul_comm,hval,jet_apply]
  rfl

end PhaseTwo.ManuscriptOrbit
