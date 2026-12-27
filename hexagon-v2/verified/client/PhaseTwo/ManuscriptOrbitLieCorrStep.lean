import PhaseTwo.ManuscriptOrbitLieCorrJet

/-!
# Lifting a first-order correction to the two smooth subgroups

The error ideal may be nilpotent of arbitrarily high order. We
construct both factors over the test algebra, using formal smoothness
only after identifying their first-order terms.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.LieTranslation

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry CharTwo.Vertex
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.ManuscriptStabilizer
open scoped Classical TensorProduct
open Algebra.TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {K A B C R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {Y : AffineGroup K A} {D : AffineGroup K B} {G : AffineGroup K C}
    {z : Y.Point B} {π : Y.Hom G}


open CharTwo.Lattice CharTwo.Geometric CharTwo.Stabilizer
open _root_.PhaseTwo.Chart _root_.PhaseTwo.Residual
open CharTwo.Extension.WeylInvolutions CharTwo.Symbol CharTwo.Highest

variable {U : Y.SubgroupEquations} {J H : Subgroup (Y.Point K)} {f : Y.Point K}
    {r : ℕ} {T : Y.Torus r} {t : TorusPoints K r}
    {I : Ideal R} {g : Y.Point R} {v : Y.lie}

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem lift_closed (hc : Y.Connected (H : Set (Y.Point K))) (hn : IsNilpotent I)
    {z : Y.Point (R ⧸ I)} (hz : z ∈ (closed H).points _) :
    ∃ u ∈ (closed H).points R, reduce I u = z := by
  let p := Ideal.Quotient.mkₐ K I
  have hn' : IsNilpotent (RingHom.ker p) := by
    rw [show RingHom.ker p = I from Ideal.Quotient.mkₐ_ker K I]
    exact hn
  obtain ⟨x,hx⟩ := hz
  obtain ⟨f,hf⟩ := Smooth.lift_nilpotent (G := Hull.scheme H) (Hull.smooth H hc) p
    (Ideal.Quotient.mkₐ_surjective K I) hn' x.eval
  let u := (Hull.incl H).point (⟨f⟩ : (Hull.scheme H).Point R)
  refine ⟨u,⟨_,rfl⟩,Eq.trans ?_ hx⟩
  exact congrArg (Hull.incl H).point (show (⟨p.comp f⟩ : (Hull.scheme H).Point _) = x from
    Point.ext hf)

theorem lift_family (hc : Y.Connected (H : Set (Y.Point K))) (hn : IsNilpotent I)
    {n : ℕ} (u : Fin n → Y.lie) (hu : ∀ i, u i ∈ subgroupLie H)
    (c : Fin n → R) (hm : ∀ i, c i ∈ I) (s : Finset (Fin n)) :
    ∃ z ∈ (closed H).points R, reduce I z = 1 ∧
      ∀ a, jet I z a = ∑ i ∈ s, (u i).val.lin a • Ideal.Quotient.mkₐ K (I^2) (c i) := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨1,((closed H).points R).one_mem,map_one _,fun a => by
      rw [jet_apply,sub_self,map_zero,Finset.sum_empty]⟩
  | @insert i s hi ih =>
    obtain ⟨z,hz,he,hd⟩ := ih
    let q := Ideal.Quotient.mkₐ K (I^2)
    have hsq : q (c i) ^ 2 = 0 := by
      rw [← map_pow]
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      rw [sq,sq]
      exact Ideal.mul_mem_mul (hm i) (hm i)
    obtain ⟨x,hx,hv⟩ := linear_point (U := closed H) (hu i) hsq
    have hn' : IsNilpotent (I^2) := by
      obtain ⟨m,hm⟩ := hn
      exact ⟨m,by rw [← pow_mul,Nat.mul_comm,pow_mul,hm,zero_pow (by decide : (2:ℕ) ≠ 0)]⟩
    obtain ⟨y,hy,rfl⟩ := lift_closed hc hn' hx
    have hj (a : A) : jet I y a = (u i).val.lin a • q (c i) := by
      rw [jet_apply,map_sub]
      exact hv a
    have hy' : reduce I y = 1 := by
      rw [← map_one (reduce (G := Y) I),reduce_eq]
      intro a
      have h := hj a
      rw [jet_apply,← map_smul] at h
      have h' : y.eval a - (1 : Y.Point R).eval a - (u i).val.lin a • c i ∈ I :=
        Ideal.pow_le_self (by decide : 2 ≠ 0) (Ideal.Quotient.eq.mp h)
      exact (I.sub_mem_iff_left (by rw [Algebra.smul_def]; exact I.mul_mem_left _ (hm i))).mp h'
    refine ⟨y*z,((closed H).points R).mul_mem hy hz,by rw [map_mul,hy',he,one_mul],?_⟩
    intro a
    rw [jet_mul hy' he,hd,hj,Finset.sum_insert hi]

theorem correction (redY : Y.Reductive) (ht : T.τ.range ≤ J)
    (hu : tangent U ≤ joint (T.central ⊤) J) (hj : Y.Connected (J : Set (Y.Point K)))
    (hn : IsNilpotent I) (hx : reduce I g = 1) (hg : adjusted T U g) :
    ∃ y ∈ (closed (T.central ⊤)).points R, ∃ z ∈ (closed J).points R,
      reduce (I^2) g = reduce (I^2) (y*z) := by
  obtain ⟨n,u,f,hu',hf⟩ := coordinates (joint (T.central ⊤) J)
  choose v hv w hw he using fun i => Submodule.mem_sup.mp (hu' i)
  let c (i : Fin n) := g.eval (f i) - (1 : Y.Point R).eval (f i)
  have hc (i : Fin n) : c i ∈ I := reduce_one hx _
  obtain ⟨y,hy,hy',hvy⟩ := lift_family (T.central_connected ⊤) hn v hv c hc Finset.univ
  obtain ⟨z,hz,hz',hwz⟩ := lift_family hj hn w hw c hc Finset.univ
  refine ⟨y,hy,z,hz,Point.ext (AlgHom.ext fun a => ?_)⟩
  suffices jet I g a = jet I (y*z) a from sub_left_inj.mp this
  rw [jet_mul hy' hz',hvy,hwz,← Finset.sum_add_distrib]
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro l
  obtain ⟨t,ht',hval⟩ := coefficient redY ht hu hx hg l
  rw [map_sub,sub_eq_zero,← hval,hf _ ht',map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← he,← add_smul,map_smul,smul_eq_mul,mul_comm,hval,jet_apply]
  rfl

end PhaseTwo.ManuscriptOrbit.LieTranslation
