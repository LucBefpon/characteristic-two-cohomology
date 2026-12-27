import PhaseTwo.DerivedGenerators

/-!
# Characters cutting out the derived torus

A weight killing every simple coroot is dominant and its normalized
minor has trivial restriction to the commutator subgroup. The proof
uses the upper simple root formula and the lower invariance of a minor.
-/
namespace PhaseTwo.Derived
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.PhaseTwo.AC CharTwo.Symbol
open CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {a b : F.P} {p : d.RootGroups}
open CharTwo.Highest

variable {f g : A}

theorem weight_free (red : G.Reductive) (d : F.Data) (h : restriction d a = 0) :
    d.Dominant a := by
  obtain ⟨rank,_⟩ := root_structure K G red F d
  exact (rank.support.positive.dominant_simple a).mpr fun b hb =>
    le_of_eq (congrFun h (⟨b,hb⟩ : Node d)).symm

theorem root_fixes (red : G.Reductive) (hf : F.Minor a f) (h : restriction d a = 0)
    (hp : p.RootSpaces) (hb : b ∈ d.roots) (hs : b ∈ simpleRoots d.roots) (t : K) :
    G.rightPull ((p.root b hb).plus.u t) f = f := by
  let := red.domain
  have hd := weight_free red d h
  obtain ⟨rank,_⟩ := root_structure K G red F d
  apply sub_eq_zero.mp
  apply hp.dense_product rank.central
  rintro u hu _ ⟨s,rfl⟩ v hv
  have h₀ : Lattice.pair a (d.coroot b) = 0 := congrFun h (⟨b,hs⟩ : Node d)
  obtain ⟨r,hr⟩ := minor_simple_cell red hd hf p hb hs (m := 0) h₀ hv
  let w := (p.root b hb).plus.u t
  have hw : (u * F.T.τ s * v).eval (G.rightPull w f) = (u * F.T.τ s * v * w).eval f :=
    G.regular_right f w (u * F.T.τ s * v)
  rw [map_sub,sub_eq_zero,hw,hf.at_product hu s hv,mul_assoc _ v,
    mul_assoc u _ (v * w),minor_upper hf hu,minor_torus_left red hd hf s]
  unfold w
  rw [hr,pow_zero,mul_one]

theorem derived_fixes (red : G.Reductive) (hf : F.Minor a f) (h : restriction d a = 0)
    (x : G.Point K) (hx : x ∈ _root_.commutator (G.Point K)) : G.rightPull x f = f := by
  let := red.domain
  obtain ⟨rank,hnd⟩ := root_structure K G red F d
  let r := rank.rootGroups hnd
  rw [← simple_eq red r,simpleGroup] at hx
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨b,hb,hs,t,rfl|rfl⟩ := hx
    · exact root_fixes red hf h (rank.spaces hnd) hb hs t
    exact hf.lower _ ((r.root b hb).negative t)
  | one => rw [rightPull_one,AlgHom.id_apply]
  | mul x y _ _ hx hy => rw [rightPull_mul,AlgHom.comp_apply,hy,hx]
  | inv x _ hx =>
    have h' := congrArg (G.rightPull x⁻¹) hx
    rw [← AlgHom.comp_apply,← rightPull_mul,inv_mul_cancel,rightPull_one,AlgHom.id_apply] at h'
    exact h'.symm

theorem free_minor (red : G.Reductive) (hf : F.Minor a f) (h : restriction d a = 0) :
    (Hull.incl (_root_.commutator (G.Point K))).pull f = 1 := by
  rw [Hull.pull,← sub_eq_zero,← map_one (Hull.π _),← map_sub,Hull.zero_iff]
  intro x hx
  rw [map_sub,map_one,sub_eq_zero,← one_mul x,← G.regular_apply,← G.regular_right]
  change G.regular (G.rightPull x f) 1 = 1
  rw [derived_fixes red hf h x hx,G.regular_apply,Point.one_eval,Algebra.algebraMap_self_apply,hf.norm]

theorem derived_minor (red : G.Reductive) (d : F.Data) {a b : F.P} {f g : A}
    (hf : F.Minor a f) (hg : F.Minor b g) (he : restriction d a = restriction d b) :
    (Hull.incl (_root_.commutator (G.Point K))).pull f =
      (Hull.incl (_root_.commutator (G.Point K))).pull g := by
  have h : restriction d (a-b) = 0 := by rw [map_sub,he,sub_self]
  obtain ⟨t,ht⟩ := all_dominant_realized red F d (weight_free red d h)
  have hm := ht.mul hg
  rw [sub_add_cancel] at hm
  rw [minor_unique red F d hf hm,map_mul,free_minor red ht h,one_mul]

theorem torus_kernel (red : G.Reductive) (d : F.Data)
    {t : TorusPoints K F.rank} (ht : F.T.τ t ∈ (Hull.embed (_root_.commutator (G.Point K))).range)
    (a : F.P) (he : restriction d a = 0) : character a t = 1 := by
  obtain ⟨f,hf⟩ := all_dominant_realized red F d (weight_free red d he)
  have h : (F.T.τ t).eval f = 1 := by
    obtain ⟨x,hx⟩ := ht
    rw [← hx,Hull.embed,Hom.point_eval,free_minor red hf he,map_one]
  rw [← one_mul (F.T.τ t),minor_torus hf,Point.one_eval,Algebra.algebraMap_self_apply,hf.norm,
    mul_one] at h
  have hu : character (-a) t = 1 := Units.ext h
  rwa [character_neg,inv_eq_one] at hu

end
end PhaseTwo.Derived
