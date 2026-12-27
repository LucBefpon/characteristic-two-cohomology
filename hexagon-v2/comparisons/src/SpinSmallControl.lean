import SpinFamilyMap

/-!
# Subgroup and infinitesimal kernel computations for the small families

The actual scalar equations imply centrality and descent of squares. The
zero test algebra is included even though the released Family.ρ is indexed
by algebras of characteristic two.
-/
namespace PhaseTwo.ManuscriptLate.SpinComparison
noncomputable section
open CharTwo CharTwo.AffineGroup
open PhaseTwo.ManuscriptLate.Small (spin₃ spin₄ spin₅ cover₃ cover₄ cover₅ leftMatrix rightMatrix)
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000
attribute [local instance] tensor_finiteType Sp.finite
variable {K A R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] {G : AffineGroup K A} {n : ℕ} {alt : Bool}

theorem trivial_point [Subsingleton R] (x : G.Point R) : x = 1 :=
  Point.ext (AlgHom.ext fun _ => Subsingleton.elim _ _)

theorem sp_control (x : (Sp.group K n).Point R) {u : R} (hu : u^2 = 1)
    (hx : (Sp.points K n R x).val = u • (1 : Sp.M n R)) :
    x ∈ Subgroup.center ((Sp.group K n).Point R) ∧ Point.extend (atOne K u) x = 1 := by
  constructor
  · apply Subgroup.mem_center_iff.mpr
    intro y
    apply (Sp.points K n R).injective
    rw [map_mul,map_mul,show Sp.points K n R x = Small.scalar n u hu from Subtype.ext hx]
    exact (Small.scalar_central _ u hu).symm
  apply (Sp.points K n _).injective
  rw [map_one]
  apply Subtype.ext
  change (Sp.points K n R x).val.map (atOne K u) = 1
  rw [hx]
  ext i j
  simp only [Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,map_mul,reduce_unit,one_mul,
    Matrix.one_apply]
  split <;> simp

variable [CharP K 2] [IsAlgClosed K]

omit [IsAlgClosed K] in
theorem control_of_char [Algebra.FiniteType K A] (red : G.Reductive) (V : Small.Family G n alt)
    (h : ∀ {S : Type} [CommRing S] [Algebra K S] [CharP S 2] (x : G.Point S),
      V.ρ S x = 1 → x ∈ Subgroup.center (G.Point S) ∧
      ∃ u : S, u^2 = 1 ∧ Point.extend (atOne K u) x = 1) :
    KernelControl (ambientMap red V) := by
  have he {S : Type} [CommRing S] [Algebra K S] (x : G.Point S)
      (hx : (ambientMap red V).point x = 1) : x ∈ Subgroup.center (G.Point S) ∧
      ∃ u : S, u^2 = 1 ∧ Point.extend (atOne K u) x = 1 := by
    rcases subsingleton_or_nontrivial S with h'|h'
    · rw [trivial_point x]
      exact ⟨Subgroup.one_mem _,1,one_pow _,map_one _⟩
    let := charP_of_injective_algebraMap (algebraMap K S).injective 2
    exact h x ((ambient_kernel red V x).mp hx)
  exact ⟨fun _ hx => (he _ hx).1,fun _ hx => (he _ hx).2⟩

variable (K)

omit [IsAlgClosed K] in
theorem control_three : KernelControl (ambientMap (Sp.reductive K 1) (cover₃ K)) := by
  apply control_of_char
  intro R _ _ _ x hx
  obtain ⟨u,⟨hu,hg⟩,_⟩ := (Small.kernel₃ K x).mp hx
  obtain ⟨hc,he⟩ := sp_control x hu hg
  exact ⟨hc,u,hu,he⟩

omit [IsAlgClosed K] in
theorem control_five : KernelControl (ambientMap (Sp.reductive K 2) (cover₅ K)) := by
  apply control_of_char
  intro R _ _ _ x hx
  obtain ⟨u,⟨hu,hg⟩,_⟩ := (Small.kernel₅ K x).mp hx
  obtain ⟨hc,he⟩ := sp_control x hu hg
  exact ⟨hc,u,hu,he⟩

abbrev redFour := Blocks.reductive (Sp.reductive K 1) (Sp.reductive K 1)

theorem control_four : KernelControl (ambientMap (redFour K) (cover₄ K)) := by
  apply control_of_char
  intro R _ _ _ x hx
  obtain ⟨u,⟨hu,hl,hr⟩,_⟩ := (Small.kernel₄ K x).mp hx
  let H := spin₃ K
  obtain ⟨hc,he⟩ := sp_control ((fstHom H H).point x) hu hl
  obtain ⟨hc',he'⟩ := sp_control ((sndHom H H).point x) hu hr
  refine ⟨Subgroup.mem_center_iff.mpr ?_,u,hu,?_⟩
  · intro y
    apply Product.point_ext H H
    · rw [map_mul,map_mul]
      exact Subgroup.mem_center_iff.mp hc _
    rw [map_mul,map_mul]
    exact Subgroup.mem_center_iff.mp hc' _
  apply Product.point_ext H H
  · rw [CoverCommutator.extend_point,he,map_one]
  rw [CoverCommutator.extend_point,he',map_one]

end
end PhaseTwo.ManuscriptLate.SpinComparison
