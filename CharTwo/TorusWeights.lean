import CharTwo.TorusFlags
import CharTwo.HeightFiltration
import CharTwo.HeightDegree
import CharTwo.VertexCupGrading

/-!
# Height comparisons for the empty root system

The only self-dual character is zero. Its induced representation
consists of constants. The evaluation maps in every row are computed
using the same matrix entries as for positive rank root systems.
-/
namespace CharTwo
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]

theorem Untwist.scalar [CharP K 2] [IsAlgClosed K]
    (h : Function.Surjective (algebraMap K B)) :
    Function.Surjective (algebraMap K (Untwist K B)) := by
  intro x
  obtain ⟨b,rfl⟩ := (Untwist.of K B).surjective x
  obtain ⟨k,rfl⟩ := h b
  obtain ⟨c,rfl⟩ := IsAlgClosed.exists_pow_nat_eq k (by decide : 0 < 2)
  exact ⟨c,rfl⟩

namespace AffineGroup
variable {G : AffineGroup K A} {F : G.Flag}

theorem AlgebraAction.scalar_act (X : G.AlgebraAction B)
    (h : Function.Surjective (algebraMap K B)) (g : G.Point K) (x : B) : X.act g x = x := by
  obtain ⟨k,rfl⟩ := h x
  exact (X.act g).commutes k

namespace Flag.Toral
variable (h : F.Toral) (d : F.Data)
section
variable [Infinite K] (X : G.AlgebraAction B)
include h

theorem constant_section (i : d.Λ) (f : d.nabla i.val) (g : G.Point K) :
    f.val g = f.val 1 := by
  obtain ⟨t,ht⟩ := h g⁻¹
  have he := f.property.2.2 1 (F.T.τ t) ⟨t,rfl⟩
  change f.val (1 * (F.T.τ t)⁻¹) = F.T.χ i.val (F.T.τ t) * f.val 1 at he
  have hz : character i.val t = 1 := by rw [h.lambda,character_zero]
  rw [Torus.χ_apply,hz,Units.val_one,one_mul,ht,inv_inv,one_mul] at he
  exact he

theorem sections : d.HasSections := by
  intro i
  exact ⟨⟨1,by rw [h.lambda]; exact d.nabla_one⟩,rfl⟩

variable (scalar : Function.Surjective (algebraMap K B))

include scalar in
theorem peaks (e : B →ₐ[K] K) : d.Peaks X e := by
  have hg (g : G.Point K) (x : B) : Representation.onPoints X.rep g x = x :=
    (X.act_rep g x).trans (X.scalar_act scalar g x)
  refine ⟨h.expansion d,?_,?_,?_⟩
  · intro u _ i x _ j _
    rw [hg,sub_self,map_zero]
  · intro u _ i x _ j _
    rw [hg,sub_self,map_zero]
  · intro i x hx hi
    constructor
    · obtain ⟨k,rfl⟩ := scalar x
      rw [AlgHom.commutes,Algebra.algebraMap_self_apply]
      exact fun he => hx (by rw [he,map_zero])
    · suffices i = 0 by rw [this]; exact d.Λ.zero_mem
      by_contra hn
      obtain ⟨t,ht⟩ := Lattice.separate (K := K) hn
      have he := (d.eig_iff X.rep).mp hi.1 t
      rw [hg] at he
      exact ht (Units.ext (smul_left_injective K hx
        (he.symm.trans (by rw [character_zero, Units.val_one]; exact (one_smul K x).symm))))

theorem full {e : B →ₐ[K] K} (p : d.Peaks X e) : p.Full := by
  intro m y
  by_cases hn : Nonempty ↥(p.expansion.row m)
  · obtain ⟨i⟩ := hn
    have hm : m = 0 := by
      have hi := p.expansion.mem_row.mp i.property
      rw [h.lambda,d.height_zero] at hi
      exact hi.symm
    subst m
    let c := (y i).val 1
    let x : d.W X.rep 0 := ⟨c • (1 : B),Submodule.smul_mem _ c (d.W_one X)⟩
    refine ⟨x,funext fun j => ?_⟩
    have hij : j = i := Subtype.ext (Subtype.ext ((h.lambda d _).trans (h.lambda d _).symm))
    subst j
    apply Subtype.ext
    funext g
    rw [p.rows_apply,d.matrix_apply]
    change e ((d.split X.rep).proj i.val.val (X.act g⁻¹ (c • 1))) = _
    conv_lhs => rw [h.lambda]
    rw [map_smul,map_one,map_smul,(d.split _).proj_same (d.weight_one X),map_smul,
      map_one,smul_eq_mul,mul_one]
    exact (h.constant_section d _ (y i) g).symm
  · refine ⟨0,funext fun i => ?_⟩
    exact (hn ⟨i⟩).elim

include scalar in
theorem weights [Nontrivial B] : d.WeightConclusion X := by
  let e : K ≃ₐ[K] B := AlgEquiv.ofBijective (Algebra.ofId _ _)
    ⟨(algebraMap K B).injective,scalar⟩
  let p := h.peaks d X scalar e.symm.toAlgHom
  exact p.conclusion (h.sections d) (h.full d X p)

end

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
include h in
theorem cohomological (s : G.Smooth) :
    d.CohomologicalComparison s := by
  let := Bar.nontrivial_cup K G.Aug
  let : Nontrivial (Untwist K G.H) := (Untwist.of K G.H).symm.toRingHom.domain_nontrivial
  have scalar := Untwist.scalar (F.T.cup_scalar h (G.separating_of_smooth s))
  let e : K ≃ₐ[K] Untwist K G.H := AlgEquiv.ofBijective (Algebra.ofId _ _)
    ⟨(algebraMap K (Untwist K G.H)).injective,scalar⟩
  let X := G.cupUntwist s
  let p := h.peaks d X scalar e.symm.toAlgHom
  have hs : d.ScaledGrading X e.symm.toAlgHom G.untwistGrading := by
    constructor
    · intro q g x hx
      rwa [X.scalar_act scalar]
    · intro n x hx z
      rw [X.scalar_act scalar]
      by_cases hn : n = 0
      · rw [hn,pow_zero,one_mul]
      change Untwist.val x ∈ G.cupDegree n at hx
      rw [G.cupDegree_nat,F.T.cup_positive h (G.separating_of_smooth s) hn,
        Submodule.mem_bot] at hx
      have hz : x = 0 := (Untwist.of K G.H).symm.injective (hx.trans (map_zero _).symm)
      rw [hz,map_zero,mul_zero]
  have hf := h.full d X p
  refine ⟨p.heightIso hf, fun q z => ?_⟩
  rw [hs.induced p hf]
  change d.inducedPiece X (Untwist.sub (G.cupDegree q)) z ↔ _
  rw [G.cupDegree_nat]

end Flag.Toral
end AffineGroup
end
end CharTwo
