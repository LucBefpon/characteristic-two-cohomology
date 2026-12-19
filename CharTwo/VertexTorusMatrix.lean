import CharTwo.VertexTorusLaurent
import CharTwo.SymbolBorelConjugate

/-!
# A finite matrix action with generating coefficients

The matrix coefficients are chosen in one fixed basis. Their
polynomial algebra surjects onto the entire coordinate ring. This
allows diagonalization in any other basis with a uniform bound on
the support of the equations.
-/

noncomputable section
namespace CharTwo.AffineGroup.Torus

open CharTwo.Lattice CharTwo.Lattice.Diagonal Symbol MvPolynomial
set_option autoImplicit false

variable {K A V : Type} [Field K] [CommRing A] [Algebra K A]
    [AddCommGroup V] [Module K V] {G : AffineGroup K A} {n : ℕ}
    {π : Action K (G.Point K) V} {b : Module.Basis (Fin n) K V}

def entries (b : Module.Basis (Fin n) K V) (f : Module.End K V) (i : Fin n × Fin n) : K :=
  b.coord i.1 (f (b i.2))

theorem entries_injective (b : Module.Basis (Fin n) K V) : Function.Injective (entries b) :=
  fun _ _ h => b.ext fun j => b.ext_elem fun i => congrFun h (i,j)

structure MatrixModel (π : Action K (G.Point K) V) (b : Module.Basis (Fin n) K V) where
  reg : Flag.RegularCoefficients π
  gen : Fin n × Fin n → A
  eval : ∀ g : G.Point K, ∀ i, g.eval (gen i) = entries b (π g) i
  onto : Function.Surjective (aeval (R := K) gen)

namespace MatrixModel

variable (M : MatrixModel π b)

theorem eval_poly (p : MvPolynomial (Fin n × Fin n) K) (g : G.Point K) :
    g.eval (aeval M.gen p) = aeval (entries b (π g)) p := by
  have he : g.eval.comp (aeval M.gen) = aeval (R := K) (entries b (π g)) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,aeval_X,aeval_X,M.eval]
  exact DFunLike.congr_fun he p

include M in
theorem injective : Function.Injective π := by
  intro g h e
  apply Point.ext
  apply AlgHom.ext
  intro a
  obtain ⟨p,rfl⟩ := M.onto a
  rw [M.eval_poly,M.eval_poly,e]

private theorem action_coordinates (f : Module.End K V) (v : V) (l : V →ₗ[K] K) :
    l (f v) = ∑ j, ∑ i, (b.repr v j * l (b i)) * entries b f (i,j) := by
  conv_lhs => rw [← b.sum_repr v,map_sum,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,map_smul]
  conv_lhs => rw [← b.sum_repr (f (b j)),map_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,smul_eq_mul,smul_eq_mul,entries,Module.Basis.coord_apply]
  change _ = _ * (b.repr (f (b j))) i
  ring

theorem of_generating (sep : G.separating) {W : Submodule K A}
    (h : Weights.Stable G.regularL W) (hg : Algebra.adjoin K (W : Set A) = ⊤)
    (b : Module.Basis (Fin n) K W) : Nonempty (MatrixModel h.restrict b) := by
  let reg := (Flag.regular_coefficients G).restrict h
  choose z hz using fun i : Fin n × Fin n => reg (b.coord i.1) (b i.2)
  let S := Algebra.adjoin K (Set.range z)
  have hw : Algebra.adjoin K (W : Set A) ≤ S.comap G.σ := by
    apply Algebra.adjoin_le
    intro a ha
    let v : W := ⟨a,ha⟩
    let l := G.ε.toLinearMap.comp W.subtype
    have he : G.σ a = ∑ j, ∑ i, (b.repr v j * l (b i)) • z (i,j) := by
      apply sep
      intro g
      rw [← Point.inv_eval]
      have hh : g⁻¹.eval a = l (h.restrict g v) := by
        change G.regular a g⁻¹ = G.ε (G.regularL g a)
        rw [← G.regular_one,G.regular_left,mul_one]
      rw [hh,action_coordinates (b := b)]
      simp only [map_sum,map_smul,smul_eq_mul,hz,entries]
    change G.σ a ∈ S
    rw [he]
    exact S.sum_mem (fun j _ => S.sum_mem fun i _ =>
      S.smul_mem (Algebra.subset_adjoin ⟨(i,j),rfl⟩) _)
  refine ⟨reg,z,fun g i => hz i g,?_⟩
  rw [← AlgHom.range_eq_top,aeval_range]
  apply top_unique
  intro a _
  have ha : G.σ a ∈ Algebra.adjoin K (W : Set A) := by rw [hg];trivial
  have hb : G.σ (G.σ a) ∈ S := hw ha
  rwa [G.involutive] at hb

theorem exists_model (G : AffineGroup K A) [Algebra.FiniteType K A] (sep : G.separating) :
    ∃ W : Submodule K A, ∃ π : Action K (G.Point K) W, ∃ n : ℕ,
      ∃ b : Module.Basis (Fin n) K W, Nonempty (MatrixModel π b) := by
  obtain ⟨W,hW,h,hg⟩ := G.finite_generators
  exact ⟨W,h.restrict,_,Module.finBasis K W,of_generating sep h hg _⟩

end MatrixModel

def diagonal (b : Module.Basis (Fin n) K V) : TorusPoints K n →* Module.End K V where
  toFun t := b.constr K fun i => (t i : K) • b i
  map_one' := by
    apply b.ext
    intro i
    simp
  map_mul' t z := by
    apply b.ext
    intro i
    simp only [Module.Basis.constr_basis,Pi.mul_apply,Units.val_mul,mul_apply_eq_comp,map_smul,
      smul_smul,mul_comm]

theorem diagonal_apply (b : Module.Basis (Fin n) K V) (t : TorusPoints K n) (i : Fin n) :
    diagonal b t (b i) = (t i : K) • b i := Module.Basis.constr_basis _ _ _ _

theorem diagonal_injective (b : Module.Basis (Fin n) K V) : Function.Injective (diagonal b) := by
  intro x y he
  funext i
  have h := LinearMap.congr_fun he (b i)
  rw [diagonal_apply,diagonal_apply] at h
  exact Units.ext (smul_left_injective K (b.ne_zero i) h)

def unitBand (n : ℕ) := (Finset.univ : Finset (Fin n)).image unitVector

theorem mon_unit (t : TorusPoints K n) (i : Fin n) : mon K (unitVector i) t = (t i : K) := by
  unfold mon character
  rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [unitVector]
  intro j _ h
  simp [unitVector,h]

theorem diagonal_band (b : Module.Basis (Fin n) K V) (v : V) (l : V →ₗ[K] K) :
    (fun t => l (diagonal b t v)) ∈ band K (unitBand n) := by
  have he : (fun t => l (diagonal b t v)) =
      ∑ i, (b.repr v i * l (b i)) • mon K (unitVector i) := by
    funext t
    conv_lhs => rw [← b.sum_repr v,map_sum,map_sum]
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,diagonal_apply,map_smul,map_smul,Pi.smul_apply,mon_unit,smul_eq_mul,
      smul_eq_mul,smul_eq_mul]
    ring
  rw [he]
  exact Submodule.sum_mem _ (fun i hi => Submodule.smul_mem _ _ (mon_mem
    (Finset.mem_image_of_mem unitVector hi)))

end CharTwo.AffineGroup.Torus
