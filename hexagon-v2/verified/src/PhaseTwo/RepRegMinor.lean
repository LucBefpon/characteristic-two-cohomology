import PhaseTwo.RepReg
import Mathlib.LinearAlgebra.Determinant

/-!
# Bilinear regular families and the open locus of an injective differential
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K R S A B : Type} [Field K] [CommRing R] [CommRing S]
    [CommRing A] [CommRing B] [Algebra K R] [Algebra K S] [Algebra K A] [Algebra K B]
open CharTwo.AffineGroup.OrbitRank Module
variable {U V W : Type} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    {ι : Type} {x : R →ₐ[K] K} {v : ι → tangentSpace x}
    {f g : (R →ₐ[K] K) → V} {df dg : ι → V}


theorem DAt.bilin [Module.Finite K V] {g : (R →ₐ[K] K) → U} {dg : ι → U}
    (hf : DAt v f df) (hg : DAt v g dg) (L : V →ₗ[K] U →ₗ[K] W) :
    DAt v (fun z => L (f z) (g z)) (fun i => L (f x) (dg i) + L (df i) (g x)) := by
  let b := Module.finBasis K V
  have he (a : V) (c : U) : ∑ j, b.coord j a • L (b j) c = L a c := by
    simpa only [map_sum,map_smul,LinearMap.flip_apply,Module.Basis.coord_apply]
      using congrArg (L.flip c) (b.sum_repr a)
  have h (j) := (hf.lin (b.coord j)).smul (hg.lin (L (b j)))
  refine (DAt.sum Finset.univ (fun j _ => h j)).congr (fun z => he _ _) (fun i => ?_)
  rw [Finset.sum_add_distrib,he,he]

theorem Reg.of_coords [Module.Finite K V] {I : Type} [Fintype I] (b : Basis I K V)
    (h : ∀ i, ∃ a : R, ∀ z : R →ₐ[K] K, z a = b.coord i (f z)) : Reg f := by
  intro l
  choose c hc using h
  refine ⟨∑ i, l (b i) • c i,fun z => ?_⟩
  rw [map_sum]
  simpa only [map_smul,hc,smul_eq_mul,mul_comm,Module.Basis.coord_apply,map_sum]
    using congrArg l (b.sum_repr (f z))

theorem Reg.add (h : Reg f) (k : Reg g) : Reg (fun z => f z + g z) := by
  intro l
  obtain ⟨a,ha⟩ := h l
  obtain ⟨b,hb⟩ := k l
  exact ⟨a+b,fun z => by rw [map_add,ha,hb,map_add]⟩

theorem Reg.lin (h : Reg f) (L : V →ₗ[K] W) : Reg (fun z => L (f z)) :=
  fun l => h (l.comp L)

theorem Reg.const (y : V) : Reg (fun _ : R →ₐ[K] K => y) := by
  intro l
  exact ⟨algebraMap K R (l y),fun z => (z.commutes _).trans (Algebra.algebraMap_self_apply _)⟩

theorem Reg.smul {c : (R →ₐ[K] K) → K} (hc : Reg c) (h : Reg f) :
    Reg (fun z => c z • f z) := by
  intro l
  obtain ⟨a,ha⟩ := hc LinearMap.id
  obtain ⟨b,hb⟩ := h l
  exact ⟨a*b,fun z => by rw [map_mul,ha,hb,LinearMap.id_apply,map_smul,smul_eq_mul]⟩

theorem reg_injective_open [Module.Finite K U] {L : (R →ₐ[K] K) → U →ₗ[K] V}
    (h : ∀ a, Reg (fun z => L z a)) (hx : Function.Injective (L x)) :
    ∃ r : R, x r ≠ 0 ∧ ∀ z : R →ₐ[K] K, z r ≠ 0 → Function.Injective (L z) := by
  obtain ⟨P,hP⟩ := (L x).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hx)
  let b := Module.finBasis K U
  choose c hc using fun i j => h (b j) ((b.coord i).comp P)
  let M : Matrix _ _ R := Matrix.of c
  have hdet (z : R →ₐ[K] K) : z M.det = LinearMap.det (P.comp (L z)) := by
    rw [AlgHom.map_det,← LinearMap.det_toMatrix b]
    congr 1
    apply Matrix.ext
    intro i j
    rw [LinearMap.toMatrix_apply]
    exact hc i j z
  refine ⟨M.det,?_,fun z hz => ?_⟩
  · rw [hdet,hP,LinearMap.det_id]
    exact one_ne_zero
  have hi : Function.Injective (P.comp (L z)) := by
    rw [hdet,Ne,LinearMap.det_eq_zero_iff_ker_ne_bot,not_not] at hz
    exact LinearMap.ker_eq_bot.mp hz
  exact fun a b hab => hi (congrArg P hab)


end PhaseTwo.Rep
