import PhaseTwo.ManuscriptSteinbergCrossSection
import PhaseTwo.ABComplementDivisible

/-!
# A height function adapted to the ordered simple-root product

At each step the new linear functional is obtained by reflection across
the next simple root. After a full circuit the ordinary height has been
subtracted. The intermediate heights are strictly positive on the respective
simple roots.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 260000
set_option synthInstance.maxHeartbeats 35000
namespace SectionOrbit

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank CharTwo.Lattice
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open PhaseTwo.Manuscript.Forms PhaseTwo.Manuscript.ClassFunctions CrossSection

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] {G : AffineGroup K A} {p : ℕ}
    {F : G.Flag} {d : F.Data} {D : System d} {i : Fin F.rank}
    {a b : F.P} {u l : List (Fin F.rank)} {x v : G.lie}
    {z : Fin F.rank → K} {f : G.lie →ₗ[K] K}

theorem rational_injective : Bar.IsInjectiveModule ℤ ℚ := by
  apply Vertex.Injective.baer_iff.mp
  intro I f
  let d := Submodule.IsPrincipal.generator I
  let x : I := ⟨d,Submodule.IsPrincipal.generator_mem I⟩
  have hs (a : I) : ∃ n : ℤ, n • x = a := by
    have ha : a.val ∈ Submodule.span ℤ {d} := by
      rw [show d = _ from rfl,Submodule.IsPrincipal.span_singleton_generator]
      exact a.property
    obtain ⟨n,hn⟩ := Submodule.mem_span_singleton.mp ha
    exact ⟨n,Subtype.ext hn⟩
  by_cases hd : d = 0
  · have hx : x = 0 := Subtype.ext hd
    refine ⟨0,fun a => ?_⟩
    obtain ⟨n,rfl⟩ := hs a
    rw [hx,smul_zero,map_zero,smul_zero]
  have he : d • (f x / (d:ℚ)) = f x := by
    rw [zsmul_eq_mul,mul_div_cancel₀ _ (by exact_mod_cast hd)]
  refine ⟨f x / (d:ℚ),fun a => ?_⟩
  obtain ⟨n,rfl⟩ := hs a
  rw [map_smul]
  conv_lhs => rw [← he,← mul_smul]
  rfl

theorem prescribed {M : Type} [AddCommGroup M] (h : Bar.IsInjectiveModule ℤ M)
    (D : System d) (b : Fin F.rank → M) :
    ∃ L : F.P →ₗ[ℤ] M, ∀ i, L (D.α i) = b i := by
  obtain ⟨L,hL⟩ := h _ D.indep.finsuppLinearCombination_injective (Finsupp.linearCombination ℤ b)
  refine ⟨L,fun i => ?_⟩
  have he := LinearMap.congr_fun hL (Finsupp.single i 1)
  simpa only [LinearMap.comp_apply,Finsupp.linearCombination_single,one_smul] using he

abbrev order (r : ℕ) := List.finRange r

def before {r : ℕ} (i : Fin r) : List (Fin r) := (order r).take ((order r).idxOf i)

theorem parts (h : u ++ i :: l = order F.rank) : i ∉ u ∧ before i = u := by
  have hu := List.nodup_finRange F.rank
  rw [←show u ++ i :: l = List.finRange F.rank from h,List.nodup_append] at hu
  have hn : i ∉ u := fun hi => hu.2.2 i hi i List.mem_cons_self rfl
  refine ⟨hn,?_⟩
  rw [before,←h,List.idxOf_append_of_notMem hn]
  simp

def coordinate (D : System d) (i : Fin F.rank) : F.P →ₗ[ℤ] ℚ where
  toFun a := (D.pairingAt a i : ℚ) * (d.height (D.ω i) : ℚ)
  map_add' a b := by simp only [System.pairingAt,add_pair,Int.cast_add,add_mul]
  map_smul' n a := by
    rw [System.pairingAt,smul_pair,Int.cast_mul,zsmul_eq_mul,RingHom.id_apply,mul_assoc]

def amount (D : System d) (u : List (Fin F.rank)) : F.P →ₗ[ℤ] ℚ :=
  ∑ i ∈ u.toFinset, coordinate D i

def offset (D : System d) (i : Fin F.rank) : ℚ :=
  (d.height (D.ω i) : ℚ) + amount D (before i) (D.α i)

def gauge (D : System d) (u : List (Fin F.rank)) : F.P →ₗ[ℤ] ℚ :=
  (prescribed rational_injective D (offset D)).choose - amount D u

theorem gauge_simple (h : u ++ i :: l = order F.rank) (D : System d) :
    gauge D u (D.α i) = (d.height (D.ω i) : ℚ) := by
  rw [gauge,LinearMap.sub_apply,(prescribed rational_injective D (offset D)).choose_spec i,
    offset,(parts h).2,add_sub_cancel_right]

theorem gauge_next (h : u ++ i :: l = order F.rank) (D : System d) (a : F.P) :
    gauge D (u ++ [i]) a = gauge D u (d.rootReflection (D.α i) a) := by
  have he : amount D (u ++ [i]) = coordinate D i + amount D u := by
    simp [amount,Finset.sum_insert,(parts h).1]
  rw [reflection_apply,map_sub,map_smul,gauge_simple h,zsmul_eq_mul]
  simp only [gauge,he,LinearMap.sub_apply,LinearMap.add_apply]
  simp only [coordinate,LinearMap.coe_mk,AddHom.coe_mk,System.pairingAt]
  ring

theorem gauge_wrap (D : System d) (a : F.P) :
    gauge D (order F.rank) a = gauge D [] a - d.height a := by
  have h : (order F.rank).toFinset = Finset.univ := by ext; simp [order]
  rw [D.height_formula a]
  simp [gauge,amount,h,coordinate]

end SectionOrbit

end PhaseTwo.ManuscriptPicard.Unipotent
