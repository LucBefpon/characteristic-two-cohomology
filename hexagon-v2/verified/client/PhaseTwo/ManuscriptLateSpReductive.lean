import PhaseTwo.ManuscriptLateSpConnected
import CharTwo.VertexUnipotentFixed

/-! # Proposition 12.1, reductivity for the concrete matrix group

The geometric unipotent radical has a nonzero common fixed vector in
the natural representation. Normality makes its whole orbit fixed.
Transvections send this vector to every standard basis element.
-/
namespace PhaseTwo.ManuscriptLate.Sp
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Representation
open CharTwo.ExtensionA204.ConcreteExamples
open Minors (Letter)
set_option autoImplicit false
set_option maxHeartbeats 950000
variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}
open Orthogonal
attribute [local instance] finite
variable [CharP K 2]

theorem to_basis (x : Space n K) (hx : x ≠ 0) (a : Slot n) :
    ∃ g : Mat n K, act g x = vec K a := by
  have hn : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  obtain ⟨i,hi⟩ := hn
  have hu : polar ((x i)⁻¹ • vec K (mate i)) x = 1 := by
    rw [polar_smul,polar_vec,mate_mate,inv_mul_cancel₀ hi]
  have hz : polar (vec K (mate a)) (vec K a) = 1 := by
    rw [polar_vec,mate_mate]; simp [vec]
  obtain ⟨g,_,hg,_⟩ := joined_any (Y := vec K) (s := ∅)
    (fun j h => (Finset.notMem_empty j h).elim) hu hz
    (fun j h => (Finset.notMem_empty j h).elim) (fun j h => (Finset.notMem_empty j h).elim)
  exact ⟨g,hg⟩

theorem radical (K : Type) [Field K] [CharP K 2] (n : ℕ) :
    (group K n).TrivialRadical := by
  intro L _ _ _ U hn _ _ hu
  let := charP_of_injective_algebraMap (algebraMap K L).injective 2
  let e := points K n L
  let f := points L n L
  let π := (acts n L).comp (e.toMonoidHom.comp U.subtype)
  obtain ⟨k,hk⟩ := Vertex.unipotent_exponent (group L n)
  have hp (u : U) : π u ^ (2^k : ℕ) = 1 := by
    obtain ⟨m,hm⟩ := hu u.val u.property
    have he := hk (f.symm (e u.val)) ⟨m,by rw [← map_pow,← map_pow,hm,map_one,map_one]⟩
    have h : e u.val ^ (2^k : ℕ) = 1 := f.symm.injective (by rw [map_pow,he,map_one])
    change (acts n L (e u.val)) ^ (2^k : ℕ) = _
    rw [← map_pow,h,map_one]
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro u h
  apply e.injective
  rw [map_one]
  apply act_ext
  intro a
  let : Nonempty (Slot n) := ⟨a⟩
  obtain ⟨x,hx,hfix⟩ := Symbol.unipotent_fixed hp
  obtain ⟨g,hg⟩ := to_basis x hx a
  obtain ⟨y,rfl⟩ := e.surjective g
  have hm : y⁻¹ * u * y ∈ U := by simpa only [inv_inv] using hn.conj_mem _ h y⁻¹
  have h₁ : act (e (y⁻¹ * u * y)) x = x := hfix ⟨_,hm⟩
  have h₂ := congrArg (act (e y)) h₁
  rw [← act_mul,← map_mul,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul,map_mul,act_mul,hg] at h₂
  rw [act_one,h₂]

theorem reductive (K : Type) [Field K] [CharP K 2] (n : ℕ) :
    (group K n).Reductive := ⟨smooth K n,connected K n,radical K n⟩
end
end PhaseTwo.ManuscriptLate.Sp
