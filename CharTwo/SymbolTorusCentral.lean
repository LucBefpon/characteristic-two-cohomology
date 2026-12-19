import CharTwo.SymbolTorusFormal
import CharTwo.SymbolNeutral
import CharTwo.SymbolJetDensity
import CharTwo.LocalTorusConnected
import CharTwo.VertexCharacters

/-!
# Connected centralizers and their Lie algebras

The neutral centralizer is cut out at the tangent level by the
zero weight condition. The nontrivial implication uses a compatible
sequence of invariant jets. Its kernel is prime by the leading term
calculation, so its vanishing locus is connected and passes through
the identity.
-/
namespace CharTwo.AffineGroup
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {H J : Subgroup (G.Point K)} {S : Set (G.Point K)} {v : G.lie} {r : ℕ}

theorem lie_mono (h : H ≤ J) : subgroupLie H ≤ subgroupLie J :=
  fun _ hv a ha => hv a (fun y hy => ha y (h hy))

theorem Closed.inf_centralizer (h : G.Closed (H : Set (G.Point K))) (S : Set (G.Point K)) :
    G.Closed ((H ⊓ Subgroup.centralizer S : Subgroup (G.Point K)) : Set (G.Point K)) := by
  apply closed_of_test
  intro x hx
  refine ⟨h.test fun a ha => hx a fun y hy => ha y hy.1,Subgroup.mem_centralizer_iff.mpr ?_⟩
  intro t ht
  have he : x = t⁻¹*x*t := by
    apply Point.ext
    apply AlgHom.ext
    intro a
    rw [← conjugate_at,Hom.point_eval]
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply hx
    intro y hy
    rw [map_sub,← Hom.point_eval,conjugate_at,mul_assoc,← Subgroup.mem_centralizer_iff.mp hy.2 _ ht,
      inv_mul_cancel_left,sub_self]
  rw [mul_assoc] at he
  exact eq_inv_mul_iff_mul_eq.mp he

theorem centralizer_ad (hv : v ∈ subgroupLie (Subgroup.centralizer S))
    {t : G.Point K} (ht : t ∈ S) : localAd t v = v := by
  apply Subtype.ext
  apply Dual.ext
  intro x
  rw [localAd,Hom.tangent_apply]
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply hv
  intro y hy
  rw [map_sub,← Hom.point_eval,conjugate_at,inv_inv,Subgroup.mem_centralizer_iff.mp hy t ht,
    mul_inv_cancel_right,sub_self]

namespace Torus

variable (T : G.Torus r)

def central (H : Subgroup (G.Point K)) :=
  neutral (H ⊓ Subgroup.centralizer (T.τ.range : Set (G.Point K)))

def PowerBound (H : Subgroup (G.Point K)) : Prop :=
  ∃ M : ℕ, 0 < M ∧ ∀ c ∈ T.central H, c^M ∈ T.τ.range

theorem central_le (H : Subgroup (G.Point K)) : T.central H ≤ H :=
  (neutral_le _).trans inf_le_left

theorem central_commutes (H : Subgroup (G.Point K)) :
    T.central H ≤ Subgroup.centralizer (T.τ.range : Set (G.Point K)) :=
  (neutral_le _).trans inf_le_right

theorem central_connected (H : Subgroup (G.Point K)) :
    G.Connected (T.central H : Set (G.Point K)) := neutral_connected _

theorem central_closed (hH : G.Closed (H : Set (G.Point K))) :
    G.Closed (T.central H : Set (G.Point K)) := neutral_closed (hH.inf_centralizer _)

theorem le_central [Infinite K] (ht : T.τ.range ≤ H) : T.τ.range ≤ T.central H := by
  apply subset_neutral _ T.connected_points T.τ.range.one_mem
  refine fun x hx => ⟨ht hx,Subgroup.mem_centralizer_iff.mpr ?_⟩
  obtain ⟨u,rfl⟩ := hx
  rintro _ ⟨t,rfl⟩
  rw [← map_mul,mul_comm,map_mul]

theorem central_weight (hv : v ∈ subgroupLie (T.central H)) : T.Weight 0 v := by
  intro t
  rw [character_zero,Units.val_one,one_smul]
  exact centralizer_ad (lie_mono (T.central_commutes _) hv) (show T.τ t ∈ T.τ.range from ⟨t,rfl⟩)

namespace FormalPath
variable {T} {a : Lattice r} (f : T.FormalPath H a)

def kernel : Ideal A where
  carrier := {x | ∀ i, f.q i x = 0}
  zero_mem' i := map_zero _
  add_mem' hx hy i := by rw [map_add,hx i,hy i,add_zero]
  smul_mem' x y hy i := by
    rw [smul_eq_mul,(f.jet (i+1)).mul i (by omega)]
    exact Finset.sum_eq_zero (fun u _ => by rw [hy u.2,mul_zero])

theorem kernel_prime : f.kernel.IsPrime := by
  classical
  constructor
  · intro ht
    have h1 : (1 : A) ∈ f.kernel := ht ▸ (show (1 : A) ∈ (⊤ : Ideal A) from trivial)
    have hz := h1 0
    rw [(f.jet 1).zero,map_one] at hz
    exact one_ne_zero hz
  intro x y hxy
  by_contra! h
  obtain ⟨hx,hy⟩ := h
  have ex : ∃ i, f.q i x ≠ 0 := not_forall.mp hx
  have ey : ∃ i, f.q i y ≠ 0 := not_forall.mp hy
  let i := Nat.find ex
  let j := Nat.find ey
  have he := hxy (i+j)
  rw [(f.jet (i+j+1)).mul _ (by omega),Finset.sum_eq_single_of_mem (i,j)
    (Finset.mem_antidiagonal.mpr rfl)] at he
  · exact mul_ne_zero (Nat.find_spec ex) (Nat.find_spec ey) he
  intro u hu hn
  have hs := Finset.mem_antidiagonal.mp hu
  rcases lt_or_ge u.1 i with h|h
  · rw [of_not_not (Nat.find_min ex h),zero_mul]
  have h' : u.2 < j := by
    by_contra! hn'
    exact hn (Prod.ext (by omega) (by omega))
  rw [of_not_not (Nat.find_min ey h'),mul_zero]

def locus : Set (G.Point K) := {x | f.kernel ≤ RingHom.ker x.eval}

theorem one_mem : 1 ∈ f.locus := by
  intro x hx
  have h := hx 0
  rw [(f.jet 1).zero] at h
  rw [RingHom.mem_ker,Point.one_eval,h,map_zero]

theorem locus_subset (hc : G.Closed (H : Set (G.Point K))) :
    f.locus ⊆ (H : Set (G.Point K)) := by
  intro g hg
  apply hc.test
  intro x hx
  exact hg (show x ∈ f.kernel from fun i => (f.jet (i+1)).vanishes i (by omega) x hx)

theorem locus_centralizer (f : T.FormalPath H 0) :
    f.locus ⊆ (Subgroup.centralizer (T.τ.range : Set (G.Point K)) : Set (G.Point K)) := by
  intro g hg
  apply Subgroup.mem_centralizer_iff.mpr
  rintro _ ⟨t,rfl⟩
  apply eq_inv_mul_iff_mul_eq.mp
  rw [← mul_assoc,← conjugate_at]
  apply Point.ext
  apply AlgHom.ext
  intro x
  rw [Hom.point_eval,← G.diagonal_apply]
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply hg
  intro i
  rw [map_sub,(f.weight (i+1)) i (by omega),jetWeight,neg_zero,smul_zero,character_zero,
    Units.val_one,one_mul,sub_self]

variable [IsAlgClosed K] [Algebra.FiniteType K A]

theorem vanish_locus {x : A} (hx : ∀ g ∈ f.locus, g.eval x = 0) : x ∈ f.kernel := by
  obtain ⟨n,hn⟩ := (Vertex.vanishes_iff_radical K f.kernel x).mp (fun u hu => hx ⟨u⟩ hu)
  exact f.kernel_prime.mem_of_pow_mem _ hn

theorem locus_connected : G.Connected f.locus := by
  apply Hull.connected_test _ ⟨1,f.one_mem⟩
  intro x y hxy
  have he : x*y ∈ f.kernel := f.vanish_locus fun g hg => by rw [map_mul,hxy _ hg]
  exact (f.kernel_prime.mem_or_mem he).imp (fun hx _ hg => hg hx) (fun hy _ hg => hg hy)

theorem locus_central (f : T.FormalPath H 0) (hH : G.Closed (H : Set (G.Point K))) :
    f.locus ⊆ (T.central H : Set (G.Point K)) :=
  subset_neutral (fun _ hg => ⟨f.locus_subset hH hg,f.locus_centralizer hg⟩)
    f.locus_connected f.one_mem

end FormalPath

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem central_lie (hH : G.Closed (H : Set (G.Point K)))
    (hc : G.Connected (H : Set (G.Point K))) (ht : T.τ.range ≤ H) :
    v ∈ subgroupLie (T.central H) ↔ v ∈ subgroupLie H ∧ T.Weight 0 v := by
  refine ⟨fun hv => ⟨lie_mono (T.central_le _) hv,T.central_weight hv⟩,?_⟩
  rintro ⟨hv,hw⟩
  obtain ⟨f,hf⟩ := T.formalPath ht hc hv hw
  intro x hx
  have he := f.vanish_locus (x := x) (fun _ hg => hx _ (f.locus_central hH hg))
  rw [← hf]
  exact he 1

end Torus
end
end CharTwo.AffineGroup
