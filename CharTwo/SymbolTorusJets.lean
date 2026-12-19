import CharTwo.SymbolTorusProjection

/-!
# Equivariant jets under any split torus

At each order project to the required torus weight. For the top
convolution, the other factor of each term has lower order and
already transforms by a character. The shift formula for Laurent
coefficient extraction then gives multiplicativity.
-/
namespace CharTwo.AffineGroup.Torus
open CharTwo.Lattice Symbol
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {r : ℕ} {T : G.Torus r}
    {B : Subgroup (G.Point K)} {a : Lattice r} {n : ℕ} {q p : ℕ → A →ₗ[K] K}

def JetWeight (T : G.Torus r) (a : Lattice r) (n : ℕ) (q : ℕ → A →ₗ[K] K) : Prop :=
  ∀ i, i < n → ∀ t b, q i (G.diagonal (T.τ t) b) = (character (jetWeight a i) t : K) * q i b

theorem Weight.torus_first {v : G.lie} (hv : T.Weight a v) :
    T.JetWeight a 2 (SubgroupJet.firstSystem v) := by
  intro i hi t b
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · rw [jetWeight_zero,character_zero,Units.val_one,one_mul]
    exact Hom.counit (conjugate (T.τ t)) b
  · have he := congrArg (fun x : G.lie => x.val.lin b) (hv t⁻¹)
    rw [localAd,map_inv,inv_inv,Hom.tangent_apply,character_inv] at he
    rw [jetWeight_one,character_neg]
    exact he

variable [Infinite K] (T : G.Torus r)

def projectJet (a : Lattice r) (p : ℕ → A →ₗ[K] K) (i : ℕ) : A →ₗ[K] K :=
  (p i).comp (T.diagonal_split.proj (jetWeight a i))

theorem projectJet_extract (a : Lattice r) (p : ℕ → A →ₗ[K] K) (i : ℕ) (b : A) :
    T.projectJet a p i b =
      Lattice.extract K (jetWeight a i) (fun t => p i (G.diagonal (T.τ t) b)) :=
  (T.extract_value T.diagonal_split _ _ _).symm

theorem projectJet_weight (a : Lattice r) (p : ℕ → A →ₗ[K] K) (n : ℕ) :
    T.JetWeight a n (T.projectJet a p) := by
  intro i _ t b
  rw [projectJet,LinearMap.comp_apply,T.diagonal_split.torus_proj ⟨t,rfl⟩,map_smul]
  change T.χ _ (T.τ t) * _ = _
  rw [T.χ_apply]
  rfl

theorem projectJet_eq (hq : T.JetWeight a n q) (hl : ∀ i, i < n → p i = q i)
    (i : ℕ) (hi : i < n) : T.projectJet a p i = q i := by
  apply LinearMap.ext
  intro b
  rw [T.projectJet_extract,hl i hi]
  simp only [hq i hi,extract_self]

theorem projectJet_vanishes (hb : T.τ.range ≤ B) (hp : SubgroupJet B n p)
    (a : Lattice r) (i : ℕ) (hi : i < n) (b : A) (h : b ∈ vanishIdeal (B : Set (G.Point K))) :
    T.projectJet a p i b = 0 := by
  rw [T.projectJet_extract]
  have he (t : TorusPoints K r) : p i (G.diagonal (T.τ t) b) = 0 := by
    apply hp.vanishes _ hi
    intro g hg
    have ht := hb (show T.τ t ∈ T.τ.range from ⟨t,rfl⟩)
    rw [G.diagonal_apply,← Hom.point_eval,conjugate_at]
    exact h _ (B.mul_mem (B.mul_mem (B.inv_mem ht) hg) ht)
  rw [show (fun t => p i (G.diagonal (T.τ t) b)) = 0 from funext he,map_zero]

theorem extract_pair (hw : T.JetWeight a n p) {i : ℕ} (hi : i < n) (j : ℕ) (x y : A) :
    Lattice.extract K (jetWeight a (i+j))
      (fun t => p i (G.diagonal (T.τ t) x) * p j (G.diagonal (T.τ t) y)) =
        T.projectJet a p i x * T.projectJet a p j y := by
  have he := T.projectJet_eq hw (p := p) (fun _ _ => rfl) i hi
  rw [he,jetWeight_add]
  have ht (t : TorusPoints K r) : p i (G.diagonal (T.τ t) x) *
      p j (G.diagonal (T.τ t) y) = p i x *
        ((character (jetWeight a i) t : K) * p j (G.diagonal (T.τ t) y)) := by
    rw [hw i hi,mul_comm _ (p i x),mul_assoc]
  simp only [ht,extract_mul,T.extract_shift T.diagonal_split]
  rfl

theorem projectJet_mul (hp : SubgroupJet B (n+1) p) (hw : T.JetWeight a n p)
    (hn : 0 < n) (i : ℕ) (hi : i < n+1) (x y : A) :
    T.projectJet a p i (x*y) =
      ∑ u ∈ Finset.antidiagonal i, T.projectJet a p u.1 x * T.projectJet a p u.2 y := by
  rw [T.projectJet_extract]
  have he : (fun t => p i (G.diagonal (T.τ t) (x*y))) =
      ∑ u ∈ Finset.antidiagonal i,
        fun t => p u.1 (G.diagonal (T.τ t) x) * p u.2 (G.diagonal (T.τ t) y) := by
    funext t
    rw [Finset.sum_apply,G.diagonal_apply,map_mul,hp.mul i hi]
    rfl
  rw [he,map_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hs := Finset.mem_antidiagonal.mp hu
  rw [← hs]
  rcases (show u.1 < n ∨ u.2 < n by omega) with h|h
  · exact T.extract_pair hw h _ _ _
  · rw [add_comm,mul_comm]
    conv_lhs => enter [2,t]; rw [mul_comm]
    exact T.extract_pair hw h _ _ _

theorem projectJet_jet (hb : T.τ.range ≤ B) (hp : SubgroupJet B (n+1) p)
    (hw : T.JetWeight a n p) (hn : 0 < n) :
    SubgroupJet B (n+1) (T.projectJet a p) := by
  refine ⟨fun x => ?_,?_,T.projectJet_mul hp hw hn,T.projectJet_vanishes hb hp a⟩
  · rw [T.projectJet_eq hw (fun _ _ => rfl) 0 hn,hp.zero]
  intro i hi
  by_cases he : i = 0
  · rw [T.projectJet_eq hw (fun _ _ => rfl) i (he ▸ hn),hp.one i hi]
  rw [T.projectJet_extract,ite_eq_right he]
  have hz (t : TorusPoints K r) : p i (G.diagonal (T.τ t) 1) = 0 := by
    rw [G.diagonal_apply,map_one,hp.one i hi,ite_eq_right he]
  rw [show (fun t => p i (G.diagonal (T.τ t) 1)) = 0 from funext hz,map_zero]

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem lift_weight (hb : T.τ.range ≤ B) (hc : G.Connected (B : Set (G.Point K)))
    (hn : 0 < n) (hq : SubgroupJet B n q) (hw : T.JetWeight a n q) :
    ∃ p : ℕ → A →ₗ[K] K, SubgroupJet B (n+1) p ∧ T.JetWeight a (n+1) p ∧
      ∀ i, i < n → p i = q i := by
  obtain ⟨p,hp,hl⟩ := hq.lift hc hn
  have hw' : T.JetWeight a n p := by
    intro i hi t x
    rw [hl i hi,hw i hi]
  exact ⟨_,T.projectJet_jet hb hp hw' hn,T.projectJet_weight _ _ _,T.projectJet_eq hw hl⟩

end
end CharTwo.AffineGroup.Torus
