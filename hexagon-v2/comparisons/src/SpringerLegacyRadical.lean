import SpringerOddConverse
import SpringerSmoothMaps
import CharTwo.ScalarGeometry

/-!
# Interpreting the older power-of-two radical in odd characteristic

Over an algebraically closed field of odd characteristic, an integral
affine group whose points all have two-power order has trivial p-radical.
Its root geometry therefore exists. Both its torus and every additive root
group must be trivial. This applies to the reduced hull of any connected
closed two-power subgroup, with no normality assumption on that subgroup.
-/
noncomputable section
namespace SpringerLegacyRadical
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open _root_.PhaseTwo _root_.PhaseTwo.Manuscript.Forms _root_.PhaseTwo.DerivedCover
open _root_.PhaseTwo.ManuscriptPicard.Unipotent _root_.PhaseTwo.ManuscriptSpringer
open _root_.PhaseTwo.ManuscriptDetect
open scoped Classical Polynomial
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 120000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {p : ℕ}

theorem coprime_trivial {M : Type} [Group M] {x : M} {n m : ℕ} (h : n.Coprime m)
    (hn : x^n = 1) (hm : x^m = 1) : x = 1 := by
  apply orderOf_eq_one_iff.mp
  exact Nat.dvd_one.mp (h.gcd_eq_one ▸ Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hn)
    (orderOf_dvd_of_pow_eq_one hm))

variable [Fact p.Prime] [CharP K p]

theorem two_nonzero (ho : p ≠ 2) : NeZero (2 : K) := by
  constructor
  intro hz
  apply ho
  apply (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp
  apply (CharP.cast_eq_zero_iff K p 2).mp
  rwa [Nat.cast_ofNat]

theorem coprime_odd (ho : p ≠ 2) : Nat.Coprime 2 p :=
  Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
    ho ((Nat.prime_dvd_prime_iff_eq Nat.prime_two Fact.out).mp h).symm

section Closed
variable [IsAlgClosed K]

open Polynomial in
theorem unit_not_two (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] :
    ∃ u : Kˣ, ∀ k : ℕ, u^(2^k : ℕ) ≠ 1 := by
  let n := 2*p + 1
  let P := ∑ i ∈ Finset.range n, (X : K[X])^i
  have e : P * (X - C 1) = X^n - C 1 := by rw [map_one]; exact geom_sum_mul _ _
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hd : P.degree ≠ 0 := by
    apply ne_of_gt
    apply natDegree_pos_iff_degree_pos.mp
    have h := natDegree_mul_le (p := P) (q := X - C 1)
    rw [e,natDegree_X_pow_sub_C,natDegree_X_sub_C] at h
    unfold n at h
    omega
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root P hd
  change P.eval z = 0 at hz
  have hz' : z ^ n = 1 := by
    have h := congrArg (eval z) e
    rw [eval_mul,hz,zero_mul,eval_sub,eval_pow,eval_X,eval_C] at h
    exact sub_eq_zero.mp h.symm
  have hn : z ≠ 0 := by
    intro h
    rw [h,zero_pow (show n ≠ 0 by unfold n; omega)] at hz'
    exact zero_ne_one hz'
  have h₁ : z ≠ 1 := by
    rintro rfl
    have he : P.eval 1 = 1 := by
      simp only [P,eval_finsetSum,eval_pow,eval_X,one_pow,Finset.sum_const,Finset.card_range,
        nsmul_eq_mul,mul_one,n,Nat.cast_add,Nat.cast_mul,Nat.cast_one,CharP.cast_eq_zero K p,
        mul_zero,zero_add]
    exact one_ne_zero (he.symm.trans hz)
  let u := Units.mk0 z hn
  have hu : u^n = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hz')
  have hc : Nat.Coprime 2 n := Nat.coprime_two_left.mpr ⟨p,rfl⟩
  exact ⟨u,fun k h => h₁ (congrArg Units.val (coprime_trivial (hc.pow_left k) h hu))⟩

variable [Algebra.FiniteType K A]

theorem points_trivial [IsDomain A] (ho : p ≠ 2)
    (h : ∀ x : G.Point K, ∃ n : ℕ, x^(2^n : ℕ) = 1) (x : G.Point K) : x = 1 := by
  have hrad : Radical p G := by
    intro U _ _ _ hu
    apply (Subgroup.eq_bot_iff_forall _).mpr
    intro u hu'
    obtain ⟨n,hn⟩ := h u
    obtain ⟨k,hk⟩ := hu _ hu'
    exact coprime_trivial (((coprime_odd ho).pow_left n).pow_right k) hn hk
  have hs := SpringerSmoothMaps.smooth_connected p G
  obtain ⟨F,d,g⟩ := ManuscriptOpposition.geometry hs hrad
  have ht : F.T.τ.range ≤ ⊥ := by
    obtain ⟨a,ha⟩ := unit_not_two K p
    rintro _ ⟨t,rfl⟩
    have he : t = 1 := by
      funext i
      obtain ⟨n,hn⟩ := h (F.T.τ (fun _ => a))
      have h₁ := F.T.injective ((map_pow F.T.τ _ _).trans (hn.trans (map_one _).symm))
      exact (ha n (congrFun h₁ i)).elim
    rw [he,map_one]
    exact Subgroup.one_mem _
  refine Bruhat.generate g ⊥ ht ?_ x
  intro a _ q z
  have he (n : ℕ) : (q.u z)^n = q.u ((n : K)*z) := by
    induction n with
    | zero => rw [pow_zero,Nat.cast_zero,zero_mul,q.zero]
    | succ n ih => rw [pow_succ,ih,←q.add,Nat.cast_succ,add_mul,one_mul]
  have hz : (q.u z)^p = 1 := by rw [he,CharP.cast_eq_zero K p,zero_mul,q.zero]
  obtain ⟨n,hn⟩ := h (q.u z)
  exact coprime_trivial ((coprime_odd ho).pow_left n) hn hz

theorem subgroup_trivial (ho : p ≠ 2) (U : Subgroup (G.Point K)) (he : G.Closed (U : Set (G.Point K)))
    (hc : G.Connected (U : Set (G.Point K))) (hu : G.Unipotent U) : U = ⊥ := by
  let := Hull.domain U hc
  have ht (x : (Hull.scheme U).Point K) : ∃ n : ℕ, x^(2^n : ℕ) = 1 := by
    have hx : (Hull.incl U).point x ∈ U := (Hull.rational U he).le ⟨x,rfl⟩
    obtain ⟨n,hn⟩ := hu _ hx
    exact ⟨n,Hull.point_inj U (by rw [map_pow,hn,map_one])⟩
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro x hx
  exact (congrArg (Hull.incl U).point (points_trivial ho ht (Hull.member U hx))).trans (map_one _)

end Closed

variable [Algebra.FiniteType K A]

theorem legacy_radical (ho : p ≠ 2) (G : AffineGroup K A) : G.TrivialRadical := by
  intro L _ _ _ U _ he hc hu
  let := charP_of_injective_algebraMap (algebraMap K L).injective p
  let f := G.restrictPoint L L
  let V := U.comap f.toMonoidHom
  have hv : (V : Set _) = f.symm '' (U : Set _) := by
    ext x
    exact ⟨fun hx => ⟨f x,hx,f.symm_apply_apply x⟩,by
      rintro ⟨y,hy,rfl⟩
      change f (f.symm y) ∈ U
      rwa [f.apply_symm_apply]⟩
  have hV : V = ⊥ := by
    apply subgroup_trivial ho V (he.restrictPoint L) (by rw [hv];exact hc.restrictPoint_symm_image L)
    intro x hx
    obtain ⟨n,hn⟩ := hu (f x) hx
    exact ⟨n,f.injective (by rw [map_pow,hn,map_one])⟩
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro x hx
  have hm : f.symm x ∈ V := by change f (f.symm x) ∈ U; rwa [f.apply_symm_apply]
  exact f.symm.injective (((Subgroup.eq_bot_iff_forall _).mp hV _ hm).trans (map_one _).symm)

theorem reductive (ho : p ≠ 2) (hs : SmoothConnected G) : G.Reductive :=
  ⟨hs.smooth,hs.connected,legacy_radical ho G⟩

omit [Algebra.FiniteType K A] in
theorem legacy_iff (p : ℕ) [Fact p.Prime] [CharP K p] (ho : p ≠ 2) (G : AffineGroup K A) :
    SimplyConnected G ↔
      ∀ ⦃U : Type⦄ [CommRing U] [Algebra K U] [Algebra.FiniteType K U]
        ⦃Z : AffineGroup K U⦄ (ρ : Z.Hom G), SmoothConnected Z → CentralIsogeny ρ →
          ∃ e : Z.Isomorphism G, e.hom = ρ := by
  constructor
  · intro h U _ _ _ Z ρ hz hρ
    exact h ρ (reductive ho hz) hρ
  intro h U _ _ _ Z ρ hz hρ
  exact h ρ ⟨hz.smooth,hz.connected⟩ hρ

theorem comparison [IsAlgClosed K] {F : G.Flag} (ho : p ≠ 2) (hs : SmoothConnected G) (rad : Radical p G)
    (hp : _root_.commutator (G.Point K) = ⊤) (d : F.Data) :
    CorootBasis d ↔ SimplyConnected G := by
  let := two_nonzero (K := K) ho
  exact (SpringerOddConverse.equivalence hs rad hp d).trans (legacy_iff p ho G).symm

#print axioms subgroup_trivial
#print axioms legacy_radical
#print axioms legacy_iff
#print axioms comparison

end SpringerLegacyRadical
