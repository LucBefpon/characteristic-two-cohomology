import PhaseTwo.ManuscriptLateOrthogonalModel

/-! # Theorem 12.6, a symplectic action on a space of sections -/
namespace PhaseTwo.ManuscriptLate.Orthogonal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}
open CharTwo CharTwo.Lattice CharTwo.Symbol CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier CharTwo.PhaseTwo.AC
variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data} {z : Slot n → A} {μ : Slot n → F.P}

def embed (K : Type) [Field K] {A : Type} [CommRing A] [Algebra K A]
    (z : Slot n → A) : Space n K →ₗ[K] A where
  toFun x := ∑ i, x i • z i
  map_add' x y := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c x := by simp only [Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum,RingHom.id_apply]

theorem embed_vec (a : Slot n) : embed K z (vec K a) = z a := by
  change ∑ i, vec K a i • z i = _
  simp [vec,Pi.single_apply]

def Carries (z : Slot n → A) (g : G.Point K) : Prop :=
  ∃ T : Space n K → Space n K, (∀ x, G.regularL g (embed K z x) = embed K z (T x)) ∧
    ∀ x y, polar (T x) (T y) = polar x y

theorem carries_one (G : AffineGroup K A) (z : Slot n → A) : Carries z (1 : G.Point K) :=
  ⟨id,fun x => by rw [map_one,one_apply_eq_self]; rfl,fun _ _ => rfl⟩

theorem Carries.mul {g h : G.Point K} (hg : Carries z g) (hh : Carries z h) :
    Carries z (g*h) := by
  obtain ⟨U,hu,hU⟩ := hg
  obtain ⟨V,hv,hV⟩ := hh
  exact ⟨U ∘ V,fun x => by rw [map_mul,mul_apply_eq_comp,hv,hu];rfl,
    fun x y => (hU _ _).trans (hV x y)⟩

theorem carries_torus {g : G.Point K} {u : Slot n → K}
    (h : ∀ a, G.regularL g (z a) = u a • z a) (hp : ∀ i, u (e i) * u (f i) = 1) :
    Carries z g := by
  refine ⟨fun x a => u a * x a,fun x => ?_,fun x y => ?_⟩
  · change G.regularL g (∑ a, x a • z a) = ∑ a, (u a * x a) • z a
    rw [map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [map_smul,h,smul_smul,mul_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_mul_mul_comm, hp,one_mul,mul_mul_mul_comm (u (f i)),mul_comm (u (f i)),hp,one_mul]

theorem model_of_sections (hi : Function.Injective (embed K z))
    (hG : ∀ g : G.Point K, Carries z g) : ∃ M : Model G n,
      ∀ g x, G.regularL g (embed K z x) = embed K z (M.op g x) := by
  obtain ⟨p,hp⟩ := (embed K z).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let T : G.Point K → Operator n K := fun g => p.comp ((G.regularL g).comp (embed K z))
  have ht (g x) : G.regularL g (embed K z x) = embed K z (T g x) := by
    obtain ⟨U,h,_⟩ := hG g
    have he : p (embed K z (U x)) = U x := LinearMap.congr_fun hp _
    rw [h,show T g x = p (G.regularL g (embed K z x)) from rfl,h,he]
  have hm (a b) : ∃ u : A, ∀ g : G.Point K, g.eval u = T g (vec K a) b :=
    Flag.regular_coefficients G ((LinearMap.proj b).comp p) (embed K z (vec K a))
  choose m h using hm
  refine ⟨⟨T,fun x => hi ?_,fun g k x => hi ?_,fun g x y => ?_,m,fun g a b => h a b g⟩,ht⟩
  · rw [← ht,map_one,one_apply_eq_self]
  · rw [← ht,map_mul,mul_apply_eq_comp,ht k x,ht]
  obtain ⟨U,hu,hU⟩ := hG g
  have hh (v) : T g v = U v := hi ((ht g v).symm.trans (hu v))
  rw [hh,hh,hU]

variable [IsAlgClosed K]

theorem independent (hd : Function.Injective μ) (he : ∀ i, z i ∈ d.weights.eig G.regularL (μ i))
    (hn : ∀ i, z i ≠ 0) : Function.Injective (embed K z) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  funext i
  have hh := congrArg (d.regular_split.proj (μ i)) hx
  change d.regular_split.proj (μ i) (∑ j, x j • z j) = d.regular_split.proj (μ i) 0 at hh
  rw [map_sum,map_zero,Finset.sum_eq_single i] at hh
  · rw [map_smul,d.regular_split.proj_same (he i)] at hh
    exact (smul_eq_zero.mp hh).resolve_right (hn i)
  · intro j _ hj
    rw [map_smul,d.regular_split.proj_other (hd.ne hj.symm) (he j),smul_zero]
  simp

end
end PhaseTwo.ManuscriptLate.Orthogonal
