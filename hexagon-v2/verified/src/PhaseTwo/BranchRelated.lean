import PhaseTwo.BranchDetect

/-!
# Extending an additive operator on a pointed chart

The relation says that a pair can be approximated at every finite
order by a value and its image. No ring completion is needed.
-/
namespace PhaseTwo.Branch
open CharTwo PhaseTwo.Multiplicity
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K R B : Type} [Field K] [CommRing R] [CommRing B] [Algebra K R] [Algebra K B]

variable {f : R →ₐ[K] B} {v : B →ₐ[K] K} {e : ℕ} {s : R →+ R} {a b a' b' : B}

def Related (f : R →ₐ[K] B) (v : B →ₐ[K] K) (s : R →+ R) (a b : B) : Prop :=
  ∀ n, ∃ r : R, jet v n (f r) = jet v n a ∧ jet v n (f (s r)) = jet v n b

theorem relates (f : R →ₐ[K] B) (v : B →ₐ[K] K) (s : R →+ R) (r : R) :
    Related f v s (f r) (f (s r)) := fun _ => ⟨r,rfl,rfl⟩

theorem Related.add (h : Related f v s a b) (h' : Related f v s a' b') :
    Related f v s (a+a') (b+b') := by
  intro n
  obtain ⟨r,hr,ht⟩ := h n
  obtain ⟨r',hr',ht'⟩ := h' n
  exact ⟨r+r',by rw [map_add,map_add,hr,hr',map_add],
    by rw [map_add,map_add,map_add,ht,ht',map_add]⟩

theorem Related.sub (h : Related f v s a b) (h' : Related f v s a' b') :
    Related f v s (a-a') (b-b') := by
  intro n
  obtain ⟨r,hr,ht⟩ := h n
  obtain ⟨r',hr',ht'⟩ := h' n
  exact ⟨r-r',by rw [map_sub,map_sub,hr,hr',map_sub],
    by rw [map_sub,map_sub,map_sub,ht,ht',map_sub]⟩

theorem Related.scale (h : Related f v s a b) (hs : Operator e s) (hf : Approx f v)
    (d : B) : Related f v s (d^(2^e)*a) (d^2*b) := by
  intro n
  obtain ⟨r,hr,ht⟩ := h n
  obtain ⟨u,hu⟩ := hf n d
  have hu' := (jet_eq v n _ _).mpr hu
  refine ⟨u^(2^e)*r,?_,?_⟩
  · rw [map_mul,map_pow,map_mul,map_pow,hu',hr,map_mul,map_pow]
  · rw [hs,map_mul,map_pow,map_mul,map_pow,hu',ht,map_mul,map_pow]

theorem related_span [CharP B 2] (hs : Operator e s) (hf : Approx f v)
    (z : Push B e) (hz : z ∈ imageSpan f e) :
    ∃ b, Related f v s ((Push.put e).symm z) b := by
  induction hz using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨r,rfl⟩ := h
    exact ⟨_,relates f v s r⟩
  | zero =>
    have h := relates f v s 0
    rw [map_zero,map_zero,map_zero] at h
    exact ⟨_,h⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    rw [map_add]
    exact ⟨_,ha.add hb⟩
  | smul d x _ hx =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨r,rfl⟩ := (Push.put e).surjective x
    exact ⟨_,ha.scale hs hf d⟩

theorem Related.vanish [IsNoetherianRing R] [CharP R 2]
    (h : Related f v s a b) (hs : Operator e s) (hf : JetAt f v)
    (ha : ∀ n : ℕ, a ∈ (RingHom.ker v)^n) :
    ∀ n : ℕ, b ∈ (RingHom.ker v)^n := by
  intro n
  obtain ⟨m,hm⟩ := hs.continuous (RingHom.ker (v.comp f)) n
  obtain ⟨r,hr,ht⟩ := h (m+n)
  rw [(jet_eq_zero v _ _).mpr (ha _),jet_eq_zero] at hr
  have hr' := (hf.power_iff _ _).mp hr
  have hsr := hm r (Ideal.pow_le_pow_right (by omega : m ≤ m+n+1) hr')
  have ht' := (jet_eq _ _ _ _).mp ht
  have hfs := (hf.power_iff n _).mpr hsr
  exact sub_sub_cancel (f (s r)) b ▸ Submodule.sub_mem _ hfs
    (Ideal.pow_le_pow_right (by omega : n ≤ m+n+1) ht')

end
end PhaseTwo.Branch

