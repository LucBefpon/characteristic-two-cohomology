import PhaseTwo.RegularLiftFunctions

/-!
# Changing coefficients of regular functions
-/
namespace PhaseTwo.RegularLift
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
open Algebra.TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {E A Ω : Type} [Field E] [CommRing A] [Algebra E A]
    {R S : Type} [CommRing R] [CommRing S]
    {v : Ω → A →ₐ[E] E} {i : E →+* R} {j : E →+* S}

theorem post {f : Ω → R} (hf : f ∈ values v i) (p : R →+* S) :
    (fun x => p (f x)) ∈ values v (p.comp i) :=
  across hf p (map_add p) (map_zero p) (fun r c => map_mul p r (i c))

theorem pre {Λ D : Type} [CommRing D] [Algebra E D] {w : Λ → D →ₐ[E] E}
    {f : Ω → R} (hf : f ∈ values v i) (t : Λ → Ω)
    (ht : ∀ a, ∃ b, ∀ l, v (t l) a = w l b) :
    (fun l => f (t l)) ∈ values w i := by
  change f ∈ forms v i at hf
  induction hf using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨b,rfl⟩ := ha
    obtain ⟨c,hc⟩ := ht b
    simp only [evaluations,hc]
    exact value _ _ _
  | zero => exact Subalgebra.zero_mem _
  | add a b _ _ ha hb => exact Subalgebra.add_mem _ ha hb
  | smul c a _ ha => exact Subalgebra.smul_mem _ ha c

theorem preimage (i : E →+* R) {p : R →+* S} (hp : Function.Surjective p)
    {f : Ω → S} (hf : f ∈ values v (p.comp i)) :
    ∃ g ∈ values v i, ∀ x, p (g x) = f x := by
  change f ∈ forms v (p.comp i) at hf
  induction hf using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨b,rfl⟩ := ha
    exact ⟨_,value v i b,fun _ => rfl⟩
  | zero => exact ⟨0,Subalgebra.zero_mem _,fun _ => map_zero p⟩
  | add a b _ _ ha hb =>
    obtain ⟨r,hr,hr'⟩ := ha
    obtain ⟨s,hs,hs'⟩ := hb
    exact ⟨r+s,Subalgebra.add_mem _ hr hs,fun x => by rw [Pi.add_apply,map_add,hr',hs',Pi.add_apply]⟩
  | smul c a _ ha =>
    obtain ⟨r,hr,hr'⟩ := ha
    obtain ⟨d,rfl⟩ := hp c
    exact ⟨d • r,Subalgebra.smul_mem _ hr d,fun x => by
      simp only [Pi.smul_apply,smul_eq_mul,map_mul,hr']⟩

variable {L : Type} [Field L] [Algebra L R] [Algebra L S]

def change (v : Ω → A →ₐ[E] E) (i : E →+* R) (p : R →ₐ[L] S) :
    (values v i) →ₐ[L] values v (p.toRingHom.comp i) where
  toFun f := ⟨_,post f.property p.toRingHom⟩
  map_one' := Subtype.ext (funext fun _ => map_one p)
  map_zero' := Subtype.ext (funext fun _ => map_zero p)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add p _ _)
  map_mul' _ _ := Subtype.ext (funext fun _ => map_mul p _ _)
  commutes' l := Subtype.ext (funext fun _ => p.commutes l)

theorem change_apply (v : Ω → A →ₐ[E] E) (i : E →+* R) (p : R →ₐ[L] S)
    (f : values v i) (x : Ω) : (change v i p f).val x = p (f.val x) := rfl

theorem change_surjective (v : Ω → A →ₐ[E] E) (i : E →+* R) {p : R →ₐ[L] S}
    (hp : Function.Surjective p) : Function.Surjective (change v i p) := by
  intro f
  obtain ⟨g,hg,he⟩ := preimage i (p := p.toRingHom) hp f.property
  exact ⟨⟨g,hg⟩,Subtype.ext (funext he)⟩

theorem change_square (v : Ω → A →ₐ[E] E) (i : E →+* R) {p : R →ₐ[L] S}
    (hp : RingHom.ker p ^ 2 = ⊥) : RingHom.ker (change v i p) ^ 2 = ⊥ := by
  rw [sq,eq_bot_iff,Ideal.mul_le]
  intro f hf g hg
  rw [Ideal.mem_bot]
  apply Subtype.ext
  funext x
  have hf' : f.val x ∈ RingHom.ker p := RingHom.mem_ker.mpr <|
    congrArg (fun z : values v (p.toRingHom.comp i) => z.val x)
    (RingHom.mem_ker.mp hf)
  have hg' : g.val x ∈ RingHom.ker p := RingHom.mem_ker.mpr <|
    congrArg (fun z : values v (p.toRingHom.comp i) => z.val x)
    (RingHom.mem_ker.mp hg)
  rw [sq] at hp
  exact Ideal.mem_bot.mp (hp.le (Ideal.mul_mem_mul hf' hg'))

end
end PhaseTwo.RegularLift
