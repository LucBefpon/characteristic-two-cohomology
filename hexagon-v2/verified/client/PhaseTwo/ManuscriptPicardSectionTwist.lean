import PhaseTwo.ManuscriptPicardSectionPath

/-!
# Torus conjugation with independently varying simple-root values

Solving for a torus point uses divisibility on algebraically closed points.
The point need not depend rationally on the parameter. Its conjugation
of the ordered product is, however, given by explicit rational formulas.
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

open CharTwo.Symbol.RationalPath
open PhaseTwo.Manuscript.Forms.Parameter

variable [Infinite K]

omit [Infinite K] in
def motion (D : System d) (z : Fin F.rank → K) (i : Fin F.rank) (c : Kˣ) : G.Point K :=
  (D.pin i).plus.u ((↑(c⁻¹) : K)*z i - z i) *
    (D.factor i (z i) * F.T.τ (cocharacter (d.coroot (D.α i)) c) * (D.factor i (z i))⁻¹)

omit [Infinite K] in
theorem motion_factor (D : System d) (z : Fin F.rank → K) (i : Fin F.rank) {c : Kˣ}
    {b : TorusPoints K F.rank} (hb : character (D.α i) b = c⁻¹) :
    F.T.τ b * D.factor i (z i) * (F.T.τ b)⁻¹ = motion D z i c * D.factor i (z i) := by
  let p := D.pin i
  let g := F.T.τ b
  have he : g * D.factor i (z i) * g⁻¹ = g * p.plus.u (z i) * g⁻¹ * (g * p.n * g⁻¹) := by
    rw [System.factor]
    unfold p
    group
  rw [show F.T.τ b * _ * _ = _ from he,p.plus.scales,p.conjugate,hb,inv_inv,motion,
    mul_assoc,inv_mul_cancel_right]
  rw [System.factor,←mul_assoc,←mul_assoc,←mul_assoc _ ((D.pin i).plus.u (z i)),
    ←Flag.Parameter.add,sub_add_cancel]

theorem motion_velocity (D : System d) (z : Fin F.rank → K) (i : Fin F.rank) (s : K) :
    HasVelocity (fun t => D.word (before i) z * motion D z i (unitLine 1 (s*t)) *
      (D.word (before i) z)⁻¹) (s • twist D z i) := by
  have h := (delta (D.pin i).plus (z i)).mul
    ((F.T.cocharacter_velocity (d.coroot (D.α i))).choose_spec.conj (D.factor i (z i)))
  exact scale (h.conj (D.word (before i) z)) s

omit [Infinite K] in
def changed (D : System d) (z : Fin F.rank → K) (c : Fin F.rank → Kˣ) (i : Fin F.rank) :=
  D.word (before i) z * motion D z i (c i) * (D.word (before i) z)⁻¹

omit [Infinite K] in
theorem shifted_product (h : u ++ l = order F.rank) (D : System d) (z : Fin F.rank → K)
    {c : Fin F.rank → Kˣ} {b : TorusPoints K F.rank} (hb : ∀ i, character (D.α i) b = (c i)⁻¹) :
    (l.map (changed D z c)).prod * D.cells z =
      D.word u z * (F.T.τ b * D.word l z * (F.T.τ b)⁻¹) := by
  induction l generalizing u with
  | nil =>
    rw [List.append_nil] at h
    rw [h,List.map_nil,List.prod_nil,System.word_nil,mul_one,mul_inv_cancel,mul_one,one_mul]
    rfl
  | cons i l ih =>
    have he : D.word (u ++ [i]) z = D.word u z * D.factor i (z i) := by
      simp only [System.word,List.map_append,List.prod_append,List.map_cons,
        List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    rw [List.map_cons,List.prod_cons,mul_assoc,
      ih (u := u ++ [i]) (by simpa only [List.append_assoc,List.singleton_append]),
      changed,(parts h).2,he,System.word_cons]
    let x := F.T.τ b
    have hf := motion_factor D z i (hb i)
    calc
      _ = D.word u z * (motion D z i (c i) * D.factor i (z i)) *
            (x * D.word l z * x⁻¹) := by unfold x;group
      _ = _ := by rw [←hf];unfold x;group

omit [Infinite K] in
theorem realize [IsAlgClosed K] (D : System d) (z : Fin F.rank → K) (c : Fin F.rank → Kˣ) :
    ∃ b, ((order F.rank).map (changed D z c)).prod =
      F.T.τ b * D.cells z * (F.T.τ b)⁻¹ * (D.cells z)⁻¹ := by
  obtain ⟨L,hL⟩ := prescribed (ABComplement.units_injective K) D (fun i => Additive.ofMul (c i)⁻¹)
  obtain ⟨b,rfl⟩ := ABComplement.evaluates_onto L
  have hb (i) : character (D.α i) b = (c i)⁻¹ := congrArg Additive.toMul (hL i)
  refine ⟨b,eq_mul_inv_of_mul_eq ?_⟩
  have he := shifted_product (u := []) (l := order F.rank) rfl D z hb
  rw [System.word_nil,one_mul] at he
  exact he

end SectionOrbit

end PhaseTwo.ManuscriptPicard.Unipotent
