import PhaseTwo.ManuscriptBoundRoot
import PhaseTwo.ManuscriptSteinbergUnipotent
import PhaseTwo.ManuscriptSpringerBig
import PhaseTwo.ManuscriptPicardFlagRegular
import CharTwo.SymbolSchemeProduct
import CharTwo.LocalGeometricGroup

/-! # Corollary 10.3, separating successive Springer chart coordinates -/
namespace PhaseTwo.ManuscriptSubgroups
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice PhaseTwo.Manuscript.Forms PhaseTwo.ManuscriptSpringer
open PhaseTwo.ManuscriptPicard.Unipotent
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 150000

variable {K A B C L : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  [CommRing C] [Algebra K C] [Field L] [Algebra K L] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {r p : ℕ} {T : G.Torus r} {η : F.Y}

open PhaseTwo.ManuscriptSpringer.Frame
open PhaseTwo.ManuscriptSpringer (atPoint)
variable [Infinite K] {ι : Type} [Fintype ι] {e : Frame F η ι}
  {n : ℕ} {w v : Patch G ι}

/-- The approximation of order n has unique parameters modulo order n. -/
def Separates (e : Frame F η ι) (n : ℕ) (w : Patch G ι) : Prop :=
  ∀ t t' : ι → K, OrderAt η n ((atPoint w t)⁻¹ * atPoint w t') →
    ∀ i ∈ e.cut n, t i = t' i

theorem one_less {x : G.Point K} (hn : 0 < n) (h : OrderAt η (n+1) x) : Profile η n x 0 := by
  obtain ⟨hx,hf⟩ := h
  exact ⟨hx,fun b i hi hij => hf b i hi (by omega),fun b => hf b n hn (by omega)⟩

theorem Separates.step (hn : 0 < n) (hw : e.Word (e.cut n) w) (h : Separates e n w)
    (hv : e.Word (e.layer n) v) : Separates e (n+1) (w*v) := by
  intro t t' hdiff
  have hprod (u : ι → K) : atPoint (w*v) u = atPoint w u * atPoint v u := map_mul _ _ _
  have hh := one_less hn hdiff
  have ht (u : ι → K) := hv.starts n hn (fun _ hi => (Finset.mem_filter.mp hi).2.ge) u
  have hlow := ((ht t).mul hh hn).mul ((ht t').inv hn) hn
  have he : atPoint v t * ((atPoint (w*v) t)⁻¹ * atPoint (w*v) t') * (atPoint v t')⁻¹ =
      (atPoint w t)⁻¹ * atPoint w t' := by
    rw [hprod,hprod]
    group
  rw [he] at hlow
  have hk : ∀ i ∈ e.cut n, t i = t' i := h t t' ⟨hlow.choose,hlow.choose_spec.1⟩
  rw [hprod,hprod,hw.support _ _ hk,mul_inv_rev,mul_assoc,inv_mul_cancel_left] at hh
  have heq := (((ht t).inv hn).mul (ht t') hn).unique hh
  have hvec := neg_add_eq_zero.mp heq
  intro i hi
  rw [cut_next,Finset.mem_union] at hi
  rcases hi with hi|hi
  · exact hk i hi
  have hd := (Finset.mem_filter.mp hi).2
  rw [← e.read_vector (e.layer n) n t i hi hd,← e.read_vector (e.layer n) n t' i hi hd,hvec]

end
end PhaseTwo.ManuscriptSubgroups
