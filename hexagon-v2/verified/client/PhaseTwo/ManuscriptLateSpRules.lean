import PhaseTwo.ManuscriptLateSpFamily

/-! # Theorem 12.6, elementary symplectic matrices from simple strings -/
namespace PhaseTwo.ManuscriptLate.Sp
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data}
open CharTwo.PhaseTwo.AC
open CharTwo.Symbol CharTwo.Highest CharTwo.AstraSprint.Lines
open CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge
open Orthogonal (Slot Space Model vec mate e f)
variable {lam α : F.P} {p : d.RootGroups}
open Orthogonal
variable {r : d.Root α} {z : Slot n → A} {g : G.Point K} {a b : Slot n}

def PairRule (g : G.Point K) (z : Slot n → A) (a b : Slot n) (t : K) : Prop :=
  ∀ i, G.regularL g (z i) =
    z i + ((if i = b then t • z a else 0) + (if i = mate a then t • z (mate b) else 0))

def SingleRule (g : G.Point K) (z : Slot n → A) (a : Slot n) (t : K) : Prop :=
  ∀ i, G.regularL g (z i) = z i + (if i = mate a then t • z a else 0)

theorem coupled (_hab : a ≠ b) (ham : a ≠ mate b) (h : StringEdge r 1 (z a) (z b))
    (h' : StringEdge r 1 (z (mate b)) (z (mate a)))
    (h0 : ∀ i, i ≠ a → i ≠ b → i ≠ mate a → i ≠ mate b → Neutral r (z i)) :
    ∀ t, PairRule (r.plus.u t) z a b t ∧ PairRule (r.minus.u t) z b a t := by
  have hbm : b ≠ mate a := fun e => ham ((mate_mate a).symm.trans (congrArg mate e.symm))
  intro t
  constructor
  · intro i
    by_cases hi : i = b
    · subst i; rw [h.raise,ite_eq_left rfl,ite_eq_right hbm,pow_one,add_zero]
    by_cases hm : i = mate a
    · subst i; rw [h'.raise,ite_eq_left rfl,ite_eq_right hi,pow_one,zero_add]
    rw [ite_eq_right hi,ite_eq_right hm,add_zero,add_zero]
    by_cases hia : i = a
    · subst i; exact h.up t
    by_cases hib : i = mate b
    · subst i; exact h'.up t
    exact (h0 i hia hi hm hib).up t
  intro i
  by_cases hi : i = a
  · subst i; rw [h.lower,ite_eq_left rfl,ite_eq_right ham,pow_one,add_zero]
  by_cases hm : i = mate b
  · subst i; rw [h'.lower,ite_eq_left rfl,ite_eq_right hi,pow_one,zero_add]
  rw [ite_eq_right hi,ite_eq_right hm,add_zero,add_zero]
  by_cases hib : i = b
  · subst i; exact h.down t
  by_cases hia : i = mate a
  · subst i; exact h'.down t
  exact (h0 i hi hib hia hm).down t

theorem singles (h : StringEdge r 1 (z a) (z (mate a)))
    (h0 : ∀ i, i ≠ a → i ≠ mate a → Neutral r (z i)) :
    ∀ t, SingleRule (r.plus.u t) z a t ∧ SingleRule (r.minus.u t) z (mate a) t := by
  intro t
  constructor
  · intro i
    by_cases hi : i = mate a
    · subst i; rw [h.raise,ite_eq_left rfl,pow_one]
    rw [ite_eq_right hi,add_zero]
    by_cases he : i = a
    · subst i; exact h.up t
    exact (h0 i he hi).up t
  intro i
  rw [mate_mate]
  by_cases hi : i = a
  · subst i; rw [h.lower,ite_eq_left rfl,pow_one]
  rw [ite_eq_right hi,add_zero]
  by_cases he : i = mate a
  · subst i; exact h.down t
  exact (h0 i hi he).down t


def exchange (a b : Slot n) (t : K) (x : Space n K) :=
  x + ((x b*t) • vec K a + (x (mate a)*t) • vec K (mate b))

def trans (v : Space n K) (t : K) (x : Space n K) :=
  x + (polar v x * t) • v

theorem pair_action {t : K} (h : PairRule g z a b t) (x : Space n K) :
    G.regularL g (embed K z x) = embed K z (exchange a b t x) := by
  unfold PairRule at h
  unfold exchange
  rw [map_add]
  change G.regularL g (∑ i, x i • z i) = (∑ i, x i • z i) + _
  simp only [map_sum,map_smul,h,smul_add,Finset.sum_add_distrib,smul_ite,smul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,map_add,embed_vec,smul_smul]

theorem single_action {t : K} (h : SingleRule g z a t) (x : Space n K) :
    G.regularL g (embed K z x) = embed K z (trans (vec K a) t x) := by
  unfold SingleRule at h
  rw [trans,polar_vec,map_add]
  change G.regularL g (∑ i, x i • z i) = (∑ i, x i • z i) + _
  simp only [map_sum,map_smul,h,smul_add,Finset.sum_add_distrib,smul_ite,smul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,embed_vec,smul_smul]
end
end PhaseTwo.ManuscriptLate.Sp
