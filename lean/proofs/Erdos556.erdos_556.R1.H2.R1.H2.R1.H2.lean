import OMAReductions.R_Erdos556_erdos_556_R1_H2_R1_H2_R1
import Mathlib

-- Step Erdos556.erdos_556.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction Erdos556.erdos_556.R1.H2.R1.H2.R1

section
namespace Erdos556N7
namespace G0
theorem arS (A L P K Q Y : ℤ) (hA : 2 ≤ A) (hQ : 2 ≤ Q) (hK : 2 ≤ K) (hL : 2 ≤ L)
    (hP : 0 ≤ P) (hY : 0 ≤ Y) (hKY : 3 ≤ K + Y) (hLP : 3 ≤ L + P) :
    3 * (A + L + P + K + Q + Y) - 13 ≤ Q + Y + A * (1 + Q) + L * (K + Y) + P * (1 + K) := by
  rcases le_or_gt K 2 with h1 | h1 <;> rcases le_or_gt L 2 with h2 | h2
  · nlinarith [mul_nonneg (sub_nonneg.2 hA) (sub_nonneg.2 hQ)]
  · have : K = 2 := le_antisymm h1 hK
    subst this
    nlinarith [mul_nonneg (sub_nonneg.2 hA) (sub_nonneg.2 hQ), mul_nonneg (sub_nonneg.2 (show 1 ≤ Y by linarith)) (sub_nonneg.2 hL)]
  · have : L = 2 := le_antisymm h2 hL
    subst this
    nlinarith [mul_nonneg (sub_nonneg.2 hA) (sub_nonneg.2 hQ), mul_nonneg (sub_nonneg.2 (show 1 ≤ P by linarith)) (sub_nonneg.2 hK)]
  · nlinarith [mul_nonneg (sub_nonneg.2 hA) (sub_nonneg.2 hQ), mul_nonneg (sub_nonneg.2 h1.le) (sub_nonneg.2 h2.le),
      mul_nonneg hY (sub_nonneg.2 hL), mul_nonneg hP (sub_nonneg.2 hK)]
theorem arN1 (A R L P K S Q Y m1 mu f : ℤ) (hA0 : 0 ≤ A) (hR : 1 ≤ R) (hL : 1 ≤ L) (hP : 0 ≤ P)
    (hK : 1 ≤ K) (hS : 1 ≤ S) (hQ0 : 0 ≤ Q) (hY : 0 ≤ Y) (hm1 : 0 ≤ m1) (hmu : 0 ≤ mu) (hf0 : 0 ≤ f)
    (hC1 : 2 * S ≤ f + m1) (hC2 : 2 * R ≤ f + mu) (hC3 : m1 + 2 ≤ A) (hC4 : mu + 2 ≤ Q)
    (hFf : f ≤ R + S - 1) :
    3 * (A + R + L + P + K + S + Q + Y) - 13 ≤
      Q + Y + A * (1 + S + Q) + m1 * (K - 1) + R * (K + Y + S + Q) - f - mu + L * (K + S + Y + mu) + P * (1 + K + S) := by
  have b1 := mul_nonneg (show 0 ≤ A - 2 by linarith) (show 0 ≤ Q - 2 by linarith)
  have b2 := mul_nonneg hm1 (show 0 ≤ K - 1 by linarith)
  have b3 := mul_nonneg hmu (show 0 ≤ L - 1 by linarith)
  have b4 := mul_nonneg hY (show 0 ≤ L + R - 2 by linarith)
  have b5 := mul_nonneg hP (show 0 ≤ K + S - 2 by linarith)
  have b6 := mul_nonneg (show 0 ≤ A - 2 by linarith) (show 0 ≤ S by linarith)
  have b7 := mul_nonneg (show 0 ≤ Q - 2 by linarith) (show 0 ≤ R by linarith)
  rcases le_or_gt (K + S) 2 with h1 | h1 <;> rcases le_or_gt (L + R) 2 with h2 | h2
  · nlinarith
  · have hK1 : K = 1 := by linarith
    have hS1 : S = 1 := by linarith
    subst hK1 hS1
    nlinarith [mul_nonneg (show 0 ≤ Q - R - 2 by linarith) (show 0 ≤ R by linarith),
      mul_nonneg (show 0 ≤ mu - R by linarith) (show 0 ≤ L - 1 by linarith),
      mul_nonneg (show 0 ≤ R - 1 by linarith) (show 0 ≤ L by linarith)]
  · have hL1 : L = 1 := by linarith
    have hR1 : R = 1 := by linarith
    subst hL1 hR1
    nlinarith [mul_nonneg (show 0 ≤ A - S - 2 by linarith) (show 0 ≤ S by linarith),
      mul_nonneg (show 0 ≤ m1 - S by linarith) (show 0 ≤ K - 1 by linarith),
      mul_nonneg (show 0 ≤ S - 1 by linarith) (show 0 ≤ K by linarith)]
  · nlinarith [mul_nonneg (show 0 ≤ K + S - 3 by linarith) (show 0 ≤ L + R - 3 by linarith)]
theorem arN2 (A R P S Q Y m1 mu f : ℤ) (hA0 : 0 ≤ A) (hP : 0 ≤ P) (hQ0 : 0 ≤ Q) (hY : 0 ≤ Y)
    (hm1 : 0 ≤ m1) (hmu : 0 ≤ mu) (hRS : S ≤ R) (hS : 2 ≤ S)
    (hC1 : 2 * S ≤ f + m1) (hC2 : 2 * R ≤ f + mu) (hm1A : m1 ≤ A) (hmuQ : mu ≤ Q)
    (hC5 : 1 ≤ mu → 2 ≤ P) (hFf : f ≤ R + S - 1) :
    3 * (A + R + P + S + Q + Y) - 13 ≤
      Q + Y + A * (1 + S + Q) - m1 + R * (Y + S + Q) - f - mu + P * (1 + S) := by
  have hP2 : 2 ≤ P := hC5 (by linarith)
  have b1 := mul_nonneg (show 0 ≤ P - 2 by linarith) (show 0 ≤ S - 2 by linarith)
  have b2 := mul_nonneg hY (show 0 ≤ R - 2 by linarith)
  rcases le_or_gt A 0 with h1 | h1
  · have hA : A = 0 := le_antisymm h1 hA0
    subst hA
    nlinarith [mul_nonneg (show 0 ≤ Q - R + S - 1 by linarith) (show 0 ≤ R - 3 by linarith), sq_nonneg (R - 3)]
  · have b3 := mul_nonneg (show 0 ≤ A - 1 by linarith) (show 0 ≤ S + Q - 3 by linarith)
    rcases le_or_gt R 2 with h2 | h2
    · have hR : R = 2 := by linarith
      have hS2 : S = 2 := by linarith
      subst hR hS2
      nlinarith
    · nlinarith [mul_nonneg (show 0 ≤ Q - R + S - 1 by linarith) (show 0 ≤ R - 2 by linarith), sq_nonneg (2 * R - 5)]
theorem arN3 (A R P K S Q Y m1 mu f : ℤ) (hA0 : 0 ≤ A) (hR : 2 ≤ R) (hP : 0 ≤ P)
    (hK : 1 ≤ K) (hS : 1 ≤ S) (hQ0 : 0 ≤ Q) (hY : 0 ≤ Y) (hm1 : 0 ≤ m1) (hmu : 0 ≤ mu)
    (hC1 : 2 * S ≤ f + m1) (hC2 : 2 * R ≤ f + mu) (hC3 : m1 + 2 ≤ A) (hmuQ : mu ≤ Q)
    (hC5 : 1 ≤ mu → 2 ≤ P) (hFf : f ≤ R + S - 1) :
    3 * (A + R + P + K + S + Q + Y) - 13 ≤
      Q + Y + A * (1 + S + Q) + m1 * (K - 1) + R * (K + Y + S + Q) - f - mu + P * (1 + K + S) := by
  have b2 := mul_nonneg hm1 (show 0 ≤ K - 1 by linarith)
  have b4 := mul_nonneg hY (show 0 ≤ R - 2 by linarith)
  have b5 := mul_nonneg hP (show 0 ≤ K + S - 2 by linarith)
  rcases le_or_gt mu 0 with h0 | h0
  · have hmu0 : mu = 0 := le_antisymm h0 hmu
    subst hmu0
    have b6 := mul_nonneg (show 0 ≤ A - S + R - 3 by linarith) (show 0 ≤ S - 2 by linarith)
    have b7 := mul_nonneg (show 0 ≤ m1 - S + R - 1 by linarith) (show 0 ≤ K - 1 by linarith)
    have b8 := mul_nonneg hA0 hQ0
    have b9 := mul_nonneg hQ0 (show 0 ≤ R - 2 by linarith)
    have b10 := mul_nonneg (show 0 ≤ S - R - 1 by linarith) (show 0 ≤ S - 1 by linarith)
    have b11 := mul_nonneg (show 0 ≤ S - R - 1 by linarith) (show 0 ≤ K - 1 by linarith)
    rcases le_or_gt R 2 with h2 | h2
    · have hR2 : R = 2 := by linarith
      subst hR2
      nlinarith
    · nlinarith [mul_nonneg (show 0 ≤ K + S - 3 by linarith) (show 0 ≤ R - 3 by linarith)]
  · have hP2 : 2 ≤ P := hC5 (by linarith)
    have b6 := mul_nonneg (show 0 ≤ A - 2 by linarith) (show 0 ≤ S + Q - 2 by linarith)
    have b7 := mul_nonneg (show 0 ≤ P - 2 by linarith) (show 0 ≤ K + S - 2 by linarith)
    rcases le_or_gt (K + S) 2 with h1 | h1
    · have hK1 : K = 1 := by linarith
      have hS1 : S = 1 := by linarith
      subst hK1 hS1
      nlinarith [mul_nonneg (show 0 ≤ Q - R by linarith) (show 0 ≤ R - 1 by linarith), sq_nonneg (2 * R - 3)]
    · nlinarith [mul_nonneg (show 0 ≤ K + S - 3 by linarith) (show 0 ≤ R - 1 by linarith),
        mul_nonneg (show 0 ≤ Q - 1 by linarith) (show 0 ≤ R - 1 by linarith)]
section Comb
variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  (r : α → β → Prop) [∀ u v, Decidable (r u v)] (x : α) (y : β)
def B1 (v : β) : Prop := r x v ∧ v ≠ y
def A2 (u : α) : Prop := r u y ∧ u ≠ x
def A1 (u : α) : Prop := u ≠ x ∧ ∃ v, B1 r x y v ∧ r u v
def B2 (v : β) : Prop := v ≠ y ∧ ∃ u, A2 r x y u ∧ r u v
instance : DecidablePred (B1 r x y) := fun _ => by unfold B1; infer_instance
instance : DecidablePred (A2 r x y) := fun _ => by unfold A2; infer_instance
instance : DecidablePred (A1 r x y) := fun _ => by unfold A1; infer_instance
instance : DecidablePred (B2 r x y) := fun _ => by unfold B2; infer_instance
def lu (u : α) : ℕ :=
  if u = x then 0 else if A1 r x y u then (if A2 r x y u then 2 else 1) else if A2 r x y u then 3 else 4
def lv (v : β) : ℕ :=
  if v = y then 0 else if B2 r x y v then (if B1 r x y v then 2 else 3) else if B1 r x y v then 1 else 4
def NoP5 : Prop := ∀ b1 a1 b2 a2, r x b1 → r a1 b1 → r a1 b2 → r a2 b2 → r a2 y →
  b1 ≠ y → b2 ≠ y → b1 ≠ b2 → a1 ≠ x → a2 ≠ x → a1 ≠ a2 → False
variable {r x y}
theorem lu_le (u : α) : lu r x y u ≤ 4 := by unfold lu; split_ifs <;> omega
theorem lv_le (v : β) : lv r x y v ≤ 4 := by unfold lv; split_ifs <;> omega
theorem lu0 {u : α} : lu r x y u = 0 ↔ u = x := by unfold lu; split_ifs <;> (constructor <;> intro hh <;> first | omega | tauto)
theorem lu1 {u : α} : lu r x y u = 1 ↔ (u ≠ x ∧ A1 r x y u ∧ ¬ A2 r x y u) := by
  unfold lu; split_ifs <;> (constructor <;> intro hh <;> first | omega | tauto)
theorem lu2 {u : α} : lu r x y u = 2 ↔ (u ≠ x ∧ A1 r x y u ∧ A2 r x y u) := by
  unfold lu; split_ifs <;> (constructor <;> intro hh <;> first | omega | tauto)
theorem lu3 {u : α} : lu r x y u = 3 ↔ (u ≠ x ∧ ¬ A1 r x y u ∧ A2 r x y u) := by
  unfold lu; split_ifs <;> (constructor <;> intro hh <;> first | omega | tauto)
theorem lu4 {u : α} : lu r x y u = 4 ↔ (u ≠ x ∧ ¬ A1 r x y u ∧ ¬ A2 r x y u) := by
  unfold lu; split_ifs <;> (constructor <;> intro hh <;> first | omega | tauto)
theorem lv0 {v : β} : lv r x y v = 0 ↔ v = y := by unfold lv; split_ifs <;> (constructor <;> intro hh <;> first | omega | tauto)
theorem lv1 {v : β} : lv r x y v = 1 ↔ (v ≠ y ∧ ¬ B2 r x y v ∧ B1 r x y v) := by
  unfold lv; split_ifs <;> (constructor <;> intro hh <;> first | omega | tauto)
theorem lv2 {v : β} : lv r x y v = 2 ↔ (v ≠ y ∧ B2 r x y v ∧ B1 r x y v) := by
  unfold lv; split_ifs <;> (constructor <;> intro hh <;> first | omega | tauto)
theorem lv3 {v : β} : lv r x y v = 3 ↔ (v ≠ y ∧ B2 r x y v ∧ ¬ B1 r x y v) := by
  unfold lv; split_ifs <;> (constructor <;> intro hh <;> first | omega | tauto)
theorem lv4 {v : β} : lv r x y v = 4 ↔ (v ≠ y ∧ ¬ B2 r x y v ∧ ¬ B1 r x y v) := by
  unfold lv; split_ifs <;> (constructor <;> intro hh <;> first | omega | tauto)
variable (h : NoP5 r x y)
include h
theorem fa {u : α} {v : β} (hu : lu r x y u = 1) (hv : lv r x y v = 3) : ¬ r u v := by
  intro huv
  obtain ⟨hux, ⟨-, b1, ⟨hxb, hby⟩, hub⟩, hnA⟩ := lu1.1 hu
  obtain ⟨hvy, ⟨-, a2, ⟨hay, hax⟩, hav⟩, hnB⟩ := lv3.1 hv
  exact h b1 u v a2 hxb hub huv hav hay hby hvy (fun e => hnB (e ▸ ⟨hxb, hby⟩)) hux hax
    (fun e => hnA (e ▸ ⟨hay, hax⟩))
theorem fb {u : α} {z b : β} (hu : lu r x y u = 1) (hz : lv r x y z = 2) (huz : r u z)
    (hb : B1 r x y b) (hub : r u b) : b = z := by
  by_contra hne
  obtain ⟨hux, -, hnA⟩ := lu1.1 hu
  obtain ⟨hzy, ⟨-, a2, ⟨hay, hax⟩, haz⟩, -⟩ := lv2.1 hz
  exact h b u z a2 hb.1 hub huz haz hay hb.2 hzy hne hux hax (fun e => hnA (e ▸ ⟨hay, hax⟩))
theorem fc {c : β} {w a : α} (hc : lv r x y c = 3) (hw : lu r x y w = 2) (hwc : r w c)
    (ha : A2 r x y a) (hac : r a c) : a = w := by
  by_contra hne
  obtain ⟨hwx, ⟨-, b1, ⟨hxb, hby⟩, hwb⟩, -⟩ := lu2.1 hw
  obtain ⟨hcy, -, hnB⟩ := lv3.1 hc
  exact h b1 w c a hxb hwb hwc hac ha.1 hby hcy (fun e => hnB (e ▸ ⟨hxb, hby⟩)) hwx ha.2
    (fun e => hne e.symm)
theorem fd {w w' : α} {z z' : β} (hw : lu r x y w = 2) (hz : lv r x y z = 2) (hwz : r w z)
    (hz' : lv r x y z' = 2) (hwz' : r w z') (hw' : lu r x y w' = 2) (hw'z : r w' z) :
    z' = z ∨ w' = w := by
  by_contra hne
  push Not at hne
  obtain ⟨hwx, -, -⟩ := lu2.1 hw
  obtain ⟨-, -, hw'y, hw'x⟩ := lu2.1 hw'
  obtain ⟨hzy, -, -⟩ := lv2.1 hz
  obtain ⟨hz'y, -, hxz', -⟩ := lv2.1 hz'
  exact h z' w z w' hxz' hwz' hwz hw'z hw'y hz'y hzy hne.1 hwx hw'x (fun e => hne.2 e.symm)
omit h in
theorem lu_cases (u : α) : lu r x y u = 0 ∨ lu r x y u = 1 ∨ lu r x y u = 2 ∨ lu r x y u = 3 ∨
    lu r x y u = 4 := by have := lu_le (r := r) (x := x) (y := y) u; omega
omit h in
theorem lv_cases (v : β) : lv r x y v = 0 ∨ lv r x y v = 1 ∨ lv r x y v = 2 ∨ lv r x y v = 3 ∨
    lv r x y v = 4 := by have := lv_le (r := r) (x := x) (y := y) v; omega
end Comb
section Count
open Finset
variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  (r : α → β → Prop) [∀ u v, Decidable (r u v)] (x : α) (y : β)
def cU (i : ℕ) : ℕ := (univ.filter (fun u => lu r x y u = i)).card
def cV (i : ℕ) : ℕ := (univ.filter (fun v => lv r x y v = i)).card
def nn (u : α) : ℕ := (univ.filter (fun v => ¬ r u v)).card
def dZ (u : α) : ℕ := (univ.filter (fun v => lv r x y v = 2 ∧ r u v)).card
def dB (u : α) : ℕ := (univ.filter (fun v => lv r x y v = 3 ∧ r u v)).card
def att (v : β) : Prop := ∃ u, lu r x y u = 2 ∧ r u v
instance : DecidablePred (att r x y) := fun _ => by unfold att; infer_instance
def mu : ℕ := (univ.filter (fun v => lv r x y v = 3 ∧ att r x y v)).card
def m1 : ℕ := ∑ u, if lu r x y u = 1 then dZ r x y u else 0
def ff : ℕ := ∑ u, if lu r x y u = 2 then dZ r x y u else 0
def m2 : ℕ := ∑ u, if lu r x y u = 2 then dB r x y u else 0
variable {r x y}
omit [DecidableEq α] [DecidableEq β] in
theorem dc (P : α → Prop) (Q : β → Prop) [DecidablePred P] [DecidablePred Q] :
    (∑ u, if P u then (univ.filter (fun v => Q v ∧ r u v)).card else 0) =
      ∑ v, if Q v then (univ.filter (fun u => P u ∧ r u v)).card else 0 := by
  simp only [card_filter]
  rw [show (∑ u, if P u then ∑ v, (if Q v ∧ r u v then 1 else 0) else 0) =
      ∑ u, ∑ v, (if P u ∧ Q v ∧ r u v then 1 else 0) from
    sum_congr rfl fun u _ => by by_cases hp : P u <;> simp [hp]]
  rw [sum_comm]
  exact sum_congr rfl fun v _ => by
    by_cases hq : Q v <;> simp only [hq, if_true, if_false, true_and, false_and, and_false,
      sum_const_zero] <;> exact sum_congr rfl fun u _ => by by_cases hp : P u <;> simp [hp]
omit [DecidableEq α] [DecidableEq β] in
theorem sum_ite_const (P : α → Prop) [DecidablePred P] (c : ℕ) :
    (∑ u, if P u then c else 0) = c * (univ.filter P).card := by
  rw [card_filter, mul_sum]
  exact sum_congr rfl fun u _ => by by_cases hp : P u <;> simp [hp]
omit [DecidableEq α] [DecidableEq β] in
theorem pos_exists {f : α → ℕ} (hf : 1 ≤ ∑ u, f u) : ∃ u, 1 ≤ f u := by
  by_contra hc
  push Not at hc
  have : ∑ u, f u = 0 := sum_eq_zero fun u _ => by have := hc u; omega
  omega
omit [DecidableEq α] [DecidableEq β] in
theorem card_pos_exists {P : α → Prop} [DecidablePred P] (hp : 1 ≤ (univ.filter P).card) :
    ∃ u, P u := by
  obtain ⟨u, hu⟩ := card_pos.1 hp
  exact ⟨u, (mem_filter.1 hu).2⟩
variable (h : NoP5 r x y)
include h
theorem dZ_le1 {u : α} (hu : lu r x y u = 1) : dZ r x y u ≤ 1 := by
  refine card_le_one.2 fun a ha b hb => ?_
  simp only [mem_filter, mem_univ, true_and] at ha hb
  exact (fb h hu ha.1 ha.2 (lv2.1 hb.1).2.2 hb.2).symm
theorem e1 {u : α} {v : β} (hu : lu r x y u = 1) (hd : 1 ≤ dZ r x y u) (hv : lv r x y v = 1) :
    ¬ r u v := by
  intro huv
  obtain ⟨z, hz, huz⟩ := card_pos_exists hd
  have := fb h hu hz huz (lv1.1 hv).2.2 huv
  rw [this] at hv
  omega
theorem row1 {u : α} (hu : lu r x y u = 1) :
    cV r x y 0 + cV r x y 3 + cV r x y 2 + dZ r x y u * cV r x y 1 ≤ nn r u + dZ r x y u := by
  have hd := dZ_le1 h hu
  obtain ⟨hux, -, hnA⟩ := lu1.1 hu
  have key : ∀ v, (if lv r x y v = 0 then 1 else 0) + (if lv r x y v = 3 then 1 else 0) +
      (if lv r x y v = 2 then 1 else 0) + dZ r x y u * (if lv r x y v = 1 then 1 else 0) ≤
      (if ¬ r u v then 1 else 0) + (if lv r x y v = 2 ∧ r u v then 1 else 0) := by
    intro v
    have q0 : lv r x y v = 0 → ¬ r u v := fun hv huv => hnA ⟨lv0.1 hv ▸ huv, hux⟩
    have q3 : lv r x y v = 3 → ¬ r u v := fa h hu
    have q1 : 1 ≤ dZ r x y u → lv r x y v = 1 → ¬ r u v := fun hh => e1 h hu hh
    rcases lv_cases (r := r) (x := x) (y := y) v with hl | hl | hl | hl | hl <;>
      by_cases hr : r u v <;> simp_all <;> omega
  calc _ = ∑ v, ((if lv r x y v = 0 then 1 else 0) + (if lv r x y v = 3 then 1 else 0) +
      (if lv r x y v = 2 then 1 else 0) + dZ r x y u * (if lv r x y v = 1 then 1 else 0)) := by
        simp only [cV, card_filter, mul_sum, sum_add_distrib]
    _ ≤ _ := sum_le_sum fun v _ => key v
    _ = _ := by simp only [nn, dZ, card_filter, sum_add_distrib]
omit h in
theorem notB1_x {v : β} (hv : lv r x y v = 3 ∨ lv r x y v = 4) : ¬ r x v := by
  intro hxv
  rcases hv with hv | hv
  · exact (lv3.1 hv).2.2 ⟨hxv, (lv3.1 hv).1⟩
  · exact (lv4.1 hv).2.2 ⟨hxv, (lv4.1 hv).1⟩
omit h in
theorem nb_A2 {u : α} {v : β} (hu : A2 r x y u) (hv : lv r x y v = 1 ∨ lv r x y v = 4) :
    ¬ r u v := by
  intro huv
  rcases hv with hv | hv
  · exact (lv1.1 hv).2.1 ⟨(lv1.1 hv).1, u, hu, huv⟩
  · exact (lv4.1 hv).2.1 ⟨(lv4.1 hv).1, u, hu, huv⟩
omit h in
theorem nb_B1 {u : α} {v : β} (hv : B1 r x y v) (hu : u ≠ x) (huv : r u v) : A1 r x y u :=
  ⟨hu, v, hv, huv⟩
theorem row0 : cV r x y 3 + cV r x y 4 ≤ nn r x := by
  have key : ∀ v, (if lv r x y v = 3 then 1 else 0) + (if lv r x y v = 4 then 1 else 0) ≤
      (if ¬ r x v then 1 else 0) := by
    intro v
    have q := fun hv => notB1_x (r := r) (x := x) (y := y) (v := v) hv
    rcases lv_cases (r := r) (x := x) (y := y) v with hl | hl | hl | hl | hl <;>
      by_cases hr : r x v <;> simp_all
  calc _ = ∑ v, ((if lv r x y v = 3 then 1 else 0) + (if lv r x y v = 4 then 1 else 0)) := by
        simp only [cV, card_filter, sum_add_distrib]
    _ ≤ _ := sum_le_sum fun v _ => key v
    _ = _ := by simp only [nn, card_filter]
theorem row2 {u : α} (hu : lu r x y u = 2) :
    cV r x y 1 + cV r x y 4 + cV r x y 2 + cV r x y 3 ≤ nn r u + dZ r x y u + dB r x y u := by
  have hA := (lu2.1 hu).2.2
  have key : ∀ v, (if lv r x y v = 1 then 1 else 0) + (if lv r x y v = 4 then 1 else 0) +
      (if lv r x y v = 2 then 1 else 0) + (if lv r x y v = 3 then 1 else 0) ≤
      (if ¬ r u v then 1 else 0) + (if lv r x y v = 2 ∧ r u v then 1 else 0) +
      (if lv r x y v = 3 ∧ r u v then 1 else 0) := by
    intro v
    have q := fun hv => nb_A2 (r := r) (x := x) (y := y) (u := u) (v := v) hA hv
    rcases lv_cases (r := r) (x := x) (y := y) v with hl | hl | hl | hl | hl <;>
      by_cases hr : r u v <;> simp_all
  calc _ = ∑ v, ((if lv r x y v = 1 then 1 else 0) + (if lv r x y v = 4 then 1 else 0) +
      (if lv r x y v = 2 then 1 else 0) + (if lv r x y v = 3 then 1 else 0)) := by
        simp only [cV, card_filter, sum_add_distrib]
    _ ≤ _ := sum_le_sum fun v _ => key v
    _ = _ := by simp only [nn, dZ, dB, card_filter, sum_add_distrib]
theorem row3 {u : α} (hu : lu r x y u = 3) :
    cV r x y 1 + cV r x y 2 + cV r x y 4 + mu r x y ≤ nn r u := by
  obtain ⟨hux, hnA1, hA⟩ := lu3.1 hu
  have key : ∀ v, (if lv r x y v = 1 then 1 else 0) + (if lv r x y v = 2 then 1 else 0) +
      (if lv r x y v = 4 then 1 else 0) + (if lv r x y v = 3 ∧ att r x y v then 1 else 0) ≤
      (if ¬ r u v then 1 else 0) := by
    intro v
    have q := fun hv => nb_A2 (r := r) (x := x) (y := y) (u := u) (v := v) hA hv
    have q2 : lv r x y v = 2 → ¬ r u v := fun hv huv => hnA1 (nb_B1 (lv2.1 hv).2.2 hux huv)
    have q3 : lv r x y v = 3 → att r x y v → ¬ r u v := by
      rintro hv ⟨w, hw, hwv⟩ huv
      have := fc h hv hw hwv hA huv
      rw [this] at hu
      omega
    rcases lv_cases (r := r) (x := x) (y := y) v with hl | hl | hl | hl | hl <;>
      by_cases hr : r u v <;> by_cases ha : att r x y v <;> simp_all
  calc _ = ∑ v, ((if lv r x y v = 1 then 1 else 0) + (if lv r x y v = 2 then 1 else 0) +
      (if lv r x y v = 4 then 1 else 0) + (if lv r x y v = 3 ∧ att r x y v then 1 else 0)) := by
        simp only [cV, mu, card_filter, sum_add_distrib]
    _ ≤ _ := sum_le_sum fun v _ => key v
    _ = _ := by simp only [nn, card_filter]
theorem row4 {u : α} (hu : lu r x y u = 4) :
    cV r x y 0 + cV r x y 1 + cV r x y 2 ≤ nn r u := by
  obtain ⟨hux, hnA1, hnA2⟩ := lu4.1 hu
  have key : ∀ v, (if lv r x y v = 0 then 1 else 0) + (if lv r x y v = 1 then 1 else 0) +
      (if lv r x y v = 2 then 1 else 0) ≤ (if ¬ r u v then 1 else 0) := by
    intro v
    have q0 : lv r x y v = 0 → ¬ r u v := fun hv huv => hnA2 ⟨lv0.1 hv ▸ huv, hux⟩
    have q1 : lv r x y v = 1 → ¬ r u v := fun hv huv => hnA1 (nb_B1 (lv1.1 hv).2.2 hux huv)
    have q2 : lv r x y v = 2 → ¬ r u v := fun hv huv => hnA1 (nb_B1 (lv2.1 hv).2.2 hux huv)
    rcases lv_cases (r := r) (x := x) (y := y) v with hl | hl | hl | hl | hl <;>
      by_cases hr : r u v <;> simp_all
  calc _ = ∑ v, ((if lv r x y v = 0 then 1 else 0) + (if lv r x y v = 1 then 1 else 0) +
      (if lv r x y v = 2 then 1 else 0)) := by
        simp only [cV, card_filter, sum_add_distrib]
    _ ≤ _ := sum_le_sum fun v _ => key v
    _ = _ := by simp only [nn, card_filter]
theorem rows :
    (cV r x y 3 + cV r x y 4) * cU r x y 0 + (cV r x y 0 + cV r x y 3 + cV r x y 2) * cU r x y 1 +
      cV r x y 1 * m1 r x y + (cV r x y 1 + cV r x y 4 + cV r x y 2 + cV r x y 3) * cU r x y 2 +
      (cV r x y 1 + cV r x y 2 + cV r x y 4 + mu r x y) * cU r x y 3 +
      (cV r x y 0 + cV r x y 1 + cV r x y 2) * cU r x y 4 ≤
    (univ.filter (fun p : α × β => ¬ r p.1 p.2)).card + m1 r x y + ff r x y + m2 r x y := by
  have ht : (univ.filter (fun p : α × β => ¬ r p.1 p.2)).card = ∑ u, nn r u := by
    rw [card_filter, Fintype.sum_prod_type]
    simp only [nn, card_filter]
  rw [ht]
  simp only [cU, m1, ff, m2, ← sum_ite_const, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun u _ => ?_
  rcases lu_cases (r := r) (x := x) (y := y) u with hl | hl | hl | hl | hl
  · have hux := lu0.1 hl
    subst hux
    have := row0 h
    simp only [hl]
    simp
    omega
  · have := row1 h hl
    simp only [hl]
    simp
    nlinarith
  · have := row2 h hl
    simp only [hl]
    simp
    omega
  · have := row3 h hl
    simp only [hl]
    simp
    omega
  · have := row4 h hl
    simp only [hl]
    simp
    omega
omit h in
theorem degV {v : β} {g : α → ℕ} (hk : ∀ u, (if r u v then 1 else 0) ≤ g u) :
    (univ.filter (fun u => r u v)).card ≤ ∑ u, g u := by
  rw [card_filter]; exact sum_le_sum fun u _ => hk u
omit h in
theorem degU {u : α} {g : β → ℕ} (hk : ∀ v, (if r u v then 1 else 0) ≤ g v) :
    (univ.filter (r u)).card ≤ ∑ v, g v := by
  rw [card_filter]; exact sum_le_sum fun v _ => hk v
omit h in
theorem sum_x : (∑ u : α, if u = x then 1 else 0) = 1 := by
  rw [sum_ite_eq']; simp
omit h in
theorem sum_y : (∑ v : β, if v = y then 1 else 0) = 1 := by
  rw [sum_ite_eq']; simp
omit h in
theorem cU0 : cU r x y 0 = 1 := by
  unfold cU; rw [card_filter]; simp only [lu0]; exact sum_x
omit h in
theorem cV0 : cV r x y 0 = 1 := by
  unfold cV; rw [card_filter]; simp only [lv0]; exact sum_y
omit h in
theorem cardU : Fintype.card α =
    cU r x y 0 + cU r x y 1 + cU r x y 2 + cU r x y 3 + cU r x y 4 := by
  rw [← card_univ, card_eq_sum_ones]
  simp only [cU, card_filter, ← sum_add_distrib]
  exact sum_congr rfl fun u _ => by
    rcases lu_cases (r := r) (x := x) (y := y) u with hl | hl | hl | hl | hl <;> simp [hl]
omit h in
theorem cardV : Fintype.card β =
    cV r x y 0 + cV r x y 1 + cV r x y 2 + cV r x y 3 + cV r x y 4 := by
  rw [← card_univ, card_eq_sum_ones]
  simp only [cV, card_filter, ← sum_add_distrib]
  exact sum_congr rfl fun v _ => by
    rcases lv_cases (r := r) (x := x) (y := y) v with hl | hl | hl | hl | hl <;> simp [hl]
theorem wnb_le1 {c : β} (hc : lv r x y c = 3) :
    (univ.filter (fun u => lu r x y u = 2 ∧ r u c)).card ≤ 1 := by
  refine card_le_one.2 fun a ha b hb => ?_
  simp only [mem_filter, mem_univ, true_and] at ha hb
  exact (fc h hc ha.1 ha.2 (lu2.1 hb.1).2.2 hb.2).symm
theorem cC1 (hV : ∀ v, 3 ≤ (univ.filter (fun u => r u v)).card) :
    3 * cV r x y 2 ≤ cV r x y 2 + ff r x y + m1 r x y := by
  have hpt : ∀ v, lv r x y v = 2 → 3 ≤ 1 + (univ.filter (fun u => lu r x y u = 2 ∧ r u v)).card +
      (univ.filter (fun u => lu r x y u = 1 ∧ r u v)).card := by
    intro v hv
    have hd := hV v
    have hB := (lv2.1 hv).2.2
    have := degV (r := r) (v := v) (g := fun u => (if u = x then 1 else 0) +
      (if lu r x y u = 2 ∧ r u v then 1 else 0) + (if lu r x y u = 1 ∧ r u v then 1 else 0))
      (fun u => by
        have q : u ≠ x → r u v → A1 r x y u := fun hu huv => nb_B1 hB hu huv
        rcases lu_cases (r := r) (x := x) (y := y) u with hl | hl | hl | hl | hl
        · obtain rfl := lu0.1 hl; simp [hl]; try (split_ifs <;> omega)
        · by_cases hr : r u v <;> simp [hl, hr, (lu1.1 hl).1]
        · by_cases hr : r u v <;> simp [hl, hr, (lu2.1 hl).1]
        · have := lu3.1 hl
          by_cases hr : r u v <;> simp_all
        · have := lu4.1 hl
          by_cases hr : r u v <;> simp_all)
    rw [sum_add_distrib, sum_add_distrib, sum_x] at this
    simp only [← card_filter] at this
    omega
  have e1 : ff r x y = ∑ v, if lv r x y v = 2 then
      (univ.filter (fun u => lu r x y u = 2 ∧ r u v)).card else 0 :=
    dc (r := r) (fun u => lu r x y u = 2) (fun v => lv r x y v = 2)
  have e2 : m1 r x y = ∑ v, if lv r x y v = 2 then
      (univ.filter (fun u => lu r x y u = 1 ∧ r u v)).card else 0 :=
    dc (r := r) (fun u => lu r x y u = 1) (fun v => lv r x y v = 2)
  rw [e1, e2, cV, card_filter, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_le_sum fun v _ => by
    by_cases hv : lv r x y v = 2
    · simp only [hv, if_true]; have := hpt v hv; omega
    · simp [hv]
theorem cC2 (hU : ∀ u, 3 ≤ (univ.filter (r u)).card) :
    3 * cU r x y 2 ≤ cU r x y 2 + ff r x y + m2 r x y := by
  have hpt : ∀ u, lu r x y u = 2 → 3 ≤ 1 + dZ r x y u + dB r x y u := by
    intro u hu
    have hd := hU u
    have hA := (lu2.1 hu).2.2
    have := degU (r := r) (u := u) (g := fun v => (if v = y then 1 else 0) +
      (if lv r x y v = 2 ∧ r u v then 1 else 0) + (if lv r x y v = 3 ∧ r u v then 1 else 0))
      (fun v => by
        have q := fun hv => nb_A2 (r := r) (x := x) (y := y) (u := u) (v := v) hA hv
        rcases lv_cases (r := r) (x := x) (y := y) v with hl | hl | hl | hl | hl
        · obtain rfl := lv0.1 hl; simp [hl]; try (split_ifs <;> omega)
        · by_cases hr : r u v <;> simp_all [(lv1.1 hl).1]
        · by_cases hr : r u v <;> simp [hl, hr, (lv2.1 hl).1]
        · by_cases hr : r u v <;> simp [hl, hr, (lv3.1 hl).1]
        · by_cases hr : r u v <;> simp_all [(lv4.1 hl).1])
    rw [sum_add_distrib, sum_add_distrib, sum_y] at this
    simp only [← card_filter] at this
    unfold dZ dB
    omega
  unfold ff m2
  rw [cU, card_filter, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_le_sum fun u _ => by
    by_cases hu : lu r x y u = 2
    · simp only [hu, if_true]; have := hpt u hu; omega
    · simp [hu]
theorem m2_le : m2 r x y ≤ mu r x y := by
  have e : m2 r x y = ∑ v, if lv r x y v = 3 then
      (univ.filter (fun u => lu r x y u = 2 ∧ r u v)).card else 0 :=
    dc (r := r) (fun u => lu r x y u = 2) (fun v => lv r x y v = 3)
  rw [e, mu, card_filter]
  exact sum_le_sum fun v _ => by
    by_cases hv : lv r x y v = 3
    · by_cases ha : att r x y v
      · simp only [hv, ha, and_self, if_true]; exact wnb_le1 h hv
      · simp only [hv, ha, and_false, if_true, if_false, Nat.le_zero, card_eq_zero]
        exact filter_eq_empty_iff.2 fun u _ hu => ha ⟨u, hu⟩
    · simp [hv]
theorem split1 : (univ.filter (fun u => lu r x y u = 1 ∧ dZ r x y u = 0)).card + m1 r x y =
    cU r x y 1 := by
  rw [card_filter, m1, cU, card_filter, ← sum_add_distrib]
  exact sum_congr rfl fun u _ => by
    by_cases hu : lu r x y u = 1
    · have := dZ_le1 h hu
      by_cases hd : dZ r x y u = 0 <;> simp [hu, hd] <;> omega
    · simp [hu]
omit h in
theorem split3 : (univ.filter (fun v => lv r x y v = 3 ∧ ¬ att r x y v)).card + mu r x y =
    cV r x y 3 := by
  rw [card_filter, mu, cV, card_filter, card_filter, ← sum_add_distrib]
  exact sum_congr rfl fun v _ => by
    by_cases hv : lv r x y v = 3 <;> by_cases ha : att r x y v <;> simp [hv, ha]
theorem cC3 (hV : ∀ v, 3 ≤ (univ.filter (fun u => r u v)).card) (hK : 1 ≤ cV r x y 1) :
    m1 r x y + 2 ≤ cU r x y 1 := by
  obtain ⟨v, hv⟩ := card_pos_exists hK
  obtain ⟨hvy, hnB2, hB⟩ := lv1.1 hv
  have := degV (r := r) (v := v) (g := fun u => (if u = x then 1 else 0) +
    (if lu r x y u = 1 ∧ dZ r x y u = 0 then 1 else 0))
    (fun u => by
      by_cases hr : r u v
      · rcases lu_cases (r := r) (x := x) (y := y) u with hl | hl | hl | hl | hl
        · obtain rfl := lu0.1 hl; simp [hl]; try (split_ifs <;> omega)
        · have hux := (lu1.1 hl).1
          have : dZ r x y u = 0 := by
            by_contra hne; exact e1 h hl (by omega) hv hr
          simp [hl, hux, hr, this]
        · exact absurd ⟨hvy, u, (lu2.1 hl).2.2, hr⟩ hnB2
        · exact absurd (nb_B1 hB (lu3.1 hl).1 hr) (lu3.1 hl).2.1
        · exact absurd (nb_B1 hB (lu4.1 hl).1 hr) (lu4.1 hl).2.1
      · simp [hr])
  rw [sum_add_distrib, sum_x] at this
  simp only [← card_filter] at this
  have := hV v
  have := split1 h
  omega
theorem cC4 (hU : ∀ u, 3 ≤ (univ.filter (r u)).card) (hL : 1 ≤ cU r x y 3) :
    mu r x y + 2 ≤ cV r x y 3 := by
  obtain ⟨u, hu⟩ := card_pos_exists hL
  obtain ⟨hux, hnA1, hA⟩ := lu3.1 hu
  have := degU (r := r) (u := u) (g := fun v => (if v = y then 1 else 0) +
    (if lv r x y v = 3 ∧ ¬ att r x y v then 1 else 0))
    (fun v => by
      by_cases hr : r u v
      · rcases lv_cases (r := r) (x := x) (y := y) v with hl | hl | hl | hl | hl
        · obtain rfl := lv0.1 hl; simp [hl]; try (split_ifs <;> omega)
        · exact absurd hr (nb_A2 hA (Or.inl hl))
        · exact absurd (nb_B1 (lv2.1 hl).2.2 hux hr) hnA1
        · have : ¬ att r x y v := by
            rintro ⟨w, hw, hwv⟩
            have := fc h hl hw hwv hA hr
            rw [this] at hu; omega
          simp [hl, hr, this, (lv3.1 hl).1]
        · exact absurd hr (nb_A2 hA (Or.inr hl))
      · simp [hr])
  rw [sum_add_distrib, sum_y] at this
  simp only [← card_filter] at this
  have := hU u
  have := split3 (r := r) (x := x) (y := y)
  omega
theorem cC5 (hV : ∀ v, 3 ≤ (univ.filter (fun u => r u v)).card) (hm : 1 ≤ mu r x y) :
    2 ≤ cU r x y 4 := by
  obtain ⟨c, hc, ⟨w, hw, hwc⟩⟩ := card_pos_exists hm
  have := degV (r := r) (v := c) (g := fun u => (if lu r x y u = 2 ∧ r u c then 1 else 0) +
    (if lu r x y u = 4 then 1 else 0))
    (fun u => by
      by_cases hr : r u c
      · rcases lu_cases (r := r) (x := x) (y := y) u with hl | hl | hl | hl | hl
        · exact absurd (lu0.1 hl ▸ hr) (notB1_x (Or.inl hc))
        · exact absurd hr (fa h hl hc)
        · simp [hl, hr]
        · have := fc h hc hw hwc (lu3.1 hl).2.2 hr
          rw [this] at hl; omega
        · simp [hl, hr]
      · simp [hr])
  simp only [sum_add_distrib, ← card_filter] at this
  have := hV c
  have := wnb_le1 h hc
  unfold cU
  omega
theorem cC6 (hU : ∀ u, 3 ≤ (univ.filter (r u)).card) (hm : 1 ≤ m1 r x y) :
    2 ≤ cV r x y 4 := by
  obtain ⟨u, hu⟩ := pos_exists hm
  have hl1 : lu r x y u = 1 := by by_contra hne; simp [hne] at hu
  simp only [hl1, if_true] at hu
  obtain ⟨hux, -, hnA⟩ := lu1.1 hl1
  have := degU (r := r) (u := u) (g := fun v => (if lv r x y v = 2 ∧ r u v then 1 else 0) +
    (if lv r x y v = 4 then 1 else 0))
    (fun v => by
      by_cases hr : r u v
      · rcases lv_cases (r := r) (x := x) (y := y) v with hl | hl | hl | hl | hl
        · exact absurd ⟨lv0.1 hl ▸ hr, hux⟩ hnA
        · exact absurd hr (e1 h hl1 hu hl)
        · simp [hl, hr]
        · exact absurd hr (fa h hl1 hl)
        · simp [hl, hr]
      · simp [hr])
  simp only [sum_add_distrib, ← card_filter] at this
  have := hU u
  have := dZ_le1 h hl1
  unfold cV
  unfold dZ at *
  omega
theorem cD6 (hU : ∀ u, 3 ≤ (univ.filter (r u)).card) (hm : m1 r x y + 1 ≤ cU r x y 1) :
    3 ≤ cV r x y 1 + cV r x y 4 := by
  have hs := split1 h
  obtain ⟨u, hl1, hd⟩ := card_pos_exists (P := fun u => lu r x y u = 1 ∧ dZ r x y u = 0)
    (by omega)
  obtain ⟨hux, -, hnA⟩ := lu1.1 hl1
  have := degU (r := r) (u := u) (g := fun v => (if lv r x y v = 1 then 1 else 0) +
    (if lv r x y v = 4 then 1 else 0))
    (fun v => by
      by_cases hr : r u v
      · rcases lv_cases (r := r) (x := x) (y := y) v with hl | hl | hl | hl | hl
        · exact absurd ⟨lv0.1 hl ▸ hr, hux⟩ hnA
        · simp [hl, hr]
        · have : v ∈ univ.filter (fun v => lv r x y v = 2 ∧ r u v) := by simp [hl, hr]
          unfold dZ at hd
          rw [card_eq_zero] at hd
          rw [hd] at this
          simp at this
        · exact absurd hr (fa h hl1 hl)
        · simp [hl, hr]
      · simp [hr])
  simp only [sum_add_distrib, ← card_filter] at this
  have := hU u
  unfold cV
  omega
theorem cD8 (hV : ∀ v, 3 ≤ (univ.filter (fun u => r u v)).card) (hm : mu r x y + 1 ≤ cV r x y 3) :
    3 ≤ cU r x y 3 + cU r x y 4 := by
  have hs := split3 (r := r) (x := x) (y := y)
  obtain ⟨c, hc, ha⟩ := card_pos_exists (P := fun v => lv r x y v = 3 ∧ ¬ att r x y v)
    (by omega)
  have := degV (r := r) (v := c) (g := fun u => (if lu r x y u = 3 then 1 else 0) +
    (if lu r x y u = 4 then 1 else 0))
    (fun u => by
      by_cases hr : r u c
      · rcases lu_cases (r := r) (x := x) (y := y) u with hl | hl | hl | hl | hl
        · exact absurd (lu0.1 hl ▸ hr) (notB1_x (Or.inl hc))
        · exact absurd hr (fa h hl hc)
        · exact absurd ⟨u, hl, hr⟩ ha
        · simp [hl, hr]
        · simp [hl, hr]
      · simp [hr])
  simp only [sum_add_distrib, ← card_filter] at this
  have := hV c
  unfold cU
  omega
omit h in
theorem cC7 (hU : ∀ u, 3 ≤ (univ.filter (r u)).card)
    (hV : ∀ v, 3 ≤ (univ.filter (fun u => r u v)).card) :
    2 ≤ cV r x y 1 + cV r x y 2 ∧ 2 ≤ cU r x y 3 + cU r x y 2 := by
  constructor
  · have := degU (r := r) (u := x) (g := fun v => (if v = y then 1 else 0) +
      (if lv r x y v = 1 then 1 else 0) + (if lv r x y v = 2 then 1 else 0))
      (fun v => by
        by_cases hr : r x v
        · rcases lv_cases (r := r) (x := x) (y := y) v with hl | hl | hl | hl | hl
          · obtain rfl := lv0.1 hl; simp [hl]; try (split_ifs <;> omega)
          · simp [hl, hr]
          · simp [hl, hr]
          · exact absurd hr (notB1_x (Or.inl hl))
          · exact absurd hr (notB1_x (Or.inr hl))
        · simp [hr])
    rw [sum_add_distrib, sum_add_distrib, sum_y] at this
    simp only [← card_filter] at this
    have := hU x
    unfold cV
    omega
  · have := degV (r := r) (v := y) (g := fun u => (if u = x then 1 else 0) +
      (if lu r x y u = 3 then 1 else 0) + (if lu r x y u = 2 then 1 else 0))
      (fun u => by
        by_cases hr : r u y
        · rcases lu_cases (r := r) (x := x) (y := y) u with hl | hl | hl | hl | hl
          · obtain rfl := lu0.1 hl; simp [hl]; try (split_ifs <;> omega)
          · exact absurd ⟨hr, (lu1.1 hl).1⟩ (lu1.1 hl).2.2
          · simp [hl, hr]
          · simp [hl, hr]
          · exact absurd ⟨hr, (lu4.1 hl).1⟩ (lu4.1 hl).2.2
        · simp [hr])
    rw [sum_add_distrib, sum_add_distrib, sum_x] at this
    simp only [← card_filter] at this
    have := hV y
    unfold cU
    omega
omit h in
theorem RS : cU r x y 2 = 0 ↔ cV r x y 2 = 0 := by
  constructor
  · intro h0
    by_contra hne
    obtain ⟨v, hv⟩ := card_pos_exists (P := fun v => lv r x y v = 2) (by unfold cV at hne; omega)
    obtain ⟨-, ⟨-, u, hA, huv⟩, hB⟩ := lv2.1 hv
    have hu : lu r x y u = 2 := lu2.2 ⟨hA.2, nb_B1 hB hA.2 huv, hA⟩
    have : 0 < cU r x y 2 := card_pos.2 ⟨u, by simp [hu]⟩
    omega
  · intro h0
    by_contra hne
    obtain ⟨u, hu⟩ := card_pos_exists (P := fun u => lu r x y u = 2) (by unfold cU at hne; omega)
    obtain ⟨hux, ⟨-, v, hB, huv⟩, hA⟩ := lu2.1 hu
    have hv : lv r x y v = 2 := lv2.2 ⟨hB.2, ⟨hB.2, u, hA, huv⟩, hB⟩
    have : 0 < cV r x y 2 := card_pos.2 ⟨v, by simp [hv]⟩
    omega
omit h in
theorem dZ_le (u : α) : dZ r x y u ≤ cV r x y 2 :=
  card_le_card fun v hv => by
    simp only [mem_filter, mem_univ, true_and] at hv ⊢; exact hv.1
omit h in
theorem S0 (h0 : cV r x y 2 = 0) : m1 r x y = 0 :=
  sum_eq_zero fun u _ => by
    have := dZ_le (r := r) (x := x) (y := y) u
    split_ifs <;> omega
omit h in
theorem R0 (h0 : cU r x y 2 = 0) : mu r x y = 0 ∧ ff r x y = 0 := by
  have hn : ∀ u, lu r x y u ≠ 2 := fun u hu => by
    have : 0 < cU r x y 2 := card_pos.2 ⟨u, by simp [hu]⟩
    omega
  constructor
  · exact card_eq_zero.2 (filter_eq_empty_iff.2 fun v _ hv => by
      obtain ⟨w, hw, -⟩ := hv.2
      exact hn w hw)
  · exact sum_eq_zero fun u _ => by simp [hn u]
theorem m1_le : m1 r x y ≤ cU r x y 1 := by
  rw [m1, cU, card_filter]
  exact sum_le_sum fun u _ => by
    by_cases hu : lu r x y u = 1
    · simp only [hu, if_true]; exact dZ_le1 h hu
    · simp [hu]
omit h in
theorem mu_le : mu r x y ≤ cV r x y 3 :=
  card_le_card fun v hv => by
    simp only [mem_filter, mem_univ, true_and] at hv ⊢; exact hv.1
theorem cFf (hR : 1 ≤ cU r x y 2) : ff r x y + 1 ≤ cU r x y 2 + cV r x y 2 := by
  have hS : 1 ≤ cV r x y 2 := by
    have := (RS (r := r) (x := x) (y := y)).not.1 (by omega); omega
  by_cases hall : ∀ u, lu r x y u = 2 → dZ r x y u = 1
  · have : ff r x y = cU r x y 2 := by
      rw [ff, cU, card_filter]
      exact sum_congr rfl fun u _ => by
        by_cases hu : lu r x y u = 2 <;> simp [hu, hall]
    omega
  · push Not at hall
    obtain ⟨w0, hw0, hd0⟩ := hall
    have hsplit : ff r x y = (univ.filter (fun u => lu r x y u = 2 ∧ dZ r x y u = 1)).card +
        ∑ u, if lu r x y u = 2 ∧ dZ r x y u ≠ 1 then dZ r x y u else 0 := by
      rw [ff, card_filter, ← sum_add_distrib]
      exact sum_congr rfl fun u _ => by
        by_cases hu : lu r x y u = 2 <;> by_cases hd : dZ r x y u = 1 <;> simp [hu, hd]
    have c1 : (univ.filter (fun u => lu r x y u = 2 ∧ dZ r x y u = 1)).card + 1 ≤ cU r x y 2 := by
      apply card_lt_card
      refine (ssubset_iff_of_subset fun u hu => by
        simp only [mem_filter, mem_univ, true_and] at hu ⊢; exact hu.1).2 ⟨w0, ?_, ?_⟩
      · simp [hw0]
      · simp [hd0]
    have c2 : (∑ u, if lu r x y u = 2 ∧ dZ r x y u ≠ 1 then dZ r x y u else 0) ≤ cV r x y 2 := by
      have e := dc (r := r) (fun u => lu r x y u = 2 ∧ dZ r x y u ≠ 1) (fun v => lv r x y v = 2)
      refine le_trans (le_of_eq e) ?_
      rw [cV, card_filter]
      exact sum_le_sum fun v _ => by
        by_cases hv : lv r x y v = 2
        · simp only [hv, if_true]
          refine card_le_one.2 fun a ha b hb => ?_
          simp only [mem_filter, mem_univ, true_and] at ha hb
          have hpos : 1 < dZ r x y a := by
            have : 0 < dZ r x y a := card_pos.2 ⟨v, by simp [hv, ha.2]⟩
            have := ha.1.2; omega
          obtain ⟨z, hz, hzv⟩ := exists_mem_ne hpos v
          simp only [mem_filter, mem_univ, true_and] at hz
          rcases fd h ha.1.1 hv ha.2 hz.1 hz.2 hb.1.1 hb.2 with e | e
          · exact absurd e hzv
          · exact e.symm
        · simp [hv]
    omega
end Count
theorem arith (A R L P K S Q Y m1 mu f : ℤ) (hA : 0 ≤ A) (hR : 0 ≤ R) (hL : 0 ≤ L) (hP : 0 ≤ P)
    (hK : 0 ≤ K) (hS : 0 ≤ S) (hQ : 0 ≤ Q) (hY : 0 ≤ Y) (hm1 : 0 ≤ m1) (hmu : 0 ≤ mu)
    (hf : 0 ≤ f) (hm1A : m1 ≤ A) (hmuQ : mu ≤ Q) (hC1 : 2 * S ≤ f + m1) (hC2 : 2 * R ≤ f + mu)
    (hC3 : 1 ≤ K → m1 + 2 ≤ A) (hC4 : 1 ≤ L → mu + 2 ≤ Q) (hC5 : 1 ≤ mu → 2 ≤ P)
    (hC6 : 1 ≤ m1 → 2 ≤ Y) (hD6 : m1 + 1 ≤ A → 3 ≤ K + Y) (hD8 : mu + 1 ≤ Q → 3 ≤ L + P)
    (hk : 2 ≤ K + S) (hl : 2 ≤ L + R) (hFf : 1 ≤ R → f + 1 ≤ R + S)
    (hRS : R = 0 → S = 0) (hSR : S = 0 → R = 0) (hS0 : S = 0 → m1 = 0)
    (hR0 : R = 0 → mu = 0 ∧ f = 0) :
    3 * (A + R + L + P + K + S + Q + Y) - 13 ≤
      Q + Y + A * (1 + S + Q) + m1 * (K - 1) + R * (K + Y + S + Q) - f - mu +
        L * (K + S + Y + mu) + P * (1 + K + S) := by
  rcases eq_or_lt_of_le hR with hR0' | hR1
  · have hR00 := hR0'.symm
    have hS00 := hRS hR00
    obtain ⟨hmu0, hf0⟩ := hR0 hR00
    have hm10 := hS0 hS00
    subst hR00 hS00 hmu0 hf0 hm10
    have := arS A L P K Q Y (hC3 (by linarith)) (hC4 (by linarith)) (by linarith) (by linarith)
      hP hY (hD6 (by linarith [hC3 (by linarith)])) (hD8 (by linarith [hC4 (by linarith)]))
    linarith
  · have hS1 : 1 ≤ S := by
      rcases eq_or_lt_of_le hS with e | e
      · exact absurd (hSR e.symm) (by linarith)
      · linarith
    have hF := hFf (by linarith)
    rcases eq_or_lt_of_le hK with hK0 | hK1 <;> rcases eq_or_lt_of_le hL with hL0 | hL1
    · subst hK0 hL0
      rcases le_total S R with h1 | h1
      · have := arN2 A R P S Q Y m1 mu f hA hP hQ hY hm1 hmu h1 (by linarith) hC1 hC2 hm1A hmuQ
          hC5 (by linarith)
        linarith
      · have := arN2 Q S Y R A P mu m1 f hQ hY hA hP hmu hm1 h1 (by linarith) hC2 hC1 hmuQ hm1A
          hC6 (by linarith)
        linarith
    · subst hK0
      have := arN3 Q S Y L R A P mu m1 f hQ (by linarith) hY (by linarith) hR1 hA hP hmu hm1
        hC2 hC1 (hC4 (by linarith)) hm1A hC6 (by linarith)
      linarith
    · subst hL0
      have := arN3 A R P K S Q Y m1 mu f hA (by linarith) hP (by linarith) hS1 hQ hY hm1 hmu
        hC1 hC2 (hC3 (by linarith)) hmuQ hC5 (by linarith)
      linarith
    · have := arN1 A R L P K S Q Y m1 mu f hA hR1 (by linarith) hP (by linarith) hS1 hQ hY hm1
        hmu hf hC1 hC2 (hC3 (by linarith)) (hC4 (by linarith)) (by linarith)
      linarith
section Main
open Finset
variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  {r : α → β → Prop} [∀ u v, Decidable (r u v)] {x : α} {y : β}
theorem thmP (hU : ∀ u, 3 ≤ (univ.filter (r u)).card)
    (hV : ∀ v, 3 ≤ (univ.filter (fun u => r u v)).card) (h : NoP5 r x y) :
    3 * (Fintype.card α + Fintype.card β) ≤
      (univ.filter (fun p : α × β => ¬ r p.1 p.2)).card + 19 := by
  have hrows := rows h
  rw [cU0, cV0] at hrows
  rw [cardU (r := r) (x := x) (y := y), cardV (r := r) (x := x) (y := y), cU0, cV0]
  have h7 := cC7 (x := x) (y := y) hU hV
  have hRS := RS (r := r) (x := x) (y := y)
  have key := arith (cU r x y 1) (cU r x y 2) (cU r x y 3) (cU r x y 4) (cV r x y 1) (cV r x y 2)
    (cV r x y 3) (cV r x y 4) (m1 r x y) (mu r x y) (ff r x y) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast m1_le h) (by exact_mod_cast mu_le (r := r) (x := x) (y := y))
    (by have := cC1 h hV; push_cast; omega) (by have := cC2 h hU; have := m2_le h; omega)
    (fun hk => by have := cC3 h hV (by exact_mod_cast hk); omega)
    (fun hk => by have := cC4 h hU (by exact_mod_cast hk); omega)
    (fun hk => by have := cC5 h hV (by exact_mod_cast hk); omega)
    (fun hk => by have := cC6 h hU (by exact_mod_cast hk); omega)
    (fun hk => by have := cD6 h hU (by exact_mod_cast hk); omega)
    (fun hk => by have := cD8 h hV (by exact_mod_cast hk); omega)
    (by omega) (by omega)
    (fun hk => by have := cFf h (by exact_mod_cast hk); omega)
    (fun hk => by have := hRS.1 (by exact_mod_cast hk); omega)
    (fun hk => by have := hRS.2 (by exact_mod_cast hk); omega)
    (fun hk => by have := S0 (r := r) (x := x) (y := y) (by exact_mod_cast hk); omega)
    (fun hk => by have := R0 (r := r) (x := x) (y := y) (by exact_mod_cast hk); omega)
  have hm2 := m2_le h
  zify at hrows hm2 ⊢
  nlinarith [key, hrows, hm2]
theorem g0 (hU : ∀ u, 3 ≤ (univ.filter (r u)).card)
    (hV : ∀ v, 3 ≤ (univ.filter (fun u => r u v)).card)
    (ha : 5 ≤ Fintype.card α) (ha' : Fintype.card α ≤ 12)
    (hb : 5 ≤ Fintype.card β) (hb' : Fintype.card β ≤ 12)
    (ht : (univ.filter (fun p : α × β => ¬ r p.1 p.2)).card ≤
      (Fintype.card α - 5) * (Fintype.card β - 5)) : ¬ NoP5 r x y := by
  intro h
  have := thmP hU hV h
  generalize Fintype.card α = a at *
  generalize Fintype.card β = b at *
  interval_cases a <;> interval_cases b <;> omega
end Main
end G0
end Erdos556N7
end
section
namespace Erdos556N7
open SimpleGraph
section Basic
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
def dS (S : Finset V) (v : V) : ℕ := (S.filter (G.Adj v)).card
def E2 (S : Finset V) : ℕ := ∑ v ∈ S, dS G S v
def Bip (S : Finset V) : Prop :=
  ∃ c : V → Bool, ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v
def CycOn (S : Finset V) (m : ℕ) : Prop :=
  ∃ f : ℕ → V, 3 ≤ m ∧ (∀ i < m, f i ∈ S) ∧ (∀ i < m, ∀ j < m, f i = f j → i = j) ∧
    (∀ i, i + 1 < m → G.Adj (f i) (f (i + 1))) ∧ G.Adj (f (m - 1)) (f 0)
end Basic
section Lemmas
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem dS_eq_sum (S : Finset V) (v : V) :
    dS G S v = ∑ w ∈ S, if G.Adj v w then 1 else 0 := by
  unfold dS
  rw [Finset.card_filter]
theorem dS_le_card (S : Finset V) (v : V) : dS G S v ≤ S.card :=
  Finset.card_filter_le _ _
theorem dS_mono {S T : Finset V} (h : S ⊆ T) (v : V) : dS G S v ≤ dS G T v :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)
theorem dS_union {A B : Finset V} (h : Disjoint A B) (v : V) :
    dS G (A ∪ B) v = dS G A v + dS G B v := by
  unfold dS
  rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter h)]
theorem dS_erase_self {S : Finset V} {v : V} : dS G (S.erase v) v = dS G S v := by
  unfold dS
  congr 1
  ext w
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨_, h⟩, h'⟩
    exact ⟨h, h'⟩
  · rintro ⟨h, h'⟩
    exact ⟨⟨(G.ne_of_adj h').symm, h⟩, h'⟩
theorem E2_erase {S : Finset V} {x : V} (hx : x ∈ S) :
    E2 G S = E2 G (S.erase x) + 2 * dS G S x := by
  set T := S.erase x with hT
  have key : ∀ v ∈ T, dS G S v = dS G T v + (if G.Adj v x then 1 else 0) := by
    intro v _
    rw [dS_eq_sum, dS_eq_sum, ← Finset.add_sum_erase S _ hx]
    ring
  have hsum : ∑ v ∈ T, (if G.Adj v x then 1 else 0) = dS G S x := by
    rw [dS_eq_sum, ← Finset.add_sum_erase S _ hx]
    simp only [SimpleGraph.irrefl, if_false, zero_add]
    exact Finset.sum_congr rfl (fun v _ => by
      by_cases h : G.Adj v x
      · simp [h, h.symm]
      · have h' : ¬ G.Adj x v := fun e => h e.symm
        simp [h, h'])
  unfold E2
  rw [← Finset.add_sum_erase S _ hx, Finset.sum_congr rfl key, Finset.sum_add_distrib, hsum]
  ring
theorem E2_le (S : Finset V) : E2 G S ≤ S.card * (S.card - 1) := by
  unfold E2
  have h : ∀ v ∈ S, dS G S v ≤ S.card - 1 := by
    intro v hv
    have h1 : dS G S v = dS G (S.erase v) v := dS_erase_self.symm
    rw [h1, ← Finset.card_erase_of_mem hv]
    exact dS_le_card _ _
  calc ∑ v ∈ S, dS G S v ≤ ∑ v ∈ S, (S.card - 1) := Finset.sum_le_sum h
    _ = S.card * (S.card - 1) := by rw [Finset.sum_const, smul_eq_mul]
theorem E2_univ : E2 G Finset.univ = 2 * G.edgeFinset.card := by
  rw [← sum_degrees_eq_twice_card_edges]
  unfold E2 dS
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [← card_neighborFinset_eq_degree]
  congr 1
  ext w
  simp
end Lemmas
section Cycles
variable {V : Type*} {G : SimpleGraph V}
theorem seven_cycle_of_fun (f : Fin 7 → V)
    (hinj : Function.Injective f) (hadj : ∀ i : Fin 7, G.Adj (f i) (f (i + 1))) :
    cycleGraph 7 ⊑ G := by
  refine ⟨⟨⟨f, ?_⟩, hinj⟩⟩
  intro i j hij
  rcases (cycleGraph_adj (n := 5)).mp hij with h | h
  · have hi : i = j + 1 := by rw [← h, add_sub_cancel]
    rw [hi]; exact (hadj j).symm
  · have hj : j = i + 1 := by rw [← h, add_sub_cancel]
    rw [hj]; exact hadj i
theorem c7_of_7 {x0 x1 x2 x3 x4 x5 x6 : V} (hnd : [x0, x1, x2, x3, x4, x5, x6].Nodup)
    (h01 : G.Adj x0 x1) (h12 : G.Adj x1 x2) (h23 : G.Adj x2 x3) (h34 : G.Adj x3 x4)
    (h45 : G.Adj x4 x5) (h56 : G.Adj x5 x6) (h60 : G.Adj x6 x0) :
    cycleGraph 7 ⊑ G := by
  refine seven_cycle_of_fun (fun i => [x0, x1, x2, x3, x4, x5, x6][i.val]'(by simp)) ?_ ?_
  · intro i j hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij)
  · intro i
    fin_cases i <;> simp <;> assumption
theorem c7 (hfree : ¬ cycleGraph 7 ⊑ G) {x0 x1 x2 x3 x4 x5 x6 : V}
    (hnd : [x0, x1, x2, x3, x4, x5, x6].Nodup)
    (h01 : G.Adj x0 x1) (h12 : G.Adj x1 x2) (h23 : G.Adj x2 x3) (h34 : G.Adj x3 x4)
    (h45 : G.Adj x4 x5) (h56 : G.Adj x5 x6) (h60 : G.Adj x6 x0) : False :=
  hfree (c7_of_7 hnd h01 h12 h23 h34 h45 h56 h60)
theorem cyc7_emb [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {S : Finset V}
    (h : CycOn G S 7) : cycleGraph 7 ⊑ G := by
  obtain ⟨f, _, _, hinj, hadj, hcl⟩ := h
  refine seven_cycle_of_fun (fun i => f i.val) ?_ ?_
  · intro i j hij
    exact Fin.ext (hinj i.val i.isLt j.val j.isLt hij)
  · intro i
    fin_cases i
    · exact hadj 0 (by norm_num)
    · exact hadj 1 (by norm_num)
    · exact hadj 2 (by norm_num)
    · exact hadj 3 (by norm_num)
    · exact hadj 4 (by norm_num)
    · exact hadj 5 (by norm_num)
    · exact hcl
theorem no_cyc7 [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (hfree : ¬ cycleGraph 7 ⊑ G)
    (S : Finset V) : ¬ CycOn G S 7 :=
  fun h => hfree (cyc7_emb h)
theorem nodup_app_map {ι : Type*} (Z : ι → V) (hZ : Function.Injective Z) (ws : List V)
    (idx : List ι) (hw : ws.Nodup) (hwZ : ∀ w ∈ ws, ∀ i, w ≠ Z i) (hidx : idx.Nodup) :
    (ws ++ idx.map Z).Nodup := by
  rw [List.nodup_append]
  refine ⟨hw, hidx.map hZ, ?_⟩
  intro a ha b hb hab
  rw [List.mem_map] at hb
  obtain ⟨i, _, rfl⟩ := hb
  exact hwZ a ha i hab
end Cycles
end Erdos556N7
end
section
namespace Erdos556N7
namespace Z8
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}
structure Anchor (G : SimpleGraph V) (Z : Fin 8 → V) : Prop where
  inj : Function.Injective Z
  adj : ∀ i : Fin 8, G.Adj (Z i) (Z (i + 1))
def Out (Z : Fin 8 → V) (x : V) : Prop := ∀ i, x ≠ Z i
theorem nd_of {Z : Fin 8 → V} (hA : Anchor G Z) (ws : List V) (idx : List (Fin 8))
    (hw : ws.Nodup) (hwZ : ∀ w ∈ ws, Out Z w) (hidx : idx.Nodup) : (ws ++ idx.map Z).Nodup :=
  nodup_app_map Z hA.inj ws idx hw hwZ hidx
theorem rot {Z : Fin 8 → V} (hA : Anchor G Z) (k : Fin 8) : Anchor G (fun j => Z (j + k)) := by
  refine ⟨fun a b h => add_right_cancel (hA.inj h), fun j => ?_⟩
  have h := hA.adj (j + k)
  rw [add_right_comm j 1 k]; exact h
theorem out_rot {Z : Fin 8 → V} {x : V} (hx : Out Z x) (k : Fin 8) :
    Out (fun j => Z (j + k)) x := fun j => hx (j + k)
theorem s1 {Z : Fin 8 → V} (hA : Anchor G Z) (i : Fin 8) : G.Adj (Z (i + 1)) (Z (i + 2)) := by
  simpa [add_assoc] using hA.adj (i + 1)
theorem s2 {Z : Fin 8 → V} (hA : Anchor G Z) (i : Fin 8) : G.Adj (Z (i + 2)) (Z (i + 3)) := by
  simpa [add_assoc] using hA.adj (i + 2)
theorem s3 {Z : Fin 8 → V} (hA : Anchor G Z) (i : Fin 8) : G.Adj (Z (i + 3)) (Z (i + 4)) := by
  simpa [add_assoc] using hA.adj (i + 3)
theorem s4 {Z : Fin 8 → V} (hA : Anchor G Z) (i : Fin 8) : G.Adj (Z (i + 4)) (Z (i + 5)) := by
  simpa [add_assoc] using hA.adj (i + 4)
theorem s5 {Z : Fin 8 → V} (hA : Anchor G Z) (i : Fin 8) : G.Adj (Z (i + 5)) (Z (i + 6)) := by
  simpa [add_assoc] using hA.adj (i + 5)
theorem s6 {Z : Fin 8 → V} (hA : Anchor G Z) (i : Fin 8) : G.Adj (Z (i + 6)) (Z (i + 7)) := by
  simpa [add_assoc] using hA.adj (i + 6)
theorem s7 {Z : Fin 8 → V} (hA : Anchor G Z) (i : Fin 8) : G.Adj (Z (i + 7)) (Z i) := by
  simpa [add_assoc] using hA.adj (i + 7)
theorem ndA : ∀ j : Fin 8, [j, j + 2, j + 3, j + 4, j + 5, j + 6, j + 7].Nodup := by decide
theorem ndB : ∀ j : Fin 8, [j + 3, j + 4, j + 5, j + 6, j + 7, j].Nodup := by decide
theorem ndC : ∀ j : Fin 8, [j + 2, j + 3, j + 4, j, j + 7, j + 6].Nodup := by decide
theorem ndD : ∀ j : Fin 8, [j + 1, j + 2, j + 3, j + 4, j, j + 7].Nodup := by decide
theorem ndE : ∀ j : Fin 8, [j, j + 1, j + 2, j + 3, j + 4].Nodup := by decide
theorem ndF : ∀ j : Fin 8, [j, j + 1, j + 2, j + 3].Nodup := by decide
theorem ndG : ∀ j : Fin 8, [j, j + 1, j + 2].Nodup := by decide
section C7
variable {Z : Fin 8 → V} (hA : Anchor G Z) (hfree : ¬ cycleGraph 7 ⊑ G)
include hA hfree
theorem chord2 (i : Fin 8) (h : G.Adj (Z i) (Z (i + 2))) : False := by
  have hnd := nd_of hA [] _ List.nodup_nil (by simp) (ndA i)
  simp only [List.nil_append, List.map_cons, List.map_nil] at hnd
  exact c7 hfree hnd h (s2 hA i) (s3 hA i) (s4 hA i) (s5 hA i) (s6 hA i) (s7 hA i)
theorem out3 {x : V} (hx : Out Z x) (i : Fin 8) (h1 : G.Adj x (Z i)) (h2 : G.Adj x (Z (i + 3))) :
    False := by
  have hnd := nd_of hA [x] _ (by simp) (by simpa using hx) (ndB i)
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil] at hnd
  exact c7 hfree hnd h2 (s3 hA i) (s4 hA i) (s5 hA i) (s6 hA i) (s7 hA i) h1.symm
theorem chord4_even {x : V} (hx : Out Z x) (i : Fin 8) (hc : G.Adj (Z i) (Z (i + 4)))
    (h1 : G.Adj x (Z (i + 2))) (h2 : G.Adj x (Z (i + 6))) : False := by
  have hnd := nd_of hA [x] _ (by simp) (by simpa using hx) (ndC i)
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil] at hnd
  exact c7 hfree hnd h1 (s2 hA i) (s3 hA i) hc.symm (s7 hA i).symm (s6 hA i).symm h2.symm
theorem chord4_odd {x : V} (hx : Out Z x) (i : Fin 8) (hc : G.Adj (Z i) (Z (i + 4)))
    (h1 : G.Adj x (Z (i + 1))) (h2 : G.Adj x (Z (i + 7))) : False := by
  have hnd := nd_of hA [x] _ (by simp) (by simpa using hx) (ndD i)
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil] at hnd
  exact c7 hfree hnd h1 (s1 hA i) (s2 hA i) (s3 hA i) hc.symm (s7 hA i).symm h2.symm
theorem path1 {p q : V} (hp : Out Z p) (hq : Out Z q) (hpq : p ≠ q) (i : Fin 8)
    (h1 : G.Adj p (Z i)) (h2 : G.Adj q (Z (i + 4))) (a : G.Adj q p) : False := by
  have hnd := nd_of hA [q, p] _ (by simp [Ne.symm hpq]) (by simp [hp, hq]) (ndE i)
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil] at hnd
  exact c7 hfree hnd a h1 (hA.adj i) (s1 hA i) (s2 hA i) (s3 hA i) h2.symm
theorem path2 {p q r : V} (hp : Out Z p) (hq : Out Z q) (hr : Out Z r)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (i : Fin 8) (h1 : G.Adj p (Z i)) (h2 : G.Adj q (Z (i + 3))) (a1 : G.Adj r p) (a2 : G.Adj q r) :
    False := by
  have hnd := nd_of hA [q, r, p] _ (by simp [hqr, Ne.symm hpq, Ne.symm hpr])
    (by simp [hp, hq, hr]) (ndF i)
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil] at hnd
  exact c7 hfree hnd a2 a1 h1 (hA.adj i) (s1 hA i) (s2 hA i) h2.symm
theorem path3 {p q r s : V} (hp : Out Z p) (hq : Out Z q) (hr : Out Z r) (hs : Out Z s)
    (hnd4 : [q, r, s, p].Nodup)
    (i : Fin 8) (h1 : G.Adj p (Z i)) (h2 : G.Adj q (Z (i + 2))) (a1 : G.Adj s p) (a2 : G.Adj r s)
    (a3 : G.Adj q r) : False := by
  have hnd := nd_of hA [q, r, s, p] _ hnd4 (by simp [hp, hq, hr, hs]) (ndG i)
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil] at hnd
  exact c7 hfree hnd a3 a2 a1 h1 (hA.adj i) (s1 hA i) h2.symm
end C7
end Z8
end Erdos556N7
end
section
namespace Erdos556N7
namespace Z8
open SimpleGraph
set_option maxRecDepth 100000 in
theorem sub3_free : ∀ A : Finset (Fin 8), (∀ a ∈ A, ∀ b ∈ A, b ≠ a + 3) →
    A.card ≤ 4 ∧ (A.card = 4 → (∀ i, i ∈ A ↔ i.val % 2 = 0) ∨ (∀ i, i ∈ A ↔ i.val % 2 = 1)) := by
  decide +kernel
theorem pl123 (A B : Finset (Fin 8)) (hA : 3 ≤ A.card) (hB : 2 ≤ B.card)
    (h : ∀ a ∈ A, ∀ b ∈ B, b = a ∨ b = a + 1 ∨ a = b + 1) : False := by
  obtain ⟨a1, a2, a3, h1, h2, h3, h12, h13, h23⟩ := Finset.two_lt_card_iff.mp (show 2 < A.card by omega)
  obtain ⟨b1, b2, hb1, hb2, hb12⟩ := Finset.one_lt_card_iff.mp (show 1 < B.card by omega)
  have e11 := h a1 h1 b1 hb1
  have e12 := h a1 h1 b2 hb2
  have e21 := h a2 h2 b1 hb1
  have e22 := h a2 h2 b2 hb2
  have e31 := h a3 h3 b1 hb1
  have e32 := h a3 h3 b2 hb2
  simp only [Fin.ext_iff, Fin.val_add, Fin.val_one, ne_eq] at *
  omega
theorem dist_cases : ∀ a b : Fin 8, b = a ∨ b = a + 1 ∨ a = b + 1 ∨ b = a + 2 ∨ a = b + 2 ∨
    b = a + 3 ∨ a = b + 3 ∨ b = a + 4 := by decide
def sp3 (c03 c14 c47 c50 : Bool) : ℕ → Bool
  | 0 => c03
  | 1 => c14
  | 4 => c47
  | 5 => c50
  | _ => false
def pat (c03 c14 c47 c50 c15 c26 c37 : Bool) (i j : Fin 8) : Bool :=
  if (j - i).val = 1 ∨ (j - i).val = 7 then true
  else if (j - i).val = 4 then
    (if i.val % 4 = 0 then true else if i.val % 4 = 1 then c15 else if i.val % 4 = 2 then c26
      else c37)
  else if (j - i).val = 3 then sp3 c03 c14 c47 c50 i.val
  else if (j - i).val = 5 then sp3 c03 c14 c47 c50 j.val
  else false
theorem h8_count : ∀ c03 c14 c47 c50 c15 c26 c37 : Bool,
    (c03 && c15) = false → (c03 && c26) = false → (c14 && c26) = false → (c14 && c37) = false →
    (c47 && c15) = false → (c47 && c26) = false → (c50 && c26) = false → (c50 && c37) = false →
    (c15 && c26) = false → (c15 && c37) = false → (c26 && c37) = false →
    (∑ i : Fin 8, ∑ j : Fin 8, (pat c03 c14 c47 c50 c15 c26 c37 i j).toNat) ≤ 26 := by
  decide
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
def NZ (G : SimpleGraph V) [DecidableRel G.Adj] (Z : Fin 8 → V) (x : V) : Finset (Fin 8) :=
  Finset.univ.filter (fun i => G.Adj x (Z i))
theorem mem_NZ {Z : Fin 8 → V} {x : V} {i : Fin 8} : i ∈ NZ G Z x ↔ G.Adj x (Z i) := by
  simp [NZ]
theorem dS_image {Z : Fin 8 → V} (hA : Anchor G Z) (x : V) :
    dS G (Finset.univ.image Z) x = (NZ G Z x).card := by
  unfold dS NZ
  rw [Finset.filter_image, Finset.card_image_of_injective _ hA.inj]
theorem E2_image {Z : Fin 8 → V} (hA : Anchor G Z) :
    E2 G (Finset.univ.image Z) = ∑ i : Fin 8, ∑ j : Fin 8, if G.Adj (Z i) (Z j) then 1 else 0 := by
  unfold E2
  rw [Finset.sum_image (fun a _ b _ h => hA.inj h)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [dS_eq_sum, Finset.sum_image (fun a _ b _ h => hA.inj h)]
theorem nd7 {Z : Fin 8 → V} (hA : Anchor G Z) (a0 a1 a2 a3 a4 a5 a6 : Fin 8)
    (h : [a0, a1, a2, a3, a4, a5, a6].Nodup) : [Z a0, Z a1, Z a2, Z a3, Z a4, Z a5, Z a6].Nodup := by
  simpa using h.map hA.inj
section H8
variable {Z : Fin 8 → V} (hA : Anchor G Z) (hfree : ¬ cycleGraph 7 ⊑ G)
include hA hfree
theorem f25 (h04 : G.Adj (Z 0) (Z 4)) (h25 : G.Adj (Z 2) (Z 5)) : False := by
  have hnd : [Z 0, Z 4, Z 3, Z 2, Z 5, Z 6, Z 7].Nodup := nd7 hA 0 4 3 2 5 6 7 (by decide)
  exact c7 hfree hnd h04 (hA.adj 3).symm (hA.adj 2).symm h25 (hA.adj 5) (hA.adj 6) (hA.adj 7)
theorem f36 (h04 : G.Adj (Z 0) (Z 4)) (h36 : G.Adj (Z 3) (Z 6)) : False := by
  have hnd : [Z 0, Z 1, Z 2, Z 3, Z 6, Z 5, Z 4].Nodup := nd7 hA 0 1 2 3 6 5 4 (by decide)
  exact c7 hfree hnd (hA.adj 0) (hA.adj 1) (hA.adj 2) h36 (hA.adj 5).symm (hA.adj 4).symm h04.symm
theorem f16 (h04 : G.Adj (Z 0) (Z 4)) (h16 : G.Adj (Z 1) (Z 6)) : False := by
  have hnd : [Z 0, Z 4, Z 3, Z 2, Z 1, Z 6, Z 7].Nodup := nd7 hA 0 4 3 2 1 6 7 (by decide)
  exact c7 hfree hnd h04 (hA.adj 3).symm (hA.adj 2).symm (hA.adj 1).symm h16 (hA.adj 6) (hA.adj 7)
theorem f27 (h04 : G.Adj (Z 0) (Z 4)) (h27 : G.Adj (Z 2) (Z 7)) : False := by
  have hnd : [Z 0, Z 1, Z 2, Z 7, Z 6, Z 5, Z 4].Nodup := nd7 hA 0 1 2 7 6 5 4 (by decide)
  exact c7 hfree hnd (hA.adj 0) (hA.adj 1) h27 (hA.adj 6).symm (hA.adj 5).symm (hA.adj 4).symm h04.symm
theorem g0315 (h04 : G.Adj (Z 0) (Z 4)) (h03 : G.Adj (Z 0) (Z 3)) (h15 : G.Adj (Z 1) (Z 5)) : False := by
  have hnd : [Z 0, Z 3, Z 2, Z 1, Z 5, Z 6, Z 7].Nodup := nd7 hA 0 3 2 1 5 6 7 (by decide)
  exact c7 hfree hnd h03 (hA.adj 2).symm (hA.adj 1).symm h15 (hA.adj 5) (hA.adj 6) (hA.adj 7)
theorem g0326 (h04 : G.Adj (Z 0) (Z 4)) (h03 : G.Adj (Z 0) (Z 3)) (h26 : G.Adj (Z 2) (Z 6)) : False := by
  have hnd : [Z 0, Z 1, Z 2, Z 6, Z 5, Z 4, Z 3].Nodup := nd7 hA 0 1 2 6 5 4 3 (by decide)
  exact c7 hfree hnd (hA.adj 0) (hA.adj 1) h26 (hA.adj 5).symm (hA.adj 4).symm (hA.adj 3).symm h03.symm
theorem g1426 (h04 : G.Adj (Z 0) (Z 4)) (h14 : G.Adj (Z 1) (Z 4)) (h26 : G.Adj (Z 2) (Z 6)) : False := by
  have hnd : [Z 0, Z 1, Z 4, Z 3, Z 2, Z 6, Z 7].Nodup := nd7 hA 0 1 4 3 2 6 7 (by decide)
  exact c7 hfree hnd (hA.adj 0) h14 (hA.adj 3).symm (hA.adj 2).symm h26 (hA.adj 6) (hA.adj 7)
theorem g1437 (h04 : G.Adj (Z 0) (Z 4)) (h14 : G.Adj (Z 1) (Z 4)) (h37 : G.Adj (Z 3) (Z 7)) : False := by
  have hnd : [Z 1, Z 2, Z 3, Z 7, Z 6, Z 5, Z 4].Nodup := nd7 hA 1 2 3 7 6 5 4 (by decide)
  exact c7 hfree hnd (hA.adj 1) (hA.adj 2) h37 (hA.adj 6).symm (hA.adj 5).symm (hA.adj 4).symm h14.symm
theorem g4715 (h04 : G.Adj (Z 0) (Z 4)) (h47 : G.Adj (Z 4) (Z 7)) (h15 : G.Adj (Z 1) (Z 5)) : False := by
  have hnd : [Z 1, Z 2, Z 3, Z 4, Z 7, Z 6, Z 5].Nodup := nd7 hA 1 2 3 4 7 6 5 (by decide)
  exact c7 hfree hnd (hA.adj 1) (hA.adj 2) (hA.adj 3) h47 (hA.adj 6).symm (hA.adj 5).symm h15.symm
theorem g4726 (h04 : G.Adj (Z 0) (Z 4)) (h47 : G.Adj (Z 4) (Z 7)) (h26 : G.Adj (Z 2) (Z 6)) : False := by
  have hnd : [Z 0, Z 1, Z 2, Z 6, Z 5, Z 4, Z 7].Nodup := nd7 hA 0 1 2 6 5 4 7 (by decide)
  exact c7 hfree hnd (hA.adj 0) (hA.adj 1) h26 (hA.adj 5).symm (hA.adj 4).symm h47 (hA.adj 7)
theorem g0526 (h04 : G.Adj (Z 0) (Z 4)) (h05 : G.Adj (Z 0) (Z 5)) (h26 : G.Adj (Z 2) (Z 6)) : False := by
  have hnd : [Z 0, Z 5, Z 4, Z 3, Z 2, Z 6, Z 7].Nodup := nd7 hA 0 5 4 3 2 6 7 (by decide)
  exact c7 hfree hnd h05 (hA.adj 4).symm (hA.adj 3).symm (hA.adj 2).symm h26 (hA.adj 6) (hA.adj 7)
theorem g0537 (h04 : G.Adj (Z 0) (Z 4)) (h05 : G.Adj (Z 0) (Z 5)) (h37 : G.Adj (Z 3) (Z 7)) : False := by
  have hnd : [Z 0, Z 1, Z 2, Z 3, Z 7, Z 6, Z 5].Nodup := nd7 hA 0 1 2 3 7 6 5 (by decide)
  exact c7 hfree hnd (hA.adj 0) (hA.adj 1) (hA.adj 2) h37 (hA.adj 6).symm (hA.adj 5).symm h05.symm
theorem g1526 (h04 : G.Adj (Z 0) (Z 4)) (h15 : G.Adj (Z 1) (Z 5)) (h26 : G.Adj (Z 2) (Z 6)) : False := by
  have hnd : [Z 0, Z 1, Z 5, Z 6, Z 2, Z 3, Z 4].Nodup := nd7 hA 0 1 5 6 2 3 4 (by decide)
  exact c7 hfree hnd (hA.adj 0) h15 (hA.adj 5) h26.symm (hA.adj 2) (hA.adj 3) h04.symm
theorem g1537 (h04 : G.Adj (Z 0) (Z 4)) (h15 : G.Adj (Z 1) (Z 5)) (h37 : G.Adj (Z 3) (Z 7)) : False := by
  have hnd : [Z 0, Z 4, Z 5, Z 1, Z 2, Z 3, Z 7].Nodup := nd7 hA 0 4 5 1 2 3 7 (by decide)
  exact c7 hfree hnd h04 (hA.adj 4) h15.symm (hA.adj 1) (hA.adj 2) h37 (hA.adj 7)
theorem g2637 (h04 : G.Adj (Z 0) (Z 4)) (h26 : G.Adj (Z 2) (Z 6)) (h37 : G.Adj (Z 3) (Z 7)) : False := by
  have hnd : [Z 0, Z 1, Z 2, Z 6, Z 7, Z 3, Z 4].Nodup := nd7 hA 0 1 2 6 7 3 4 (by decide)
  exact c7 hfree hnd (hA.adj 0) (hA.adj 1) h26 (hA.adj 6) h37.symm (hA.adj 3) h04.symm
theorem adj_pat (h04 : G.Adj (Z 0) (Z 4)) : ∀ a b : Fin 8, G.Adj (Z a) (Z b) →
    pat (decide (G.Adj (Z 0) (Z 3))) (decide (G.Adj (Z 1) (Z 4))) (decide (G.Adj (Z 4) (Z 7)))
      (decide (G.Adj (Z 0) (Z 5))) (decide (G.Adj (Z 1) (Z 5))) (decide (G.Adj (Z 2) (Z 6)))
      (decide (G.Adj (Z 3) (Z 7))) a b = true := by
  intro a b h
  fin_cases a <;> fin_cases b
  · exact (G.irrefl h).elim
  · rfl
  · exact (chord2 hA hfree 0 h).elim
  · exact decide_eq_true h
  · rfl
  · exact decide_eq_true h
  · exact (chord2 hA hfree 6 h.symm).elim
  · rfl
  · rfl
  · exact (G.irrefl h).elim
  · rfl
  · exact (chord2 hA hfree 1 h).elim
  · exact decide_eq_true h
  · exact decide_eq_true h
  · exact (f16 hA hfree h04 h).elim
  · exact (chord2 hA hfree 7 h.symm).elim
  · exact (chord2 hA hfree 0 h.symm).elim
  · rfl
  · exact (G.irrefl h).elim
  · rfl
  · exact (chord2 hA hfree 2 h).elim
  · exact (f25 hA hfree h04 h).elim
  · exact decide_eq_true h
  · exact (f27 hA hfree h04 h).elim
  · exact decide_eq_true h.symm
  · exact (chord2 hA hfree 1 h.symm).elim
  · rfl
  · exact (G.irrefl h).elim
  · rfl
  · exact (chord2 hA hfree 3 h).elim
  · exact (f36 hA hfree h04 h).elim
  · exact decide_eq_true h
  · rfl
  · exact decide_eq_true h.symm
  · exact (chord2 hA hfree 2 h.symm).elim
  · rfl
  · exact (G.irrefl h).elim
  · rfl
  · exact (chord2 hA hfree 4 h).elim
  · exact decide_eq_true h
  · exact decide_eq_true h.symm
  · exact decide_eq_true h.symm
  · exact (f25 hA hfree h04 h.symm).elim
  · exact (chord2 hA hfree 3 h.symm).elim
  · rfl
  · exact (G.irrefl h).elim
  · rfl
  · exact (chord2 hA hfree 5 h).elim
  · exact (chord2 hA hfree 6 h).elim
  · exact (f16 hA hfree h04 h.symm).elim
  · exact decide_eq_true h.symm
  · exact (f36 hA hfree h04 h.symm).elim
  · exact (chord2 hA hfree 4 h.symm).elim
  · rfl
  · exact (G.irrefl h).elim
  · rfl
  · rfl
  · exact (chord2 hA hfree 7 h).elim
  · exact (f27 hA hfree h04 h.symm).elim
  · exact decide_eq_true h.symm
  · exact decide_eq_true h.symm
  · exact (chord2 hA hfree 5 h.symm).elim
  · rfl
  · exact (G.irrefl h).elim
theorem h8_of_chord (h04 : G.Adj (Z 0) (Z 4)) : E2 G (Finset.univ.image Z) ≤ 26 := by
  rw [E2_image hA]
  refine le_trans (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_)))
    (h8_count (decide (G.Adj (Z 0) (Z 3))) (decide (G.Adj (Z 1) (Z 4)))
      (decide (G.Adj (Z 4) (Z 7))) (decide (G.Adj (Z 0) (Z 5))) (decide (G.Adj (Z 1) (Z 5)))
      (decide (G.Adj (Z 2) (Z 6))) (decide (G.Adj (Z 3) (Z 7))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · by_cases hij : G.Adj (Z i) (Z j)
    · rw [if_pos hij, adj_pat hA hfree h04 i j hij]
      rfl
    · rw [if_neg hij]
      exact Nat.zero_le _
  all_goals
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
    by_contra hc
    simp only [not_or, not_not] at hc
  · exact g0315 hA hfree h04 hc.1 hc.2
  · exact g0326 hA hfree h04 hc.1 hc.2
  · exact g1426 hA hfree h04 hc.1 hc.2
  · exact g1437 hA hfree h04 hc.1 hc.2
  · exact g4715 hA hfree h04 hc.1 hc.2
  · exact g4726 hA hfree h04 hc.1 hc.2
  · exact g0526 hA hfree h04 hc.1 hc.2
  · exact g0537 hA hfree h04 hc.1 hc.2
  · exact g1526 hA hfree h04 hc.1 hc.2
  · exact g1537 hA hfree h04 hc.1 hc.2
  · exact g2637 hA hfree h04 hc.1 hc.2
end H8
end Z8
end Erdos556N7
end
section
namespace Erdos556N7
namespace BPV
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem ext_bip {S : Finset V} {x : V} (hx : x ∈ S) (c : V → Bool)
    (hc : ∀ u ∈ S.erase x, ∀ v ∈ S.erase x, G.Adj u v → c u ≠ c v) (hno : ¬ Bip G S) :
    ∃ u w, u ∈ S.erase x ∧ w ∈ S.erase x ∧ G.Adj x u ∧ G.Adj x w ∧ c u = true ∧ c w = false := by
  by_contra hcon
  have key : ∀ b : Bool, (∀ v ∈ S.erase x, G.Adj x v → c v ≠ b) → False := by
    intro b hb
    apply hno
    refine ⟨Function.update c x b, ?_⟩
    intro u hu v hv huv
    by_cases hux : u = x
    · have hvx : v ≠ x := fun h => G.ne_of_adj huv (hux.trans h.symm)
      rw [hux, Function.update_self, Function.update_of_ne hvx]
      rw [hux] at huv
      exact (hb v (Finset.mem_erase.mpr ⟨hvx, hv⟩) huv).symm
    · by_cases hvx : v = x
      · rw [hvx, Function.update_self, Function.update_of_ne hux]
        rw [hvx] at huv
        exact hb u (Finset.mem_erase.mpr ⟨hux, hu⟩) huv.symm
      · rw [Function.update_of_ne hux, Function.update_of_ne hvx]
        exact hc u (Finset.mem_erase.mpr ⟨hux, hu⟩) v (Finset.mem_erase.mpr ⟨hvx, hv⟩) huv
  by_cases ht : ∃ u ∈ S.erase x, G.Adj x u ∧ c u = true
  · obtain ⟨u, hu, hxu, hcu⟩ := ht
    apply key false
    intro v hv hxv hcv
    exact hcon ⟨u, v, hu, hv, hxu, hxv, hcu, hcv⟩
  · apply key true
    intro v hv hxv hcv
    exact ht ⟨v, hv, hxv, hcv⟩
theorem pick2 {α : Type*} {A B : Finset α} (hA : 1 ≤ A.card) (hB : 1 ≤ B.card)
    (h : 3 ≤ A.card + B.card) : ∃ a ∈ A, ∃ b ∈ B, a ≠ b := by
  by_contra hne
  push_neg at hne
  obtain ⟨a0, ha0⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  obtain ⟨b0, hb0⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
  have h1 : A.card ≤ 1 := Finset.card_le_one.mpr
    (fun a ha a' ha' => by rw [hne a ha b0 hb0, hne a' ha' b0 hb0])
  have h2 : B.card ≤ 1 := Finset.card_le_one.mpr
    (fun b hb b' hb' => by rw [← hne a0 ha0 b hb, ← hne a0 ha0 b' hb'])
  omega
theorem side_count (A B : Finset V) (u w : V) (hu : u ∈ B) :
    ((A.erase w).filter (fun a => ∃ b ∈ B.erase u, ¬ G.Adj a b)).card +
      ((A.erase w).filter (fun a => ¬ G.Adj a u)).card ≤
    ∑ a ∈ A, (B.filter (fun b => ¬ G.Adj a b)).card := by
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  refine le_trans (Finset.sum_le_sum (fun a _ => ?_))
    (Finset.sum_le_sum_of_subset (Finset.erase_subset w A))
  by_cases h1 : ∃ b ∈ B.erase u, ¬ G.Adj a b
  · obtain ⟨b, hb, hab⟩ := h1
    have hbB : b ∈ B.filter (fun b => ¬ G.Adj a b) :=
      Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hb, hab⟩
    by_cases h2 : ¬ G.Adj a u
    · have huB : u ∈ B.filter (fun b => ¬ G.Adj a b) := Finset.mem_filter.mpr ⟨hu, h2⟩
      have hbu : b ≠ u := Finset.ne_of_mem_erase hb
      have hsub : ({b, u} : Finset V) ⊆ B.filter (fun b => ¬ G.Adj a b) := by
        intro y hy
        rw [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact hbB
        · exact huB
      have hc := Finset.card_le_card hsub
      rw [Finset.card_pair hbu] at hc
      rw [if_pos ⟨b, hb, hab⟩, if_pos h2]
      exact hc
    · rw [if_pos ⟨b, hb, hab⟩, if_neg h2]
      exact Finset.card_pos.mpr ⟨b, hbB⟩
  · rw [if_neg h1]
    by_cases h2 : ¬ G.Adj a u
    · rw [if_pos h2]
      exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, h2⟩⟩
    · rw [if_neg h2]
      omega
theorem pick_side (A B : Finset V) (u w : V) (hu : u ∈ B) (hw : w ∈ A)
    (hm : ∑ a ∈ A, (B.filter (fun b => ¬ G.Adj a b)).card + 2 ≤ A.card) (h3 : 3 ≤ A.card) :
    ∃ a1 a2, a1 ∈ A.erase w ∧ a2 ∈ A.erase w ∧ a1 ≠ a2 ∧ G.Adj a1 u ∧
      ∀ b ∈ B.erase u, G.Adj a2 b := by
  have hc := side_count (G := G) A B u w hu
  have hP := Finset.card_filter_add_card_filter_not (s := A.erase w)
    (fun a => ∃ b ∈ B.erase u, ¬ G.Adj a b)
  have hQ := Finset.card_filter_add_card_filter_not (s := A.erase w)
    (fun a => ¬ G.Adj a u)
  have hAw := Finset.card_erase_of_mem hw
  obtain ⟨a1, ha1, a2, ha2, hne⟩ :=
    pick2 (A := (A.erase w).filter (fun a => ¬ ¬ G.Adj a u))
      (B := (A.erase w).filter (fun a => ¬ ∃ b ∈ B.erase u, ¬ G.Adj a b))
      (by omega) (by omega) (by omega)
  rw [Finset.mem_filter] at ha1 ha2
  refine ⟨a1, a2, ha1.1, ha2.1, hne, not_not.mp ha1.2, fun b hb => ?_⟩
  by_contra hab
  exact ha2.2 ⟨b, hb, hab⟩
theorem arith (p q e m : ℕ) (h8 : 8 ≤ p + q) (h13 : p + q ≤ 13)
    (he : 2 * ((p + q - 1) * (p + q - 1) / 4 + 2) ≤ e + e) (hm : m + e = p * q) :
    m + 2 ≤ p ∧ m + 2 ≤ q ∧ 3 ≤ p ∧ 3 ≤ q := by
  have hp : p ≤ 13 := by omega
  have hq : q ≤ 13 := by omega
  interval_cases p <;> interval_cases q <;> omega
theorem bpv_core (hfree : ¬ cycleGraph 7 ⊑ G) (S X Y : Finset V) (c : V → Bool)
    (hXm : ∀ v, v ∈ X ↔ v ∈ S ∧ c v = true) (hYm : ∀ v, v ∈ Y ↔ v ∈ S ∧ c v = false)
    (hc : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v)
    (hN : 8 ≤ S.card) (hN' : S.card ≤ 13)
    (he : 2 * ((S.card - 1) * (S.card - 1) / 4 + 2) ≤ E2 G S)
    (x : V) (hx : x ∉ S) (u w : V) (hu : u ∈ S) (hw : w ∈ S) (hcu : c u = true)
    (hcw : c w = false) (hxu : G.Adj x u) (hxw : G.Adj x w) : False := by
  have hSXY : S = X ∪ Y := by
    ext v
    rw [Finset.mem_union, hXm, hYm]
    cases c v <;> simp
  have hdisj : Disjoint X Y := by
    rw [Finset.disjoint_left]
    intro v hvX hvY
    rw [hXm] at hvX
    rw [hYm] at hvY
    rw [hvX.2] at hvY
    exact Bool.noConfusion hvY.2
  have hcard : S.card = X.card + Y.card := by
    rw [hSXY, Finset.card_union_of_disjoint hdisj]
  have hdX : ∀ b ∈ X, dS G S b = (Y.filter (G.Adj b)).card := by
    intro b hb
    rw [hXm] at hb
    unfold dS
    congr 1
    ext v
    rw [Finset.mem_filter, Finset.mem_filter, hYm]
    constructor
    · rintro ⟨hv, hbv⟩
      refine ⟨⟨hv, ?_⟩, hbv⟩
      have h := hc b hb.1 v hv hbv
      rw [hb.2] at h
      cases hcv : c v
      · rfl
      · rw [hcv] at h
        exact absurd rfl h
    · rintro ⟨⟨hv, _⟩, hbv⟩
      exact ⟨hv, hbv⟩
  have hdY : ∀ a ∈ Y, dS G S a = (X.filter (G.Adj a)).card := by
    intro a ha
    rw [hYm] at ha
    unfold dS
    congr 1
    ext v
    rw [Finset.mem_filter, Finset.mem_filter, hXm]
    constructor
    · rintro ⟨hv, hav⟩
      refine ⟨⟨hv, ?_⟩, hav⟩
      have h := hc a ha.1 v hv hav
      rw [ha.2] at h
      cases hcv : c v
      · rw [hcv] at h
        exact absurd rfl h
      · rfl
    · rintro ⟨⟨hv, _⟩, hav⟩
      exact ⟨hv, hav⟩
  have hE : E2 G S = ∑ b ∈ X, (Y.filter (G.Adj b)).card +
      ∑ a ∈ Y, (X.filter (G.Adj a)).card := by
    unfold E2
    rw [hSXY, Finset.sum_union hdisj, ← hSXY, Finset.sum_congr rfl hdX,
      Finset.sum_congr rfl hdY]
  have hdc : ∑ b ∈ X, (Y.filter (G.Adj b)).card = ∑ a ∈ Y, (X.filter (G.Adj a)).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    simp only [G.adj_comm b a]
  have hmA : ∑ a ∈ Y, (X.filter (fun b => ¬ G.Adj a b)).card +
      ∑ a ∈ Y, (X.filter (G.Adj a)).card = X.card * Y.card := by
    have h : ∀ a ∈ Y, (X.filter (fun b => ¬ G.Adj a b)).card + (X.filter (G.Adj a)).card =
        X.card := fun a _ => by
      rw [add_comm]
      exact Finset.card_filter_add_card_filter_not _
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl h, Finset.sum_const, smul_eq_mul,
      mul_comm]
  have hmB : ∑ b ∈ X, (Y.filter (fun a => ¬ G.Adj b a)).card +
      ∑ b ∈ X, (Y.filter (G.Adj b)).card = X.card * Y.card := by
    have h : ∀ b ∈ X, (Y.filter (fun a => ¬ G.Adj b a)).card + (Y.filter (G.Adj b)).card =
        Y.card := fun b _ => by
      rw [add_comm]
      exact Finset.card_filter_add_card_filter_not _
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl h, Finset.sum_const, smul_eq_mul]
  rw [hcard] at hN hN' he
  rw [hE, ← hdc] at he
  rw [← hdc] at hmA
  obtain ⟨hA1, hA2, hA3, hA4⟩ := arith X.card Y.card _ _ hN hN' he hmA
  obtain ⟨hB1, hB2, hB3, hB4⟩ := arith X.card Y.card _ _ hN hN' he hmB
  have huX : u ∈ X := (hXm u).mpr ⟨hu, hcu⟩
  have hwY : w ∈ Y := (hYm w).mpr ⟨hw, hcw⟩
  obtain ⟨a1, a2, ha1, ha2, ha12, ha1u, ha2B⟩ := pick_side (G := G) Y X u w huX hwY hA2 hA4
  obtain ⟨b2, b1, hb2, hb1, hb21, hb2w, hb1A⟩ := pick_side (G := G) X Y w u hwY huX hB1 hB3
  have hmem : ∀ {y : V} {T : Finset V} {z : V}, y ∈ T.erase z → y ≠ z ∧ y ∈ T :=
    fun h => Finset.mem_erase.mp h
  obtain ⟨ha1w, ha1Y⟩ := hmem ha1
  obtain ⟨ha2w, ha2Y⟩ := hmem ha2
  obtain ⟨hb1u, hb1X⟩ := hmem hb1
  obtain ⟨hb2u, hb2X⟩ := hmem hb2
  rw [hYm] at ha1Y ha2Y
  rw [hXm] at hb1X hb2X
  have col : ∀ y z : V, c y = true → c z = false → y ≠ z := fun y z hy hz h => by
    rw [h, hz] at hy
    exact Bool.noConfusion hy
  have xo : ∀ y : V, y ∈ S → x ≠ y := fun y hy h => hx (h ▸ hy)
  refine c7 hfree (x0 := x) (x1 := u) (x2 := a1) (x3 := b1) (x4 := a2) (x5 := b2) (x6 := w)
    ?_ hxu ha1u.symm (hb1A a1 ha1).symm (hb1A a2 ha2) (ha2B b2 hb2) hb2w hxw.symm
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true]
  exact ⟨⟨xo u hu, xo a1 ha1Y.1, xo b1 hb1X.1, xo a2 ha2Y.1, xo b2 hb2X.1, xo w hw⟩,
    ⟨col u a1 hcu ha1Y.2, hb1u.symm, col u a2 hcu ha2Y.2, hb2u.symm, col u w hcu hcw⟩,
    ⟨(col b1 a1 hb1X.2 ha1Y.2).symm, ha12, (col b2 a1 hb2X.2 ha1Y.2).symm, ha1w⟩,
    ⟨col b1 a2 hb1X.2 ha2Y.2, hb21.symm, col b1 w hb1X.2 hcw⟩,
    ⟨(col b2 a2 hb2X.2 ha2Y.2).symm, ha2w⟩, col b2 w hb2X.2 hcw⟩
theorem bpv (hfree : ¬ cycleGraph 7 ⊑ G) (S : Finset V) (c : V → Bool)
    (hc : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v)
    (hN : 8 ≤ S.card) (hN' : S.card ≤ 13)
    (he : 2 * ((S.card - 1) * (S.card - 1) / 4 + 2) ≤ E2 G S)
    (x : V) (hx : x ∉ S) (u w : V) (hu : u ∈ S) (hw : w ∈ S) (hcu : c u = true)
    (hcw : c w = false) (hxu : G.Adj x u) (hxw : G.Adj x w) : False :=
  bpv_core hfree S (S.filter (fun v => c v = true)) (S.filter (fun v => c v = false)) c
    (fun _ => Finset.mem_filter) (fun _ => Finset.mem_filter) hc hN hN' he x hx u w hu hw hcu hcw
    hxu hxw
end BPV
end Erdos556N7
end
section
namespace Erdos556N7
namespace Pz
open SimpleGraph Z8
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem out_of_not_mem {Z : Fin 8 → V} {x : V} (h : x ∉ Finset.univ.image Z) : Out Z x := by
  intro i hi
  exact h (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi.symm⟩)
theorem image_rot (Z : Fin 8 → V) (k : Fin 8) :
    Finset.univ.image (fun j => Z (j + k)) = Finset.univ.image Z := by
  ext v
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨j + k, rfl⟩
  · rintro ⟨j, rfl⟩
    exact ⟨j - k, by simp⟩
theorem par_fact : ∀ i j : Fin 8, j ≠ i → j ≠ i + 2 → i ≠ j + 2 → j ≠ i + 4 → i ≠ j + 4 →
    ((i.val % 2 = 0) ↔ ¬ (j.val % 2 = 0)) := by decide
theorem par2 : ∀ i : Fin 8, (i + 2).val % 2 = i.val % 2 ∧ (i + 6).val % 2 = i.val % 2 ∧
    (i + 1).val % 2 ≠ i.val % 2 ∧ (i + 7).val % 2 ≠ i.val % 2 ∧ (i + 4).val % 2 = i.val % 2 := by
  decide
theorem bip_of_classes {Z : Fin 8 → V} (hA : Anchor G Z) (hfree : ¬ cycleGraph 7 ⊑ G)
    (S : Finset V)
    (hcl : ∀ x ∈ S, x ∉ Finset.univ.image Z →
      (∀ i, G.Adj x (Z i) ↔ i.val % 2 = 0) ∨ (∀ i, G.Adj x (Z i) ↔ i.val % 2 = 1))
    (hch : ∀ i, ¬ G.Adj (Z i) (Z (i + 4)))
    (hww : ∀ x ∈ S, ∀ y ∈ S, x ∉ Finset.univ.image Z → y ∉ Finset.univ.image Z → G.Adj x y →
      (G.Adj x (Z 0) ↔ ¬ G.Adj y (Z 0))) :
    Bip G S := by
  classical
  let c : V → Bool := fun v =>
    if h : ∃ i, Z i = v then decide ((Classical.choose h).val % 2 = 0)
    else !(decide (G.Adj v (Z 0)))
  have cZ : ∀ i, c (Z i) = decide (i.val % 2 = 0) := by
    intro i
    have h : ∃ j, Z j = Z i := ⟨i, rfl⟩
    simp only [c, dif_pos h]
    rw [hA.inj (Classical.choose_spec h)]
  have cO : ∀ v, v ∉ Finset.univ.image Z → c v = !(decide (G.Adj v (Z 0))) := by
    intro v hv
    have h : ¬ ∃ i, Z i = v := fun ⟨i, hi⟩ =>
      hv (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
    simp only [c, dif_neg h]
  refine ⟨c, ?_⟩
  have zz : ∀ i j : Fin 8, G.Adj (Z i) (Z j) → c (Z i) ≠ c (Z j) := by
    intro i j h
    rw [cZ, cZ]
    have e := par_fact i j (fun e => G.irrefl (e ▸ h))
      (fun e => chord2 hA hfree i (e ▸ h)) (fun e => chord2 hA hfree j (e ▸ h.symm))
      (fun e => hch i (e ▸ h)) (fun e => hch j (e ▸ h.symm))
    intro hd
    by_cases hi : i.val % 2 = 0
    · have hj := e.mp hi
      simp [hi, hj] at hd
    · have hj : j.val % 2 = 0 := by
        by_contra hj
        exact hi (e.mpr hj)
      simp [hi, hj] at hd
  have zo : ∀ i v, v ∈ S → v ∉ Finset.univ.image Z → G.Adj (Z i) v → c (Z i) ≠ c v := by
    intro i v hv hvZ h
    rw [cZ, cO v hvZ]
    rcases hcl v hv hvZ with hc | hc
    · have h0 : G.Adj v (Z 0) := (hc 0).mpr (by decide)
      have hi : i.val % 2 = 0 := (hc i).mp h.symm
      simp [h0, hi]
    · have h0 : ¬ G.Adj v (Z 0) := fun e => by have := (hc 0).mp e; simp at this
      have hi : i.val % 2 = 1 := (hc i).mp h.symm
      have hi' : ¬ i.val % 2 = 0 := by omega
      simp [h0, hi']
  intro u hu v hv huv
  by_cases hu' : u ∈ Finset.univ.image Z
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu'
    by_cases hv' : v ∈ Finset.univ.image Z
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv'
      exact zz i j huv
    · exact zo i v hv hv' huv
  · by_cases hv' : v ∈ Finset.univ.image Z
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv'
      exact fun e => zo j u hu hu' huv.symm e.symm
    · rw [cO u hu', cO v hv']
      have e := hww u hu v hv hu' hv' huv
      by_cases h0 : G.Adj u (Z 0)
      · have h1 := e.mp h0
        simp [h0, h1]
      · have h1 : G.Adj v (Z 0) := by
          by_contra h1
          exact h0 (e.mpr h1)
        simp [h0, h1]
theorem h8 {Z : Fin 8 → V} (hA : Anchor G Z) (hfree : ¬ cycleGraph 7 ⊑ G)
    (hnb : ¬ Bip G (Finset.univ.image Z)) : E2 G (Finset.univ.image Z) ≤ 26 := by
  by_cases hc : ∃ i, G.Adj (Z i) (Z (i + 4))
  · obtain ⟨i, hi⟩ := hc
    have hA' := rot hA i
    have h := h8_of_chord hA' hfree (by simpa [add_comm] using hi)
    rwa [image_rot] at h
  · simp only [not_exists] at hc
    exfalso
    refine hnb (bip_of_classes hA hfree _ ?_ hc ?_)
    · intro x hx hxZ
      exact absurd hx hxZ
    · intro x hx _ _ hxZ
      exact absurd hx hxZ
theorem triple (W : Finset V) (x : V) (hx : x ∈ W) (k : ℕ) (hk : k = 12 ∨ k = 13)
    (hWc : W.card = k - 8) (hd : ∀ y ∈ W, k ≤ 8 + 2 * dS G W y) :
    ∃ y w u, y ∈ W ∧ w ∈ W ∧ u ∈ W ∧ y ≠ x ∧ w ≠ x ∧ u ≠ x ∧ y ≠ w ∧ y ≠ u ∧ w ≠ u ∧
      G.Adj y w ∧ G.Adj w u := by
  have hWx : (W.erase x).card = k - 9 := by rw [Finset.card_erase_of_mem hx, hWc]; omega
  obtain ⟨a, ha⟩ : (W.erase x).Nonempty := by
    rw [← Finset.card_pos, hWx]; omega
  have haW : a ∈ W := Finset.mem_of_mem_erase ha
  have hax : a ≠ x := Finset.ne_of_mem_erase ha
  have da := hd a haW
  have hNa : 1 ≤ ((W.filter (G.Adj a)).erase x).card := by
    have := Finset.pred_card_le_card_erase (s := W.filter (G.Adj a)) (a := x)
    unfold dS at da
    omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < ((W.filter (G.Adj a)).erase x).card)
  have hbx : b ≠ x := Finset.ne_of_mem_erase hb
  have hb' := Finset.mem_of_mem_erase hb
  have hbW : b ∈ W := (Finset.mem_filter.mp hb').1
  have hab : G.Adj a b := (Finset.mem_filter.mp hb').2
  have hba : b ≠ a := (G.ne_of_adj hab).symm
  by_cases hc : ∃ c ∈ ((W.filter (G.Adj b)).erase x).erase a, True
  · obtain ⟨c, hc, -⟩ := hc
    have hca : c ≠ a := Finset.ne_of_mem_erase hc
    have hc1 := Finset.mem_of_mem_erase hc
    have hcx : c ≠ x := Finset.ne_of_mem_erase hc1
    have hc2 := Finset.mem_of_mem_erase hc1
    have hcW : c ∈ W := (Finset.mem_filter.mp hc2).1
    have hbc : G.Adj b c := (Finset.mem_filter.mp hc2).2
    exact ⟨a, b, c, haW, hbW, hcW, hax, hbx, hcx, hba.symm, hca.symm, (G.ne_of_adj hbc), hab, hbc⟩
  · simp only [not_exists, and_true] at hc
    have hsub : W.filter (G.Adj b) ⊆ {x, a} := by
      intro v hv
      by_contra hv'
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv'
      exact hc v (Finset.mem_erase.mpr ⟨hv'.2, Finset.mem_erase.mpr ⟨hv'.1, hv⟩⟩)
    have db := hd b hbW
    have hle : dS G W b ≤ 2 := by
      unfold dS
      exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    have hk12 : k = 12 := by omega
    have h3 : (((W.erase x).erase a).erase b).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hba, Finset.mem_erase.mpr ⟨hbx, hbW⟩⟩),
        Finset.card_erase_of_mem ha, hWx]
      omega
    obtain ⟨c, hc3⟩ := Finset.card_pos.mp (by omega : 0 < (((W.erase x).erase a).erase b).card)
    have hcb : c ≠ b := Finset.ne_of_mem_erase hc3
    have hc4 := Finset.mem_of_mem_erase hc3
    have hca : c ≠ a := Finset.ne_of_mem_erase hc4
    have hc5 := Finset.mem_of_mem_erase hc4
    have hcx : c ≠ x := Finset.ne_of_mem_erase hc5
    have hcW : c ∈ W := Finset.mem_of_mem_erase hc5
    have hnbc : ¬ G.Adj b c := fun e =>
      hc c (Finset.mem_erase.mpr ⟨hca, Finset.mem_erase.mpr ⟨hcx, Finset.mem_filter.mpr ⟨hcW, e⟩⟩⟩)
    have hac : G.Adj a c := by
      by_contra hac
      have hsub2 : W.filter (G.Adj c) ⊆ ((W.erase c).erase b).erase a := by
        intro v hv
        obtain ⟨hvW, hcv⟩ := Finset.mem_filter.mp hv
        refine Finset.mem_erase.mpr ⟨fun e => hac (e ▸ hcv.symm), Finset.mem_erase.mpr
          ⟨fun e => hnbc (e ▸ hcv.symm), Finset.mem_erase.mpr ⟨(G.ne_of_adj hcv).symm, hvW⟩⟩⟩
      have hc6 : (((W.erase c).erase b).erase a).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hba.symm,
            Finset.mem_erase.mpr ⟨hca.symm, haW⟩⟩),
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hcb.symm, hbW⟩),
          Finset.card_erase_of_mem hcW, hWc]
        omega
      have dc := hd c hcW
      have : dS G W c ≤ 1 := by
        unfold dS
        exact (Finset.card_le_card hsub2).trans hc6.le
      omega
    exact ⟨b, a, c, hbW, haW, hcW, hbx, hax, hcx, hba, hcb.symm, hca.symm, hab.symm, hac⟩
theorem pz {Z : Fin 8 → V} (hA : Anchor G Z) (hfree : ¬ cycleGraph 7 ⊑ G) :
    ∀ k : ℕ, ∀ S : Finset V, S.card = k → 8 ≤ k → k ≤ 13 → Finset.univ.image Z ⊆ S →
      ¬ Bip G S → E2 G S < 2 * ((k - 1) * (k - 1) / 4 + 2) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro S hSk hk8 hk13 hZS hnb
  by_contra hE
  rw [not_lt] at hE
  have hZcard : (Finset.univ.image Z).card = 8 := by
    rw [Finset.card_image_of_injective _ hA.inj]; simp
  by_cases hlow : ∃ x ∈ S, x ∉ Finset.univ.image Z ∧ 2 * dS G S x ≤ k - 1
  · obtain ⟨x, hxS, hxZ, hxd⟩ := hlow
    have hS' : (S.erase x).card = k - 1 := by rw [Finset.card_erase_of_mem hxS, hSk]
    have hZS' : Finset.univ.image Z ⊆ S.erase x := fun v hv =>
      Finset.mem_erase.mpr ⟨fun e => hxZ (e ▸ hv), hZS hv⟩
    have hk9 : 9 ≤ k := by have := Finset.card_le_card hZS'; omega
    have hE2 := E2_erase (G := G) hxS
    by_cases hb : Bip G (S.erase x)
    · obtain ⟨c, hc⟩ := hb
      obtain ⟨u, w, hu, hw, hxu, hxw, hcu, hcw⟩ := BPV.ext_bip hxS c hc hnb
      refine BPV.bpv hfree (S.erase x) c hc (by omega) (by omega) ?_ x
        (Finset.notMem_erase x S) u w hu hw hcu hcw hxu hxw
      rw [hS']
      interval_cases k <;> omega
    · have := ih (k - 1) (by omega) (S.erase x) hS' (by omega) (by omega) hZS' hb
      interval_cases k <;> omega
  · simp only [not_exists, not_and, not_le] at hlow
    set ZS := Finset.univ.image Z with hZSdef
    set W := S \ ZS with hWdef
    have hWcard : W.card = k - 8 := by rw [Finset.card_sdiff_of_subset hZS, hSk, hZcard]
    have hSsplit : S = ZS ∪ W := (Finset.union_sdiff_of_subset hZS).symm
    have hdisj : Disjoint ZS W := Finset.disjoint_sdiff
    have hWS : ∀ x ∈ W, x ∈ S ∧ x ∉ ZS := fun x hx => Finset.mem_sdiff.mp hx
    have hout : ∀ x ∈ W, Out Z x := fun x hx => out_of_not_mem (hWS x hx).2
    have hdeg : ∀ x ∈ W, dS G S x = (NZ G Z x).card + dS G W x := by
      intro x _
      rw [hSsplit, dS_union hdisj, dS_image hA]
    have hdW : ∀ x ∈ W, dS G W x ≤ k - 9 := by
      intro x hx
      rw [← dS_erase_self]
      calc dS G (W.erase x) x ≤ (W.erase x).card := dS_le_card _ _
        _ = k - 9 := by rw [Finset.card_erase_of_mem hx, hWcard]; omega
    have hNZ : ∀ x ∈ W, (NZ G Z x).card ≤ 4 ∧ ((NZ G Z x).card = 4 →
        (∀ i, i ∈ NZ G Z x ↔ i.val % 2 = 0) ∨ (∀ i, i ∈ NZ G Z x ↔ i.val % 2 = 1)) := by
      intro x hx
      refine sub3_free (NZ G Z x) (fun a ha b hb e => ?_)
      rw [e] at hb
      exact out3 hA hfree (hout x hx) a (mem_NZ.mp ha) (mem_NZ.mp hb)
    have hhigh : ∀ x ∈ W, k ≤ 2 * dS G S x := by
      intro x hx
      have := hlow x (hWS x hx).1 (hWS x hx).2
      omega
    rcases Nat.lt_or_ge k 9 with hk | hk
    · have hk8' : k = 8 := by omega
      have hSZ : ZS = S := Finset.eq_of_subset_of_card_le hZS (by omega)
      rw [← hSZ] at hnb hE
      have := h8 hA hfree hnb
      rw [← hZSdef] at this
      subst hk8'
      omega
    by_cases hall : ∀ x ∈ W, (NZ G Z x).card = 4
    · have hcls : ∀ x ∈ W, (∀ i, G.Adj x (Z i) ↔ i.val % 2 = 0) ∨
          (∀ i, G.Adj x (Z i) ↔ i.val % 2 = 1) := by
        intro x hx
        rcases (hNZ x hx).2 (hall x hx) with h | h
        · exact Or.inl (fun i => by rw [← mem_NZ]; exact h i)
        · exact Or.inr (fun i => by rw [← mem_NZ]; exact h i)
      obtain ⟨x0, hx0⟩ : W.Nonempty := by rw [← Finset.card_pos, hWcard]; omega
      refine hnb (bip_of_classes hA hfree S ?_ ?_ ?_)
      · intro x hx hxZ
        exact hcls x (Finset.mem_sdiff.mpr ⟨hx, hxZ⟩)
      · intro i hc
        obtain ⟨p2, p6, p1, p7, -⟩ := par2 i
        rcases hcls x0 hx0 with h | h
        · by_cases hi : i.val % 2 = 0
          · exact chord4_even hA hfree (hout x0 hx0) i hc ((h _).mpr (by omega))
              ((h _).mpr (by omega))
          · exact chord4_odd hA hfree (hout x0 hx0) i hc ((h _).mpr (by omega))
              ((h _).mpr (by omega))
        · by_cases hi : i.val % 2 = 1
          · exact chord4_even hA hfree (hout x0 hx0) i hc ((h _).mpr (by omega))
              ((h _).mpr (by omega))
          · exact chord4_odd hA hfree (hout x0 hx0) i hc ((h _).mpr (by omega))
              ((h _).mpr (by omega))
      · intro x hx y hy hxZ hyZ hxy
        have hxW : x ∈ W := Finset.mem_sdiff.mpr ⟨hx, hxZ⟩
        have hyW : y ∈ W := Finset.mem_sdiff.mpr ⟨hy, hyZ⟩
        have hne : x ≠ y := G.ne_of_adj hxy
        constructor
        · intro h0 h0'
          rcases hcls y hyW with h | h
          · exact path1 hA hfree (hout x hxW) (hout y hyW) hne 0 h0 ((h 4).mpr (by decide)) hxy.symm
          · have := (h 0).mp h0'; simp at this
        · intro h0
          by_contra hx0
          rcases hcls x hxW with hx' | hx'
          · exact hx0 ((hx' 0).mpr (by decide))
          · rcases hcls y hyW with h | h
            · exact h0 ((h 0).mpr (by decide))
            · exact path1 hA hfree (hout x hxW) (hout y hyW) hne 1 ((hx' 1).mpr (by decide))
                ((h (1 + 4)).mpr (by decide)) hxy.symm
    · simp only [not_forall] at hall
      obtain ⟨x, hxW, hx4⟩ := hall
      have hx3 : (NZ G Z x).card ≤ 3 := by have := (hNZ x hxW).1; omega
      have hx1 := hhigh x hxW
      have hx2 := hdeg x hxW
      have hx5 := hdW x hxW
      have hk12 : k = 12 ∨ k = 13 := by omega
      have hfull : ∀ y ∈ W, y ≠ x → G.Adj x y := by
        have hc : ((W.erase x).filter (G.Adj x)).card = (W.erase x).card := by
          have e1 : dS G W x = ((W.erase x).filter (G.Adj x)).card := by
            rw [← dS_erase_self]; rfl
          have e2 : (W.erase x).card = k - 9 := by
            rw [Finset.card_erase_of_mem hxW, hWcard]; omega
          have := Finset.card_filter_le (W.erase x) (G.Adj x)
          omega
        intro y hy hyx
        exact Finset.filter_card_eq hc y (Finset.mem_erase.mpr ⟨hyx, hy⟩)
      have hdy : ∀ y ∈ W, k ≤ 8 + 2 * dS G W y := by
        intro y hy
        have := hhigh y hy
        have := hdeg y hy
        have := (hNZ y hy).1
        omega
      obtain ⟨y, w, u, hyW, hwW, huW, hyx, hwx, hux, hyw, hyu, hwu, ayw, awu⟩ :=
        triple W x hxW k hk12 hWcard hdy
      have axw := hfull w hwW hwx
      have axu := hfull u huW hux
      have axy := hfull y hyW hyx
      have hy3 : 2 ≤ (NZ G Z y).card := by
        have := hhigh y hyW
        have := hdeg y hyW
        have := hdW y hyW
        omega
      have hxn3 : 3 ≤ (NZ G Z x).card := by omega
      have ox := hout x hxW
      have oy := hout y hyW
      have ow := hout w hwW
      have ou := hout u huW
      refine pl123 (NZ G Z x) (NZ G Z y) hxn3 hy3 (fun a ha b hb => ?_)
      have ha' := mem_NZ.mp ha
      have hb' := mem_NZ.mp hb
      rcases dist_cases a b with e | e | e | e | e | e | e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr e)
      · exfalso
        rw [e] at hb'
        exact path3 hA hfree ox oy ow ou (by simp [hyw, hyu, hwu, hyx, hwx, hux])
          a ha' hb' axu.symm awu ayw
      · exfalso
        rw [e] at ha'
        exact path3 hA hfree oy ox ou ow (by simp [hux, hwx, hyx, Ne.symm hwu, Ne.symm hyw,
          Ne.symm hyu, Ne.symm hux, Ne.symm hwx, Ne.symm hyx]) b hb' ha' ayw.symm awu.symm axu
      · exfalso
        rw [e] at hb'
        exact path2 hA hfree ox oy ow (Ne.symm hyx) (Ne.symm hwx) hyw a ha' hb' axw.symm ayw
      · exfalso
        rw [e] at ha'
        exact path2 hA hfree oy ox ow hyx hyw (Ne.symm hwx) b hb' ha' ayw.symm axw
      · exfalso
        rw [e] at hb'
        exact path1 hA hfree ox oy (Ne.symm hyx) a ha' hb' axy.symm
end Pz
end Erdos556N7
end
section
namespace Erdos556N7
namespace EG
open SimpleGraph
universe u
def HamiltonEnds {V : Type*} (G : SimpleGraph V) (c : List V) (a b : V) : Prop :=
  ∃ p : List V, p.Perm c ∧ p.IsChain G.Adj ∧
    p.head? = some a ∧ p.getLast? = some b
def LongestChain {V : Type*} (G : SimpleGraph V) (p : List V) : Prop :=
  p.Nodup ∧ p.IsChain G.Adj ∧
    ∀ q : List V, q.Nodup → q.IsChain G.Adj → q.length ≤ p.length
structure TerminalCycle {V : Type*} (G : SimpleGraph V) (stem cycle : List V) : Prop where
  nodup : (stem ++ cycle).Nodup
  chain : (stem ++ cycle).IsChain G.Adj
  three_le : 3 ≤ cycle.length
  close : ∀ a ∈ cycle.getLast?, ∀ b ∈ cycle.head?, G.Adj a b
lemma countP_add_countP_le {V : Type*} (p q : V → Bool) :
    ∀ l : List V, l.IsChain (fun x y => ¬ (q x = true ∧ p y = true)) →
      l.countP p + l.countP q ≤ l.length +
        (if l.head?.any p then 1 else 0) := by
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    intro h
    cases l with
    | nil =>
      cases hp : p a <;> cases hq : q a <;> simp [hp, hq]
    | cons b l =>
      have hab : ¬ (q a = true ∧ p b = true) := h.rel
      have ht := ih h.tail
      have ht' : (b :: l).countP p + (b :: l).countP q ≤
          (b :: l).length + (if p b then 1 else 0) := ht
      have hflags : (if p b then 1 else 0) + (if q a then 1 else 0) ≤ (1 : ℕ) := by
        cases hqa : q a <;> cases hpb : p b <;> simp_all
      rw [List.countP_cons (p := p) (a := a) (l := b :: l),
        List.countP_cons (p := q) (a := a) (l := b :: l)]
      change (b :: l).countP p + (if p a then 1 else 0) +
        ((b :: l).countP q + (if q a then 1 else 0)) ≤
        (b :: l).length + 1 + (if p a then 1 else 0)
      omega
variable {V : Type*} {G : SimpleGraph V}
lemma chain_reverse {p : List V} (h : p.IsChain G.Adj) : p.reverse.IsChain G.Adj :=
  List.isChain_reverse.mpr (h.imp (fun _ _ h => h.symm))
lemma chain_append {p q : List V} {a b : V}
    (hp : p.IsChain G.Adj) (hq : q.IsChain G.Adj)
    (ha : p.getLast? = some a) (hb : q.head? = some b) (hab : G.Adj a b) :
    (p ++ q).IsChain G.Adj := by
  apply hp.append hq
  intro x hx y hy
  rw [ha] at hx
  rw [hb] at hy
  have hx' : x = a := by simpa using hx.symm
  have hy' : y = b := by simpa using hy.symm
  simpa [hx', hy'] using hab
lemma reconnect_first {L R Q : List V} {a b x y u v : V}
    (hL : L.IsChain G.Adj) (hR : R.IsChain G.Adj) (hQ : Q.IsChain G.Adj)
    (hLx : L.head? = some x) (hLu : L.getLast? = some u)
    (hRv : R.head? = some v) (hRb : R.getLast? = some b)
    (hQy : Q.head? = some y) (hQa : Q.getLast? = some a)
    (hyu : G.Adj y u) (hxv : G.Adj x v) :
    HamiltonEnds G ((L ++ R) ++ Q) a b := by
  have hQn : Q.reverse ≠ [] := by
    intro h
    have : Q = [] := List.reverse_eq_nil_iff.mp h
    simp [this] at hQa
  have hRn : R ≠ [] := by intro h; simp [h] at hRv
  have hLn : L.reverse ≠ [] := by
    intro h
    have : L = [] := List.reverse_eq_nil_iff.mp h
    simp [this] at hLx
  refine ⟨(Q.reverse ++ L.reverse) ++ R, ?_, ?_, ?_, ?_⟩
  · have h₁ : ((Q.reverse ++ L.reverse) ++ R).Perm ((Q ++ L) ++ R) :=
      ((List.reverse_perm Q).append (List.reverse_perm L)).append_right R
    have h₂ : ((Q ++ L) ++ R).Perm ((L ++ R) ++ Q) := by
      rw [List.append_assoc]
      exact List.perm_append_comm
    exact h₁.trans h₂
  · apply chain_append (chain_append (chain_reverse hQ) (chain_reverse hL)
      (by simpa using hQy) (by simpa using hLu) hyu) hR
      (by simpa [List.getLast?_append_of_ne_nil _ hLn] using hLx) hRv hxv
  · simp only [List.head?_append_of_ne_nil _ (List.append_ne_nil_of_left_ne_nil hQn _),
      List.head?_append_of_ne_nil _ hQn, List.head?_reverse, hQa]
  · simpa only [List.getLast?_append_of_ne_nil _ hRn] using hRb
lemma reconnect_second {P L R : List V} {a b x y u v : V}
    (hP : P.IsChain G.Adj) (hL : L.IsChain G.Adj) (hR : R.IsChain G.Adj)
    (hPx : P.head? = some x) (hPb : P.getLast? = some b)
    (hLy : L.head? = some y) (hLu : L.getLast? = some u)
    (hRv : R.head? = some v) (hRa : R.getLast? = some a)
    (hxu : G.Adj x u) (hyv : G.Adj y v) :
    HamiltonEnds G (P ++ (L ++ R)) a b := by
  have hPn : P ≠ [] := by intro h; simp [h] at hPx
  have hLn : L ≠ [] := by intro h; simp [h] at hLy
  have hRn : R.reverse ≠ [] := by
    intro h
    have : R = [] := List.reverse_eq_nil_iff.mp h
    simp [this] at hRa
  refine ⟨(R.reverse ++ L) ++ P, ?_, ?_, ?_, ?_⟩
  · have h₁ : ((R.reverse ++ L) ++ P).Perm ((R ++ L) ++ P) :=
      ((List.reverse_perm R).append_right L).append_right P
    have h₂ : ((R ++ L) ++ P).Perm (P ++ (L ++ R)) :=
      List.perm_append_comm.trans (List.Perm.append_left P List.perm_append_comm)
    exact h₁.trans h₂
  · apply chain_append (chain_append (chain_reverse hR) hL
      (by simpa using hRv) hLy hyv.symm) hP
      (by simpa only [List.getLast?_append_of_ne_nil _ hLn] using hLu) hPx hxu.symm
  · simp only [List.head?_append_of_ne_nil _ (List.append_ne_nil_of_left_ne_nil hRn _),
      List.head?_append_of_ne_nil _ hRn, List.head?_reverse, hRa]
  · simpa only [List.getLast?_append_of_ne_nil _ hPn] using hPb
lemma arc_neighbor_count_le [DecidableRel G.Adj] {P Q : List V} {a b x y : V}
    (hP : P.IsChain G.Adj) (hQ : Q.IsChain G.Adj)
    (hPx : P.head? = some x) (hPb : P.getLast? = some b)
    (hQy : Q.head? = some y) (hQa : Q.getLast? = some a)
    (hno : ¬ HamiltonEnds G (P ++ Q) a b) :
    (P ++ Q).countP (fun z => decide (G.Adj x z)) +
      (P ++ Q).countP (fun z => decide (G.Adj y z)) ≤ (P ++ Q).length := by
  have hpairs : P.IsChain (fun u v =>
      ¬ (decide (G.Adj y u) = true ∧ decide (G.Adj x v) = true)) := by
    apply List.isChain_iff_forall_rel_of_append_cons_cons.mpr
    intro u v L R he hh
    have hsplit : P = (L ++ [u]) ++ (v :: R) := by simpa using he
    have hL := (List.isChain_append.mp (hsplit ▸ hP)).1
    have hR := (List.isChain_append.mp (hsplit ▸ hP)).2.1
    have hLx : (L ++ [u]).head? = some x := by
      rw [hsplit, List.head?_append_of_ne_nil _ (by simp)] at hPx
      exact hPx
    have hRb : (v :: R).getLast? = some b := by
      rw [hsplit, List.getLast?_append_of_ne_nil _ (by simp)] at hPb
      exact hPb
    apply hno
    rw [hsplit]
    exact reconnect_first hL hR hQ hLx (by simp) (by rfl) hRb hQy hQa
      (of_decide_eq_true hh.1) (of_decide_eq_true hh.2)
  have hqpairs : Q.IsChain (fun u v =>
      ¬ (decide (G.Adj x u) = true ∧ decide (G.Adj y v) = true)) := by
    apply List.isChain_iff_forall_rel_of_append_cons_cons.mpr
    intro u v L R he hh
    have hsplit : Q = (L ++ [u]) ++ (v :: R) := by simpa using he
    have hL := (List.isChain_append.mp (hsplit ▸ hQ)).1
    have hR := (List.isChain_append.mp (hsplit ▸ hQ)).2.1
    have hLy : (L ++ [u]).head? = some y := by
      rw [hsplit, List.head?_append_of_ne_nil _ (by simp)] at hQy
      exact hQy
    have hRa : (v :: R).getLast? = some a := by
      rw [hsplit, List.getLast?_append_of_ne_nil _ (by simp)] at hQa
      exact hQa
    apply hno
    rw [hsplit]
    exact reconnect_second hP hL hR hPx hPb hLy (by simp) (by rfl) hRa
      (of_decide_eq_true hh.1) (of_decide_eq_true hh.2)
  have hfirst := countP_add_countP_le
    (fun z => decide (G.Adj x z)) (fun z => decide (G.Adj y z)) P hpairs
  have hsecond := countP_add_countP_le
    (fun z => decide (G.Adj y z)) (fun z => decide (G.Adj x z)) Q hqpairs
  simp [hPx, hQy] at hfirst hsecond
  simp only [List.countP_append, List.length_append]
  omega
lemma countP_neighbors_eq_degree [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {c : List V} (hc : c.Nodup) (x : V)
    (hs : ∀ z, G.Adj x z → z ∈ c) :
    c.countP (fun z => decide (G.Adj x z)) = G.degree x := by
  have hset : G.neighborFinset x = c.toFinset.filter (G.Adj x) := by
    ext z
    simp only [mem_neighborFinset, Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun hz => ⟨hs z hz, hz⟩, fun hz => hz.2⟩
  rw [← card_neighborFinset_eq_degree, hset, hc.card_eq_countP]
lemma hamiltonEnds_of_degree_sum [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {P Q : List V} {a b x y : V}
    (hnd : (P ++ Q).Nodup) (hP : P.IsChain G.Adj) (hQ : Q.IsChain G.Adj)
    (hPx : P.head? = some x) (hPb : P.getLast? = some b)
    (hQy : Q.head? = some y) (hQa : Q.getLast? = some a)
    (hx : ∀ z, G.Adj x z → z ∈ P ++ Q)
    (hy : ∀ z, G.Adj y z → z ∈ P ++ Q)
    (hdeg : (P ++ Q).length < G.degree x + G.degree y) :
    HamiltonEnds G (P ++ Q) a b := by
  by_contra hno
  have h := arc_neighbor_count_le hP hQ hPx hPb hQy hQa hno
  rw [countP_neighbors_eq_degree hnd x hx, countP_neighbors_eq_degree hnd y hy] at h
  omega
lemma all_of_chain_imp {α : Type*} (R : α → Prop) :
    ∀ l : List α, l.IsChain (fun x y => R x → R y) →
      (∀ x ∈ l.head?, R x) → ∀ x ∈ l, R x := by
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    intro hc ha x hx
    have hRa : R a := ha a rfl
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hRa
    · exact ih hc.tail (fun b hb => hc.rel_head? hb hRa) x hx
lemma all_cycle_ends [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {D : List V} {b x : V}
    (hD : D.head? = some x)
    (hnd : (D ++ [b]).Nodup) (hch : (D ++ [b]).IsChain G.Adj)
    (hclose : G.Adj b x)
    (hdeg : ∀ z ∈ D ++ [b], (D ++ [b]).length < 2 * G.degree z)
    (hclosed : ∀ z, HamiltonEnds G (D ++ [b]) b z →
      ∀ w, G.Adj z w → w ∈ D ++ [b]) :
    ∀ z ∈ D, HamiltonEnds G (D ++ [b]) b z := by
  let C := D ++ [b]
  let Good := fun z => HamiltonEnds G C b z
  change C.Nodup at hnd
  change C.IsChain G.Adj at hch
  have hDn : D ≠ [] := by intro h; simp [h] at hD
  have hx : Good x := by
    refine ⟨C.reverse, List.reverse_perm C, chain_reverse hch, ?_, ?_⟩
    · simp [C]
    · simp only [List.getLast?_reverse, C, List.head?_append_of_ne_nil _ hDn, hD]
  have hback : D.IsChain (fun u v => Good v → Good u) := by
    apply List.isChain_iff_forall_rel_of_append_cons_cons.mpr
    intro u v L R he hv
    have heC : C = (L ++ [u]) ++ ((v :: R) ++ [b]) := by simp [C, he]
    have hP := (List.isChain_append.mp (heC ▸ hch)).1
    have hQ := (List.isChain_append.mp (heC ▸ hch)).2.1
    have hPx : (L ++ [u]).head? = some x := by
      have hh : C.head? = some x := by
        simpa only [C, List.head?_append_of_ne_nil _ hDn] using hD
      rw [heC, List.head?_append_of_ne_nil _ (by simp)] at hh
      exact hh
    have hux : ∀ w, G.Adj x w → w ∈ (L ++ [u]) ++ ((v :: R) ++ [b]) := by
      simpa only [← heC] using hclosed x hx
    have hvx : ∀ w, G.Adj v w → w ∈ (L ++ [u]) ++ ((v :: R) ++ [b]) := by
      simpa only [← heC] using hclosed v hv
    have hxm : x ∈ C := by
      have hxD : x ∈ D := List.mem_of_mem_head? hD
      exact List.mem_append_left [b] hxD
    have hvm : v ∈ C := by simp [C, he]
    have hd := hdeg x hxm
    have hdv := hdeg v hvm
    have hsum : ((L ++ [u]) ++ ((v :: R) ++ [b])).length <
        G.degree x + G.degree v := by
      rw [← heC]
      change C.length < 2 * G.degree x at hd
      change C.length < 2 * G.degree v at hdv
      omega
    change HamiltonEnds G C b u
    rw [heC]
    exact hamiltonEnds_of_degree_sum (heC ▸ hnd) hP hQ hPx (by simp)
      (by simp) (by
        rw [List.getLast?_append_of_ne_nil _ (by simp)]
        rfl) hux hvx hsum
  have hstart : ∀ z ∈ D.reverse.head?, Good z := by
    intro z hz
    have hz' : D.getLast? = some z := by simpa using hz
    refine ⟨b :: D, ?_, ?_, by rfl, ?_⟩
    · exact List.perm_append_comm (l₁ := [b]) (l₂ := D)
    · apply (List.isChain_append.mp hch).1.cons
      intro v hv
      rw [hD] at hv
      have hv' : v = x := by simpa using hv.symm
      simpa [hv'] using hclose
    · simpa [List.getLast?_cons_of_ne_nil hDn] using hz'
  have hr : D.reverse.IsChain (fun u v => Good u → Good v) :=
    List.isChain_reverse.mpr hback
  intro z hz
  exact all_of_chain_imp Good D.reverse hr hstart z (List.mem_reverse.mpr hz)
lemma last_neighbors_mem {p : List V} (hp : LongestChain G p) {v : V}
    (hv : p.getLast? = some v) : ∀ w, G.Adj v w → w ∈ p := by
  intro w hw
  by_contra hwm
  have hnd : (p ++ [w]).Nodup := by
    rw [List.nodup_append]
    refine ⟨hp.1, by simp, ?_⟩
    intro a ha b hb
    have hb' : b = w := by simpa using hb
    subst b
    intro haw
    exact hwm (haw ▸ ha)
  have hch := chain_append hp.2.1 (List.isChain_singleton w) hv (by rfl) hw
  have hh := hp.2.2 (p ++ [w]) hnd hch
  simp only [List.length_append, List.length_singleton] at hh
  omega
lemma terminal_end_closed {stem C : List V} {b z : V}
    (ht : TerminalCycle G stem C) (hl : LongestChain G (stem ++ C))
    (hb : C.head? = some b)
    (hm : ∀ s c, TerminalCycle G s c →
      (s ++ c).length = (stem ++ C).length → c.length ≤ C.length)
    (hz : HamiltonEnds G C b z) :
    ∀ w, G.Adj z w → w ∈ C := by
  obtain ⟨p, hp, hpch, hpb, hpz⟩ := hz
  have hpn : p ≠ [] := by intro h; simp [h] at hpz
  have hperm : (stem ++ p).Perm (stem ++ C) := List.Perm.append_left stem hp
  have hnd : (stem ++ p).Nodup := hperm.nodup_iff.mpr ht.nodup
  have hch : (stem ++ p).IsChain G.Adj := by
    apply (List.isChain_append.mp ht.chain).1.append hpch
    intro a ha v hv
    have hv' : v = b := by rw [hpb] at hv; simpa using hv.symm
    subst v
    exact (List.isChain_append.mp ht.chain).2.2 a ha b hb
  have hlong : LongestChain G (stem ++ p) := by
    refine ⟨hnd, hch, ?_⟩
    intro q hq hqch
    rw [hperm.length_eq]
    exact hl.2.2 q hq hqch
  have hend : (stem ++ p).getLast? = some z := by
    simpa only [List.getLast?_append_of_ne_nil _ hpn] using hpz
  intro w hw
  have hmem := last_neighbors_mem hlong hend w hw
  rcases List.mem_append.mp hmem with hws | hwp
  · by_contra hwc
    obtain ⟨A, B, hstem⟩ := List.append_of_mem hws
    have heq : stem ++ p = A ++ ((w :: B) ++ p) := by simp [hstem]
    have hnew : TerminalCycle G A ((w :: B) ++ p) := by
      refine ⟨heq ▸ hnd, heq ▸ hch, ?_, ?_⟩
      · have hpLen := hp.length_eq
        have hc3 := ht.three_le
        simp only [List.length_append, List.length_cons]
        omega
      · intro a ha v hv
        rw [List.getLast?_append_of_ne_nil _ hpn, hpz] at ha
        have ha' : a = z := by simpa using ha.symm
        have hv' : v = w := by simpa using hv.symm
        simpa [ha', hv'] using hw
    have hlen : (A ++ ((w :: B) ++ p)).length = (stem ++ C).length := by
      rw [← heq]
      exact hperm.length_eq
    have hh := hm A ((w :: B) ++ p) hnew hlen
    simp only [List.length_append, List.length_cons, hp.length_eq] at hh
    omega
  · exact hp.mem_iff.mp hwp
lemma exists_longest_chain [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    ∃ p : List V, LongestChain G p := by
  classical
  let v : V := Classical.choice inferInstance
  let PP : ℕ → Prop := fun n => ∃ p : List V,
    p.Nodup ∧ p.IsChain G.Adj ∧ p.length = n
  have h1 : PP 1 := ⟨[v], by simp, List.isChain_singleton v, by rfl⟩
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos
  obtain ⟨p, hnd, hch, he⟩ := Nat.findGreatest_spec hn h1
  refine ⟨p, hnd, hch, ?_⟩
  intro q hq hqc
  rw [he]
  exact Nat.le_findGreatest hq.length_le_card ⟨q, hq, hqc, rfl⟩
lemma getD_last (p : List V) (hp : p ≠ []) (v : V) :
    p.getD (p.length - 1) v = p.getLast hp := by
  rw [List.getLast_eq_getElem, List.getD_eq_getElem]
lemma longest_chain_terminal [Fintype V] [DecidableEq V] [Nonempty V]
    [DecidableRel G.Adj] (hdeg : ∀ v, 2 ≤ G.degree v) :
    ∃ s c, TerminalCycle G s c ∧ LongestChain G (s ++ c) := by
  obtain ⟨p, hp⟩ := exists_longest_chain G
  have hpn : p ≠ [] := by
    intro h
    let v : V := Classical.choice inferInstance
    have hh := hp.2.2 [v] (by simp) (List.isChain_singleton v)
    simp [h] at hh
  let v := p.getLast hpn
  have hv : p.getLast? = some v := List.getLast?_eq_some_getLast hpn
  have hcard : 1 < (G.neighborFinset v).card := by
    rw [card_neighborFinset_eq_degree]
    exact hdeg v
  obtain ⟨w, hw, hwp⟩ := Finset.exists_mem_ne hcard (p.getD (p.length - 2) v)
  have haw := (mem_neighborFinset G v w).mp hw
  have hwm := last_neighbors_mem hp hv w haw
  obtain ⟨i, hi, hiw⟩ := List.getElem_of_mem hwm
  have hiD : p.getD i v = w := by rw [List.getD_eq_getElem _ _ hi]; exact hiw
  have hilast : i ≠ p.length - 1 := by
    intro he
    have hew : w = v := by rw [← hiD, he, getD_last]
    exact haw.ne hew.symm
  have hiprev : i ≠ p.length - 2 := by
    intro he
    exact hwp (by rw [← hiD, he])
  have hib : i + 3 ≤ p.length := by omega
  refine ⟨p.take i, p.drop i, ?_, ?_⟩
  · refine ⟨by simpa using hp.1, by simpa using hp.2.1, ?_, ?_⟩
    · simp only [List.length_drop]
      omega
    · intro a ha b hb
      have hdlast : (p.drop i).getLast? = some v := by
        rw [List.getLast?_drop, if_neg (by omega)]
        exact hv
      have hdhead : (p.drop i).head? = some w := by
        rw [List.head?_drop, List.getElem?_eq_getElem hi, hiw]
      rw [hdlast] at ha
      rw [hdhead] at hb
      have ha' : a = v := by simpa using ha.symm
      have hb' : b = w := by simpa using hb.symm
      simpa [ha', hb'] using haw
  · simpa using hp
lemma exists_maximal_terminal [Fintype V] [DecidableEq V] [Nonempty V]
    [DecidableRel G.Adj] (hdeg : ∀ v, 2 ≤ G.degree v) :
    ∃ s c, TerminalCycle G s c ∧ LongestChain G (s ++ c) ∧
      ∀ s' c', TerminalCycle G s' c' →
        (s' ++ c').length = (s ++ c).length → c'.length ≤ c.length := by
  classical
  let P : ℕ → Prop := fun n => ∃ s c : List V,
    TerminalCycle G s c ∧ LongestChain G (s ++ c) ∧ c.length = n
  obtain ⟨s₀, c₀, ht₀, hl₀⟩ := longest_chain_terminal hdeg
  have hb₀ : c₀.length ≤ Fintype.card V := by
    have hh := ht₀.nodup.length_le_card
    simp only [List.length_append] at hh
    omega
  have hp₀ : P c₀.length := ⟨s₀, c₀, ht₀, hl₀, rfl⟩
  obtain ⟨s, c, ht, hl, he⟩ := Nat.findGreatest_spec hb₀ hp₀
  refine ⟨s, c, ht, hl, ?_⟩
  intro s' c' ht' hlen
  have hl' : LongestChain G (s' ++ c') := by
    refine ⟨ht'.nodup, ht'.chain, ?_⟩
    intro q hq hqc
    rw [hlen]
    exact hl.2.2 q hq hqc
  have hb' : c'.length ≤ Fintype.card V := by
    have hh := ht'.nodup.length_le_card
    simp only [List.length_append] at hh
    omega
  rw [he]
  exact Nat.le_findGreatest hb' ⟨s', c', ht', hl', rfl⟩
lemma cycle_of_list {C : List V} (hnd : C.Nodup) (hch : C.IsChain G.Adj)
    (h3 : 3 ≤ C.length)
    (hclose : ∀ a ∈ C.getLast?, ∀ b ∈ C.head?, G.Adj a b) :
    ∃ v, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = C.length := by
  have hne : C ≠ [] := by intro h; simp [h] at h3
  let p := Walk.ofSupport C hne hch
  have hplen : p.length = C.length - 1 := Walk.length_ofSupport hne hch
  have hp : p.IsPath := Walk.IsPath.mk' (by
    rw [Walk.support_ofSupport]
    exact hnd)
  have hadj : G.Adj (C.getLast hne) (C.head hne) :=
    hclose _ (List.getLast?_eq_some_getLast hne) _ (List.head?_eq_some_head hne)
  refine ⟨C.getLast hne, Walk.cons hadj p, ?_, ?_⟩
  · apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    refine ⟨by simpa using hp, ?_⟩
    simp only [Walk.length_cons, hplen]
    omega
  · simp only [Walk.length_cons, hplen]
    omega
lemma high_degree_long_cycle_or_block [Fintype V] [DecidableEq V] [Nonempty V]
    [DecidableRel G.Adj] (k : ℕ) (hk : 3 ≤ k)
    (hdeg : ∀ v, k - 1 < 2 * G.degree v) :
    (∃ v, ∃ p : G.Walk v v, p.IsCycle ∧ k ≤ p.length) ∨
      ∃ (b : V) (D : List V), (b :: D).Nodup ∧ 2 ≤ D.length ∧ D.length + 1 < k ∧
        ∀ z ∈ D, ∀ w, G.Adj z w → w ∈ b :: D := by
  have hd2 : ∀ v, 2 ≤ G.degree v := by
    intro v
    have hh := hdeg v
    omega
  obtain ⟨s, C, ht, hl, hm⟩ := exists_maximal_terminal hd2
  have hnd := (List.nodup_append.mp ht.nodup).2.1
  have hch := (List.isChain_append.mp ht.chain).2.1
  by_cases hc : k ≤ C.length
  · obtain ⟨v, p, hp, he⟩ := cycle_of_list hnd hch ht.three_le ht.close
    exact Or.inl ⟨v, p, hp, by omega⟩
  right
  cases C with
  | nil => have hh := ht.three_le; simp at hh
  | cons b D =>
    have hD2 : 2 ≤ D.length := by have hh := ht.three_le; simpa using hh
    have hDn : D ≠ [] := by intro h; simp [h] at hD2
    let x := D.getLast hDn
    have hDx : D.reverse.head? = some x := by
      rw [List.head?_reverse]
      exact List.getLast?_eq_some_getLast hDn
    have hp : (D.reverse ++ [b]).Perm (b :: D) := by
      simpa using List.reverse_perm (b :: D)
    have hrev : (D.reverse ++ [b]).IsChain G.Adj := by
      simpa using chain_reverse hch
    have hclose : G.Adj b x := by
      have hlast : (b :: D).getLast? = some x := by
        simpa [List.getLast?_cons_of_ne_nil hDn] using List.getLast?_eq_some_getLast hDn
      exact (ht.close x hlast b rfl).symm
    have hrd : ∀ z ∈ D.reverse ++ [b], (D.reverse ++ [b]).length < 2 * G.degree z := by
      intro z hz
      have hd := hdeg z
      rw [hp.length_eq]
      omega
    have hclosed : ∀ z, HamiltonEnds G (D.reverse ++ [b]) b z →
        ∀ w, G.Adj z w → w ∈ D.reverse ++ [b] := by
      intro z hz w hw
      obtain ⟨p, hpp, hpc, hph, hpl⟩ := hz
      have hz' : HamiltonEnds G (b :: D) b z := ⟨p, hpp.trans hp, hpc, hph, hpl⟩
      exact hp.mem_iff.mpr (terminal_end_closed ht hl rfl hm hz' w hw)
    have hall := all_cycle_ends hDx (hp.nodup_iff.mpr hnd) hrev hclose hrd hclosed
    refine ⟨b, D, hnd, hD2, by simpa only [List.length_cons] using Nat.lt_of_not_ge hc, ?_⟩
    intro z hz w hw
    exact hp.mem_iff.mp (hclosed z (hall z (List.mem_reverse.mpr hz)) w hw)
lemma edge_bound_of_attached_set [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (S : Finset V) (b : V)
    (hclosed : ∀ z ∈ S, ∀ w, G.Adj z w → w ∈ insert b S) :
    G.edgeFinset.card ≤ (G.induce (↑(Sᶜ) : Set V)).edgeFinset.card +
      (insert b S).card.choose 2 := by
  let T := Sᶜ
  let C := insert b S
  have hcover : G.edgeFinset ⊆
      (G.edgeFinset.filter fun e => e.toFinset ⊆ T) ∪
      (G.edgeFinset.filter fun e => e.toFinset ⊆ C) := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have ha : G.Adj u v := by simpa using he
      by_cases hu : u ∈ S
      · apply Finset.mem_union_right
        apply Finset.mem_filter.mpr
        refine ⟨he, ?_⟩
        simp only [Sym2.toFinset_mk_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨Finset.mem_insert_of_mem hu, hclosed u hu v ha⟩
      · by_cases hv : v ∈ S
        · apply Finset.mem_union_right
          apply Finset.mem_filter.mpr
          refine ⟨he, ?_⟩
          simp only [Sym2.toFinset_mk_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff]
          exact ⟨hclosed v hv u ha.symm, Finset.mem_insert_of_mem hv⟩
        · apply Finset.mem_union_left
          apply Finset.mem_filter.mpr
          refine ⟨he, ?_⟩
          simp [T, Sym2.toFinset_mk_eq, Finset.insert_subset_iff, hu, hv]
  have hcount := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  rw [G.card_filter_edgeFinset_toFinset_subset T,
    G.card_filter_edgeFinset_toFinset_subset C] at hcount
  have hcomplete : (G.induce (C : Set V)).edgeFinset.card ≤ C.card.choose 2 := by
    simpa using (G.induce (C : Set V)).card_edgeFinset_le_card_choose_two
  have hh := hcount.trans (Nat.add_le_add_left hcomplete _)
  exact hh
lemma two_mul_choose_two_le (n : ℕ) : 2 * n.choose 2 ≤ n * (n - 1) := by
  rw [Nat.choose_two_right, Nat.mul_comm]
  exact Nat.div_mul_le_self _ _
lemma card_ge_of_edge_density_strict [Fintype V] [Nonempty V] [DecidableRel G.Adj]
    (k : ℕ) (hd : (k - 1) * (Fintype.card V - 1) < 2 * G.edgeFinset.card) :
    k ≤ Fintype.card V := by
  classical
  have he := G.card_edgeFinset_le_card_choose_two
  have hc := two_mul_choose_two_le (Fintype.card V)
  have h2 : 2 * G.edgeFinset.card ≤ Fintype.card V * (Fintype.card V - 1) := by omega
  have hlt : (k - 1) * (Fintype.card V - 1) < Fintype.card V * (Fintype.card V - 1) :=
    lt_of_lt_of_le hd h2
  have hk : k - 1 < Fintype.card V := lt_of_mul_lt_mul_right hlt (Nat.zero_le _)
  have hn : 0 < Fintype.card V - 1 := by
    rcases Nat.eq_zero_or_pos (Fintype.card V - 1) with h | h
    · rw [h] at hlt
      simp at hlt
    · exact h
  omega
lemma dense_cycle_induction_strict (k : ℕ) (hk : 3 ≤ k) (n : ℕ) :
    ∀ (V : Type u) [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → (k - 1) * (Fintype.card V - 1) < 2 * G.edgeFinset.card →
      ∃ v, ∃ p : G.Walk v v, p.IsCycle ∧ k ≤ p.length := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ G _ hn hd
    have hkn := card_ge_of_edge_density_strict k hd
    by_cases hlow : ∃ v, 2 * G.degree v ≤ k - 1
    · obtain ⟨v, hv⟩ := hlow
      let W := ({v} : Set V)ᶜ
      let F := G.induce W
      have hn3 : 3 ≤ Fintype.card V := hk.trans hkn
      obtain ⟨w, _, hw⟩ := (Finset.univ : Finset V).exists_mem_ne
        (by simpa using (show 1 < Fintype.card V by omega)) v
      let : Nonempty W := ⟨⟨w, by simpa [W] using hw⟩⟩
      have hcard : Fintype.card W + 1 = Fintype.card V := by
        change Fintype.card ↥(({v} : Set V)ᶜ) + 1 = Fintype.card V
        have hs : Fintype.card ({v} : Set V) = 1 := Fintype.card_unique
        rw [Fintype.card_compl_set, hs]
        omega
      have hsmall : Fintype.card W < n := by omega
      have hcount : F.edgeFinset.card + G.degree v = G.edgeFinset.card := by
        change (G.induce ({v} : Set V)ᶜ).edgeFinset.card + G.degree v = _
        rw [card_edgeFinset_induce_compl_singleton, card_edgeFinset_deleteIncidenceSet,
          Nat.sub_add_cancel (G.degree_le_card_edgeFinset v)]
      have hdf : (k - 1) * (Fintype.card W - 1) < 2 * F.edgeFinset.card := by
        obtain ⟨m, hm⟩ : ∃ m, Fintype.card W = m + 1 := ⟨Fintype.card W - 1, by omega⟩
        have hV : Fintype.card V - 1 = m + 1 := by omega
        rw [hV, Nat.mul_succ] at hd
        rw [hm, Nat.add_sub_cancel]
        omega
      obtain ⟨x, p, hp, hlen⟩ := ih (Fintype.card W) hsmall W F rfl hdf
      let f : F →g G := ⟨Subtype.val, fun ha => ha⟩
      refine ⟨x.val, p.map f, ?_, ?_⟩
      · exact (Walk.isCycle_map_iff_of_injective Subtype.val_injective).mpr hp
      · simpa only [Walk.length_map] using hlen
    · have hmin : ∀ v, k - 1 < 2 * G.degree v := by
        intro v
        exact Nat.lt_of_not_ge (fun hv => hlow ⟨v, hv⟩)
      rcases high_degree_long_cycle_or_block k hk hmin with
        hcycle | ⟨b, D, hnd, hD2, hDk, hclosed⟩
      · exact hcycle
      let S := D.toFinset
      have hb : b ∉ S := by simpa [S] using (List.nodup_cons.mp hnd).1
      have hScard : S.card = D.length :=
        List.toFinset_card_of_nodup (List.nodup_cons.mp hnd).2
      have hS2 : 2 ≤ S.card := by omega
      have hSk : S.card + 1 ≤ k - 1 := by omega
      let W := (↑(Sᶜ) : Set V)
      let F := G.induce W
      let : Nonempty W := ⟨⟨b, by simpa [W] using hb⟩⟩
      have hcard : Fintype.card W + S.card = Fintype.card V := by
        have hs : Fintype.card W = (Sᶜ).card := Fintype.card_coe (Sᶜ)
        rw [hs]
        exact Finset.card_compl_add_card S
      have hW1 : 1 ≤ Fintype.card W := Fintype.card_pos
      have hsmall : Fintype.card W < n := by omega
      have hbound : G.edgeFinset.card ≤ F.edgeFinset.card + (S.card + 1).choose 2 := by
        have hh := edge_bound_of_attached_set (G := G) S b (by
          intro z hz w hw
          have hzD : z ∈ D := by simpa [S] using hz
          simpa [S] using hclosed z hzD w hw)
        simpa only [Finset.card_insert_of_notMem hb] using hh
      have hchoose : 2 * (S.card + 1).choose 2 ≤ (S.card + 1) * S.card := by
        simpa using two_mul_choose_two_le (S.card + 1)
      have hprod := Nat.mul_le_mul_right S.card hSk
      have hdf : (k - 1) * (Fintype.card W - 1) < 2 * F.edgeFinset.card := by
        have hV : Fintype.card V - 1 = (Fintype.card W - 1) + S.card := by omega
        rw [hV, Nat.mul_add] at hd
        omega
      obtain ⟨x, p, hp, hlen⟩ := ih (Fintype.card W) hsmall W F rfl hdf
      let f : F →g G := ⟨Subtype.val, fun ha => ha⟩
      refine ⟨x.val, p.map f, ?_, ?_⟩
      · exact (Walk.isCycle_map_iff_of_injective Subtype.val_injective).mpr hp
      · simpa only [Walk.length_map] using hlen
theorem long_cycle_strict (V : Type u) [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (hk : 3 ≤ k)
    (hd : (k - 1) * (Fintype.card V - 1) < 2 * G.edgeFinset.card) :
    ∃ v, ∃ p : G.Walk v v, p.IsCycle ∧ k ≤ p.length :=
  dense_cycle_induction_strict k hk (Fintype.card V) V G rfl hd
section OnSets
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem cycOn_of_walk (S : Finset V) {v : V} (p : G.Walk v v) (hp : p.IsCycle)
    (hS : ∀ w ∈ p.support, w ∈ S) : CycOn G S p.length := by
  have h3 := hp.three_le_length
  refine ⟨fun i => p.getVert i, h3, fun i _ => hS _ (p.getVert_mem_support i), ?_, ?_, ?_⟩
  · intro i hi j hj hij
    exact hp.getVert_injOn' (show i ≤ p.length - 1 by omega) (show j ≤ p.length - 1 by omega) hij
  · intro i hi
    exact p.adj_getVert_succ (by omega)
  · have h := p.adj_getVert_succ (i := p.length - 1) (by omega)
    rw [Nat.sub_add_cancel (by omega), Walk.getVert_length] at h
    show G.Adj (p.getVert (p.length - 1)) (p.getVert 0)
    rwa [Walk.getVert_zero]
theorem two_mul_card_edgeFinset_induce (S : Finset V) :
    2 * (G.induce (S : Set V)).edgeFinset.card = E2 G S := by
  rw [← sum_degrees_eq_twice_card_edges]
  unfold E2
  rw [← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [← card_neighborFinset_eq_degree, dS_eq_sum, ← Finset.sum_coe_sort S,
    neighborFinset_eq_filter, Finset.card_filter]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  simp
theorem long_cycle_on (S : Finset V) (k : ℕ) (hk : 3 ≤ k)
    (hd : (k - 1) * (S.card - 1) < E2 G S) :
    ∃ m, k ≤ m ∧ CycOn G S m := by
  have hne : S.Nonempty := by
    rcases S.eq_empty_or_nonempty with h | h
    · subst h
      simp [E2] at hd
    · exact h
  obtain ⟨s0, hs0⟩ := hne
  have : Nonempty (S : Set V) := ⟨⟨s0, hs0⟩⟩
  have hcard : Fintype.card (S : Set V) = S.card := by simp
  have hd' : (k - 1) * (Fintype.card (S : Set V) - 1) <
      2 * (G.induce (S : Set V)).edgeFinset.card := by
    rw [hcard, two_mul_card_edgeFinset_induce]
    exact hd
  obtain ⟨x, p, hp, hlen⟩ := long_cycle_strict _ (G.induce (S : Set V)) k hk hd'
  let f : G.induce (S : Set V) →g G := (Embedding.induce (S : Set V)).toHom
  have hf : Function.Injective f := Subtype.val_injective
  refine ⟨(p.map f).length, by simpa only [Walk.length_map] using hlen, ?_⟩
  refine cycOn_of_walk S (p.map f) ((Walk.isCycle_map_iff_of_injective hf).mpr hp) ?_
  intro w hw
  rw [Walk.support_map, List.mem_map] at hw
  obtain ⟨y, _, rfl⟩ := hw
  exact y.2
end OnSets
end EG
end Erdos556N7
end
section
namespace Erdos556N7
namespace CaseA
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
def sh (l i r : ℕ) : ℕ := if i + r < l then i + r else i + r - l
theorem sh_lt {l i r : ℕ} (hi : i < l) (hr : r < l) : sh l i r < l := by
  unfold sh; split_ifs <;> omega
theorem sh_inj {l i r r' : ℕ} (hr : r < l) (hr' : r' < l) (h : sh l i r = sh l i r') : r = r' := by
  unfold sh at h; split_ifs at h <;> omega
theorem cadj {m : ℕ} {f : ℕ → V}
    (hadj : ∀ i, i + 1 < m → G.Adj (f i) (f (i + 1))) (hcl : G.Adj (f (m - 1)) (f 0))
    {p : ℕ} (hp : p < m) : G.Adj (f p) (f (if p + 1 < m then p + 1 else 0)) := by
  split_ifs with h
  · exact hadj p h
  · have : p = m - 1 := by omega
    subst this; exact hcl
theorem sh_succ {l i r : ℕ} (hi : i < l) (hr : r + 1 < l) :
    sh l i (r + 1) = (if sh l i r + 1 < l then sh l i r + 1 else 0) := by
  unfold sh; split_ifs <;> omega
theorem arc_chord {S : Finset V} {m : ℕ} {f : ℕ → V} (hS : ∀ i < m, f i ∈ S)
    (hinj : ∀ i < m, ∀ j < m, f i = f j → i = j)
    (hadj : ∀ i, i + 1 < m → G.Adj (f i) (f (i + 1))) (hcl : G.Adj (f (m - 1)) (f 0))
    {i t : ℕ} (hi : i < m) (ht2 : 2 ≤ t) (htm : t < m) (h : G.Adj (f i) (f (sh m i t))) :
    CycOn G S (t + 1) := by
  refine ⟨fun r => f (sh m i r), by omega, fun r hr => hS _ (sh_lt hi (by omega)), ?_, ?_, ?_⟩
  · intro r hr r' hr' e
    exact sh_inj (l := m) (i := i) (by omega) (by omega)
      (hinj _ (sh_lt hi (by omega)) _ (sh_lt hi (by omega)) e)
  · intro r hr
    show G.Adj (f (sh m i r)) (f (sh m i (r + 1)))
    rw [sh_succ hi (by omega)]
    exact cadj hadj hcl (sh_lt hi (by omega))
  · show G.Adj (f (sh m i (t + 1 - 1))) (f (sh m i 0))
    have e0 : sh m i 0 = i := by unfold sh; split_ifs <;> omega
    rw [e0, show t + 1 - 1 = t by omega]
    exact h.symm
theorem arc_out {S : Finset V} {m : ℕ} {f : ℕ → V} (hS : ∀ i < m, f i ∈ S)
    (hinj : ∀ i < m, ∀ j < m, f i = f j → i = j)
    (hadj : ∀ i, i + 1 < m → G.Adj (f i) (f (i + 1))) (hcl : G.Adj (f (m - 1)) (f 0))
    {x : V} (hxS : x ∈ S) (hx : ∀ j < m, x ≠ f j)
    {i t : ℕ} (hi : i < m) (ht1 : 1 ≤ t) (htm : t < m)
    (h1 : G.Adj x (f i)) (h2 : G.Adj x (f (sh m i t))) : CycOn G S (t + 2) := by
  refine ⟨fun r => if r ≤ t then f (sh m i r) else x, by omega, ?_, ?_, ?_, ?_⟩
  · intro r hr
    dsimp only
    split_ifs
    · exact hS _ (sh_lt hi (by omega))
    · exact hxS
  · intro r hr r' hr' e
    dsimp only at e
    split_ifs at e with h1 h2 h2
    · exact sh_inj (l := m) (i := i) (by omega) (by omega)
        (hinj _ (sh_lt hi (by omega)) _ (sh_lt hi (by omega)) e)
    · exact absurd e.symm (hx _ (sh_lt hi (by omega)))
    · exact absurd e (hx _ (sh_lt hi (by omega)))
    · omega
  · intro r hr
    by_cases hrt : r + 1 ≤ t
    · simp only [show r ≤ t by omega, hrt, if_true]
      rw [sh_succ hi (by omega)]
      exact cadj hadj hcl (sh_lt hi (by omega))
    · have : r = t := by omega
      subst this
      simp only [le_refl, if_true, hrt, if_false]
      exact h2.symm
  · simp only [show ¬ (t + 2 - 1 ≤ t) by omega, if_false, Nat.zero_le, if_true]
    have e0 : sh m i 0 = i := by unfold sh; split_ifs <;> omega
    rw [e0]
    exact h1
theorem sh_back {l i j : ℕ} (hi : i < l) (hj : j < l) (hij : i ≠ j) :
    ∃ t, 1 ≤ t ∧ t < l ∧ sh l i t = j ∧ sh l j (l - t) = i := by
  by_cases h : i < j
  · exact ⟨j - i, by omega, by omega, by unfold sh; split_ifs <;> omega,
      by unfold sh; split_ifs <;> omega⟩
  · exact ⟨j + l - i, by omega, by omega, by unfold sh; split_ifs <;> omega,
      by unfold sh; split_ifs <;> omega⟩
theorem sum_cross (A B : Finset V) : ∑ a ∈ A, dS G B a = ∑ b ∈ B, dS G A b := by
  simp only [dS_eq_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun a _ => ?_))
  by_cases h : G.Adj a b
  · simp [h, h.symm]
  · have h' : ¬ G.Adj b a := fun e => h e.symm
    simp [h, h']
section Main
variable (hfree : ¬ cycleGraph 7 ⊑ G)
include hfree
theorem caseA (S : Finset V) (hS13 : S.card = 13) (h8 : ¬ CycOn G S 8)
    (hlong : ∃ m, 9 ≤ m ∧ CycOn G S m) : E2 G S ≤ 72 := by
  classical
  let P : ℕ → Prop := fun m => 9 ≤ m ∧ CycOn G S m
  have hP : ∃ m, P m := hlong
  set l := Nat.find hP with hl
  obtain ⟨hl9, f, -, hS, hinj, hadj, hcl⟩ := Nat.find_spec hP
  have hnone : ∀ m, 7 ≤ m → m < l → ¬ CycOn G S m := by
    intro m hm7 hml hc
    rcases Nat.lt_or_ge m 9 with h | h
    · interval_cases m
      · exact no_cyc7 hfree S hc
      · exact h8 hc
    · exact Nat.find_min hP hml ⟨h, hc⟩
  set C := (Finset.range l).image f with hC
  have hfinj : Set.InjOn f (Finset.range l : Set ℕ) := fun a ha b hb e =>
    hinj a (Finset.mem_range.mp ha) b (Finset.mem_range.mp hb) e
  have hCcard : C.card = l := by
    rw [Finset.card_image_of_injOn hfinj, Finset.card_range]
  have hCS : C ⊆ S := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    exact hS i (Finset.mem_range.mp hi)
  have hl13 : l ≤ 13 := by have := Finset.card_le_card hCS; omega
  set O := S \ C with hO
  have hOcard : O.card = 13 - l := by rw [Finset.card_sdiff_of_subset hCS, hS13, hCcard]
  have hdisj : Disjoint C O := Finset.disjoint_sdiff
  have hSsplit : S = C ∪ O := (Finset.union_sdiff_of_subset hCS).symm
  have hCdeg : ∀ v ∈ C, dS G C v ≤ 4 := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    have hi' := Finset.mem_range.mp hi
    have hsub : (C.filter (G.Adj (f i))) ⊆
        ({1, l - 1, 4, 5} : Finset ℕ).image (fun t => f (sh l i t)) := by
      intro w hw
      obtain ⟨hwC, hadjw⟩ := Finset.mem_filter.mp hw
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hwC
      have hj' := Finset.mem_range.mp hj
      have hij : i ≠ j := fun e => G.irrefl (e ▸ hadjw)
      obtain ⟨t, ht1, htl, e1, e2⟩ := sh_back hi' hj' hij
      refine Finset.mem_image.mpr ⟨t, ?_, by rw [e1]⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hne
      have ht2 : 2 ≤ t := by omega
      have htl2 : t ≤ l - 2 := by omega
      have c1 : CycOn G S (t + 1) := arc_chord hS hinj hadj hcl hi' ht2 htl (by rw [e1]; exact hadjw)
      have c2 : CycOn G S (l - t + 1) :=
        arc_chord hS hinj hadj hcl hj' (by omega) (by omega) (by rw [e2]; exact hadjw.symm)
      by_cases h6 : t + 1 ≤ 6
      · by_cases h6' : l - t + 1 ≤ 6
        · omega
        · exact hnone (l - t + 1) (by omega) (by omega) c2
      · exact hnone (t + 1) (by omega) (by omega) c1
    unfold dS
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (Finset.card_le_four))
  have hOdeg : ∀ x ∈ O, dS G C x ≤ 3 := by
    intro x hx
    obtain ⟨hxS, hxC⟩ := Finset.mem_sdiff.mp hx
    have hxf : ∀ j < l, x ≠ f j := fun j hj e =>
      hxC (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, e.symm⟩)
    set N := (Finset.range l).filter (fun j => G.Adj x (f j)) with hN
    have hNC : C.filter (G.Adj x) = N.image f := by
      rw [hC, Finset.filter_image]
    have hpair : ∀ a ∈ N, ∀ b ∈ N, a ≠ b → (a ≤ b + 2 ∧ b ≤ a + 2) ∨ a + l ≤ b + 2 ∨
        b + l ≤ a + 2 := by
      intro a ha b hb hab
      obtain ⟨ha', hxa⟩ := Finset.mem_filter.mp ha
      obtain ⟨hb', hxb⟩ := Finset.mem_filter.mp hb
      have ha'' := Finset.mem_range.mp ha'
      have hb'' := Finset.mem_range.mp hb'
      obtain ⟨t, ht1, htl, e1, e2⟩ := sh_back ha'' hb'' hab
      have c1 : CycOn G S (t + 2) := arc_out hS hinj hadj hcl hxS hxf ha'' ht1 htl hxa (by rw [e1]; exact hxb)
      have c2 : CycOn G S (l - t + 2) :=
        arc_out hS hinj hadj hcl hxS hxf hb'' (by omega) (by omega) hxb (by rw [e2]; exact hxa)
      have k1 : ¬ (7 ≤ t + 2 ∧ t + 2 < l) := fun h => hnone _ h.1 h.2 c1
      have k2 : ¬ (7 ≤ l - t + 2 ∧ l - t + 2 < l) := fun h => hnone _ h.1 h.2 c2
      unfold sh at e1
      split_ifs at e1 <;> omega
    rw [show dS G C x = (C.filter (G.Adj x)).card from rfl, hNC]
    refine Finset.card_image_le.trans ?_
    by_contra hN4
    rw [not_le] at hN4
    obtain ⟨a, ha⟩ : N.Nonempty := Finset.card_pos.mp (by omega)
    have h3 : 2 < (N.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
    obtain ⟨b, c, d, hb, hc, hd, hbc, hbd, hcd⟩ := Finset.two_lt_card_iff.mp h3
    have hba := Finset.ne_of_mem_erase hb
    have hca := Finset.ne_of_mem_erase hc
    have hda := Finset.ne_of_mem_erase hd
    have hb' := Finset.mem_of_mem_erase hb
    have hc' := Finset.mem_of_mem_erase hc
    have hd' := Finset.mem_of_mem_erase hd
    have p1 := hpair a ha b hb' (Ne.symm hba)
    have p2 := hpair a ha c hc' (Ne.symm hca)
    have p3 := hpair a ha d hd' (Ne.symm hda)
    have p4 := hpair b hb' c hc' hbc
    have p5 := hpair b hb' d hd' hbd
    have p6 := hpair c hc' d hd' hcd
    have la := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    have lb := Finset.mem_range.mp (Finset.mem_filter.mp hb').1
    have lc := Finset.mem_range.mp (Finset.mem_filter.mp hc').1
    have ld := Finset.mem_range.mp (Finset.mem_filter.mp hd').1
    omega
  have hOin : ∀ x ∈ O, dS G O x ≤ 12 - l := by
    intro x hx
    rw [← dS_erase_self]
    calc dS G (O.erase x) x ≤ (O.erase x).card := dS_le_card _ _
      _ = 12 - l := by rw [Finset.card_erase_of_mem hx, hOcard]; omega
  have hE : E2 G S = ∑ v ∈ C, dS G C v + 2 * ∑ x ∈ O, dS G C x + ∑ x ∈ O, dS G O x := by
    unfold E2
    rw [hSsplit, Finset.sum_union hdisj]
    have e1 : ∀ v, dS G (C ∪ O) v = dS G C v + dS G O v := fun v => dS_union hdisj v
    simp only [e1, Finset.sum_add_distrib]
    rw [sum_cross C O]
    ring
  have b1 : ∑ v ∈ C, dS G C v ≤ 4 * l := by
    calc ∑ v ∈ C, dS G C v ≤ ∑ v ∈ C, 4 := Finset.sum_le_sum hCdeg
      _ = 4 * l := by rw [Finset.sum_const, hCcard, smul_eq_mul, mul_comm]
  have b2 : ∑ x ∈ O, dS G C x ≤ 3 * (13 - l) := by
    calc ∑ x ∈ O, dS G C x ≤ ∑ x ∈ O, 3 := Finset.sum_le_sum hOdeg
      _ = 3 * (13 - l) := by rw [Finset.sum_const, hOcard, smul_eq_mul, mul_comm]
  have b3 : ∑ x ∈ O, dS G O x ≤ (13 - l) * (12 - l) := by
    calc ∑ x ∈ O, dS G O x ≤ ∑ x ∈ O, (12 - l) := Finset.sum_le_sum hOin
      _ = (13 - l) * (12 - l) := by rw [Finset.sum_const, hOcard, smul_eq_mul]
  rw [hE]
  interval_cases l <;> omega
end Main
end CaseA
end Erdos556N7
end
section
namespace Erdos556N7
namespace CorB
open SimpleGraph Z8
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem anchor_of_cyc8 {S : Finset V} (h : CycOn G S 8) :
    ∃ Z : Fin 8 → V, Anchor G Z ∧ Finset.univ.image Z ⊆ S := by
  obtain ⟨f, _, hS, hinj, hadj, hcl⟩ := h
  refine ⟨fun i => f i.val, ⟨fun i j e => Fin.ext (hinj _ i.isLt _ j.isLt e), fun i => ?_⟩, ?_⟩
  · fin_cases i
    · exact hadj 0 (by norm_num)
    · exact hadj 1 (by norm_num)
    · exact hadj 2 (by norm_num)
    · exact hadj 3 (by norm_num)
    · exact hadj 4 (by norm_num)
    · exact hadj 5 (by norm_num)
    · exact hadj 6 (by norm_num)
    · exact hcl
  · intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact hS i.val i.isLt
theorem corB13_on (hfree : ¬ cycleGraph 7 ⊑ G) (S : Finset V) (hS : S.card = 13)
    (he : 76 ≤ E2 G S) : Bip G S := by
  by_contra hnb
  obtain ⟨m, hm, hc⟩ := EG.long_cycle_on (G := G) S 7 (by norm_num) (by rw [hS]; omega)
  by_cases h8 : CycOn G S 8
  · obtain ⟨Z, hA, hZS⟩ := anchor_of_cyc8 h8
    have := Pz.pz hA hfree 13 S hS (by norm_num) (by norm_num) hZS hnb
    omega
  · have hm9 : 9 ≤ m := by
      rcases Nat.lt_or_ge m 9 with h | h
      · interval_cases m
        · exact absurd hc (no_cyc7 hfree S)
        · exact absurd hc h8
      · exact h
    have := CaseA.caseA hfree S hS h8 ⟨m, hm9, hc⟩
    omega
theorem exists_low (S : Finset V) (hS : S.Nonempty) :
    ∃ x ∈ S, S.card * dS G S x ≤ E2 G S := by
  obtain ⟨x, hx, hmin⟩ := S.exists_min_image (dS G S) hS
  refine ⟨x, hx, ?_⟩
  unfold E2
  calc S.card * dS G S x = ∑ _v ∈ S, dS G S x := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ v ∈ S, dS G S v := Finset.sum_le_sum (fun v hv => hmin v hv)
theorem corB14_on (hfree : ¬ cycleGraph 7 ⊑ G) (S : Finset V) (hS : S.card = 14)
    (he : 90 ≤ E2 G S) : Bip G S := by
  by_contra hnb
  obtain ⟨x, hx, hlow⟩ := exists_low (G := G) S (Finset.card_pos.mp (by omega))
  have hE := E2_erase (G := G) hx
  have hS' : (S.erase x).card = 13 := by rw [Finset.card_erase_of_mem hx, hS]
  rw [hS] at hlow
  obtain ⟨c, hc⟩ := corB13_on hfree (S.erase x) hS' (by omega)
  obtain ⟨u, w, hu, hw, hxu, hxw, hcu, hcw⟩ := BPV.ext_bip hx c hc hnb
  exact BPV.bpv hfree (S.erase x) c hc (by omega) (by omega) (by rw [hS']; omega) x
    (Finset.notMem_erase x S) u w hu hw hcu hcw hxu hxw
theorem colorable_of_bip (h : Bip G Finset.univ) : G.Colorable 2 := by
  obtain ⟨c, hc⟩ := h
  refine ⟨Coloring.mk (fun v => if c v then (0 : Fin 2) else 1) ?_⟩
  intro v w hvw
  have := hc v (Finset.mem_univ _) w (Finset.mem_univ _) hvw
  cases hv : c v <;> cases hw : c w <;> simp_all
theorem corB13 (G : SimpleGraph (Fin 13)) [DecidableRel G.Adj] (h : ¬ cycleGraph 7 ⊑ G)
    (he : 38 ≤ G.edgeFinset.card) : G.Colorable 2 :=
  colorable_of_bip (corB13_on h Finset.univ (by simp) (by rw [E2_univ]; omega))
theorem corB14 (G : SimpleGraph (Fin 14)) [DecidableRel G.Adj] (h : ¬ cycleGraph 7 ⊑ G)
    (he : 45 ≤ G.edgeFinset.card) : G.Colorable 2 :=
  colorable_of_bip (corB14_on h Finset.univ (by simp) (by rw [E2_univ]; omega))
end CorB
end Erdos556N7
end
section
namespace Erdos556N7
namespace Ram
open SimpleGraph
def code (p : Fin 7 × Fin 7) : ℕ := 7 * p.1.val + p.2.val
def C21 : List ℕ := [1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 17, 18, 19, 20, 25, 26, 27, 33, 34, 41]
def CL : List ((Fin 7 → Fin 7) × List ℕ) :=
  [(![0, 1, 4, 2, 5, 3, 6], [1, 6, 11, 18, 19, 26, 27]),
   (![0, 2, 1, 6, 5, 4, 3], [2, 3, 9, 13, 25, 33, 41]),
   (![0, 4, 6, 1, 3, 2, 5], [4, 5, 10, 13, 17, 19, 34]),
   (![0, 5, 1, 4, 3, 2, 6], [5, 6, 11, 12, 17, 20, 25]),
   (![0, 2, 6, 3, 1, 5, 4], [2, 4, 10, 12, 20, 27, 33]),
   (![0, 3, 5, 1, 2, 6, 4], [3, 4, 9, 12, 20, 26, 34]),
   (![0, 1, 2, 3, 6, 4, 5], [1, 5, 9, 17, 27, 33, 34]),
   (![0, 1, 5, 6, 2, 4, 3], [1, 3, 12, 18, 20, 25, 41]),
   (![0, 2, 4, 1, 3, 5, 6], [2, 6, 10, 11, 18, 26, 41])]
def srt (a b : Fin 7) : Fin 7 × Fin 7 := if a < b then (a, b) else (b, a)
def memb (x : ℕ) (l : List ℕ) : Bool := l.any (fun y => Nat.beq x y)
def ck : Bool := C21.all (fun x1 => C21.all (fun x2 => C21.all (fun x3 =>
  CL.any (fun pr => !(memb x1 pr.2) && !(memb x2 pr.2) && !(memb x3 pr.2)))))
theorem ck_eq : ck = true := by decide +kernel
theorem CL_ok : ∀ pr ∈ CL, Function.Injective pr.1 ∧
    ∀ k : Fin 7, memb (code (srt (pr.1 k) (pr.1 (k + 1)))) pr.2 = true := by decide +kernel
theorem codeC : ∀ p : Fin 7 × Fin 7, p.1 < p.2 → code p ∈ C21 := by decide +kernel
theorem hne7 : ∀ i : Fin 7, i ≠ i + 1 := by decide
theorem ck_spec : ∀ x1 ∈ C21, ∀ x2 ∈ C21, ∀ x3 ∈ C21, ∃ pr ∈ CL,
    memb x1 pr.2 = false ∧ memb x2 pr.2 = false ∧ memb x3 pr.2 = false := by
  have h := ck_eq
  simp only [ck, List.all_eq_true, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  intro x1 h1 x2 h2 x3 h3
  obtain ⟨pr, hpr, ⟨a, b⟩, c⟩ := h x1 h1 x2 h2 x3 h3
  exact ⟨pr, hpr, a, b, c⟩
theorem k7 (r : Fin 7 → Fin 7 → Prop) [DecidableRel r] (hsym : ∀ i j, r i j → r j i)
    (hcnt : ∑ i : Fin 7, ∑ j : Fin 7, (if r i j then 1 else 0) ≤ 6) :
    ∃ σ : Fin 7 → Fin 7, Function.Injective σ ∧ ∀ k, ¬ r (σ k) (σ (k + 1)) := by
  set Bd := Finset.univ.filter (fun p : Fin 7 × Fin 7 => p.1 < p.2 ∧ r p.1 p.2) with hBd
  set F := Finset.univ.filter (fun p : Fin 7 × Fin 7 => r p.1 p.2) with hFd
  have hF : F.card = ∑ i : Fin 7, ∑ j : Fin 7, (if r i j then 1 else 0) := by
    rw [hFd, Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
  have hsw : Bd.map (Equiv.prodComm (Fin 7) (Fin 7)).toEmbedding ⊆ F := by
    intro p hp
    rw [Finset.mem_map] at hp
    obtain ⟨a, ha, rfl⟩ := hp
    rw [hBd, Finset.mem_filter] at ha
    rw [hFd, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    simpa using hsym _ _ ha.2.2
  have hsub : Bd ⊆ F := by
    intro p hp
    rw [hBd, Finset.mem_filter] at hp
    rw [hFd, Finset.mem_filter]
    exact ⟨hp.1, hp.2.2⟩
  have hdisj : Disjoint Bd (Bd.map (Equiv.prodComm (Fin 7) (Fin 7)).toEmbedding) := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    rw [Finset.mem_map] at hp'
    obtain ⟨a, ha, rfl⟩ := hp'
    rw [hBd, Finset.mem_filter] at ha hp
    simp only [Equiv.coe_toEmbedding, Equiv.prodComm_apply, Prod.fst_swap,
      Prod.snd_swap] at hp
    exact lt_asymm ha.2.1 hp.2.1
  have h2 : 2 * Bd.card ≤ F.card := by
    have := Finset.card_le_card (Finset.union_subset hsub hsw)
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map] at this
    omega
  have hB3 : Bd.card ≤ 3 := by omega
  have hBdC : ∀ p ∈ Bd, code p ∈ C21 := fun p hp => codeC p (Finset.mem_filter.mp hp).2.1
  have hex : ∃ a b c : Fin 7 × Fin 7, code a ∈ C21 ∧ code b ∈ C21 ∧ code c ∈ C21 ∧
      ∀ p ∈ Bd, p = a ∨ p = b ∨ p = c := by
    rcases (by omega : Bd.card = 0 ∨ Bd.card = 1 ∨ Bd.card = 2 ∨ Bd.card = 3) with h | h | h | h
    · rw [Finset.card_eq_zero] at h
      refine ⟨(0, 1), (0, 1), (0, 1), by decide, by decide, by decide, fun p hp => ?_⟩
      rw [h] at hp
      exact absurd hp (Finset.notMem_empty p)
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h
      have haB : a ∈ Bd := by rw [ha]; exact Finset.mem_singleton_self a
      refine ⟨a, a, a, hBdC a haB, hBdC a haB, hBdC a haB, fun p hp => ?_⟩
      rw [ha, Finset.mem_singleton] at hp
      exact Or.inl hp
    · obtain ⟨a, b, _, hab⟩ := Finset.card_eq_two.mp h
      have haB : a ∈ Bd := by rw [hab]; simp
      have hbB : b ∈ Bd := by rw [hab]; simp
      refine ⟨a, b, b, hBdC a haB, hBdC b hbB, hBdC b hbB, fun p hp => ?_⟩
      rw [hab, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with hp | hp
      · exact Or.inl hp
      · exact Or.inr (Or.inl hp)
    · obtain ⟨a, b, c, _, _, _, habc⟩ := Finset.card_eq_three.mp h
      have haB : a ∈ Bd := by rw [habc]; simp
      have hbB : b ∈ Bd := by rw [habc]; simp
      have hcB : c ∈ Bd := by rw [habc]; simp
      refine ⟨a, b, c, hBdC a haB, hBdC b hbB, hBdC c hcB, fun p hp => ?_⟩
      rw [habc, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hp
      exact hp
  obtain ⟨e1, e2, e3, hc1, hc2, hc3, hcov⟩ := hex
  obtain ⟨pr, hpr, h1, h2, h3⟩ := ck_spec _ hc1 _ hc2 _ hc3
  obtain ⟨hinj, hmem⟩ := CL_ok pr hpr
  refine ⟨pr.1, hinj, fun k hk => ?_⟩
  have hne : pr.1 k ≠ pr.1 (k + 1) := fun h => hne7 k (hinj h)
  have hp : srt (pr.1 k) (pr.1 (k + 1)) ∈ Bd := by
    rw [hBd, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    unfold srt
    split_ifs with hlt
    · exact ⟨hlt, hk⟩
    · exact ⟨lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne), hsym _ _ hk⟩
  have hm := hmem k
  rcases hcov _ hp with he | he | he
  · rw [he, h1] at hm
    exact Bool.noConfusion hm
  · rw [he, h2] at hm
    exact Bool.noConfusion hm
  · rw [he, h3] at hm
    exact Bool.noConfusion hm
variable {V : Type*} [Fintype V] [DecidableEq V]
def CorB13 (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ S : Finset V, S.card = 13 → 76 ≤ E2 G S → Bip G S
theorem E2_even (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Even (E2 G S) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp [E2]⟩
  | insert a s ha ih =>
    rw [E2_erase (Finset.mem_insert_self a s), Finset.erase_insert ha]
    exact ih.add (even_two_mul _)
theorem E2_mono (G : SimpleGraph V) [DecidableRel G.Adj] {A S : Finset V} (h : A ⊆ S) :
    E2 G A ≤ E2 G S := by
  unfold E2
  exact le_trans (Finset.sum_le_sum (fun v _ => dS_mono (G := G) h v))
    (Finset.sum_le_sum_of_subset h)
theorem cover2 (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] (S : Finset V)
    (hcov : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v ∨ H.Adj u v) :
    S.card * (S.card - 1) ≤ E2 G S + E2 H S := by
  have hs : S.card * (S.card - 1) = ∑ v ∈ S, (S.card - 1) := by
    rw [Finset.sum_const, smul_eq_mul]
  rw [hs]
  unfold E2
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun v hv => ?_)
  rw [← Finset.card_erase_of_mem hv]
  unfold dS
  refine le_trans (Finset.card_le_card (fun w hw => ?_)) (Finset.card_union_le _ _)
  rw [Finset.mem_erase] at hw
  rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
  rcases hcov v hv w hw.2 (Ne.symm hw.1) with h | h
  · exact Or.inl ⟨hw.2, h⟩
  · exact Or.inr ⟨hw.2, h⟩
theorem cover3 (R B H : SimpleGraph V) [DecidableRel R.Adj] [DecidableRel B.Adj]
    [DecidableRel H.Adj] (S : Finset V)
    (hcov : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → R.Adj u v ∨ B.Adj u v ∨ H.Adj u v) :
    S.card * (S.card - 1) ≤ E2 R S + E2 B S + E2 H S := by
  have hs : S.card * (S.card - 1) = ∑ v ∈ S, (S.card - 1) := by
    rw [Finset.sum_const, smul_eq_mul]
  rw [hs]
  unfold E2
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun v hv => ?_)
  rw [← Finset.card_erase_of_mem hv]
  unfold dS
  refine le_trans (Finset.card_le_card (fun w hw => ?_))
    (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  rw [Finset.mem_erase] at hw
  rw [Finset.mem_union, Finset.mem_union, Finset.mem_filter, Finset.mem_filter,
    Finset.mem_filter]
  rcases hcov v hv w hw.2 (Ne.symm hw.1) with h | h | h
  · exact Or.inl (Or.inl ⟨hw.2, h⟩)
  · exact Or.inl (Or.inr ⟨hw.2, h⟩)
  · exact Or.inr ⟨hw.2, h⟩
theorem emb7 (T : Finset V) (h : 7 ≤ T.card) :
    ∃ f : Fin 7 → V, Function.Injective f ∧ ∀ i, f i ∈ T :=
  ⟨fun i => (T.equivFin.symm (Fin.castLE h i)).1,
    fun _ _ hij => Fin.castLE_injective h (T.equivFin.symm.injective (Subtype.ext hij)),
    fun i => (T.equivFin.symm (Fin.castLE h i)).2⟩
theorem big_class (S : Finset V) (c : V → Bool) (hS : S.card = 13) :
    ∃ T ⊆ S, 7 ≤ T.card ∧ ∀ u ∈ T, ∀ v ∈ T, c u = c v := by
  have h := Finset.card_filter_add_card_filter_not (s := S) (fun v => c v = true)
  by_cases h7 : 7 ≤ (S.filter (fun v => c v = true)).card
  · refine ⟨_, Finset.filter_subset _ _, h7, fun u hu v hv => ?_⟩
    rw [Finset.mem_filter] at hu hv
    rw [hu.2, hv.2]
  · refine ⟨S.filter (fun v => ¬ c v = true), Finset.filter_subset _ _, by omega,
      fun u hu v hv => ?_⟩
    rw [Finset.mem_filter, Bool.not_eq_true] at hu hv
    rw [hu.2, hv.2]
theorem clique7 (H : SimpleGraph V) (T : Finset V) (hT : 7 ≤ T.card)
    (hadj : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → H.Adj u v) : cycleGraph 7 ⊑ H := by
  obtain ⟨f, hf, hfT⟩ := emb7 T hT
  exact seven_cycle_of_fun f hf (fun i => hadj _ (hfT i) _ (hfT (i + 1))
    (fun h => hne7 i (hf h)))
theorem ramsey13 (G : SimpleGraph (Fin 13)) [DecidableRel G.Adj]
    (h1 : CorB13 G) (h2 : CorB13 Gᶜ) : cycleGraph 7 ⊑ G ∨ cycleGraph 7 ⊑ Gᶜ := by
  have hc13 : (Finset.univ : Finset (Fin 13)).card = 13 := by simp
  have hcov := cover2 G Gᶜ Finset.univ (fun u _ v _ huv => by
    by_cases h : G.Adj u v
    · exact Or.inl h
    · exact Or.inr ((compl_adj G u v).mpr ⟨huv, h⟩))
  rw [hc13] at hcov
  by_cases hG : 76 ≤ E2 G Finset.univ
  · right
    obtain ⟨c, hc⟩ := h1 _ hc13 hG
    obtain ⟨T, hTS, hT7, hTc⟩ := big_class Finset.univ c hc13
    exact clique7 Gᶜ T hT7 (fun u hu v hv huv => (compl_adj G u v).mpr
      ⟨huv, fun h => hc u (hTS hu) v (hTS hv) h (hTc u hu v hv)⟩)
  · left
    have hGc : 76 ≤ E2 Gᶜ Finset.univ := by omega
    obtain ⟨c, hc⟩ := h2 _ hc13 hGc
    obtain ⟨T, hTS, hT7, hTc⟩ := big_class Finset.univ c hc13
    exact clique7 G T hT7 (fun u hu v hv huv => by
      by_contra h
      exact hc u (hTS hu) v (hTS hv) ((compl_adj G u v).mpr ⟨huv, h⟩) (hTc u hu v hv))
theorem sum_le_E2 (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (f : Fin 7 → V)
    (hf : Function.Injective f) (hfS : ∀ i, f i ∈ S) :
    ∑ i : Fin 7, ∑ j : Fin 7, (if G.Adj (f i) (f j) then 1 else 0) ≤ E2 G S := by
  have hA : Finset.univ.map ⟨f, hf⟩ ⊆ S := by
    intro v hv
    rw [Finset.mem_map] at hv
    obtain ⟨i, _, rfl⟩ := hv
    exact hfS i
  refine le_trans (le_of_eq ?_) (E2_mono G hA)
  unfold E2
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [dS_eq_sum, Finset.sum_map]
  rfl
theorem t13_core (R K H : SimpleGraph V) [DecidableRel R.Adj] [DecidableRel K.Adj]
    [DecidableRel H.Adj] (hK : ¬ cycleGraph 7 ⊑ K) (cH : CorB13 H)
    (S : Finset V) (hS : S.card = 13)
    (hcov : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → R.Adj u v ∨ K.Adj u v ∨ H.Adj u v)
    (hred : E2 R S ≤ 6) (h76 : 76 ≤ E2 H S) : False := by
  obtain ⟨c, hc⟩ := cH S hS h76
  obtain ⟨T, hTS, hT7, hTc⟩ := big_class S c hS
  obtain ⟨f, hf, hfT⟩ := emb7 T hT7
  have hcnt : ∑ i : Fin 7, ∑ j : Fin 7, (if R.Adj (f i) (f j) then 1 else 0) ≤ 6 :=
    le_trans (sum_le_E2 R S f hf (fun i => hTS (hfT i))) hred
  obtain ⟨σ, hσ, hσr⟩ := k7 (fun i j => R.Adj (f i) (f j)) (fun _ _ h => h.symm) hcnt
  apply hK
  refine seven_cycle_of_fun (fun i => f (σ i)) (hf.comp hσ) (fun i => ?_)
  have hne : f (σ i) ≠ f (σ (i + 1)) := fun h => hne7 i (hσ (hf h))
  rcases hcov _ (hTS (hfT _)) _ (hTS (hfT _)) hne with h | h | h
  · exact absurd h (hσr i)
  · exact h
  · exact absurd (hTc _ (hfT _) _ (hfT _)) (hc _ (hTS (hfT _)) _ (hTS (hfT _)) h)
theorem t13 (R B Gr : SimpleGraph V) [DecidableRel R.Adj] [DecidableRel B.Adj]
    [DecidableRel Gr.Adj]
    (hB : ¬ cycleGraph 7 ⊑ B) (hG : ¬ cycleGraph 7 ⊑ Gr) (cB : CorB13 B) (cG : CorB13 Gr)
    (S : Finset V) (hS : S.card = 13)
    (hcov : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → R.Adj u v ∨ B.Adj u v ∨ Gr.Adj u v)
    (hred : E2 R S ≤ 6) : False := by
  have hc := cover3 R B Gr S hcov
  rw [hS] at hc
  obtain ⟨kB, hkB⟩ := E2_even B S
  obtain ⟨kG, hkG⟩ := E2_even Gr S
  by_cases hG76 : 76 ≤ E2 Gr S
  · exact t13_core R B Gr hB cG S hS hcov hred hG76
  · have hB76 : 76 ≤ E2 B S := by omega
    refine t13_core R Gr B hG cB S hS (fun u hu v hv huv => ?_) hred hB76
    rcases hcov u hu v hv huv with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
end Ram
end Erdos556N7
end
section
namespace Erdos556N7
namespace Final
open SimpleGraph
theorem ramsey_C7 (G : SimpleGraph (Fin 13)) [DecidableRel G.Adj] :
    cycleGraph 7 ⊑ G ∨ cycleGraph 7 ⊑ Gᶜ := by
  by_cases h1 : cycleGraph 7 ⊑ G
  · exact Or.inl h1
  by_cases h2 : cycleGraph 7 ⊑ Gᶜ
  · exact Or.inr h2
  exact Ram.ramsey13 G (fun S hS he => CorB.corB13_on h1 S hS he)
    (fun S hS he => CorB.corB13_on h2 S hS he)
theorem t13_free {V : Type*} [Fintype V] [DecidableEq V] (R B Gr : SimpleGraph V)
    [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel Gr.Adj]
    (hB : ¬ cycleGraph 7 ⊑ B) (hG : ¬ cycleGraph 7 ⊑ Gr)
    (S : Finset V) (hS : S.card = 13)
    (hcov : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → R.Adj u v ∨ B.Adj u v ∨ Gr.Adj u v)
    (hred : E2 R S ≤ 6) : False :=
  Ram.t13 R B Gr hB hG (fun T hT he => CorB.corB13_on hB T hT he)
    (fun T hT he => CorB.corB13_on hG T hT he) S hS hcov hred
end Final
end Erdos556N7
end
section
namespace Erdos556N7
namespace F7
open SimpleGraph
open Classical in
def D6Stmt : Prop :=
  ∀ (G : SimpleGraph (Fin 25)) (S : Finset (Fin 25)), ¬ cycleGraph 7 ⊑ G →
    (∀ v ∈ S, 6 ≤ (S.filter (G.Adj v)).card) →
    ∃ col : Fin 25 → Bool, ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → col u ≠ col v
open Classical in
def ThmPStmt : Prop :=
  ∀ (G : SimpleGraph (Fin 25)) (U V : Finset (Fin 25)), Disjoint U V →
    (∀ u ∈ U, ∀ u' ∈ U, ¬ G.Adj u u') → (∀ v ∈ V, ∀ v' ∈ V, ¬ G.Adj v v') →
    (∀ w ∈ U ∪ V, 3 ≤ ((U ∪ V).filter (G.Adj w)).card) →
    ∀ x ∈ U, ∀ y ∈ V,
      (¬ ∃ b1 a1 b2 a2, b1 ∈ V ∧ a1 ∈ U ∧ b2 ∈ V ∧ a2 ∈ U ∧ a1 ≠ x ∧ a2 ≠ x ∧ a1 ≠ a2 ∧
        b1 ≠ y ∧ b2 ≠ y ∧ b1 ≠ b2 ∧ G.Adj x b1 ∧ G.Adj b1 a1 ∧ G.Adj a1 b2 ∧ G.Adj b2 a2 ∧
        G.Adj a2 y) →
      3 * (U.card + V.card) ≤ 19 + (U.card * V.card - ((U ×ˢ V).filter (fun p => G.Adj p.1 p.2)).card)
open Classical in
def CoreCfg (c : Fin 3 → SimpleGraph (Fin 25)) (i : Fin 3) (P Q : Finset (Fin 25))
    (L : List (Fin 25)) : Prop :=
  Disjoint P Q ∧ P.card ≤ Q.card ∧ Q.card ≤ 12 ∧
  (∀ u ∈ P, ∀ u' ∈ P, ¬ (c i).Adj u u') ∧ (∀ v ∈ Q, ∀ v' ∈ Q, ¬ (c i).Adj v v') ∧
  (∀ w ∈ P ∪ Q, 5 ≤ ((P ∪ Q).filter ((c i).Adj w)).card) ∧
  P.card * Q.card + 3 ≤ ((P ×ˢ Q).filter (fun p => (c i).Adj p.1 p.2)).card +
    (P.card - 5) * (Q.card - 5) ∧
  100 ≤ (c i).edgeFinset.card ∧
  L.Nodup ∧ (∀ v, v ∈ L ↔ v ∉ P ∪ Q) ∧
  ∀ k (hk : k < L.length), (((P ∪ Q) ∪ (L.drop (k + 1)).toFinset).filter ((c i).Adj L[k])).card ≤ 5
def LemBStmt : Prop :=
  ∀ c : Fin 3 → SimpleGraph (Fin 25), (⊤ : SimpleGraph (Fin 25)).IsEdgeColouring c →
    (∀ i, ¬ cycleGraph 7 ⊑ c i) → ∀ i P Q L, CoreCfg c i P Q L → 7 ≤ P.card → False
def G4Stmt : Prop :=
  ∀ c : Fin 3 → SimpleGraph (Fin 25), (⊤ : SimpleGraph (Fin 25)).IsEdgeColouring c →
    (∀ i, ¬ cycleGraph 7 ⊑ c i) → ∀ i P Q L, CoreCfg c i P Q L → P.card = 6 → False
section Generic
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
def Chain (G : SimpleGraph V) [DecidableRel G.Adj] (L : List V) (S : Finset V) : Prop :=
  L.Nodup ∧ (∀ v, v ∈ L ↔ v ∉ S) ∧
    ∀ k (hk : k < L.length), ((S ∪ (L.drop (k + 1)).toFinset).filter (G.Adj L[k])).card ≤ 5
theorem chain_nil : Chain G [] (Finset.univ : Finset V) := by
  refine ⟨List.nodup_nil, fun v => by simp, fun k hk => by simp at hk⟩
theorem chain_append {L : List V} {S : Finset V} (h : Chain G L S) {z : V} (hz : z ∈ S)
    (hd : dS G S z ≤ 5) : Chain G (L ++ [z]) (S.erase z) := by
  obtain ⟨hnd, hmem, hdeg⟩ := h
  have hzL : z ∉ L := fun e => (hmem z).mp e hz
  refine ⟨?_, ?_, ?_⟩
  · rw [List.nodup_append]
    exact ⟨hnd, List.nodup_singleton z, fun a ha b hb e => by
      simp at hb; subst hb; exact hzL (e ▸ ha)⟩
  · intro v
    simp only [List.mem_append, List.mem_singleton, Finset.mem_erase, ne_eq, not_and, hmem v]
    by_cases hv : v = z
    · subst hv; simp [hz]
    · simp [hv]
  · intro k hk
    simp only [List.length_append, List.length_singleton] at hk
    by_cases hkL : k < L.length
    · have e1 : (L ++ [z])[k] = L[k] := List.getElem_append_left hkL
      have e2 : (L ++ [z]).drop (k + 1) = L.drop (k + 1) ++ [z] :=
        List.drop_append_of_le_length (by omega)
      have e3 : S.erase z ∪ (L.drop (k + 1) ++ [z]).toFinset = S ∪ (L.drop (k + 1)).toFinset := by
        ext w
        simp only [Finset.mem_union, Finset.mem_erase, List.mem_toFinset, List.mem_append,
          List.mem_singleton]
        constructor
        · rintro (⟨_, h⟩ | h | h)
          · exact Or.inl h
          · exact Or.inr h
          · exact Or.inl (h ▸ hz)
        · rintro (h | h)
          · by_cases hw : w = z
            · exact Or.inr (Or.inr hw)
            · exact Or.inl ⟨hw, h⟩
          · exact Or.inr (Or.inl h)
      rw [e1, e2, e3]
      exact hdeg k hkL
    · have hk' : k = L.length := by omega
      subst hk'
      have e1 : (L ++ [z])[L.length] = z := by simp
      have e2 : (L ++ [z]).drop (L.length + 1) = [] := by simp
      rw [e1, e2]
      simp only [List.toFinset_nil, Finset.union_empty]
      have := dS_erase_self (G := G) (S := S) (v := z)
      unfold dS at this
      rw [this]
      exact hd
def phi (s : ℕ) : ℕ := if s ≤ 4 then s * (s - 1) else 8 * s - 20
theorem phi_step (s : ℕ) (hs : 1 ≤ s) : phi s = phi (s - 1) + 2 * min 4 (s - 1) := by
  unfold phi
  rcases Nat.lt_or_ge s 6 with h | h
  · interval_cases s <;> simp
  · rw [if_neg (by omega), if_neg (by omega)]
    omega
theorem core : ∀ n, ∀ (S : Finset V) (L : List V), S.card = n → Chain G L S →
    ∃ T L', T ⊆ S ∧ Chain G L' T ∧ (∀ w ∈ T, 5 ≤ dS G T w) ∧
      E2 G S + phi T.card ≤ E2 G T + phi S.card ∧
      ((∃ v ∈ S, dS G S v ≤ 4) → T.card < S.card) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S L hSn hch
  by_cases hall : ∀ w ∈ S, 5 ≤ dS G S w
  · refine ⟨S, L, Finset.Subset.rfl, hch, hall, le_refl _, fun ⟨v, hv, hv4⟩ => ?_⟩
    have := hall v hv; omega
  · simp only [not_forall, not_le] at hall
    obtain ⟨v, hv, hv4⟩ := hall
    have hch' := chain_append hch hv (by omega)
    have hcard : (S.erase v).card = n - 1 := by rw [Finset.card_erase_of_mem hv, hSn]
    have hn : 1 ≤ n := by have := Finset.card_pos.mpr ⟨v, hv⟩; omega
    obtain ⟨T, L', hT, hchT, hmin, hE, -⟩ := ih (n - 1) (by omega) (S.erase v) _ hcard hch'
    have hE2 := E2_erase (G := G) hv
    have hdv : dS G S v ≤ n - 1 := by
      rw [← dS_erase_self, ← hcard]; exact dS_le_card _ _
    have hph := phi_step n hn
    refine ⟨T, L', hT.trans (Finset.erase_subset v S), hchT, hmin, ?_, fun _ => ?_⟩
    · rw [hSn, hph]
      rw [hcard] at hE
      have : dS G S v ≤ min 4 (n - 1) := le_min (by omega) hdv
      omega
    · have := Finset.card_le_card hT
      omega
theorem E2_cross (U W : Finset V) (hd : Disjoint U W) (hU : ∀ u ∈ U, ∀ u' ∈ U, ¬ G.Adj u u')
    (hW : ∀ v ∈ W, ∀ v' ∈ W, ¬ G.Adj v v') :
    E2 G (U ∪ W) = 2 * ((U ×ˢ W).filter (fun p => G.Adj p.1 p.2)).card := by
  have hU0 : ∀ u ∈ U, dS G U u = 0 := fun u hu => by
    unfold dS; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun w hw => hU u hu w hw
  have hW0 : ∀ v ∈ W, dS G W v = 0 := fun v hv => by
    unfold dS; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun w hw => hW v hv w hw
  have h1 : ∑ u ∈ U, dS G U u = 0 := Finset.sum_eq_zero hU0
  have h2 : ∑ v ∈ W, dS G W v = 0 := Finset.sum_eq_zero hW0
  unfold E2
  rw [Finset.sum_union hd]
  simp only [dS_union hd]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h1, h2]
  rw [← CaseA.sum_cross U W]
  have hprod : ((U ×ˢ W).filter (fun p => G.Adj p.1 p.2)).card = ∑ u ∈ U, dS G W u := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [dS_eq_sum]
  rw [hprod]
  omega
end Generic
theorem prod_id (p q : ℕ) (hp : 5 ≤ p) (hq : 5 ≤ q) :
    (p - 5) * (q - 5) + 5 * p + 5 * q = p * q + 25 := by
  obtain ⟨p', rfl⟩ := Nat.exists_eq_add_of_le hp
  obtain ⟨q', rfl⟩ := Nat.exists_eq_add_of_le hq
  simp only [Nat.add_sub_cancel_left]
  ring
theorem g0_arith (a b X E Es d : ℕ) (ha : a ≤ 12) (hb : b ≤ 12) (hab : 14 ≤ a + b)
    (h1 : E = 2 * X) (h2 : X ≤ a * b) (h3 : Es = E + 2 * d) (h4 : d ≤ 5)
    (h5 : 10 * (a + b + 1) ≤ Es + 50) (h6 : 3 * (a + b) ≤ 19 + (a * b - X)) : False := by
  interval_cases a <;> interval_cases b <;> omega
theorem fin3 : ∀ i j : Fin 3, j = i ∨ j = i + 1 ∨ j = i + 2 := by decide
section Col
open Classical
variable (c : Fin 3 → SimpleGraph (Fin 25)) (hc : (⊤ : SimpleGraph (Fin 25)).IsEdgeColouring c)
  (hno : ∀ i, ¬ cycleGraph 7 ⊑ c i)
include hc in
theorem cov {u v : Fin 25} (h : u ≠ v) : ∃ j, (c j).Adj u v := by
  have h1 : (⊤ : SimpleGraph (Fin 25)).Adj u v := (top_adj u v).mpr h
  rw [hc.1] at h1
  exact iSup_adj.mp h1
include hc hno in
theorem t13c (i : Fin 3) (S : Finset (Fin 25)) (hS : S.card = 13) (hred : E2 (c i) S ≤ 6) :
    False := by
  refine Final.t13_free (c i) (c (i + 1)) (c (i + 2)) (hno _) (hno _) S hS
    (fun u _ v _ huv => ?_) hred
  obtain ⟨j, hj⟩ := cov c hc huv
  rcases fin3 i j with rfl | rfl | rfl
  · exact Or.inl hj
  · exact Or.inr (Or.inl hj)
  · exact Or.inr (Or.inr hj)
include hc hno in
theorem a12 (i : Fin 3) (S : Finset (Fin 25)) (hS : 13 ≤ S.card)
    (hind : ∀ u ∈ S, ∀ v ∈ S, ¬ (c i).Adj u v) : False := by
  obtain ⟨T, hT, hT13⟩ := Finset.exists_subset_card_eq hS
  refine t13c c hc hno i T hT13 ?_
  have : E2 (c i) T = 0 := by
    unfold E2
    refine Finset.sum_eq_zero (fun v hv => ?_)
    unfold dS
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun w hw => hind v (hT hv) w (hT hw)
  omega
include hc in
theorem pigeon : ∃ i, 200 ≤ E2 (c i) Finset.univ := by
  have h := Ram.cover3 (c 0) (c 1) (c 2) (Finset.univ : Finset (Fin 25)) (fun u _ v _ huv => by
    obtain ⟨j, hj⟩ := cov c hc huv
    fin_cases j
    · exact Or.inl hj
    · exact Or.inr (Or.inl hj)
    · exact Or.inr (Or.inr hj))
  simp only [Finset.card_univ, Fintype.card_fin] at h
  by_cases h0 : 200 ≤ E2 (c 0) Finset.univ
  · exact ⟨0, h0⟩
  by_cases h1 : 200 ≤ E2 (c 1) Finset.univ
  · exact ⟨1, h1⟩
  exact ⟨2, by omega⟩
theorem dS_le_erase (G : SimpleGraph (Fin 25)) (S : Finset (Fin 25)) {z : Fin 25} (hz : z ∈ S)
    (v : Fin 25) : dS G S v ≤ dS G (S.erase z) v + 1 := by
  rw [dS_eq_sum, dS_eq_sum, ← Finset.add_sum_erase S _ hz]
  split_ifs <;> omega
variable (hP : ThmPStmt) (hB : LemBStmt) (hG4 : G4Stmt)
include hc hno hP hB hG4 in
theorem btl (i : Fin 3) (hred : 200 ≤ E2 (c i) Finset.univ) (S : Finset (Fin 25))
    (L : List (Fin 25)) (hch : Chain (c i) L S) (z : Fin 25) (hz : z ∈ S)
    (hmin : ∀ v ∈ S, dS (c i) S z ≤ dS (c i) S v) (hd : dS (c i) S z ≤ 5) (hk15 : 15 ≤ S.card)
    (hE : 10 * S.card ≤ E2 (c i) S + 50) (hnb : ¬ Bip (c i) S) (col : Fin 25 → Bool)
    (hcol : ∀ u ∈ S.erase z, ∀ v ∈ S.erase z, (c i).Adj u v → col u ≠ col v) : False := by
  obtain ⟨x, y, hx, hy, hzx, hzy, hcx, hcy⟩ := BPV.ext_bip hz col hcol hnb
  set U := (S.erase z).filter (fun v => col v = true) with hU
  set W := (S.erase z).filter (fun v => ¬ col v = true) with hW
  have hUW : Disjoint U W := Finset.disjoint_filter_filter_not _ _ _
  have hUWS : U ∪ W = (S.erase z) := Finset.filter_union_filter_not_eq (fun v => col v = true) (S.erase z)
  have iU : ∀ u ∈ U, ∀ u' ∈ U, ¬ (c i).Adj u u' := by
    intro u hu u' hu' h
    rw [Finset.mem_filter] at hu hu'
    exact hcol u hu.1 u' hu'.1 h (by rw [hu.2, hu'.2])
  have iW : ∀ u ∈ W, ∀ u' ∈ W, ¬ (c i).Adj u u' := by
    intro u hu u' hu' h
    rw [Finset.mem_filter] at hu hu'
    exact hcol u hu.1 u' hu'.1 h (by
      rw [Bool.not_eq_true] at hu hu'
      rw [hu.2, hu'.2])
  have hU12 : U.card ≤ 12 := by
    by_contra h; exact a12 c hc hno i U (by omega) iU
  have hW12 : W.card ≤ 12 := by
    by_contra h; exact a12 c hc hno i W (by omega) iW
  have hxU : x ∈ U := Finset.mem_filter.mpr ⟨hx, hcx⟩
  have hyW : y ∈ W := Finset.mem_filter.mpr ⟨hy, by rw [hcy]; decide⟩
  have hzS' : z ∉ (S.erase z) := Finset.notMem_erase z S
  have hS'card : (S.erase z).card = S.card - 1 := Finset.card_erase_of_mem hz
  have hab : U.card + W.card = (S.erase z).card := by
    rw [← hUWS, Finset.card_union_of_disjoint hUW]
  have hE2 := E2_erase (G := c i) hz
  have hcrossE := E2_cross (G := c i) U W hUW iU iW
  rw [hUWS] at hcrossE
  have hcrossle : ((U ×ˢ W).filter (fun p => (c i).Adj p.1 p.2)).card ≤ U.card * W.card := by
    rw [← Finset.card_product]; exact Finset.card_filter_le _ _
  have hnoP : ¬ ∃ b1 a1 b2 a2, b1 ∈ W ∧ a1 ∈ U ∧ b2 ∈ W ∧ a2 ∈ U ∧ a1 ≠ x ∧ a2 ≠ x ∧ a1 ≠ a2 ∧
      b1 ≠ y ∧ b2 ≠ y ∧ b1 ≠ b2 ∧ (c i).Adj x b1 ∧ (c i).Adj b1 a1 ∧ (c i).Adj a1 b2 ∧ (c i).Adj b2 a2 ∧
      (c i).Adj a2 y := by
    rintro ⟨b1, a1, b2, a2, hb1, ha1, hb2, ha2, n1, n2, n3, n4, n5, n6, e1, e2, e3, e4, e5⟩
    have dUW : ∀ p ∈ U, ∀ q ∈ W, p ≠ q := fun p hp q hq e =>
      Finset.disjoint_left.mp hUW hp (e ▸ hq)
    have zU : ∀ p ∈ U, z ≠ p := fun p hp e => hzS' (e ▸ (Finset.mem_filter.mp hp).1)
    have zW : ∀ p ∈ W, z ≠ p := fun p hp e => hzS' (e ▸ (Finset.mem_filter.mp hp).1)
    have hnd : [z, x, b1, a1, b2, a2, y].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true]
      exact ⟨⟨zU x hxU, zW b1 hb1, zU a1 ha1, zW b2 hb2, zU a2 ha2, zW y hyW⟩,
        ⟨dUW x hxU b1 hb1, Ne.symm n1, dUW x hxU b2 hb2, Ne.symm n2, dUW x hxU y hyW⟩,
        ⟨(dUW a1 ha1 b1 hb1).symm, n6, (dUW a2 ha2 b1 hb1).symm, n4⟩,
        ⟨dUW a1 ha1 b2 hb2, n3, dUW a1 ha1 y hyW⟩,
        ⟨(dUW a2 ha2 b2 hb2).symm, n5⟩, dUW a2 ha2 y hyW, not_false⟩
    exact c7 (hno i) hnd hzx e1 e2 e3 e4 e5 hzy.symm
  have hlow : ∃ v ∈ (S.erase z), dS (c i) (S.erase z) v ≤ 2 := by
    by_contra hcon
    simp only [not_exists, not_and, not_le] at hcon
    have hPt := hP (c i) U W hUW iU iW (fun w hw => by
      rw [hUWS] at hw ⊢; have := hcon w hw; unfold dS at this; omega) x hxU y hyW hnoP
    exact g0_arith U.card W.card _ _ _ _ hU12 hW12 (by omega) hcrossE hcrossle hE2 hd
      (by omega) hPt
  obtain ⟨v, hv, hv2⟩ := hlow
  have hd3 : dS (c i) S z ≤ 3 := by
    have h1 := hmin v (Finset.mem_of_mem_erase hv)
    have h2 := dS_le_erase (c i) S hz v
    omega
  obtain ⟨T, L', hTS, hchT, hT5, hphi, hlt⟩ :=
    core (G := c i) (S.erase z).card (S.erase z) (L ++ [z]) rfl (chain_append hch hz hd)
  have hTlt := hlt ⟨v, hv, by omega⟩
  have hTne : T.Nonempty := by
    by_contra hT0
    rw [Finset.not_nonempty_iff_eq_empty] at hT0
    rw [hT0] at hphi
    have e0 : E2 (c i) (∅ : Finset (Fin 25)) = 0 := by simp [E2]
    have p0 : phi (∅ : Finset (Fin 25)).card = 0 := by simp [phi]
    rw [e0, p0] at hphi
    have : phi (S.erase z).card = 8 * (S.erase z).card - 20 := by
      unfold phi; rw [if_neg (by omega)]
    omega
  set P0 := T.filter (fun v => col v = true) with hP0
  set Q0 := T.filter (fun v => ¬ col v = true) with hQ0
  have hPQ : Disjoint P0 Q0 := Finset.disjoint_filter_filter_not _ _ _
  have hPQT : P0 ∪ Q0 = T := Finset.filter_union_filter_not_eq (fun v => col v = true) T
  have hP0U : P0 ⊆ U := fun w hw => by
    rw [Finset.mem_filter] at hw ⊢; exact ⟨hTS hw.1, hw.2⟩
  have hQ0W : Q0 ⊆ W := fun w hw => by
    rw [Finset.mem_filter] at hw ⊢; exact ⟨hTS hw.1, hw.2⟩
  have iP : ∀ u ∈ P0, ∀ u' ∈ P0, ¬ (c i).Adj u u' := fun u hu u' hu' => iU u (hP0U hu) u' (hP0U hu')
  have iQ : ∀ u ∈ Q0, ∀ u' ∈ Q0, ¬ (c i).Adj u u' := fun u hu u' hu' => iW u (hQ0W hu) u' (hQ0W hu')
  have hP12 : P0.card ≤ 12 := (Finset.card_le_card hP0U).trans hU12
  have hQ12 : Q0.card ≤ 12 := (Finset.card_le_card hQ0W).trans hW12
  have degP : ∀ w ∈ P0, dS (c i) T w = dS (c i) Q0 w := by
    intro w hw
    rw [← hPQT, dS_union hPQ]
    have : dS (c i) P0 w = 0 := by
      unfold dS; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun u hu => iP w hw u hu
    omega
  have degQ : ∀ w ∈ Q0, dS (c i) T w = dS (c i) P0 w := by
    intro w hw
    rw [← hPQT, dS_union hPQ]
    have : dS (c i) Q0 w = 0 := by
      unfold dS; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun u hu => iQ w hw u hu
    omega
  have hP5 : 5 ≤ P0.card ∧ 5 ≤ Q0.card := by
    obtain ⟨w, hw⟩ := hTne
    have hw' := hw
    rw [← hPQT, Finset.mem_union] at hw'
    rcases hw' with hwP | hwQ
    · have h1 : 5 ≤ Q0.card := (hT5 w hw).trans ((degP w hwP).le.trans (dS_le_card _ _))
      obtain ⟨w', hw'⟩ := Finset.card_pos.mp (by omega : 0 < Q0.card)
      have hw'T : w' ∈ T := hPQT ▸ Finset.mem_union_right _ hw'
      exact ⟨(hT5 w' hw'T).trans ((degQ w' hw').le.trans (dS_le_card _ _)), h1⟩
    · have h1 : 5 ≤ P0.card := (hT5 w hw).trans ((degQ w hwQ).le.trans (dS_le_card _ _))
      obtain ⟨w', hw'⟩ := Finset.card_pos.mp (by omega : 0 < P0.card)
      have hw'T : w' ∈ T := hPQT ▸ Finset.mem_union_left _ hw'
      exact ⟨h1, (hT5 w' hw'T).trans ((degP w' hw').le.trans (dS_le_card _ _))⟩
  have hTcard : T.card = P0.card + Q0.card := by
    rw [← hPQT, Finset.card_union_of_disjoint hPQ]
  have hcrossT := E2_cross (G := c i) P0 Q0 hPQ iP iQ
  rw [hPQT] at hcrossT
  have hcrossT' := E2_cross (G := c i) Q0 P0 hPQ.symm iQ iP
  rw [Finset.union_comm, hPQT] at hcrossT'
  have hphT : phi T.card = 8 * T.card - 20 := by unfold phi; rw [if_neg (by omega)]
  have hphS : phi (S.erase z).card = 8 * (S.erase z).card - 20 := by unfold phi; rw [if_neg (by omega)]
  have hcl : ((P0 ×ˢ Q0).filter (fun p => (c i).Adj p.1 p.2)).card ≤ P0.card * Q0.card := by
    rw [← Finset.card_product]; exact Finset.card_filter_le _ _
  have hid := prod_id P0.card Q0.card hP5.1 hP5.2
  have hid' := prod_id Q0.card P0.card hP5.2 hP5.1
  have hcount : P0.card * Q0.card + 3 ≤ ((P0 ×ˢ Q0).filter (fun p => (c i).Adj p.1 p.2)).card +
      (P0.card - 5) * (Q0.card - 5) := by omega
  have h100 : 100 ≤ (c i).edgeFinset.card := by
    have := E2_univ (G := c i); omega
  have hmin6 : 6 ≤ P0.card ∧ 6 ≤ Q0.card := by
    constructor
    · by_contra h
      have h5 : P0.card = 5 := by omega
      rw [h5] at hcount hcl
      simp at hcount
      omega
    · by_contra h
      have h5 : Q0.card = 5 := by omega
      rw [h5] at hcount hcl
      simp at hcount
      omega
  obtain ⟨hnd', hmem', hdeg'⟩ := hchT
  rcases Nat.le_total P0.card Q0.card with hle | hle
  · have cfg : CoreCfg c i P0 Q0 L' := by
      refine ⟨hPQ, hle, hQ12, iP, iQ, ?_, hcount, h100, hnd', ?_, ?_⟩
      · intro w hw; rw [hPQT] at hw ⊢; exact hT5 w hw
      · intro w; rw [hPQT]; exact hmem' w
      · intro k hk; rw [hPQT]; exact hdeg' k hk
    rcases Nat.lt_or_ge P0.card 7 with h7 | h7
    · exact hG4 c hc hno i P0 Q0 L' cfg (by omega)
    · exact hB c hc hno i P0 Q0 L' cfg h7
  · have hcount' : Q0.card * P0.card + 3 ≤ ((Q0 ×ˢ P0).filter (fun p => (c i).Adj p.1 p.2)).card +
        (Q0.card - 5) * (P0.card - 5) := by
      have : Q0.card * P0.card = P0.card * Q0.card := Nat.mul_comm _ _
      omega
    have hQPT : Q0 ∪ P0 = T := by rw [Finset.union_comm]; exact hPQT
    have cfg : CoreCfg c i Q0 P0 L' := by
      refine ⟨hPQ.symm, hle, hP12, iQ, iP, ?_, hcount', h100, hnd', ?_, ?_⟩
      · intro w hw; rw [hQPT] at hw ⊢; exact hT5 w hw
      · intro w; rw [hQPT]; exact hmem' w
      · intro k hk; rw [hQPT]; exact hdeg' k hk
    rcases Nat.lt_or_ge Q0.card 7 with h7 | h7
    · exact hG4 c hc hno i Q0 P0 L' cfg (by omega)
    · exact hB c hc hno i Q0 P0 L' cfg h7
variable (hD6 : D6Stmt)
include hc hno hP hB hG4 hD6 in
theorem descent (i : Fin 3) (hred : 200 ≤ E2 (c i) Finset.univ) :
    ∀ k, ∀ (S : Finset (Fin 25)) (L : List (Fin 25)), S.card = k → 14 ≤ k →
      Chain (c i) L S → 10 * k ≤ E2 (c i) S + 50 → ¬ Bip (c i) S → False := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro S L hSk hk14 hch hE hnb
  rcases Nat.lt_or_ge k 15 with hk | hk
  · have hk' : k = 14 := by omega
    subst hk'
    exact hnb (CorB.corB14_on (hno i) S hSk (by omega))
  by_cases h6 : ∀ v ∈ S, 6 ≤ dS (c i) S v
  · obtain ⟨col, hcol⟩ := hD6 (c i) S (hno i) h6
    exact hnb ⟨col, hcol⟩
  simp only [not_forall, not_le] at h6
  obtain ⟨v, hv, hv5⟩ := h6
  obtain ⟨z, hz, hzmin⟩ := S.exists_min_image (dS (c i) S) ⟨v, hv⟩
  have hd : dS (c i) S z ≤ 5 := by have := hzmin v hv; omega
  have hE2 := E2_erase (G := c i) hz
  have hS'card : (S.erase z).card = k - 1 := by rw [Finset.card_erase_of_mem hz, hSk]
  by_cases hb : Bip (c i) (S.erase z)
  · obtain ⟨col, hcol⟩ := hb
    exact btl c hc hno hP hB hG4 i hred S L hch z hz hzmin hd (by omega) (by omega) hnb col hcol
  · exact ih (k - 1) (by omega) (S.erase z) (L ++ [z]) hS'card (by omega)
      (chain_append hch hz hd) (by omega) hb
end Col
theorem solution_of (hD6 : D6Stmt) (hP : ThmPStmt) (hB : LemBStmt) (hG4 : G4Stmt) :
    OMA.R_Erdos556_erdos_556_R1_H2_R1.H2 := by
  classical
  intro c hc
  by_contra hno'
  have hno : ∀ i, ¬ cycleGraph 7 ⊑ c i := fun i h => hno' ⟨i, h⟩
  obtain ⟨i, hred⟩ := pigeon c hc
  by_cases hb : Bip (c i) Finset.univ
  · obtain ⟨col, hcol⟩ := hb
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 25)))
      (fun v => col v = true)
    simp only [Finset.card_univ, Fintype.card_fin] at h
    rcases Nat.lt_or_ge ((Finset.univ : Finset (Fin 25)).filter (fun v => col v = true)).card 13
      with h13 | h13
    · refine a12 c hc hno i _ (by omega : 13 ≤ ((Finset.univ : Finset (Fin 25)).filter
        (fun v => ¬ col v = true)).card) (fun u hu v hv huv => ?_)
      rw [Finset.mem_filter, Bool.not_eq_true] at hu hv
      exact hcol u (Finset.mem_univ _) v (Finset.mem_univ _) huv (by rw [hu.2, hv.2])
    · refine a12 c hc hno i _ h13 (fun u hu v hv huv => ?_)
      rw [Finset.mem_filter] at hu hv
      exact hcol u (Finset.mem_univ _) v (Finset.mem_univ _) huv (by rw [hu.2, hv.2])
  · exact descent c hc hno hP hB hG4 hD6 i hred 25 Finset.univ [] (by simp) (by norm_num)
      chain_nil (le_trans (by norm_num : 10 * 25 ≤ 200 + 50) (Nat.add_le_add_right hred 50)) hb
end F7
end Erdos556N7
end
section
namespace Erdos556N7
namespace ThmPW
open Finset
theorem card_sub {X : Type*} (S : Finset X) (q : X → Prop) [DecidablePred q] :
    (univ.filter (fun v : S => q v)).card = (S.filter q).card := by
  rw [← card_map (Function.Embedding.subtype _)]
  congr 1
  ext a
  simp [and_comm]
theorem card_sub2 {X : Type*} [DecidableEq X] (U V : Finset X) (q : X → X → Prop)
    [∀ a b, Decidable (q a b)] :
    (univ.filter (fun p : U × V => q p.1 p.2)).card = ((U ×ˢ V).filter (fun p => q p.1 p.2)).card := by
  let e : U × V ↪ X × X := ⟨fun p => (p.1.1, p.2.1), fun p p' hp => by
    simp only [Prod.mk.injEq] at hp
    exact Prod.ext (Subtype.ext hp.1) (Subtype.ext hp.2)⟩
  rw [← card_map e]
  congr 1
  ext ⟨a, b⟩
  simp only [mem_map, mem_filter, mem_univ, true_and, mem_product, e]
  constructor
  · rintro ⟨⟨⟨a', ha⟩, ⟨b', hb⟩⟩, hq, he⟩
    have h1 : a' = a := congrArg Prod.fst he
    have h2 : b' = b := congrArg Prod.snd he
    subst h1 h2
    exact ⟨⟨ha, hb⟩, hq⟩
  · rintro ⟨⟨ha, hb⟩, hq⟩
    exact ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hq, rfl⟩
theorem thmP_stmt : F7.ThmPStmt := by
  classical
  intro G U V hUV hU hV hdeg x hx y hy hno
  let r : U → V → Prop := fun u v => G.Adj u v
  have hdU : ∀ u : U, 3 ≤ (univ.filter (r u)).card := by
    intro u
    have h3 := hdeg u (mem_union_left _ u.2)
    rw [filter_union] at h3
    have h0 : U.filter (G.Adj u) = ∅ :=
      filter_eq_empty_iff.2 fun w hw ha => hU u u.2 w hw ha
    rw [h0, empty_union] at h3
    have e := card_sub V (G.Adj (u : Fin 25))
    exact le_of_le_of_eq h3 e.symm
  have hdV : ∀ v : V, 3 ≤ (univ.filter (fun u => r u v)).card := by
    intro v
    have h3 := hdeg v (mem_union_right _ v.2)
    rw [filter_union] at h3
    have h0 : V.filter (G.Adj v) = ∅ :=
      filter_eq_empty_iff.2 fun w hw ha => hV v v.2 w hw ha
    rw [h0, union_empty] at h3
    have e := card_sub U (G.Adj (v : Fin 25))
    rw [show (univ.filter (fun u => r u v)) = univ.filter (fun u : U => G.Adj v u) from
      filter_congr fun u _ => ⟨fun h => h.symm, fun h => h.symm⟩]
    exact le_of_le_of_eq h3 e.symm
  have hP : G0.NoP5 r ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro b1 a1 b2 a2 h1 h2 h3 h4 h5 n1 n2 n3 n4 n5 n6
    exact hno ⟨b1, a1, b2, a2, b1.2, a1.2, b2.2, a2.2,
      fun e => n4 (Subtype.ext e), fun e => n5 (Subtype.ext e), fun e => n6 (Subtype.ext e),
      fun e => n1 (Subtype.ext e), fun e => n2 (Subtype.ext e), fun e => n3 (Subtype.ext e),
      h1, h2.symm, h3, h4.symm, h5⟩
  have key := G0.thmP hdU hdV hP
  have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (U × V)))
    (fun p : U × V => r p.1 p.2)
  rw [card_univ, Fintype.card_prod, Fintype.card_coe, Fintype.card_coe] at hsplit
  have he : (univ.filter (fun p : U × V => r p.1 p.2)).card =
      ((U ×ˢ V).filter (fun p => G.Adj p.1 p.2)).card := card_sub2 U V (fun a b => G.Adj a b)
  rw [Fintype.card_coe, Fintype.card_coe] at key
  have hle : ((U ×ˢ V).filter (fun p => G.Adj p.1 p.2)).card ≤ U.card * V.card := by omega
  omega
end ThmPW
end Erdos556N7
end
open Classical in
theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H2_R1_H2_R1.H2 :=
  ⟨Erdos556N7.ThmPW.thmP_stmt,
   fun G S hfree hS he => Erdos556N7.CorB.corB14_on hfree S hS he,
   fun R B Gr hB hG S hS hcov hred => Erdos556N7.Final.t13_free R B Gr hB hG S hS hcov hred⟩
