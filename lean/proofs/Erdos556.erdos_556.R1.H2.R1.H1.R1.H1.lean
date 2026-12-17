import OMAReductions.R_Erdos556_erdos_556_R1_H2_R1_H1_R1
import Mathlib

-- Step Erdos556.erdos_556.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction Erdos556.erdos_556.R1.H2.R1.H1.R1

section
namespace Erdos556N5
namespace L2T
def okT (n a : Nat) : Bool := n == 0 || a != 0
def bvL : List (List Nat) :=
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 2, 6, 12, 16, 20, 24, 28, 32, 36, 40, 44, 48, 52, 56, 60, 64],
   [0, 0, 2, 6, 12, 16, 20, 24, 28, 36, 40, 46, 50, 56, 62, 68, 72, 78],
   [0, 0, 2, 6, 12, 16, 20, 24, 30, 36, 42, 46, 52, 58, 64, 72, 78, 84],
   [0, 0, 2, 6, 12, 16, 20, 24, 32, 36, 42, 48, 54, 60, 66, 74, 80, 86],
   [0, 0, 2, 6, 12, 16, 20, 24, 32, 40, 50, 54, 58, 62, 70, 76, 82, 90]]
def bvT (n a : Nat) : Nat := (bvL.getD a []).getD n 0
def val (n d i0 c1 y n3 bm : Nat) : Nat :=
  min (n * d) (2 * d + 2 * (d - i0) + 2 * (c1 + y * max i0 2) + min bm (2 * c1 + 2 * n3 * d))
def aA (d i0 : Nat) : Nat := i0 + (if i0 < d then 1 else 0)
def stepOK (n a : Nat) : Bool :=
  (List.range n).all fun d =>
    !(okT (n - 1 - d) (a - 1)) || (List.range (d + 1)).all fun i0 =>
      decide (a < aA d i0) || (List.range (n - d)).all fun n3 =>
        !(okT n3 (a - aA d i0)) || (List.range (n - d - n3)).all fun y =>
          decide (a ≤ y) ||
            decide (val n d i0 (n - 1 - d - n3 - y) y n3 (bvT (n - 1 - d) (a - 1)) ≤ bvT n a)
def rowOK (n : Nat) : Bool := (List.range 5).all fun a => stepOK n (a + 1)
set_option maxRecDepth 100000 in
theorem rows1 : (List.range 9).all (fun n => rowOK (n + 1)) = true := by decide
set_option maxRecDepth 100000 in
theorem row10 : rowOK 10 = true := by decide
set_option maxRecDepth 100000 in
theorem row11 : rowOK 11 = true := by decide
set_option maxRecDepth 100000 in
theorem row12 : rowOK 12 = true := by decide
set_option maxRecDepth 100000 in
theorem row13 : rowOK 13 = true := by decide
set_option maxRecDepth 100000 in
theorem row14 : rowOK 14 = true := by decide
set_option maxRecDepth 100000 in
theorem row15 : rowOK 15 = true := by decide
set_option maxRecDepth 100000 in
theorem row16 : rowOK 16 = true := by decide
set_option maxRecDepth 100000 in
theorem row17 : rowOK 17 = true := by decide
theorem rowOK_all (n : Nat) (h1 : 1 ≤ n) (h2 : n ≤ 17) : rowOK n = true := by
  have h := rows1
  simp only [List.all_eq_true, List.mem_range] at h
  rcases Nat.lt_or_ge n 10 with h10 | h10
  · have := h (n - 1) (by omega)
    rwa [show n - 1 + 1 = n by omega] at this
  · interval_cases n
    exacts [row10, row11, row12, row13, row14, row15, row16, row17]
theorem stepOK_all (n a : Nat) (h1 : 1 ≤ n) (h2 : n ≤ 17) (h3 : 1 ≤ a) (h4 : a ≤ 5) :
    stepOK n a = true := by
  have h := rowOK_all n h1 h2
  simp only [rowOK, List.all_eq_true, List.mem_range] at h
  have := h (a - 1) (by omega)
  rwa [show a - 1 + 1 = a by omega] at this
theorem step_spec {n a d i0 n3 y : Nat} (h : stepOK n a = true) (hd : d < n)
    (hm : okT (n - 1 - d) (a - 1) = true) (hi : i0 ≤ d) (hA : aA d i0 ≤ a)
    (hn3 : n3 < n - d) (h3 : okT n3 (a - aA d i0) = true) (hy : y < n - d - n3) (hya : y < a) :
    val n d i0 (n - 1 - d - n3 - y) y n3 (bvT (n - 1 - d) (a - 1)) ≤ bvT n a := by
  simp only [stepOK, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  rcases h d hd with h | h
  · rw [hm] at h; exact absurd h (by decide)
  rcases h i0 (by omega) with h | h
  · omega
  rcases h n3 hn3 with h | h
  · rw [h3] at h; exact absurd h (by decide)
  rcases h y hy with h | h
  · omega
  · exact h
theorem bvT_17_5 : bvT 17 5 = 90 := by decide
end L2T
end Erdos556N5
end
section
namespace Erdos556N5
namespace L2
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem five_cycle_of_fun (f : Fin 5 → V) (hinj : Function.Injective f)
    (hadj : ∀ i : Fin 5, G.Adj (f i) (f (i + 1))) : cycleGraph 5 ⊑ G := by
  refine ⟨⟨⟨f, ?_⟩, hinj⟩⟩
  intro i j hij
  rcases (cycleGraph_adj (n := 3)).mp hij with h | h
  · have hi : i = j + 1 := by rw [← h, add_sub_cancel]
    rw [hi]; exact (hadj j).symm
  · have hj : j = i + 1 := by rw [← h, add_sub_cancel]
    rw [hj]; exact hadj i
def C5F (G : SimpleGraph V) : Prop :=
  ∀ x0 x1 x2 x3 x4 : V, [x0, x1, x2, x3, x4].Nodup →
    G.Adj x0 x1 → G.Adj x1 x2 → G.Adj x2 x3 → G.Adj x3 x4 → G.Adj x4 x0 → False
theorem c5f_of_free (h : ¬ cycleGraph 5 ⊑ G) : C5F G := by
  intro x0 x1 x2 x3 x4 hnd h01 h12 h23 h34 h40
  apply h
  refine five_cycle_of_fun (fun i => [x0, x1, x2, x3, x4][i.val]'(by simp)) ?_ ?_
  · intro i j hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij)
  · intro i
    fin_cases i <;> simp <;> assumption
def dg (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V) : ℕ :=
  (S.filter (G.Adj x)).card
def pc (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) : ℕ := ∑ x ∈ A, dg G B x
def IB (G : SimpleGraph V) (W : Finset V) (a : ℕ) : Prop :=
  ∀ s ⊆ W, (∀ x ∈ s, ∀ y ∈ s, ¬ G.Adj x y) → s.card ≤ a
theorem dg_union {B C : Finset V} (h : Disjoint B C) (x : V) :
    dg G (B ∪ C) x = dg G B x + dg G C x := by
  unfold dg
  rw [filter_union, card_union_of_disjoint (disjoint_filter_filter h)]
theorem pc_union_left {A B : Finset V} (h : Disjoint A B) (C : Finset V) :
    pc G (A ∪ B) C = pc G A C + pc G B C := sum_union h
theorem pc_union_right (A : Finset V) {B C : Finset V} (h : Disjoint B C) :
    pc G A (B ∪ C) = pc G A B + pc G A C := by
  unfold pc
  rw [← sum_add_distrib]
  exact sum_congr rfl fun x _ => dg_union h x
theorem pc_comm (A B : Finset V) : pc G A B = pc G B A := by
  simp only [pc, dg, card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => if_congr (G.adj_comm x y) rfl rfl
theorem pc_mono_right (A : Finset V) {B C : Finset V} (h : B ⊆ C) : pc G A B ≤ pc G A C :=
  sum_le_sum fun x _ => card_le_card (filter_subset_filter _ h)
theorem pc_le_mul {A B : Finset V} {d : ℕ} (h : ∀ x ∈ A, dg G B x ≤ d) :
    pc G A B ≤ A.card * d := by
  unfold pc
  simpa using sum_le_card_nsmul A (dg G B) d h
theorem charge (S : Finset V)
    (hP : ∀ x ∈ S, ∀ y ∈ S, ∀ x' ∈ S, ∀ y' ∈ S, G.Adj x y → G.Adj x x' → G.Adj y y' →
      x' ≠ y → y' ≠ x → x' ≠ y' → False) :
    pc G S S ≤ 2 * (S.filter (fun x => 0 < dg G S x)).card := by
  have key : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → 2 ≤ dg G S y → dg G S x ≤ 2 := by
    intro x hx y hy hxy h2
    by_contra hc
    have hyx : y ∈ S.filter (G.Adj x) := mem_filter.2 ⟨hy, hxy⟩
    obtain ⟨y', hy'F, hy'x⟩ := exists_mem_ne (show 1 < (S.filter (G.Adj y)).card from h2) x
    have hc' : 1 < ((S.filter (G.Adj x)).erase y).card := by
      rw [card_erase_of_mem hyx]; unfold dg at hc; omega
    obtain ⟨x', hx'F, hx'y'⟩ := exists_mem_ne hc' y'
    rw [mem_erase, mem_filter] at hx'F
    rw [mem_filter] at hy'F
    exact hP x hx y hy x' hx'F.2.1 y' hy'F.1 hxy hx'F.2.2 hy'F.2 hx'F.1 hy'x hx'y'
  have edge : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y →
      (1 : ℚ) ≤ 1 / (dg G S x : ℚ) + 1 / (dg G S y : ℚ) := by
    intro x hx y hy hxy
    have hdx : 1 ≤ dg G S x := card_pos.2 ⟨y, mem_filter.2 ⟨hy, hxy⟩⟩
    have hdy : 1 ≤ dg G S y := card_pos.2 ⟨x, mem_filter.2 ⟨hx, hxy.symm⟩⟩
    have p1 : (0 : ℚ) ≤ 1 / (dg G S x : ℚ) := by positivity
    have p2 : (0 : ℚ) ≤ 1 / (dg G S y : ℚ) := by positivity
    rcases Nat.lt_or_ge (dg G S x) 2 with h | h
    · rw [show dg G S x = 1 by omega]; norm_num
    rcases Nat.lt_or_ge (dg G S y) 2 with h' | h'
    · rw [show dg G S y = 1 by omega]; norm_num
    rw [le_antisymm (key x hx y hy hxy h') h, le_antisymm (key y hy x hx hxy.symm h) h']
    norm_num
  have hone : ∀ x ∈ S, ∑ _y ∈ S.filter (G.Adj x), (1 / (dg G S x : ℚ)) =
      if 0 < dg G S x then 1 else 0 := by
    intro x _
    rw [sum_const, nsmul_eq_mul]
    change ((S.filter (G.Adj x)).card : ℚ) * (1 / ((S.filter (G.Adj x)).card : ℚ)) = _
    change _ = if 0 < (S.filter (G.Adj x)).card then 1 else 0
    split_ifs with h
    · have : ((S.filter (G.Adj x)).card : ℚ) ≠ 0 := by positivity
      field_simp
    · simp [show (S.filter (G.Adj x)).card = 0 by omega]
  have swap : ∀ g : V → ℚ, ∑ x ∈ S, ∑ y ∈ S.filter (G.Adj x), g y =
      ∑ y ∈ S, ∑ x ∈ S.filter (G.Adj y), g y := by
    intro g
    simp only [sum_filter]
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => if_congr (G.adj_comm x y) rfl rfl
  have hpc : (pc G S S : ℚ) = ∑ x ∈ S, ∑ _y ∈ S.filter (G.Adj x), (1 : ℚ) := by
    simp [pc, dg]
  have hcnt : ∑ x ∈ S, (if 0 < dg G S x then (1 : ℚ) else 0) =
      ((S.filter (fun x => 0 < dg G S x)).card : ℚ) := by
    rw [sum_boole]
  have hq : (pc G S S : ℚ) ≤ 2 * ((S.filter (fun x => 0 < dg G S x)).card : ℚ) := by
    rw [hpc]
    calc ∑ x ∈ S, ∑ _y ∈ S.filter (G.Adj x), (1 : ℚ)
        ≤ ∑ x ∈ S, ∑ y ∈ S.filter (G.Adj x), (1 / (dg G S x : ℚ) + 1 / (dg G S y : ℚ)) := by
          refine sum_le_sum fun x hx => sum_le_sum fun y hy => ?_
          rw [mem_filter] at hy
          exact edge x hx y hy.1 hy.2
      _ = ∑ x ∈ S, ∑ _y ∈ S.filter (G.Adj x), (1 / (dg G S x : ℚ)) +
          ∑ x ∈ S, ∑ y ∈ S.filter (G.Adj x), (1 / (dg G S y : ℚ)) := by
          rw [← sum_add_distrib]
          exact sum_congr rfl fun x _ => sum_add_distrib
      _ = 2 * ((S.filter (fun x => 0 < dg G S x)).card : ℚ) := by
          rw [swap (fun y => 1 / (dg G S y : ℚ)), sum_congr rfl hone, hcnt]
          ring
  exact_mod_cast hq
end L2
end Erdos556N5
end
section
namespace Erdos556N5
namespace L2
open SimpleGraph Finset L2T
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
def nN (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V) (v : V) : Finset V :=
  W.filter (G.Adj v)
def nM (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V) (v : V) : Finset V :=
  W.filter (fun x => x ≠ v ∧ ¬ G.Adj v x)
theorem nd5 {a b c d e : V} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) (h4 : a ≠ e) (h5 : b ≠ c)
    (h6 : b ≠ d) (h7 : b ≠ e) (h8 : c ≠ d) (h9 : c ≠ e) (h10 : d ≠ e) :
    [a, b, c, d, e].Nodup := by
  simp [List.nodup_cons, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
theorem indep_le {W s : Finset V} {a : ℕ} (hI : IB G W a) (hs : s ⊆ W)
    (hi : ∀ x ∈ s, ∀ y ∈ s, ¬ G.Adj x y) : s.card ≤ a := hI s hs hi
section Step
variable {W : Finset V} {v : V}
theorem memN {x : V} : x ∈ nN G W v ↔ x ∈ W ∧ G.Adj v x := mem_filter
theorem memM {x : V} : x ∈ nM G W v ↔ x ∈ W ∧ x ≠ v ∧ ¬ G.Adj v x := mem_filter
theorem ne_NM {p x : V} (hp : p ∈ nN G W v) (hx : x ∈ nM G W v) : p ≠ x := by
  rintro rfl; exact (memM.1 hx).2.2 (memN.1 hp).2
theorem v_ne_N {p : V} (hp : p ∈ nN G W v) : v ≠ p := G.ne_of_adj (memN.1 hp).2
theorem v_ne_M {x : V} (hx : x ∈ nM G W v) : v ≠ x := fun h => (memM.1 hx).2.1 h.symm
theorem no_nb {S : Finset V} {x : V} (h : dg G S x = 0) {y : V} (hy : y ∈ S) : ¬ G.Adj x y := by
  intro hxy
  have : 0 < dg G S x := card_pos.2 ⟨y, mem_filter.2 ⟨hy, hxy⟩⟩
  omega
theorem parent {S : Finset V} {x : V} (h : dg G S x ≠ 0) : ∃ p ∈ S, G.Adj x p := by
  obtain ⟨p, hp⟩ := card_pos.1 (Nat.pos_of_ne_zero h)
  exact ⟨p, (mem_filter.1 hp).1, (mem_filter.1 hp).2⟩
variable (hC : C5F G)
include hC
theorem uniq {x z p q : V} (hx : x ∈ nM G W v) (hz : z ∈ nM G W v) (hxz : G.Adj x z)
    (hp : p ∈ nN G W v) (hpx : G.Adj x p) (hq : q ∈ nN G W v) (hqz : G.Adj z q) : p = q := by
  by_contra hpq
  exact hC v p x z q (nd5 (v_ne_N hp) (v_ne_M hx) (v_ne_M hz) (v_ne_N hq) (ne_NM hp hx)
    (ne_NM hp hz) hpq (G.ne_of_adj hxz) (ne_NM hq hx).symm (ne_NM hq hz).symm)
    (memN.1 hp).2 hpx.symm hxz hqz (memN.1 hq).2.symm
theorem three_par {x p : V} (hx : x ∈ nM G W v) (h3 : 3 ≤ dg G (nN G W v) x)
    (hp : p ∈ nN G W v) (hxp : G.Adj x p) : dg G (nN G W v) p = 0 := by
  by_contra h0
  obtain ⟨p', hp', hpp'⟩ := parent h0
  have hpF : p ∈ (nN G W v).filter (G.Adj x) := mem_filter.2 ⟨hp, hxp⟩
  have hc : 1 < (((nN G W v).filter (G.Adj x)).erase p).card := by
    rw [card_erase_of_mem hpF]; unfold dg at h3; omega
  obtain ⟨q, hqF, hqp'⟩ := exists_mem_ne hc p'
  rw [mem_erase, mem_filter] at hqF
  exact hC v p' p x q (nd5 (v_ne_N hp') (v_ne_N hp) (v_ne_M hx) (v_ne_N hqF.2.1)
    (G.ne_of_adj hpp').symm (ne_NM hp' hx) hqp'.symm (ne_NM hp hx) hqF.1.symm
    (ne_NM hqF.2.1 hx).symm) (memN.1 hp').2 hpp'.symm hxp.symm hqF.2.2 (memN.1 hqF.2.1).2.symm
theorem two_par_iso {x z : V} (hx : x ∈ nM G W v) (h2 : 2 ≤ dg G (nN G W v) x)
    (hz : z ∈ nM G W v) (hz0 : dg G (nN G W v) z ≠ 0) (hxz : G.Adj x z) : False := by
  obtain ⟨q, hq, hzq⟩ := parent hz0
  obtain ⟨p, hpF, hpq⟩ := exists_mem_ne (show 1 < ((nN G W v).filter (G.Adj x)).card from h2) q
  rw [mem_filter] at hpF
  exact hpq (uniq hC hx hz hxz hpF.1 hpF.2 hq hzq)
theorem p4N : ∀ x ∈ nN G W v, ∀ y ∈ nN G W v, ∀ x' ∈ nN G W v, ∀ y' ∈ nN G W v,
    G.Adj x y → G.Adj x x' → G.Adj y y' → x' ≠ y → y' ≠ x → x' ≠ y' → False := by
  intro x hx y hy x' hx' y' hy' hxy hxx' hyy' h1 h2 h3
  exact hC v x' x y y' (nd5 (v_ne_N hx') (v_ne_N hx) (v_ne_N hy) (v_ne_N hy')
    (G.ne_of_adj hxx').symm h1 h3 (G.ne_of_adj hxy) h2.symm (G.ne_of_adj hyy'))
    (memN.1 hx').2 hxx'.symm hxy hyy' (memN.1 hy').2.symm
theorem p4N2 : ∀ x ∈ (nM G W v).filter (fun x => dg G (nN G W v) x ≠ 0),
    ∀ y ∈ (nM G W v).filter (fun x => dg G (nN G W v) x ≠ 0),
    ∀ x' ∈ (nM G W v).filter (fun x => dg G (nN G W v) x ≠ 0),
    ∀ y' ∈ (nM G W v).filter (fun x => dg G (nN G W v) x ≠ 0),
    G.Adj x y → G.Adj x x' → G.Adj y y' → x' ≠ y → y' ≠ x → x' ≠ y' → False := by
  intro x hx y hy x' hx' y' hy' hxy hxx' hyy' h1 h2 h3
  rw [mem_filter] at hx hy hx' hy'
  obtain ⟨p, hp, hx'p⟩ := parent hx'.2
  obtain ⟨r, hr, hxr⟩ := parent hx.2
  obtain ⟨s, hs, hys⟩ := parent hy.2
  obtain ⟨q, hq, hy'q⟩ := parent hy'.2
  have e1 := uniq hC hx'.1 hx.1 hxx'.symm hp hx'p hr hxr
  have e2 := uniq hC hx.1 hy.1 hxy hr hxr hs hys
  have e3 := uniq hC hy.1 hy'.1 hyy' hs hys hq hy'q
  subst e1 e2 e3
  exact hC p x' x y y' (nd5 (ne_NM hp hx'.1) (ne_NM hp hx.1) (ne_NM hp hy.1) (ne_NM hp hy'.1)
    (G.ne_of_adj hxx').symm h1 h3 (G.ne_of_adj hxy) h2.symm (G.ne_of_adj hyy'))
    hx'p.symm hxx'.symm hxy hyy' hy'q
end Step
section Count
variable {W : Finset V} {v : V}
theorem disjNM : Disjoint (nN G W v) (nM G W v) :=
  disjoint_left.2 fun x hx hx' => ne_NM hx hx' rfl
theorem disjV : Disjoint {v} (nN G W v ∪ nM G W v) := by
  rw [disjoint_singleton_left, mem_union, not_or]
  exact ⟨fun h => v_ne_N h rfl, fun h => v_ne_M h rfl⟩
theorem W_eq (hvW : v ∈ W) : W = {v} ∪ (nN G W v ∪ nM G W v) := by
  ext x
  simp only [mem_union, mem_singleton, memN, memM]
  constructor
  · intro hx
    by_cases h1 : x = v
    · exact Or.inl h1
    · by_cases h2 : G.Adj v x
      · exact Or.inr (Or.inl ⟨hx, h2⟩)
      · exact Or.inr (Or.inr ⟨hx, h1, h2⟩)
  · rintro (rfl | ⟨hx, _⟩ | ⟨hx, _⟩) <;> assumption
theorem card_W (hvW : v ∈ W) : W.card = 1 + (nN G W v).card + (nM G W v).card := by
  conv_lhs => rw [W_eq (G := G) hvW]
  rw [card_union_of_disjoint disjV, card_union_of_disjoint disjNM, card_singleton, add_assoc]
theorem pc_decomp (hvW : v ∈ W) : pc G W W = 2 * (nN G W v).card + pc G (nN G W v) (nN G W v) +
    2 * pc G (nM G W v) (nN G W v) + pc G (nM G W v) (nM G W v) := by
  have hW := W_eq (G := G) hvW
  have h1 : pc G {v} {v} = 0 := by simp [pc, dg]
  have h2 : pc G {v} (nN G W v) = (nN G W v).card := by
    simp only [pc, dg, sum_singleton]
    congr 1; exact filter_true_of_mem fun x hx => (memN.1 hx).2
  have h3 : pc G {v} (nM G W v) = 0 := by
    simp only [pc, dg, sum_singleton, card_eq_zero, filter_eq_empty_iff]
    exact fun x hx => (memM.1 hx).2.2
  have h4 : pc G (nN G W v) {v} = (nN G W v).card := by
    rw [pc_comm, h2]
  have h5 : pc G (nM G W v) {v} = 0 := by rw [pc_comm, h3]
  have h6 : pc G (nN G W v) (nM G W v) = pc G (nM G W v) (nN G W v) := pc_comm _ _
  rw [hW, pc_union_left disjV, pc_union_left disjNM, pc_union_right _ disjV,
    pc_union_right _ disjNM, pc_union_right _ disjV, pc_union_right _ disjNM,
    pc_union_right _ disjV, pc_union_right _ disjNM, h1, h2, h3, h4, h5, h6]
  rw [← hW]
  ring
end Count
theorem split3 (M N : Finset V) :
    M.card = (M.filter (fun x => dg G N x = 1)).card + (M.filter (fun x => 2 ≤ dg G N x)).card +
      (M.filter (fun x => dg G N x = 0)).card := by
  rw [card_eq_sum_ones, card_eq_sum_ones, card_eq_sum_ones, card_eq_sum_ones, sum_filter,
    sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun x _ => by split_ifs <;> omega
theorem sum_ite_const (M : Finset V) (p : V → Prop) [DecidablePred p] (c : ℕ) :
    ∑ x ∈ M, (if p x then c else 0) = (M.filter p).card * c := by
  rw [← sum_filter, sum_const, smul_eq_mul]
theorem okT_of {S : Finset V} {a c : ℕ}
    (h : ∀ s ⊆ S, (∀ x ∈ s, ∀ y ∈ s, ¬ G.Adj x y) → s.card + c ≤ a) :
    okT S.card (a - c) = true := by
  unfold okT
  rcases S.eq_empty_or_nonempty with h0 | ⟨x, hx⟩
  · simp [h0]
  · have := h {x} (by simpa using hx) (by simp)
    simp only [card_singleton] at this
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq]
    right; omega
theorem step (hC : C5F G) {W : Finset V} {v : V} {a : ℕ} (hvW : v ∈ W)
    (hvmax : ∀ x ∈ W, dg G W x ≤ dg G W v) (hI : IB G W a) :
    ∃ M N3 : Finset V, ∃ d i0 y : ℕ, W.card = 1 + d + M.card ∧ M ⊆ W ∧ N3.card + y ≤ M.card ∧
      i0 ≤ d ∧ aA d i0 ≤ a ∧ y + 1 ≤ a ∧
      (∀ s ⊆ M, (∀ x ∈ s, ∀ y ∈ s, ¬ G.Adj x y) → s.card + 1 ≤ a) ∧
      (∀ s ⊆ N3, (∀ x ∈ s, ∀ y ∈ s, ¬ G.Adj x y) → s.card + aA d i0 ≤ a) ∧
      pc G W W ≤ W.card * d ∧
      pc G W W ≤ 2 * d + 2 * (d - i0) + 2 * ((M.card - N3.card - y) + y * max i0 2) + pc G M M ∧
      pc G M M ≤ 2 * (M.card - N3.card - y) + 2 * N3.card * d := by
  set N := nN G W v with hNdef
  set M := nM G W v with hMdef
  set I0 := N.filter (fun x => ¬ 0 < dg G N x) with hI0
  set C1 := M.filter (fun x => dg G N x = 1) with hC1
  set Y := M.filter (fun x => 2 ≤ dg G N x) with hY
  set N3 := M.filter (fun x => dg G N x = 0) with hN3
  set N2 := M.filter (fun x => dg G N x ≠ 0) with hN2
  have hMW : M ⊆ W := filter_subset _ _
  have hNW : N ⊆ W := filter_subset _ _
  have hd : dg G W v = N.card := rfl
  have hsplit : M.card = C1.card + Y.card + N3.card := split3 (G := G) M N
  have hiso : (N.filter (fun x => 0 < dg G N x)).card + I0.card = N.card :=
    card_filter_add_card_filter_not _
  have hindM : ∀ s ⊆ M, (∀ x ∈ s, ∀ y ∈ s, ¬ G.Adj x y) → s.card + 1 ≤ a := by
    intro s hs hi
    have hvs : v ∉ s := fun h => v_ne_M (hs h) rfl
    have := hI (insert v s) (insert_subset hvW (hs.trans hMW)) (by
      intro x hx y hy
      rw [mem_insert] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact G.irrefl
      · exact (memM.1 (hs hy)).2.2
      · exact fun h => (memM.1 (hs hx)).2.2 h.symm
      · exact hi x hx y hy)
    rwa [card_insert_of_notMem hvs] at this
  have hindN3 : ∀ s ⊆ N3, (∀ x ∈ s, ∀ y ∈ s, ¬ G.Adj x y) → s.card + aA N.card I0.card ≤ a := by
    intro s hs hi
    have hsM : s ⊆ M := hs.trans (filter_subset _ _)
    have hs0 : ∀ x ∈ s, dg G N x = 0 := fun x hx => (mem_filter.1 (hs hx)).2
    have hI0N : I0 ⊆ N := filter_subset _ _
    have hI00 : ∀ x ∈ I0, dg G N x = 0 := fun x hx => by
      have := (mem_filter.1 hx).2; omega
    have hdisj : Disjoint s I0 := disjoint_left.2 fun x hx hx' => ne_NM (hI0N hx') (hsM hx) rfl
    have hind : ∀ x ∈ s ∪ I0, ∀ y ∈ s ∪ I0, ¬ G.Adj x y := by
      intro x hx y hy
      rw [mem_union] at hx hy
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact hi x hx y hy
      · exact no_nb (hs0 x hx) (hI0N hy)
      · exact fun h => no_nb (hs0 y hy) (hI0N hx) h.symm
      · exact no_nb (hI00 x hx) (hI0N hy)
    have hsub : s ∪ I0 ⊆ W := union_subset (hsM.trans hMW) (hI0N.trans hNW)
    unfold aA
    split_ifs with hlt
    · obtain ⟨w, hw⟩ : (N.filter (fun x => 0 < dg G N x)).Nonempty := by
        rw [← card_pos]; omega
      rw [mem_filter] at hw
      have hwn : w ∉ s ∪ I0 := by
        rw [mem_union, not_or]
        exact ⟨fun h => ne_NM hw.1 (hsM h) rfl, fun h => by
          have := (mem_filter.1 h).2; omega⟩
      have := hI (insert w (s ∪ I0)) (insert_subset (hNW hw.1) hsub) (by
        intro x hx y hy
        rw [mem_insert] at hx hy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · exact G.irrefl
        · intro h; rw [mem_union] at hy
          rcases hy with hy | hy
          · exact no_nb (hs0 y hy) hw.1 h.symm
          · exact no_nb (hI00 y hy) hw.1 h.symm
        · rw [mem_union] at hx
          rcases hx with hx | hx
          · exact no_nb (hs0 x hx) hw.1
          · exact no_nb (hI00 x hx) hw.1
        · exact hind x hx y hy)
      rw [card_insert_of_notMem hwn, card_union_of_disjoint hdisj] at this
      omega
    · have := hI (s ∪ I0) hsub hind
      rw [card_union_of_disjoint hdisj] at this
      omega
  have hYind : ∀ x ∈ Y, ∀ y ∈ Y, ¬ G.Adj x y := by
    intro x hx y hy hxy
    rw [mem_filter] at hx hy
    exact two_par_iso hC hx.1 hx.2 hy.1 (Nat.ne_of_gt (lt_of_lt_of_le zero_lt_two hy.2)) hxy
  have hYa : Y.card + 1 ≤ a := hindM Y (filter_subset _ _) hYind
  have hA : aA N.card I0.card ≤ a := by
    have := hindN3 ∅ (empty_subset _) (by simp); simpa using this
  have hkk : pc G M N ≤ C1.card + Y.card * max I0.card 2 := by
    have hpt : ∀ x ∈ M, dg G N x ≤ (if dg G N x = 1 then 1 else 0) +
        (if 2 ≤ dg G N x then max I0.card 2 else 0) := by
      intro x hx
      by_cases h3 : 3 ≤ dg G N x
      · have hsub : N.filter (G.Adj x) ⊆ I0 := by
          intro p hp
          rw [mem_filter] at hp ⊢
          refine ⟨hp.1, ?_⟩
          exact Nat.not_lt.2 (le_of_eq (three_par hC hx h3 hp.1 hp.2))
        have := card_le_card hsub
        unfold dg
        split_ifs <;> omega
      · split_ifs <;> omega
    calc pc G M N ≤ ∑ x ∈ M, ((if dg G N x = 1 then 1 else 0) +
          (if 2 ≤ dg G N x then max I0.card 2 else 0)) := sum_le_sum hpt
      _ = C1.card + Y.card * max I0.card 2 := by
          rw [sum_add_distrib, sum_ite_const, sum_ite_const, mul_one]
  have hNN : pc G N N ≤ 2 * (N.card - I0.card) := by
    have := charge N (p4N hC)
    omega
  have hMM : pc G M M ≤ 2 * C1.card + 2 * N3.card * N.card := by
    have hMu : M = N2 ∪ N3 := by
      rw [hN2, hN3, ← filter_or]
      exact (filter_true_of_mem fun x _ => by omega).symm
    have hdj : Disjoint N2 N3 := by
      rw [hN2, hN3]
      exact disjoint_filter.2 fun x _ h1 h2 => h1 h2
    have hN2M : N2 ⊆ M := filter_subset _ _
    have hN3M : N3 ⊆ M := filter_subset _ _
    have e1 : pc G M M = pc G N2 N2 + pc G N2 N3 + pc G N3 M := by
      conv_lhs => rw [hMu]
      rw [pc_union_left hdj, pc_union_right _ hdj, ← hMu]
    have e2 : pc G N2 N3 ≤ pc G N3 M := by
      rw [pc_comm]; exact pc_mono_right _ hN2M
    have e3 : pc G N3 M ≤ N3.card * N.card := by
      refine pc_le_mul fun x hx => ?_
      have hxW : x ∈ W := hMW (hN3M hx)
      exact (card_le_card (filter_subset_filter _ hMW)).trans (hvmax x hxW)
    have e4 : pc G N2 N2 ≤ 2 * C1.card := by
      have hc := charge N2 (p4N2 hC)
      have hsub : N2.filter (fun x => 0 < dg G N2 x) ⊆ C1 := by
        intro x hx
        rw [mem_filter] at hx
        obtain ⟨hxN2, hpos⟩ := hx
        rw [mem_filter] at hxN2
        rw [mem_filter]
        refine ⟨hxN2.1, ?_⟩
        by_contra h1
        obtain ⟨z, hz, hxz⟩ := parent (show dg G N2 x ≠ 0 by omega)
        rw [mem_filter] at hz
        have h2 : 2 ≤ dg G N x := by have := hxN2.2; omega
        exact two_par_iso hC hxN2.1 h2 hz.1 hz.2 hxz
      exact hc.trans (Nat.mul_le_mul_left 2 (card_le_card hsub))
    have hma : 2 * N3.card * N.card = 2 * (N3.card * N.card) := Nat.mul_assoc _ _ _
    omega
  refine ⟨M, N3, N.card, I0.card, Y.card, ?_, hMW, ?_, ?_, hA, hYa, hindM, hindN3, ?_, ?_, ?_⟩
  · exact card_W hvW
  · omega
  · exact card_le_card (filter_subset _ _)
  · exact pc_le_mul hvmax
  · have hdec : pc G W W = 2 * N.card + pc G N N + 2 * pc G M N + pc G M M :=
      pc_decomp (G := G) hvW
    have hc1 : C1.card = M.card - N3.card - Y.card := by omega
    rw [← hc1]
    omega
  · have hc1 : C1.card = M.card - N3.card - Y.card := by omega
    rw [← hc1]; exact hMM
theorem main (hC : C5F G) : ∀ n, n ≤ 17 → ∀ a, a ≤ 5 → ∀ W : Finset V, W.card = n →
    IB G W a → pc G W W ≤ bvT n a := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn a ha W hW hI
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    rw [card_eq_zero] at hW
    subst hW
    simp [pc]
  have hne : W.Nonempty := card_pos.1 (by omega)
  rcases Nat.eq_zero_or_pos a with ha0 | hapos
  · exfalso
    obtain ⟨x, hx⟩ := hne
    have := hI {x} (by simpa using hx) (by simp)
    simp at this
    omega
  obtain ⟨v, hvW, hvmax⟩ := exists_max_image W (dg G W) hne
  obtain ⟨M, N3, d, i0, y, hcard, hMW, hN3y, hi0, hA, hya, hindM, hindN3, hb1, hb2, hb3⟩ :=
    step hC hvW hvmax hI
  have hm : M.card < n := by omega
  have hIM : IB G M (a - 1) := fun s hs hi => by have := hindM s hs hi; omega
  have hMM := ih M.card hm (by omega) (a - 1) (by omega) M rfl hIM
  have ok1 := okT_of hindM
  have ok2 := okT_of hindN3
  have hsp := step_spec (stepOK_all n a (by omega) hn (by omega) ha) (d := d) (i0 := i0)
    (n3 := N3.card) (y := y) (by omega) (by rw [show n - 1 - d = M.card by omega]; exact ok1)
    hi0 hA (by omega) ok2 (by omega) (by omega)
  rw [show n - 1 - d = M.card by omega, show M.card - N3.card - y = M.card - N3.card - y from rfl]
    at hsp
  unfold L2T.val at hsp
  refine le_trans (le_min ?_ ?_) hsp
  · rw [← hW]; exact hb1
  · refine hb2.trans ?_
    have : pc G M M ≤ min (bvT M.card (a - 1)) (2 * (M.card - N3.card - y) + 2 * N3.card * d) :=
      le_min hMM hb3
    omega
theorem twice_edges_le (hfree : ¬ cycleGraph 5 ⊑ G) {a : ℕ} (ha : a ≤ 5)
    (hV : Fintype.card V ≤ 17)
    (hα : ∀ s : Finset V, (∀ x ∈ s, ∀ y ∈ s, ¬ G.Adj x y) → s.card ≤ a) :
    2 * G.edgeFinset.card ≤ bvT (Fintype.card V) a := by
  have h := main (c5f_of_free hfree) _ hV a ha univ card_univ (fun s _ hi => hα s hi)
  rw [← sum_degrees_eq_twice_card_edges]
  refine le_trans (le_of_eq ?_) h
  unfold pc dg
  refine sum_congr rfl fun x _ => ?_
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
theorem edges_le_45 (hfree : ¬ cycleGraph 5 ⊑ G) (hV : Fintype.card V = 17)
    (hα : ∀ s : Finset V, (∀ x ∈ s, ∀ y ∈ s, ¬ G.Adj x y) → s.card ≤ 5) :
    G.edgeFinset.card ≤ 45 := by
  have := twice_edges_le hfree (le_refl 5) hV.le hα
  rw [hV, bvT_17_5] at this
  omega
end L2
end Erdos556N5
end
section
namespace Erdos556N5
open SimpleGraph Finset
def Alpha6 (G : SimpleGraph (Fin 17)) : Prop :=
  ∀ S : Finset (Fin 17), S.card = 7 → ∃ u ∈ S, ∃ v ∈ S, G.Adj u v
namespace L2C
open L2 L2T
def e12 (c1 : Nat) : Nat := min (c1 * (c1 - 1)) (2 * c1)
def score (d i0 q n3 u yI yK bm x2c x1h x32h : Nat) : Nat :=
  let m := 16 - d
  let y := yI + yK
  let c1 := m - n3 - y
  let eN := d - i0 - q
  let K := min (yI * u + 2 * yK) (min (d * d - d - 2 * eN - c1) (y * d))
  let e1 := e12 c1
  let B1 := e1 + n3 * d + x2c
  let B2 := e1 + 2 * x2c + x32h
  let x1s := min x1h (y * d - K)
  2 * d + 2 * eN + 2 * c1 + 2 * K + min bm (min (B1 + x1s) (B2 + 2 * x1s))
def okOne (d i0 t q n3 u yI yK bm : Nat) : Bool :=
  let m := 16 - d
  let y := yI + yK
  let c1 := m - n3 - y
  let eN := d - i0 - q
  let A := d - 2 * t - q
  let a3 := 6 - A
  if d * d < d + 2 * eN + c1 + 2 * y then true
  else if a3 == 1 && n3 == 4 then
    decide (score d i0 q n3 u yI yK bm c1 y 12 ≤ 91)
  else if u ≤ 3 && 2 ≤ yI then
    (List.range (min a3 n3 + 1)).all fun s =>
      (List.range (n3 - s + 1)).all fun tt =>
        decide (score d i0 q n3 u yI yK bm (c1 * n3) (s * yI + tt + yK * n3)
          ((n3 - s) * (n3 - s - 1) + 2 * s * (n3 - s - tt)) ≤ 91)
  else if a3 == 1 && u == 4 && 2 ≤ yI && 1 ≤ n3 then
    decide (score d i0 q n3 u yI yK bm (c1 * n3) (max (2 * n3) (yI + n3 - 1) + yK * n3)
      (n3 * (n3 - 1)) ≤ 91)
  else
    decide (score d i0 q n3 u yI yK bm (c1 * n3) (y * n3) (n3 * (n3 - 1)) ≤ 91)
def okD (d : Nat) : Bool :=
  let m := 16 - d
  let bm := bvT m 5
  (List.range (d + 1)).all fun i0 =>
    (List.range ((d - i0) / 3 + 1)).all fun t =>
      let rem := d - i0 - 3 * t
      (List.range (rem / 2 + 1)).all fun q =>
        if q == 0 && 0 < rem then true
        else
          let A := d - 2 * t - q
          if 6 < A then true
          else
            let a3 := 6 - A
            (List.range (m + 1)).all fun n3 =>
              if (0 < n3 && a3 == 0) || (a3 == 1 && 4 < n3) then true
              else
                let n2 := m - n3
                (List.range (i0 + 1)).all fun u =>
                  (List.range (q + 1)).all fun w =>
                    if w == q && rem != 2 * q then true
                    else
                      (List.range (min 5 n2 + 1)).all fun yI =>
                        if 0 < yI && u < 2 then true
                        else
                          (List.range (min (5 - yI) (n2 - yI) + 1)).all fun yK =>
                            if 0 < yK && w < 1 then true
                            else
                              let y := yI + yK
                              if 6 < y + A - u - w then true
                              else okOne d i0 t q n3 u yI yK bm
set_option maxRecDepth 100000 in
theorem chk6 : okD 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem chk7 : okD 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem chk8 : okD 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem chk9 : okD 9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem chk10_16 : [10, 11, 12, 13, 14, 15, 16].all okD = true := by decide +kernel
theorem okD_all (d : Nat) (h6 : 6 ≤ d) (h16 : d ≤ 16) : okD d = true := by
  have h10 := chk10_16
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h10
  interval_cases d
  · exact chk6
  · exact chk7
  · exact chk8
  · exact chk9
  · exact h10.1
  · exact h10.2.1
  · exact h10.2.2.1
  · exact h10.2.2.2.1
  · exact h10.2.2.2.2.1
  · exact h10.2.2.2.2.2.1
  · exact h10.2.2.2.2.2.2
theorem range_all_apply {n k : Nat} {f : Nat → Bool}
    (h : (List.range n).all f = true) (hk : k < n) : f k = true :=
  List.all_eq_true.1 h k (List.mem_range.2 hk)
theorem okD_spec {d i0 t q n3 u w yI yK : Nat} (hd : okD d = true)
    (hi0 : i0 ≤ d) (ht : 3 * t ≤ d - i0)
    (hq : 2 * q ≤ d - i0 - 3 * t) (hq0 : q = 0 → d - i0 - 3 * t = 0)
    (hA : d - 2 * t - q ≤ 6)
    (hn3 : n3 ≤ 16 - d) (hn30 : 0 < n3 → 6 - (d - 2 * t - q) ≠ 0)
    (hn31 : 6 - (d - 2 * t - q) = 1 → n3 ≤ 4)
    (hu : u ≤ i0) (hw : w ≤ q) (hwq : w = q → d - i0 - 3 * t = 2 * q)
    (hyI : yI ≤ 16 - d - n3) (hyIu : 0 < yI → 2 ≤ u)
    (hyK : yK ≤ 16 - d - n3 - yI) (hyKw : 0 < yK → 1 ≤ w)
    (hy5 : yI + yK ≤ 5) (hs4 : yI + yK + (d - 2 * t - q) - u - w ≤ 6) :
    okOne d i0 t q n3 u yI yK (bvT (16 - d) 5) = true := by
  unfold okD at hd
  dsimp only at hd
  have h1 := range_all_apply hd (k := i0) (by omega)
  have h2 := range_all_apply h1 (k := t) (by omega)
  have h3 := range_all_apply h2 (k := q) (by omega)
  have hq0b : (q == 0 && decide (0 < d - i0 - 3 * t)) = false := by
    by_cases hq' : q = 0
    · have := hq0 hq'; simp [hq', this]
    · simp [hq']
  rw [hq0b, if_neg Bool.false_ne_true] at h3
  rw [if_neg (by omega : ¬ (6 < d - 2 * t - q))] at h3
  have h4 := range_all_apply h3 (k := n3) (by omega)
  have hn3b : ((decide (0 < n3) && (6 - (d - 2 * t - q) == 0)) ||
      ((6 - (d - 2 * t - q) == 1) && decide (4 < n3))) = false := by
    have ha : (decide (0 < n3) && (6 - (d - 2 * t - q) == 0)) = false := by
      by_cases hc1 : 0 < n3
      · simp [hc1, hn30 hc1]
      · simp [hc1]
    have hb : ((6 - (d - 2 * t - q) == 1) && decide (4 < n3)) = false := by
      by_cases hc2 : 6 - (d - 2 * t - q) = 1
      · have := hn31 hc2; simp [hc2, show ¬ (4 < n3) by omega]
      · simp [hc2]
    rw [ha, hb]; rfl
  rw [hn3b, if_neg Bool.false_ne_true] at h4
  have h5 := range_all_apply h4 (k := u) (by omega)
  have h6 := range_all_apply h5 (k := w) (by omega)
  have hwb : ((w == q) && (d - i0 - 3 * t != 2 * q)) = false := by
    by_cases hc : w = q
    · have := hwq hc; simp [hc, this]
    · simp [hc]
  rw [hwb, if_neg Bool.false_ne_true] at h6
  have h7 := range_all_apply h6 (k := yI) (by omega)
  have hyIb : (decide (0 < yI) && decide (u < 2)) = false := by
    by_cases hc : 0 < yI
    · have := hyIu hc; simp [hc, show ¬ u < 2 by omega]
    · simp [hc]
  rw [hyIb, if_neg Bool.false_ne_true] at h7
  have h8 := range_all_apply h7 (k := yK) (by omega)
  have hyKb : (decide (0 < yK) && decide (w < 1)) = false := by
    by_cases hc : 0 < yK
    · have := hyKw hc; simp [hc, show ¬ w < 1 by omega]
    · simp [hc]
  rw [hyKb, if_neg Bool.false_ne_true] at h8
  rw [if_neg (by omega : ¬ (6 < yI + yK + (d - 2 * t - q) - u - w))] at h8
  exact h8
theorem okOne_case1 {d i0 t q n3 u yI yK bm : Nat}
    (h : okOne d i0 t q n3 u yI yK bm = true)
    (hN : d + 2 * (d - i0 - q) + (16 - d - n3 - (yI + yK)) + 2 * (yI + yK) ≤ d * d)
    (ha3 : 6 - (d - 2 * t - q) = 1) (hn3 : n3 = 4) :
    score d i0 q n3 u yI yK bm (16 - d - n3 - (yI + yK)) (yI + yK) 12 ≤ 91 := by
  unfold okOne at h; dsimp only at h
  rw [if_neg (by omega)] at h
  have hb : ((6 - (d - 2 * t - q) == 1) && (n3 == 4)) = true := by rw [ha3, hn3]; rfl
  rw [hb, if_pos rfl] at h
  exact of_decide_eq_true h
theorem okOne_case2 {d i0 t q n3 u yI yK bm s tt : Nat}
    (h : okOne d i0 t q n3 u yI yK bm = true)
    (hN : d + 2 * (d - i0 - q) + (16 - d - n3 - (yI + yK)) + 2 * (yI + yK) ≤ d * d)
    (hnc1 : ¬ (6 - (d - 2 * t - q) = 1 ∧ n3 = 4))
    (hu3 : u ≤ 3) (hy2 : 2 ≤ yI)
    (hs : s ≤ min (6 - (d - 2 * t - q)) n3) (htt : tt ≤ n3 - s) :
    score d i0 q n3 u yI yK bm ((16 - d - n3 - (yI + yK)) * n3) (s * yI + tt + yK * n3)
      ((n3 - s) * (n3 - s - 1) + 2 * s * (n3 - s - tt)) ≤ 91 := by
  unfold okOne at h; dsimp only at h
  rw [if_neg (by omega)] at h
  have hb1 : ((6 - (d - 2 * t - q) == 1) && (n3 == 4)) = false := by
    by_cases h1 : 6 - (d - 2 * t - q) = 1
    · have h2 : n3 ≠ 4 := fun e => hnc1 ⟨h1, e⟩
      simp [h1, h2]
    · simp [h1]
  rw [hb1, if_neg Bool.false_ne_true] at h
  have hb2 : (decide (u ≤ 3) && decide (2 ≤ yI)) = true := by
    rw [decide_eq_true hu3, decide_eq_true hy2]; rfl
  rw [hb2, if_pos rfl] at h
  have h1 := range_all_apply h (k := s) (by omega)
  have h2 := range_all_apply h1 (k := tt) (by omega)
  exact of_decide_eq_true h2
theorem okOne_case3 {d i0 t q n3 u yI yK bm : Nat}
    (h : okOne d i0 t q n3 u yI yK bm = true)
    (hN : d + 2 * (d - i0 - q) + (16 - d - n3 - (yI + yK)) + 2 * (yI + yK) ≤ d * d)
    (hnc1 : ¬ (6 - (d - 2 * t - q) = 1 ∧ n3 = 4))
    (ha3 : 6 - (d - 2 * t - q) = 1) (hu4 : u = 4) (hy2 : 2 ≤ yI) (hn3 : 1 ≤ n3) :
    score d i0 q n3 u yI yK bm ((16 - d - n3 - (yI + yK)) * n3)
      (max (2 * n3) (yI + n3 - 1) + yK * n3) (n3 * (n3 - 1)) ≤ 91 := by
  unfold okOne at h; dsimp only at h
  rw [if_neg (by omega)] at h
  have hb1 : ((6 - (d - 2 * t - q) == 1) && (n3 == 4)) = false := by
    by_cases h1 : 6 - (d - 2 * t - q) = 1
    · have h2 : n3 ≠ 4 := fun e => hnc1 ⟨h1, e⟩
      simp [h1, h2]
    · simp [h1]
  rw [hb1, if_neg Bool.false_ne_true] at h
  have hb2 : (decide (u ≤ 3) && decide (2 ≤ yI)) = false := by
    rw [hu4]; rfl
  rw [hb2, if_neg Bool.false_ne_true] at h
  have hb3 : ((((6 - (d - 2 * t - q) == 1) && (u == 4)) && decide (2 ≤ yI)) &&
      decide (1 ≤ n3)) = true := by
    rw [ha3, hu4, decide_eq_true hy2, decide_eq_true hn3]; rfl
  rw [hb3, if_pos rfl] at h
  exact of_decide_eq_true h
theorem okOne_case4 {d i0 t q n3 u yI yK bm : Nat}
    (h : okOne d i0 t q n3 u yI yK bm = true)
    (hN : d + 2 * (d - i0 - q) + (16 - d - n3 - (yI + yK)) + 2 * (yI + yK) ≤ d * d)
    (hnc1 : ¬ (6 - (d - 2 * t - q) = 1 ∧ n3 = 4))
    (hnc2 : ¬ (u ≤ 3 ∧ 2 ≤ yI))
    (hnc3 : ¬ (6 - (d - 2 * t - q) = 1 ∧ u = 4 ∧ 2 ≤ yI ∧ 1 ≤ n3)) :
    score d i0 q n3 u yI yK bm ((16 - d - n3 - (yI + yK)) * n3)
      ((yI + yK) * n3) (n3 * (n3 - 1)) ≤ 91 := by
  unfold okOne at h; dsimp only at h
  rw [if_neg (by omega)] at h
  have hb1 : ((6 - (d - 2 * t - q) == 1) && (n3 == 4)) = false := by
    by_cases h1 : 6 - (d - 2 * t - q) = 1
    · have h2 : n3 ≠ 4 := fun e => hnc1 ⟨h1, e⟩
      simp [h1, h2]
    · simp [h1]
  rw [hb1, if_neg Bool.false_ne_true] at h
  have hb2 : (decide (u ≤ 3) && decide (2 ≤ yI)) = false := by
    by_cases h1 : u ≤ 3
    · have h2 : ¬ (2 ≤ yI) := fun e => hnc2 ⟨h1, e⟩
      simp [h1, h2]
    · simp [h1]
  rw [hb2, if_neg Bool.false_ne_true] at h
  have hb3 : ((((6 - (d - 2 * t - q) == 1) && (u == 4)) && decide (2 ≤ yI)) &&
      decide (1 ≤ n3)) = false := by
    by_cases h1 : 6 - (d - 2 * t - q) = 1
    · by_cases h2 : u = 4
      · by_cases h3 : 2 ≤ yI
        · have h4 : ¬ (1 ≤ n3) := fun e => hnc3 ⟨h1, h2, h3, e⟩
          simp [h1, h2, h3, h4]
        · simp [h1, h2, h3]
      · simp [h1, h2]
    · simp [h1]
  rw [hb3, if_neg Bool.false_ne_true] at h
  exact of_decide_eq_true h
theorem score_sound {d i0 q n3 u yI yK bm x2c x1h x32h tot kY eM e1 x1 x2 x32 : Nat}
    (htot : tot = 2 * d + 2 * (d - i0 - q) + 2 * (16 - d - n3 - (yI + yK)) + 2 * kY + eM)
    (hkY_ub : kY ≤ yI * u + 2 * yK)
    (hNcap : d + 2 * (d - i0 - q) + (16 - d - n3 - (yI + yK)) + kY ≤ d * d)
    (hYcap : kY + x1 ≤ (yI + yK) * d)
    (hx1 : x1 ≤ x1h)
    (heM_bm : eM ≤ bm)
    (heM_eq : eM = e1 + 2 * x1 + 2 * x2 + x32)
    (he1 : e1 ≤ e12 (16 - d - n3 - (yI + yK)))
    (hx2 : x2 ≤ x2c)
    (hx32 : x32 ≤ x32h)
    (hN3cap : x1 + x2 + x32 ≤ n3 * d) :
    tot ≤ score d i0 q n3 u yI yK bm x2c x1h x32h := by
  unfold score
  dsimp only
  omega
section Helpers
variable {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
theorem pc_self_le [Fintype V] [DecidableEq V] (S : Finset V) :
    pc G S S ≤ S.card * (S.card - 1) := by
  refine pc_le_mul fun x hx => ?_
  have hsub : S.filter (G.Adj x) ⊆ S.erase x := by
    intro y hy
    rw [mem_filter] at hy
    exact mem_erase.2 ⟨(G.ne_of_adj hy.2).symm, hy.1⟩
  exact (card_le_card hsub).trans (by rw [card_erase_of_mem hx])
theorem pc_le_card_mul [Fintype V] [DecidableEq V] (A B : Finset V) :
    pc G A B ≤ A.card * B.card :=
  pc_le_mul fun _ _ => card_le_card (filter_subset _ _)
theorem pc_zero_of (A B : Finset V) (h : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y) : pc G A B = 0 := by
  unfold pc dg
  refine sum_eq_zero fun x hx => ?_
  rw [card_eq_zero, filter_eq_empty_iff]
  exact fun y hy => h x hx y hy
theorem pc_eq_mul_of {A B : Finset V} {c : ℕ} (h : ∀ x ∈ A, dg G B x = c) :
    pc G A B = A.card * c := by
  unfold pc
  rw [sum_congr rfl h, sum_const, smul_eq_mul]
theorem pc_filter_eq {A B C : Finset V} (hCB : C ⊆ B)
    (h : ∀ x ∈ A, ∀ y ∈ B, G.Adj x y → y ∈ C) : pc G A B = pc G A C := by
  unfold pc dg
  refine sum_congr rfl fun x hx => congrArg card ?_
  ext y
  simp only [mem_filter]
  exact ⟨fun ⟨hyB, hadj⟩ => ⟨h x hx y hyB hadj, hadj⟩, fun ⟨hyC, hadj⟩ => ⟨hCB hyC, hadj⟩⟩
theorem dg_sub_eq {B C : Finset V} {x : V} (hCB : C ⊆ B)
    (h : ∀ y ∈ B, G.Adj x y → y ∈ C) : dg G B x = dg G C x := by
  unfold dg
  congr 1
  ext y
  simp only [mem_filter]
  exact ⟨fun ⟨hyB, hadj⟩ => ⟨h y hyB hadj, hadj⟩, fun ⟨hyC, hadj⟩ => ⟨hCB hyC, hadj⟩⟩
theorem alpha1_adj [DecidableEq V] {S : Finset V} (h1 : IB G S 1) {x y : V}
    (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) : G.Adj x y := by
  by_contra hna
  have hsub : ({x, y} : Finset V) ⊆ S := by
    intro z hz; rw [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
  have hind : ∀ a ∈ ({x, y} : Finset V), ∀ b ∈ ({x, y} : Finset V), ¬ G.Adj a b := by
    intro a ha b hb
    rw [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact G.irrefl
    · exact hna
    · exact fun h => hna h.symm
    · exact G.irrefl
  have hc := h1 {x, y} hsub hind
  rw [card_pair hne] at hc
  omega
theorem alpha1_le4 [Fintype V] [DecidableEq V] (hC : C5F G) {S : Finset V} (h1 : IB G S 1) :
    S.card ≤ 4 := by
  by_contra hc
  have h5 : 5 ≤ S.card := by omega
  obtain ⟨x0, hx0⟩ := card_pos.1 (by omega : 0 < S.card)
  obtain ⟨x1, hx1⟩ := card_pos.1 (by rw [card_erase_of_mem hx0]; omega : 0 < (S.erase x0).card)
  have h10 : x1 ≠ x0 := (mem_erase.1 hx1).1
  have hx1S : x1 ∈ S := (mem_erase.1 hx1).2
  set S2 := (S.erase x0).erase x1
  obtain ⟨x2, hx2⟩ := card_pos.1 (by
    rw [card_erase_of_mem hx1, card_erase_of_mem hx0]; omega : 0 < S2.card)
  have h21 : x2 ≠ x1 := (mem_erase.1 hx2).1
  have hx2' := (mem_erase.1 hx2).2
  have h20 : x2 ≠ x0 := (mem_erase.1 hx2').1
  have hx2S : x2 ∈ S := (mem_erase.1 hx2').2
  set S3 := S2.erase x2
  obtain ⟨x3, hx3⟩ := card_pos.1 (by
    rw [card_erase_of_mem hx2, card_erase_of_mem hx1, card_erase_of_mem hx0]; omega : 0 < S3.card)
  have h32 : x3 ≠ x2 := (mem_erase.1 hx3).1
  have hx3' := (mem_erase.1 hx3).2
  have h31 : x3 ≠ x1 := (mem_erase.1 hx3').1
  have hx3'' := (mem_erase.1 hx3').2
  have h30 : x3 ≠ x0 := (mem_erase.1 hx3'').1
  have hx3S : x3 ∈ S := (mem_erase.1 hx3'').2
  set S4 := S3.erase x3
  obtain ⟨x4, hx4⟩ := card_pos.1 (by
    rw [card_erase_of_mem hx3, card_erase_of_mem hx2, card_erase_of_mem hx1,
      card_erase_of_mem hx0]; omega : 0 < S4.card)
  have h43 : x4 ≠ x3 := (mem_erase.1 hx4).1
  have hx4' := (mem_erase.1 hx4).2
  have h42 : x4 ≠ x2 := (mem_erase.1 hx4').1
  have hx4'' := (mem_erase.1 hx4').2
  have h41 : x4 ≠ x1 := (mem_erase.1 hx4'').1
  have hx4''' := (mem_erase.1 hx4'').2
  have h40 : x4 ≠ x0 := (mem_erase.1 hx4''').1
  have hx4S : x4 ∈ S := (mem_erase.1 hx4''').2
  exact hC x0 x1 x2 x3 x4
    (nd5 h10.symm h20.symm h30.symm h40.symm h21.symm h31.symm h41.symm h32.symm h42.symm h43.symm)
    (alpha1_adj h1 hx0 hx1S h10.symm) (alpha1_adj h1 hx1S hx2S h21.symm)
    (alpha1_adj h1 hx2S hx3S h32.symm) (alpha1_adj h1 hx3S hx4S h43.symm)
    (alpha1_adj h1 hx4S hx0 h40)
theorem k4p [Fintype V] [DecidableEq V] (hC : C5F G) {S : Finset V} (h1 : IB G S 1)
    (h4 : S.card = 4) {x : V} (hx : x ∉ S) : dg G S x ≤ 1 := by
  by_contra hc
  have h2 : 2 ≤ (S.filter (G.Adj x)).card := by unfold dg at hc; omega
  obtain ⟨z1, hz1F⟩ := card_pos.1 (by omega : 0 < (S.filter (G.Adj x)).card)
  obtain ⟨z2, hz2F, hz21⟩ := exists_mem_ne (by omega : 1 < (S.filter (G.Adj x)).card) z1
  rw [mem_filter] at hz1F hz2F
  have hz2e : z2 ∈ S.erase z1 := mem_erase.2 ⟨hz21, hz2F.1⟩
  set R := (S.erase z1).erase z2
  have hR : R.card = 2 := by rw [card_erase_of_mem hz2e, card_erase_of_mem hz1F.1]; omega
  obtain ⟨z3, hz3R⟩ := card_pos.1 (by omega : 0 < R.card)
  obtain ⟨z4, hz4R, hz43⟩ := exists_mem_ne (by omega : 1 < R.card) z3
  have h32 : z3 ≠ z2 := (mem_erase.1 hz3R).1
  have h31 : z3 ≠ z1 := (mem_erase.1 (mem_erase.1 hz3R).2).1
  have hz3S : z3 ∈ S := (mem_erase.1 (mem_erase.1 hz3R).2).2
  have h42 : z4 ≠ z2 := (mem_erase.1 hz4R).1
  have h41 : z4 ≠ z1 := (mem_erase.1 (mem_erase.1 hz4R).2).1
  have hz4S : z4 ∈ S := (mem_erase.1 (mem_erase.1 hz4R).2).2
  have hx1 : x ≠ z1 := fun h => hx (h ▸ hz1F.1)
  have hx2 : x ≠ z2 := fun h => hx (h ▸ hz2F.1)
  have hx3 : x ≠ z3 := fun h => hx (h ▸ hz3S)
  have hx4 : x ≠ z4 := fun h => hx (h ▸ hz4S)
  exact hC x z1 z3 z4 z2
    (nd5 hx1 hx3 hx4 hx2 h31.symm h41.symm hz21.symm hz43.symm h32 h42)
    hz1F.2 (alpha1_adj h1 hz1F.1 hz3S h31.symm)
    (alpha1_adj h1 hz3S hz4S hz43.symm) (alpha1_adj h1 hz4S hz2F.1 h42) hz2F.2.symm
def cl [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (N : Finset V) (x : V) : Finset V :=
  insert x (N.filter (G.Adj x))
def nI0 (G : SimpleGraph V) [DecidableRel G.Adj] (N : Finset V) : Finset V :=
  N.filter (fun x => dg G N x = 0)
def nTV (G : SimpleGraph V) [DecidableRel G.Adj] (N : Finset V) : Finset V :=
  N.filter (fun x => 2 ≤ dg G N x ∧ ∃ y ∈ N, G.Adj x y ∧ 2 ≤ dg G N y)
def nK2V (G : SimpleGraph V) [DecidableRel G.Adj] (N : Finset V) : Finset V :=
  N.filter (fun x => dg G N x = 1 ∧ ∀ y ∈ N, G.Adj x y → dg G N y = 1)
def nCs [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (N : Finset V) : Finset V :=
  N.filter (fun x => 2 ≤ dg G N x ∧ x ∉ nTV G N)
def nLs [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (N : Finset V) : Finset V :=
  N.filter (fun x => dg G N x = 1 ∧ x ∉ nK2V G N)
def nTris [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (N : Finset V) :
    Finset (Finset V) :=
  (nTV G N).image (cl G N)
def nK2s [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (N : Finset V) :
    Finset (Finset V) :=
  (nK2V G N).image (cl G N)
theorem mem_nI0 {N : Finset V} {x : V} : x ∈ nI0 G N ↔ x ∈ N ∧ dg G N x = 0 := mem_filter
theorem mem_nTV {N : Finset V} {x : V} :
    x ∈ nTV G N ↔ x ∈ N ∧ 2 ≤ dg G N x ∧ ∃ y ∈ N, G.Adj x y ∧ 2 ≤ dg G N y := mem_filter
theorem mem_nK2V {N : Finset V} {x : V} :
    x ∈ nK2V G N ↔ x ∈ N ∧ dg G N x = 1 ∧ ∀ y ∈ N, G.Adj x y → dg G N y = 1 := mem_filter
theorem mem_nCs [DecidableEq V] {N : Finset V} {x : V} :
    x ∈ nCs G N ↔ x ∈ N ∧ 2 ≤ dg G N x ∧ x ∉ nTV G N := mem_filter
theorem mem_nLs [DecidableEq V] {N : Finset V} {x : V} :
    x ∈ nLs G N ↔ x ∈ N ∧ dg G N x = 1 ∧ x ∉ nK2V G N := mem_filter
theorem p4_adj_ge2 [DecidableEq V] {N : Finset V}
    (hP : ∀ x ∈ N, ∀ y ∈ N, ∀ x' ∈ N, ∀ y' ∈ N, G.Adj x y → G.Adj x x' → G.Adj y y' →
      x' ≠ y → y' ≠ x → x' ≠ y' → False)
    {x y : V} (hx : x ∈ N) (hy : y ∈ N) (hxy : G.Adj x y)
    (hdx : 2 ≤ dg G N x) (hdy : 2 ≤ dg G N y) :
    ∃ z ∈ N, z ≠ x ∧ z ≠ y ∧ G.Adj x z ∧ G.Adj y z ∧
      N.filter (G.Adj x) = {y, z} ∧ N.filter (G.Adj y) = {x, z} ∧
      N.filter (G.Adj z) = {x, y} := by
  obtain ⟨z, hzF, hzy⟩ := exists_mem_ne (show 1 < (N.filter (G.Adj x)).card from hdx) y
  rw [mem_filter] at hzF
  have hzx : z ≠ x := (G.ne_of_adj hzF.2).symm
  have hsubY : N.filter (G.Adj y) ⊆ {x, z} := by
    intro w hw
    rw [mem_filter] at hw
    rw [mem_insert, mem_singleton]
    by_contra hne
    push Not at hne
    exact hP x hx y hy z hzF.1 w hw.1 hxy hzF.2 hw.2 hzy hne.1 (Ne.symm hne.2)
  have hYz : z ∈ N.filter (G.Adj y) := by
    by_contra hnz
    have hsubX : N.filter (G.Adj y) ⊆ {x} := by
      intro w hw
      have := hsubY hw
      rw [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl
      · exact mem_singleton.2 rfl
      · exact absurd hw hnz
    have := card_le_card hsubX
    rw [card_singleton] at this
    unfold dg at hdy; omega
  have hyz : G.Adj y z := (mem_filter.1 hYz).2
  have hNy : N.filter (G.Adj y) = {x, z} := by
    refine Subset.antisymm hsubY ?_
    intro w hw
    rw [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact mem_filter.2 ⟨hx, hxy.symm⟩
    · exact hYz
  have hNx : N.filter (G.Adj x) = {y, z} := by
    refine Subset.antisymm ?_ ?_
    · intro w hw
      rw [mem_filter] at hw
      rw [mem_insert, mem_singleton]
      by_contra hne
      push Not at hne
      exact hP x hx y hy w hw.1 z hzF.1 hxy hw.2 hyz hne.1 hzx hne.2
    · intro w hw
      rw [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact mem_filter.2 ⟨hy, hxy⟩
      · exact mem_filter.2 ⟨hzF.1, hzF.2⟩
  have hNz : N.filter (G.Adj z) = {x, y} := by
    refine Subset.antisymm ?_ ?_
    · intro w hw
      rw [mem_filter] at hw
      rw [mem_insert, mem_singleton]
      by_contra hne
      push Not at hne
      exact hP z hzF.1 x hx w hw.1 y hy hzF.2.symm hw.2 hxy hne.1 hzy.symm hne.2
    · intro w hw
      rw [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact mem_filter.2 ⟨hx, hzF.2.symm⟩
      · exact mem_filter.2 ⟨hy, hyz.symm⟩
  exact ⟨z, hzF.1, hzx, hzy, hzF.2, hyz, hNx, hNy, hNz⟩
theorem card_eq_mul_image_card [DecidableEq V] {S : Finset V} {f : V → Finset V} {k : ℕ}
    (hmem : ∀ x ∈ S, x ∈ f x)
    (hsub : ∀ x ∈ S, f x ⊆ S)
    (heq : ∀ x ∈ S, ∀ y ∈ f x, f y = f x)
    (hcard : ∀ x ∈ S, (f x).card = k) :
    S.card = k * (S.image f).card := by
  have hbi : S = (S.image f).biUnion id := by
    ext x
    simp only [mem_biUnion, mem_image, id_eq]
    constructor
    · intro hx; exact ⟨f x, ⟨x, hx, rfl⟩, hmem x hx⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, hxy⟩; exact hsub y hy hxy
  have hdisj : Set.PairwiseDisjoint (↑(S.image f) : Set (Finset V)) id := by
    intro A hA B hB hAB
    rw [mem_coe, mem_image] at hA hB
    rcases hA with ⟨x, hx, rfl⟩
    rcases hB with ⟨y, hy, rfl⟩
    rw [Function.onFun, id_eq, id_eq, Finset.disjoint_left]
    intro z hzx hzy
    exact hAB ((heq x hx z hzx).symm.trans (heq y hy z hzy))
  conv_lhs => rw [hbi]
  rw [card_biUnion hdisj]
  simp only [id_eq]
  have hsum : ∑ A ∈ S.image f, A.card = ∑ _A ∈ S.image f, k := by
    refine sum_congr rfl fun A hA => ?_
    rw [mem_image] at hA
    rcases hA with ⟨x, hx, rfl⟩
    exact hcard x hx
  rw [hsum, sum_const, smul_eq_mul, mul_comm]
theorem p4_struct [Fintype V] [LinearOrder V] {N : Finset V}
    (hP : ∀ x ∈ N, ∀ y ∈ N, ∀ x' ∈ N, ∀ y' ∈ N, G.Adj x y → G.Adj x x' → G.Adj y y' →
      x' ≠ y → y' ≠ x → x' ≠ y' → False) :
    (nI0 G N).card + 3 * (nTris G N).card + 2 * (nK2s G N).card +
      (nCs G N).card + (nLs G N).card = N.card ∧
    2 * (nCs G N).card ≤ (nLs G N).card ∧
    ((nCs G N).card = 0 → (nLs G N).card = 0) ∧
    pc G N N = 2 * (N.card - (nI0 G N).card - ((nK2s G N).card + (nCs G N).card)) ∧
    (∀ U ⊆ nI0 G N, ∀ WK ⊆ nK2s G N,
      ∃ S ⊆ N, S.card = N.card - 2 * (nTris G N).card - ((nK2s G N).card + (nCs G N).card) -
          U.card - WK.card ∧
        (∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) ∧
        (∀ x ∈ S, x ∉ U ∧ ∀ E ∈ WK, x ∉ E)) := by
  set I0 := nI0 G N
  set TV := nTV G N
  set K2V := nK2V G N
  set Cs := nCs G N
  set Ls := nLs G N
  set tris := nTris G N
  set k2s := nK2s G N
  have hTV_cl : ∀ x ∈ TV, (cl G N x).card = 3 ∧ cl G N x ⊆ TV ∧
      (∀ y ∈ cl G N x, cl G N y = cl G N x) ∧ dg G N x = 2 := by
    intro x hx
    rcases mem_nTV.1 hx with ⟨hxN, hdx, y, hyN, hxy, hdy⟩
    obtain ⟨z, hzN, hzx, hzy, hxz, hyz, hNx, hNy, hNz⟩ := p4_adj_ge2 hP hxN hyN hxy hdx hdy
    have hxyne : x ≠ y := G.ne_of_adj hxy
    have hdx2 : dg G N x = 2 := by unfold dg; rw [hNx, card_pair hzy.symm]
    have hdy2 : dg G N y = 2 := by unfold dg; rw [hNy, card_pair hzx.symm]
    have hdz2 : dg G N z = 2 := by unfold dg; rw [hNz, card_pair hxyne]
    have hclx : cl G N x = {x, y, z} := by unfold cl; rw [hNx]
    have hcly : cl G N y = {x, y, z} := by
      unfold cl; rw [hNy]; ext u; simp [or_left_comm]
    have hclz : cl G N z = {x, y, z} := by
      unfold cl; rw [hNz]; ext u; simp [or_comm, or_left_comm]
    have hxTV : x ∈ TV := mem_nTV.2 ⟨hxN, by omega, y, hyN, hxy, by omega⟩
    have hyTV : y ∈ TV := mem_nTV.2 ⟨hyN, by omega, x, hxN, hxy.symm, by omega⟩
    have hzTV : z ∈ TV := mem_nTV.2 ⟨hzN, by omega, x, hxN, hxz.symm, by omega⟩
    refine ⟨?_, ?_, ?_, hdx2⟩
    · rw [hclx, card_insert_of_notMem (by simp [hxyne, hzx.symm]), card_pair hzy.symm]
    · intro u hu; rw [hclx, mem_insert, mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> assumption
    · intro u hu; rw [hclx, mem_insert, mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · rfl
      · rw [hcly, hclx]
      · rw [hclz, hclx]
  have hTV_card : TV.card = 3 * tris.card :=
    card_eq_mul_image_card (fun x _ => mem_insert_self _ _) (fun x hx => (hTV_cl x hx).2.1)
      (fun x hx => (hTV_cl x hx).2.2.1) (fun x hx => (hTV_cl x hx).1)
  have hpcTV : pc G TV N = 2 * TV.card := by
    rw [pc_eq_mul_of (fun x hx => (hTV_cl x hx).2.2.2), mul_comm]
  have hK2_cl : ∀ x ∈ K2V, (cl G N x).card = 2 ∧ cl G N x ⊆ K2V ∧
      (∀ y ∈ cl G N x, cl G N y = cl G N x) ∧ dg G N x = 1 := by
    intro x hx
    rcases mem_nK2V.1 hx with ⟨hxN, hdx1, hall⟩
    obtain ⟨y, hyF⟩ := card_pos.1 (by unfold dg at hdx1; omega : 0 < (N.filter (G.Adj x)).card)
    have hNx : N.filter (G.Adj x) = {y} :=
      (card_eq_one.1 hdx1).elim fun w hw => by
        have : y = w := mem_singleton.1 (hw ▸ hyF); subst this; exact hw
    rw [mem_filter] at hyF
    have hxy : G.Adj x y := hyF.2
    have hxyne : x ≠ y := G.ne_of_adj hxy
    have hdy1 : dg G N y = 1 := hall y hyF.1 hxy
    have hNy : N.filter (G.Adj y) = {x} :=
      (card_eq_one.1 hdy1).elim fun w hw => by
        have hxF : x ∈ N.filter (G.Adj y) := mem_filter.2 ⟨hxN, hxy.symm⟩
        have : x = w := mem_singleton.1 (hw ▸ hxF); subst this; exact hw
    have hyK2 : y ∈ K2V := by
      refine mem_nK2V.2 ⟨hyF.1, hdy1, fun z hz hyz => ?_⟩
      have : z = x := mem_singleton.1 (hNy ▸ mem_filter.2 ⟨hz, hyz⟩)
      subst this; exact hdx1
    have hxK2 : x ∈ K2V := mem_nK2V.2 ⟨hxN, hdx1, hall⟩
    have hclx : cl G N x = {x, y} := by unfold cl; rw [hNx]
    have hcly : cl G N y = {x, y} := by unfold cl; rw [hNy]; ext u; simp [or_comm]
    refine ⟨?_, ?_, ?_, hdx1⟩
    · rw [hclx, card_pair hxyne]
    · intro u hu; rw [hclx, mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl <;> assumption
    · intro u hu; rw [hclx, mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl
      · rfl
      · rw [hcly, hclx]
  have hK2_card : K2V.card = 2 * k2s.card :=
    card_eq_mul_image_card (fun x _ => mem_insert_self _ _) (fun x hx => (hK2_cl x hx).2.1)
      (fun x hx => (hK2_cl x hx).2.2.1) (fun x hx => (hK2_cl x hx).1)
  have hpcK2 : pc G K2V N = K2V.card := by
    rw [pc_eq_mul_of (fun x hx => (hK2_cl x hx).2.2.2), mul_one]
  have hI0N : I0 ⊆ N := filter_subset _ _
  have hTVN : TV ⊆ N := filter_subset _ _
  have hK2N : K2V ⊆ N := fun _ hx => (mem_nK2V.1 hx).1
  have hCsN : Cs ⊆ N := filter_subset _ _
  have hLsN : Ls ⊆ N := filter_subset _ _
  have hNpart : N = I0 ∪ (TV ∪ (K2V ∪ (Cs ∪ Ls))) := by
    ext x
    simp only [mem_union, I0, TV, K2V, Cs, Ls, mem_nI0, mem_nTV, mem_nK2V, mem_nCs, mem_nLs]
    constructor
    · intro hx
      by_cases h0 : dg G N x = 0
      · exact Or.inl ⟨hx, h0⟩
      · by_cases h1 : dg G N x = 1
        · by_cases hk : ∀ y ∈ N, G.Adj x y → dg G N y = 1
          · exact Or.inr (Or.inr (Or.inl ⟨hx, h1, hk⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hx, h1, fun h => hk h.2.2⟩)))
        · have h2 : 2 ≤ dg G N x := by omega
          by_cases ht' : ∃ y ∈ N, G.Adj x y ∧ 2 ≤ dg G N y
          · exact Or.inr (Or.inl ⟨hx, h2, ht'⟩)
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hx, h2, fun h => ht' h.2.2⟩)))
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hd_CsLs : Disjoint Cs Ls := Finset.disjoint_left.2 fun x h1 h2 => by
    have := (mem_nCs.1 h1).2.1; have := (mem_nLs.1 h2).2.1; omega
  have hd_K2CL : Disjoint K2V (Cs ∪ Ls) := Finset.disjoint_left.2 fun x h1 h2 => by
    rw [mem_union] at h2
    rcases h2 with h2 | h2
    · have := (mem_nK2V.1 h1).2.1; have := (mem_nCs.1 h2).2.1; omega
    · exact (mem_nLs.1 h2).2.2 h1
  have hd_TVKCL : Disjoint TV (K2V ∪ (Cs ∪ Ls)) := Finset.disjoint_left.2 fun x h1 h2 => by
    rw [mem_union, mem_union] at h2
    rcases h2 with h2 | h2 | h2
    · have := (mem_nTV.1 h1).2.1; have := (mem_nK2V.1 h2).2.1; omega
    · exact (mem_nCs.1 h2).2.2 h1
    · have := (mem_nTV.1 h1).2.1; have := (mem_nLs.1 h2).2.1; omega
  have hd_I0rest : Disjoint I0 (TV ∪ (K2V ∪ (Cs ∪ Ls))) := Finset.disjoint_left.2 fun x h1 h2 => by
    rw [mem_union, mem_union, mem_union] at h2
    have h0 := (mem_nI0.1 h1).2
    rcases h2 with h2 | h2 | h2 | h2
    · have := (mem_nTV.1 h2).2.1; omega
    · have := (mem_nK2V.1 h2).2.1; omega
    · have := (mem_nCs.1 h2).2.1; omega
    · have := (mem_nLs.1 h2).2.1; omega
  have hcardN : I0.card + 3 * tris.card + 2 * k2s.card + Cs.card + Ls.card = N.card := by
    have h := congrArg card hNpart
    rw [card_union_of_disjoint hd_I0rest, card_union_of_disjoint hd_TVKCL,
      card_union_of_disjoint hd_K2CL, card_union_of_disjoint hd_CsLs, hTV_card, hK2_card] at h
    omega
  have hCs_to_Ls : ∀ c ∈ Cs, ∀ y ∈ N, G.Adj c y → y ∈ Ls := by
    intro c hc y hy hcy
    rcases mem_nCs.1 hc with ⟨hcN, hdc2, hcnTV⟩
    have hdy1 : dg G N y = 1 := by
      have hpos : 0 < dg G N y := card_pos.2 ⟨c, mem_filter.2 ⟨hcN, hcy.symm⟩⟩
      by_contra hne
      have h2 : 2 ≤ dg G N y := by omega
      exact hcnTV (mem_nTV.2 ⟨hcN, hdc2, y, hy, hcy, h2⟩)
    refine mem_nLs.2 ⟨hy, hdy1, fun hyK => ?_⟩
    have := (mem_nK2V.1 hyK).2.2 c hcN hcy.symm
    omega
  have hLs_to_Cs : ∀ l ∈ Ls, ∀ c ∈ N, G.Adj l c → c ∈ Cs := by
    intro l hl c hc hlc
    rcases mem_nLs.1 hl with ⟨hlN, hdl1, hlnK2⟩
    have hdc2 : 2 ≤ dg G N c := by
      have hpos : 0 < dg G N c := card_pos.2 ⟨l, mem_filter.2 ⟨hlN, hlc.symm⟩⟩
      by_contra hlt
      have hdc1 : dg G N c = 1 := by omega
      apply hlnK2
      refine mem_nK2V.2 ⟨hlN, hdl1, fun y hy hly => ?_⟩
      have hNl : N.filter (G.Adj l) = {c} :=
        (card_eq_one.1 hdl1).elim fun w hw => by
          have : c = w := mem_singleton.1 (hw ▸ mem_filter.2 ⟨hc, hlc⟩)
          subst this; exact hw
      have : y = c := mem_singleton.1 (hNl ▸ mem_filter.2 ⟨hy, hly⟩)
      subst this; exact hdc1
    refine mem_nCs.2 ⟨hc, hdc2, fun hcTV => ?_⟩
    have hcl := hTV_cl c hcTV
    have hlmem : l ∈ cl G N c := mem_insert_of_mem (mem_filter.2 ⟨hlN, hlc.symm⟩)
    have := (hTV_cl l (hcl.2.1 hlmem)).2.2.2
    omega
  have hpcCs : pc G Cs N = Ls.card := by
    rw [pc_filter_eq hLsN hCs_to_Ls, pc_comm, ← pc_filter_eq hCsN hLs_to_Cs]
    rw [pc_eq_mul_of (fun l hl => (mem_nLs.1 hl).2.1), mul_one]
  have hpcLs : pc G Ls N = Ls.card := by
    rw [pc_eq_mul_of (fun l hl => (mem_nLs.1 hl).2.1), mul_one]
  have h2Cs : 2 * Cs.card ≤ Ls.card := by
    rw [← hpcCs]
    have : 2 * Cs.card = ∑ _c ∈ Cs, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
    rw [this]
    exact sum_le_sum fun c hc => (mem_nCs.1 hc).2.1
  have hCs0 : Cs.card = 0 → Ls.card = 0 := by
    intro h0
    rw [card_eq_zero] at h0
    rw [← hpcCs, h0]; simp [pc]
  have hpcI0 : pc G I0 N = 0 := by
    rw [pc_eq_mul_of (fun x hx => (mem_nI0.1 hx).2), mul_zero]
  have hpcNN : pc G N N = 2 * (N.card - I0.card - (k2s.card + Cs.card)) := by
    conv_lhs => rw [hNpart]
    rw [pc_union_left hd_I0rest, pc_union_left hd_TVKCL, pc_union_left hd_K2CL,
      pc_union_left hd_CsLs, ← hNpart, hpcI0, hpcTV, hpcK2, hpcCs, hpcLs, hTV_card, hK2_card]
    omega
  have hind : ∀ U ⊆ I0, ∀ WK ⊆ k2s,
      ∃ S ⊆ N, S.card = N.card - 2 * tris.card - (k2s.card + Cs.card) - U.card - WK.card ∧
        (∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) ∧
        (∀ x ∈ S, x ∉ U ∧ ∀ E ∈ WK, x ∉ E) := by
    intro U hUI WK hWK
    have hneT : ∀ T ∈ tris, T.Nonempty := by
      intro T hT
      rcases mem_image.1 hT with ⟨x, _, rfl⟩
      exact ⟨x, mem_insert_self _ _⟩
    have hneK : ∀ E ∈ k2s \ WK, E.Nonempty := by
      intro E hE
      have hEk : E ∈ k2s := (mem_sdiff.1 hE).1
      rcases mem_image.1 hEk with ⟨x, _, rfl⟩
      exact ⟨x, mem_insert_self _ _⟩
    set repT : Finset V := tris.attach.image (fun p => p.1.min' (hneT p.1 p.2))
    set repK : Finset V := (k2s \ WK).attach.image (fun p => p.1.min' (hneK p.1 p.2))
    have hrepT_card : repT.card = tris.card := by
      rw [card_image_of_injective]
      · exact card_attach
      · intro ⟨T1, hT1⟩ ⟨T2, hT2⟩ heq
        dsimp only at heq
        ext1
        have hm1 : T1.min' (hneT T1 hT1) ∈ T1 := min'_mem T1 _
        have hm2 : T2.min' (hneT T2 hT2) ∈ T2 := min'_mem T2 _
        rw [← heq] at hm2
        rcases mem_image.1 hT1 with ⟨x1, hx1, rfl⟩
        rcases mem_image.1 hT2 with ⟨x2, hx2, rfl⟩
        exact ((hTV_cl x1 hx1).2.2.1 _ hm1).symm.trans ((hTV_cl x2 hx2).2.2.1 _ hm2)
    have hrepK_card : repK.card = k2s.card - WK.card := by
      rw [card_image_of_injective]
      · rw [card_attach, card_sdiff_of_subset hWK]
      · intro ⟨E1, hE1⟩ ⟨E2, hE2⟩ heq
        dsimp only at heq
        ext1
        have hm1 : E1.min' (hneK E1 hE1) ∈ E1 := min'_mem E1 _
        have hm2 : E2.min' (hneK E2 hE2) ∈ E2 := min'_mem E2 _
        rw [← heq] at hm2
        rcases mem_image.1 (mem_sdiff.1 hE1).1 with ⟨x1, hx1, rfl⟩
        rcases mem_image.1 (mem_sdiff.1 hE2).1 with ⟨x2, hx2, rfl⟩
        exact ((hK2_cl x1 hx1).2.2.1 _ hm1).symm.trans ((hK2_cl x2 hx2).2.2.1 _ hm2)
    have hrepT_sub : repT ⊆ TV := by
      intro x hx
      rcases mem_image.1 hx with ⟨⟨T, hT⟩, _, rfl⟩
      rcases mem_image.1 hT with ⟨y, hy, rfl⟩
      exact (hTV_cl y hy).2.1 (min'_mem _ _)
    have hrepK_sub : repK ⊆ K2V := by
      intro x hx
      rcases mem_image.1 hx with ⟨⟨E, hE⟩, _, rfl⟩
      rcases mem_image.1 (mem_sdiff.1 hE).1 with ⟨y, hy, rfl⟩
      exact (hK2_cl y hy).2.1 (min'_mem _ _)
    set S := (I0 \ U) ∪ (Ls ∪ (repT ∪ repK))
    have hSN : S ⊆ N := union_subset ((sdiff_subset).trans hI0N)
      (union_subset hLsN (union_subset (hrepT_sub.trans hTVN) (hrepK_sub.trans hK2N)))
    have hd_TK : Disjoint repT repK :=
      Finset.disjoint_left.2 fun x h1 h2 =>
        (Finset.disjoint_left.1 hd_TVKCL (hrepT_sub h1)) (mem_union_left _ (hrepK_sub h2))
    have hd_LTK : Disjoint Ls (repT ∪ repK) :=
      Finset.disjoint_left.2 fun x h1 h2 => by
        rw [mem_union] at h2
        rcases h2 with h2 | h2
        · exact (Finset.disjoint_left.1 hd_TVKCL (hrepT_sub h2))
            (mem_union_right _ (mem_union_right _ h1))
        · exact (Finset.disjoint_left.1 hd_K2CL (hrepK_sub h2)) (mem_union_right _ h1)
    have hd_ILTK : Disjoint (I0 \ U) (Ls ∪ (repT ∪ repK)) :=
      Finset.disjoint_left.2 fun x h1 h2 => by
        have hxI : x ∈ I0 := (mem_sdiff.1 h1).1
        rw [mem_union, mem_union] at h2
        rcases h2 with h2 | h2 | h2
        · exact (Finset.disjoint_left.1 hd_I0rest hxI)
            (mem_union_right _ (mem_union_right _ (mem_union_right _ h2)))
        · exact (Finset.disjoint_left.1 hd_I0rest hxI) (mem_union_left _ (hrepT_sub h2))
        · exact (Finset.disjoint_left.1 hd_I0rest hxI)
            (mem_union_right _ (mem_union_left _ (hrepK_sub h2)))
    have hScard : S.card = N.card - 2 * tris.card - (k2s.card + Cs.card) - U.card - WK.card := by
      have hUle : U.card ≤ I0.card := card_le_card hUI
      have hWle : WK.card ≤ k2s.card := card_le_card hWK
      rw [card_union_of_disjoint hd_ILTK, card_union_of_disjoint hd_LTK,
        card_union_of_disjoint hd_TK, card_sdiff_of_subset hUI, hrepT_card, hrepK_card]
      omega
    have hSind : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y := by
      intro x hx y hy hxy
      have hyN : y ∈ N := hSN hy
      simp only [S, mem_union] at hx hy
      rcases hx with hx | hx | hx | hx
      · exact no_nb (mem_nI0.1 (mem_sdiff.1 hx).1).2 hyN hxy
      · have hyCs : y ∈ Cs := hLs_to_Cs x hx y hyN hxy
        rcases hy with hy | hy | hy | hy
        · exact (Finset.disjoint_left.1 hd_I0rest (mem_sdiff.1 hy).1)
            (mem_union_right _ (mem_union_right _ (mem_union_left _ hyCs)))
        · exact (Finset.disjoint_left.1 hd_CsLs hyCs) hy
        · exact (Finset.disjoint_left.1 hd_TVKCL (hrepT_sub hy))
            (mem_union_right _ (mem_union_left _ hyCs))
        · exact (Finset.disjoint_left.1 hd_K2CL (hrepK_sub hy)) (mem_union_left _ hyCs)
      · have hxTV : x ∈ TV := hrepT_sub hx
        have hycl : y ∈ cl G N x := mem_insert_of_mem (mem_filter.2 ⟨hyN, hxy⟩)
        have hyTV : y ∈ TV := (hTV_cl x hxTV).2.1 hycl
        have hyrepT : y ∈ repT := by
          rcases hy with hy | hy | hy | hy
          · exact absurd (mem_union_left _ hyTV)
              (Finset.disjoint_left.1 hd_I0rest (mem_sdiff.1 hy).1)
          · exact absurd (mem_union_right _ (mem_union_right _ hy))
              (Finset.disjoint_left.1 hd_TVKCL hyTV)
          · exact hy
          · exact absurd (mem_union_left _ (hrepK_sub hy))
              (Finset.disjoint_left.1 hd_TVKCL hyTV)
        rcases mem_image.1 hx with ⟨⟨Tx, hTx⟩, _, rfl⟩
        rcases mem_image.1 hyrepT with ⟨⟨Ty, hTy⟩, _, rfl⟩
        rcases mem_image.1 hTx with ⟨ax, hax, rfl⟩
        rcases mem_image.1 hTy with ⟨ay, hay, rfl⟩
        have e1 : cl G N ((cl G N ax).min' (hneT _ hTx)) = cl G N ax :=
          (hTV_cl ax hax).2.2.1 _ (min'_mem _ _)
        have e2 : cl G N ((cl G N ay).min' (hneT _ hTy)) = cl G N ay :=
          (hTV_cl ay hay).2.2.1 _ (min'_mem _ _)
        have e3 : cl G N ((cl G N ay).min' (hneT _ hTy)) =
            cl G N ((cl G N ax).min' (hneT _ hTx)) :=
          (hTV_cl _ hxTV).2.2.1 _ hycl
        have hEq : cl G N ay = cl G N ax := by rw [← e2, e3, e1]
        have hmin : (cl G N ay).min' (hneT _ hTy) = (cl G N ax).min' (hneT _ hTx) := by
          congr 1
        exact G.ne_of_adj hxy hmin.symm
      · have hxK2 : x ∈ K2V := hrepK_sub hx
        have hycl : y ∈ cl G N x := mem_insert_of_mem (mem_filter.2 ⟨hyN, hxy⟩)
        have hyK2 : y ∈ K2V := (hK2_cl x hxK2).2.1 hycl
        have hyrepK : y ∈ repK := by
          rcases hy with hy | hy | hy | hy
          · exact absurd (mem_union_right _ (mem_union_left _ hyK2))
              (Finset.disjoint_left.1 hd_I0rest (mem_sdiff.1 hy).1)
          · exact absurd (mem_union_right _ hy) (Finset.disjoint_left.1 hd_K2CL hyK2)
          · exact absurd (mem_union_left _ hyK2)
              (Finset.disjoint_left.1 hd_TVKCL (hrepT_sub hy))
          · exact hy
        rcases mem_image.1 hx with ⟨⟨Ex, hEx⟩, _, rfl⟩
        rcases mem_image.1 hyrepK with ⟨⟨Ey, hEy⟩, _, rfl⟩
        rcases mem_image.1 (mem_sdiff.1 hEx).1 with ⟨ax, hax, rfl⟩
        rcases mem_image.1 (mem_sdiff.1 hEy).1 with ⟨ay, hay, rfl⟩
        have e1 : cl G N ((cl G N ax).min' (hneK _ hEx)) = cl G N ax :=
          (hK2_cl ax hax).2.2.1 _ (min'_mem _ _)
        have e2 : cl G N ((cl G N ay).min' (hneK _ hEy)) = cl G N ay :=
          (hK2_cl ay hay).2.2.1 _ (min'_mem _ _)
        have e3 : cl G N ((cl G N ay).min' (hneK _ hEy)) =
            cl G N ((cl G N ax).min' (hneK _ hEx)) :=
          (hK2_cl _ hxK2).2.2.1 _ hycl
        have hEq : cl G N ay = cl G N ax := by rw [← e2, e3, e1]
        have hmin : (cl G N ay).min' (hneK _ hEy) = (cl G N ax).min' (hneK _ hEx) := by
          congr 1
        exact G.ne_of_adj hxy hmin.symm
    have hSavoid : ∀ x ∈ S, x ∉ U ∧ ∀ E ∈ WK, x ∉ E := by
      intro x hx
      have hxNotU : x ∉ U := by
        intro hxU
        have hxI : x ∈ I0 := hUI hxU
        simp only [S, mem_union, mem_sdiff] at hx
        rcases hx with ⟨_, hnu⟩ | hx | hx | hx
        · exact hnu hxU
        · exact (Finset.disjoint_left.1 hd_I0rest hxI)
            (mem_union_right _ (mem_union_right _ (mem_union_right _ hx)))
        · exact (Finset.disjoint_left.1 hd_I0rest hxI) (mem_union_left _ (hrepT_sub hx))
        · exact (Finset.disjoint_left.1 hd_I0rest hxI)
            (mem_union_right _ (mem_union_left _ (hrepK_sub hx)))
      refine ⟨hxNotU, fun E hE hxE => ?_⟩
      have hEk : E ∈ k2s := hWK hE
      rcases mem_image.1 hEk with ⟨a, ha, rfl⟩
      have hxK2 : x ∈ K2V := (hK2_cl a ha).2.1 hxE
      have hclx : cl G N x = cl G N a := (hK2_cl a ha).2.2.1 x hxE
      simp only [S, mem_union, mem_sdiff] at hx
      rcases hx with ⟨hxI, _⟩ | hx | hx | hx
      · exact (Finset.disjoint_left.1 hd_I0rest hxI) (mem_union_right _ (mem_union_left _ hxK2))
      · exact (Finset.disjoint_left.1 hd_K2CL hxK2) (mem_union_right _ hx)
      · exact (Finset.disjoint_left.1 hd_TVKCL (hrepT_sub hx)) (mem_union_left _ hxK2)
      · rcases mem_image.1 hx with ⟨⟨Ex, hEx⟩, _, hxdef⟩
        have hxmEx : x ∈ Ex := hxdef ▸ min'_mem Ex (hneK Ex hEx)
        rcases mem_image.1 (mem_sdiff.1 hEx).1 with ⟨b, hb, hExeq⟩
        have hxm : x ∈ cl G N b := hExeq ▸ hxmEx
        have hclb : cl G N x = cl G N b := (hK2_cl b hb).2.2.1 x hxm
        have hEq : Ex = cl G N a := by rw [← hExeq, ← hclb, hclx]
        exact (mem_sdiff.1 hEx).2 (hEq ▸ hE)
    exact ⟨S, hSN, hScard, hSind, hSavoid⟩
  exact ⟨hcardN, h2Cs, hCs0, hpcNN, hind⟩
theorem par_Y_mem [Fintype V] [DecidableEq V] (hC : C5F G) {W : Finset V} {v x p : V}
    (hx : x ∈ nM G W v) (h2 : 2 ≤ dg G (nN G W v) x)
    (hp : p ∈ nN G W v) (hxp : G.Adj x p) :
    dg G (nN G W v) p = 0 ∨
      ((dg G (nN G W v) p = 1 ∧ ∀ q ∈ nN G W v, G.Adj p q → dg G (nN G W v) q = 1) ∧
        (nN G W v).filter (G.Adj x) = cl G (nN G W v) p) := by
  set N := nN G W v
  by_cases hp0 : dg G N p = 0
  · exact Or.inl hp0
  · right
    have hle2 : dg G N x ≤ 2 := by
      by_contra h3
      exact hp0 (three_par hC hx (show 3 ≤ dg G N x by omega) hp hxp)
    have hdx2 : dg G N x = 2 := by omega
    obtain ⟨q, hqF, hqp⟩ := exists_mem_ne
      (show 1 < (N.filter (G.Adj x)).card by unfold dg at hdx2; omega) p
    rw [mem_filter] at hqF
    have hNx : N.filter (G.Adj x) = {p, q} := by
      symm
      refine eq_of_subset_of_card_le ?_ ?_
      · intro r hr
        rw [mem_insert, mem_singleton] at hr
        rcases hr with rfl | rfl
        · exact mem_filter.2 ⟨hp, hxp⟩
        · exact mem_filter.2 ⟨hqF.1, hqF.2⟩
      · rw [card_pair hqp.symm]; exact hle2
    have hNp_sub : N.filter (G.Adj p) ⊆ {q} := by
      intro p' hp'
      rw [mem_filter] at hp'
      rw [mem_singleton]
      by_contra hne
      exact hC v p' p x q (nd5 (v_ne_N hp'.1) (v_ne_N hp) (v_ne_M hx) (v_ne_N hqF.1)
        (G.ne_of_adj hp'.2).symm (ne_NM hp'.1 hx) hne (ne_NM hp hx) hqp.symm
        (ne_NM hqF.1 hx).symm)
        (memN.1 hp'.1).2 hp'.2.symm hxp.symm hqF.2 (memN.1 hqF.1).2.symm
    have hNp_eq : N.filter (G.Adj p) = {q} := by
      obtain ⟨r, hr⟩ := card_pos.1 (Nat.pos_of_ne_zero hp0)
      have hrq : r = q := mem_singleton.1 (hNp_sub hr)
      subst hrq
      exact Subset.antisymm hNp_sub (singleton_subset_iff.2 hr)
    have hdp1 : dg G N p = 1 := by unfold dg; rw [hNp_eq, card_singleton]
    have hpq : G.Adj p q := (mem_filter.1 (hNp_eq ▸ mem_singleton.2 rfl)).2
    have hNq_sub : N.filter (G.Adj q) ⊆ {p} := by
      intro q' hq'
      rw [mem_filter] at hq'
      rw [mem_singleton]
      by_contra hne
      exact hC v q' q x p (nd5 (v_ne_N hq'.1) (v_ne_N hqF.1) (v_ne_M hx) (v_ne_N hp)
        (G.ne_of_adj hq'.2).symm (ne_NM hq'.1 hx) hne (ne_NM hqF.1 hx) hqp
        (ne_NM hp hx).symm)
        (memN.1 hq'.1).2 hq'.2.symm hqF.2.symm hxp (memN.1 hp).2.symm
    have hNq_eq : N.filter (G.Adj q) = {p} :=
      Subset.antisymm hNq_sub (singleton_subset_iff.2 (mem_filter.2 ⟨hp, hpq.symm⟩))
    have hdq1 : dg G N q = 1 := by unfold dg; rw [hNq_eq, card_singleton]
    refine ⟨⟨hdp1, fun r hr hpr => ?_⟩, ?_⟩
    · have : r = q := mem_singleton.1 (hNp_eq ▸ mem_filter.2 ⟨hr, hpr⟩)
      subst this; exact hdq1
    · unfold cl; rw [hNp_eq, hNx]
theorem bound_u3 [Fintype V] [DecidableEq V] (hC : C5F G) {U YI N3 : Finset V} {a3 : ℕ}
    (hUN3 : Disjoint U N3) (hUY : Disjoint U YI) (hYN3 : Disjoint YI N3)
    (hu3 : U.card ≤ 3) (hdeg : ∀ y ∈ YI, 2 ≤ dg G U y) (hI3 : IB G N3 a3) :
    ∃ s tt, s ≤ min a3 N3.card ∧ tt ≤ N3.card - s ∧
      pc G YI N3 ≤ s * YI.card + tt ∧
      pc G N3 N3 ≤ (N3.card - s) * (N3.card - s - 1) + 2 * s * (N3.card - s - tt) := by
  set S := N3.filter (fun z => 2 ≤ dg G YI z)
  set T := N3.filter (fun z => dg G YI z = 1)
  set R := N3.filter (fun z => dg G YI z = 0)
  have hshare : ∀ y1 ∈ YI, ∀ y2 ∈ YI, ∃ p ∈ U, G.Adj y1 p ∧ G.Adj y2 p := by
    intro y1 hy1 y2 hy2
    set P1 := U.filter (G.Adj y1)
    set P2 := U.filter (G.Adj y2)
    have h1 : 2 ≤ P1.card := hdeg y1 hy1
    have h2 : 2 ≤ P2.card := hdeg y2 hy2
    have hu : (P1 ∪ P2).card ≤ U.card :=
      card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    have hinter : 0 < (P1 ∩ P2).card := by
      have := card_union_add_card_inter P1 P2
      omega
    obtain ⟨p, hp⟩ := card_pos.1 hinter
    rw [mem_inter, mem_filter, mem_filter] at hp
    exact ⟨p, hp.1.1, hp.1.2, hp.2.2⟩
  have hno_edge : ∀ z1 ∈ S, ∀ z2 ∈ S ∪ T, ¬ G.Adj z1 z2 := by
    intro z1 hz1 z2 hz2 h12
    have hz1N : z1 ∈ N3 := (mem_filter.1 hz1).1
    have hz1d : 2 ≤ dg G YI z1 := (mem_filter.1 hz1).2
    have hz2N : z2 ∈ N3 := by
      rw [mem_union] at hz2; rcases hz2 with h | h <;> exact (mem_filter.1 h).1
    have hz2d : 1 ≤ dg G YI z2 := by
      rw [mem_union] at hz2; rcases hz2 with h | h <;> have := (mem_filter.1 h).2 <;> omega
    obtain ⟨y2, hy2F⟩ := card_pos.1
      (show 0 < (YI.filter (G.Adj z2)).card by unfold dg at hz2d; omega)
    rw [mem_filter] at hy2F
    obtain ⟨y1, hy1F, hy12⟩ := exists_mem_ne (show 1 < (YI.filter (G.Adj z1)).card from hz1d) y2
    rw [mem_filter] at hy1F
    obtain ⟨p, hpU, hp1, hp2⟩ := hshare y1 hy1F.1 y2 hy2F.1
    have hp_y1 : p ≠ y1 := fun h => (Finset.disjoint_left.1 hUY hpU) (h ▸ hy1F.1)
    have hp_y2 : p ≠ y2 := fun h => (Finset.disjoint_left.1 hUY hpU) (h ▸ hy2F.1)
    have hp_z1 : p ≠ z1 := fun h => (Finset.disjoint_left.1 hUN3 hpU) (h ▸ hz1N)
    have hp_z2 : p ≠ z2 := fun h => (Finset.disjoint_left.1 hUN3 hpU) (h ▸ hz2N)
    have hy1_z1 : y1 ≠ z1 := fun h => (Finset.disjoint_left.1 hYN3 hy1F.1) (h ▸ hz1N)
    have hy1_z2 : y1 ≠ z2 := fun h => (Finset.disjoint_left.1 hYN3 hy1F.1) (h ▸ hz2N)
    have hy2_z1 : y2 ≠ z1 := fun h => (Finset.disjoint_left.1 hYN3 hy2F.1) (h ▸ hz1N)
    have hy2_z2 : y2 ≠ z2 := fun h => (Finset.disjoint_left.1 hYN3 hy2F.1) (h ▸ hz2N)
    exact hC p y1 z1 z2 y2
      (nd5 hp_y1 hp_z1 hp_z2 hp_y2 hy1_z1 hy1_z2 hy12 (G.ne_of_adj h12) hy2_z1.symm hy2_z2.symm)
      hp1.symm hy1F.2.symm h12 hy2F.2 hp2
  have hSa3 : S.card ≤ a3 :=
    hI3 S (filter_subset _ _) fun z1 hz1 z2 hz2 => hno_edge z1 hz1 z2 (mem_union_left _ hz2)
  have hpart : N3 = S ∪ (T ∪ R) := by
    ext z
    simp only [S, T, R, mem_union, mem_filter]
    constructor
    · intro hz
      by_cases h0 : dg G YI z = 0
      · exact Or.inr (Or.inr ⟨hz, h0⟩)
      · by_cases h1 : dg G YI z = 1
        · exact Or.inr (Or.inl ⟨hz, h1⟩)
        · exact Or.inl ⟨hz, by omega⟩
    · rintro (⟨hz, _⟩ | ⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
  have hd_TR : Disjoint T R := Finset.disjoint_left.2 fun z h1 h2 => by
    rw [mem_filter] at h1 h2; omega
  have hd_STR : Disjoint S (T ∪ R) := Finset.disjoint_left.2 fun z h1 h2 => by
    rw [mem_union] at h2; rw [mem_filter] at h1
    rcases h2 with h2 | h2 <;> rw [mem_filter] at h2 <;> omega
  have hcard3 : N3.card = S.card + T.card + R.card := by
    have h := congrArg card hpart
    rw [card_union_of_disjoint hd_STR, card_union_of_disjoint hd_TR] at h; omega
  have hx1 : pc G YI N3 ≤ S.card * YI.card + T.card := by
    rw [pc_comm, hpart, pc_union_left hd_STR, pc_union_left hd_TR]
    have hS : pc G S YI ≤ S.card * YI.card := pc_le_card_mul S YI
    have hT : pc G T YI = T.card := by
      rw [pc_eq_mul_of (fun z hz => (mem_filter.1 hz).2), mul_one]
    have hR : pc G R YI = 0 := by
      rw [pc_eq_mul_of (fun z hz => (mem_filter.1 hz).2), mul_zero]
    omega
  have hx3 : pc G N3 N3 ≤ (N3.card - S.card) * (N3.card - S.card - 1) +
      2 * S.card * (N3.card - S.card - T.card) := by
    have hSS : pc G S S = 0 := pc_zero_of S S fun a ha b hb => hno_edge a ha b (mem_union_left _ hb)
    have hST : pc G S T = 0 := pc_zero_of S T fun a ha b hb => hno_edge a ha b (mem_union_right _ hb)
    have hTS : pc G T S = 0 := by rw [pc_comm, hST]
    have hSR : pc G S R ≤ S.card * R.card := pc_le_card_mul S R
    have hTR : pc G (T ∪ R) (T ∪ R) ≤ (T ∪ R).card * ((T ∪ R).card - 1) := pc_self_le (T ∪ R)
    have hTRc : (T ∪ R).card = N3.card - S.card := by
      rw [card_union_of_disjoint hd_TR]; omega
    have hRc : R.card = N3.card - S.card - T.card := by omega
    have hdec : pc G N3 N3 = pc G S S + pc G S T + pc G S R +
        (pc G T S + pc G R S) + pc G (T ∪ R) (T ∪ R) := by
      conv_lhs => rw [hpart]
      rw [pc_union_left hd_STR, pc_union_right S hd_STR, pc_union_right S hd_TR,
        pc_union_right (T ∪ R) hd_STR, pc_union_left hd_TR S]
      ring
    rw [hdec, hSS, hST, hTS, pc_comm R S]
    rw [hTRc] at hTR
    rw [hRc] at hSR
    have h2SR : 2 * S.card * (N3.card - S.card - T.card) =
        2 * (S.card * (N3.card - S.card - T.card)) := Nat.mul_assoc _ _ _
    omega
  refine ⟨S.card, T.card, by omega, by omega, hx1, hx3⟩
theorem bound_u4 [Fintype V] [DecidableEq V] (hC : C5F G) {U YI N3 : Finset V}
    (hUN3 : Disjoint U N3) (hUY : Disjoint U YI) (hYN3 : Disjoint YI N3)
    (h1 : IB G N3 1) (hu4 : U.card = 4) (hn3 : 1 ≤ N3.card)
    (hdeg : ∀ y ∈ YI, 2 ≤ dg G U y) :
    pc G YI N3 ≤ max (2 * N3.card) (YI.card + N3.card - 1) := by
  by_cases hall : ∀ y ∈ YI, dg G N3 y ≤ 1
  · have hle : pc G YI N3 ≤ YI.card := by
      have := pc_le_mul hall; rwa [mul_one] at this
    omega
  · push Not at hall
    obtain ⟨y0, hy0, h2y0⟩ := hall
    have hno_com : ∀ y1 ∈ YI, ∀ y2 ∈ YI, y1 ≠ y2 → 2 ≤ dg G N3 y1 → 1 ≤ dg G N3 y2 →
        Disjoint (U.filter (G.Adj y1)) (U.filter (G.Adj y2)) := by
      intro y1 hy1 y2 hy2 hne hd1 hd2
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rw [mem_filter] at hp1 hp2
      obtain ⟨z2, hz2F⟩ := card_pos.1
        (show 0 < (N3.filter (G.Adj y2)).card by unfold dg at hd2; omega)
      rw [mem_filter] at hz2F
      obtain ⟨z1, hz1F, hz12⟩ := exists_mem_ne (show 1 < (N3.filter (G.Adj y1)).card from hd1) z2
      rw [mem_filter] at hz1F
      have hzz : G.Adj z1 z2 := alpha1_adj h1 hz1F.1 hz2F.1 hz12
      have hp_y1 : p ≠ y1 := fun h => (Finset.disjoint_left.1 hUY hp1.1) (h ▸ hy1)
      have hp_y2 : p ≠ y2 := fun h => (Finset.disjoint_left.1 hUY hp1.1) (h ▸ hy2)
      have hp_z1 : p ≠ z1 := fun h => (Finset.disjoint_left.1 hUN3 hp1.1) (h ▸ hz1F.1)
      have hp_z2 : p ≠ z2 := fun h => (Finset.disjoint_left.1 hUN3 hp1.1) (h ▸ hz2F.1)
      have hy1_z1 : y1 ≠ z1 := fun h => (Finset.disjoint_left.1 hYN3 hy1) (h ▸ hz1F.1)
      have hy1_z2 : y1 ≠ z2 := fun h => (Finset.disjoint_left.1 hYN3 hy1) (h ▸ hz2F.1)
      have hy2_z1 : y2 ≠ z1 := fun h => (Finset.disjoint_left.1 hYN3 hy2) (h ▸ hz1F.1)
      have hy2_z2 : y2 ≠ z2 := fun h => (Finset.disjoint_left.1 hYN3 hy2) (h ▸ hz2F.1)
      exact hC p y1 z1 z2 y2
        (nd5 hp_y1 hp_z1 hp_z2 hp_y2 hy1_z1 hy1_z2 hne hz12 hy2_z1.symm hy2_z2.symm)
        hp1.2.symm hz1F.2 hzz hz2F.2.symm hp2.2
    set Y' := (YI.erase y0).filter (fun y => 1 ≤ dg G N3 y)
    have hpar_eq : ∀ y ∈ Y', U.filter (G.Adj y) = U \ U.filter (G.Adj y0) := by
      intro y hy
      rw [mem_filter, mem_erase] at hy
      have hdisj := hno_com y0 hy0 y hy.1.2 hy.1.1.symm h2y0 hy.2
      have hsub : U.filter (G.Adj y) ⊆ U \ U.filter (G.Adj y0) := by
        intro p hp
        exact mem_sdiff.2 ⟨(mem_filter.1 hp).1, fun h0 => (Finset.disjoint_left.1 hdisj h0) hp⟩
      have hc0 : 2 ≤ (U.filter (G.Adj y0)).card := hdeg y0 hy0
      have hcy : 2 ≤ (U.filter (G.Adj y)).card := hdeg y hy.1.2
      have hsd : (U \ U.filter (G.Adj y0)).card = U.card - (U.filter (G.Adj y0)).card :=
        card_sdiff_of_subset (filter_subset _ _)
      exact eq_of_subset_of_card_le hsub (by omega)
    have hpc_split : pc G YI N3 = dg G N3 y0 + pc G Y' N3 := by
      unfold pc
      rw [← add_sum_erase YI (dg G N3) hy0]
      congr 1
      have hzero : ∀ y ∈ (YI.erase y0).filter (fun y => ¬ (1 ≤ dg G N3 y)), dg G N3 y = 0 := by
        intro y hy; have := (mem_filter.1 hy).2; omega
      rw [← sum_filter_add_sum_filter_not (YI.erase y0) (fun y => 1 ≤ dg G N3 y)]
      rw [sum_eq_zero hzero, add_zero]
    have hd0 : dg G N3 y0 ≤ N3.card := card_le_card (filter_subset _ _)
    by_cases hY'1 : Y'.card ≤ 1
    · have hle : pc G Y' N3 ≤ Y'.card * N3.card := pc_le_card_mul Y' N3
      have hmul : Y'.card * N3.card ≤ N3.card := by
        rcases Nat.eq_zero_or_pos Y'.card with h0 | hpos
        · simp [h0]
        · rw [show Y'.card = 1 by omega, one_mul]
      omega
    · have hY'2 : 2 ≤ Y'.card := by omega
      have hdeg1 : ∀ y ∈ Y', dg G N3 y ≤ 1 := by
        intro y1 hy1
        by_contra hc
        obtain ⟨y2, hy2, h21⟩ := exists_mem_ne (show 1 < Y'.card by omega) y1
        have hy1' := mem_filter.1 hy1
        have hy2' := mem_filter.1 hy2
        have hdisj := hno_com y1 (mem_erase.1 hy1'.1).2 y2 (mem_erase.1 hy2'.1).2 h21.symm
          (by omega) hy2'.2
        rw [hpar_eq y1 hy1, hpar_eq y2 hy2] at hdisj
        have hne : (U \ U.filter (G.Adj y0)).Nonempty := by
          rw [← card_pos, ← hpar_eq y1 hy1]
          have := hdeg y1 (mem_erase.1 hy1'.1).2; unfold dg at this; omega
        obtain ⟨p, hp⟩ := hne
        exact (Finset.disjoint_left.1 hdisj hp) hp
      have hpcY' : pc G Y' N3 ≤ Y'.card := by
        have := pc_le_mul hdeg1; rwa [mul_one] at this
      have hY'le : Y'.card ≤ YI.card - 1 := by
        have := card_le_card (filter_subset (fun y => 1 ≤ dg G N3 y) (YI.erase y0))
        rwa [card_erase_of_mem hy0] at this
      omega
end Helpers
theorem twice_edges_le_17_6 (G : SimpleGraph (Fin 17)) [DecidableRel G.Adj]
    (hfree : ¬ cycleGraph 5 ⊑ G) (hI : IB G (univ : Finset (Fin 17)) 6) :
    pc G univ univ ≤ 90 := by
  have hC : C5F G := c5f_of_free hfree
  set W : Finset (Fin 17) := univ
  have hWcard : W.card = 17 := card_univ
  have hne : W.Nonempty := card_pos.1 (by omega)
  obtain ⟨v, hvW, hvmax⟩ := exists_max_image W (dg G W) hne
  set N := nN G W v
  set M := nM G W v
  set d := N.card
  have hMW : M ⊆ W := filter_subset _ _
  have hNW : N ⊆ W := filter_subset _ _
  have hcardW : W.card = 1 + d + M.card := card_W (G := G) hvW
  have hMcard : M.card = 16 - d := by omega
  have hd_le16 : d ≤ 16 := by omega
  by_cases hd5 : d ≤ 5
  · have hle : pc G W W ≤ W.card * d := pc_le_mul hvmax
    rw [hWcard] at hle
    omega
  have hd6 : 6 ≤ d := by omega
  have heven : pc G W W = 2 * G.edgeFinset.card := by
    rw [← sum_degrees_eq_twice_card_edges]
    unfold pc dg
    refine sum_congr rfl fun x _ => ?_
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  set C1 := M.filter (fun x => dg G N x = 1)
  set Y := M.filter (fun x => 2 ≤ dg G N x)
  set N3 := M.filter (fun x => dg G N x = 0)
  set N2 := M.filter (fun x => dg G N x ≠ 0)
  have hC1M : C1 ⊆ M := filter_subset _ _
  have hYM : Y ⊆ M := filter_subset _ _
  have hN3M : N3 ⊆ M := filter_subset _ _
  have hC1N2 : C1 ⊆ N2 := fun x hx => by
    rw [mem_filter] at hx ⊢; exact ⟨hx.1, by omega⟩
  have hsplit : M.card = C1.card + Y.card + N3.card := split3 (G := G) M N
  have hd_C1Y : Disjoint C1 Y := Finset.disjoint_left.2 fun x h1 h2 => by
    rw [mem_filter] at h1 h2; omega
  have hd_C1N3 : Disjoint C1 N3 := Finset.disjoint_left.2 fun x h1 h2 => by
    rw [mem_filter] at h1 h2; omega
  have hd_YN3 : Disjoint Y N3 := Finset.disjoint_left.2 fun x h1 h2 => by
    rw [mem_filter] at h1 h2; omega
  have hMpart : M = C1 ∪ (Y ∪ N3) := by
    ext x
    simp only [C1, Y, N3, mem_union, mem_filter]
    constructor
    · intro hx
      by_cases h0 : dg G N x = 0
      · exact Or.inr (Or.inr ⟨hx, h0⟩)
      · by_cases h1 : dg G N x = 1
        · exact Or.inl ⟨hx, h1⟩
        · exact Or.inr (Or.inl ⟨hx, by omega⟩)
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hd_C1YN3 : Disjoint C1 (Y ∪ N3) := disjoint_union_right.2 ⟨hd_C1Y, hd_C1N3⟩
  set I0 := nI0 G N
  set K2V := nK2V G N
  set Cs := nCs G N
  set Ls := nLs G N
  set tris := nTris G N
  set k2s := nK2s G N
  set i0 := I0.card
  set t := tris.card
  set q := k2s.card + Cs.card
  obtain ⟨hcardN, h2Cs, hCs0, hpcNN, hindN⟩ := p4_struct (G := G) (p4N hC)
  change i0 + 3 * t + 2 * k2s.card + Cs.card + Ls.card = d at hcardN
  change 2 * Cs.card ≤ Ls.card at h2Cs
  change Cs.card = 0 → Ls.card = 0 at hCs0
  change pc G N N = 2 * (d - i0 - q) at hpcNN
  set YI := Y.filter (fun x => N.filter (G.Adj x) ⊆ I0)
  set YK := Y.filter (fun x => ¬ (N.filter (G.Adj x) ⊆ I0))
  have hd_YIK : Disjoint YI YK := Finset.disjoint_left.2 fun x h1 h2 =>
    (mem_filter.1 h2).2 (mem_filter.1 h1).2
  have hYpart : Y = YI ∪ YK := by
    ext x
    simp only [YI, YK, mem_union, mem_filter]
    constructor
    · intro hx
      by_cases h : N.filter (G.Adj x) ⊆ I0
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hYcard : Y.card = YI.card + YK.card := by
    conv_lhs => rw [hYpart]; exact card_union_of_disjoint hd_YIK
  have hYIY : YI ⊆ Y := filter_subset _ _
  have hYKY : YK ⊆ Y := filter_subset _ _
  set U := I0.filter (fun p => ∃ x ∈ YI, G.Adj x p)
  set WK := k2s.filter (fun E => ∃ x ∈ YK, N.filter (G.Adj x) = E)
  set u := U.card
  set w := WK.card
  have hUI0 : U ⊆ I0 := filter_subset _ _
  have hWKk2 : WK ⊆ k2s := filter_subset _ _
  have hI0N : I0 ⊆ N := filter_subset _ _
  have hUN : U ⊆ N := hUI0.trans hI0N
  have hYI_par : ∀ x ∈ YI, N.filter (G.Adj x) ⊆ U := by
    intro x hx p hp
    have hpI0 : p ∈ I0 := (mem_filter.1 hx).2 hp
    exact mem_filter.2 ⟨hpI0, x, hx, (mem_filter.1 hp).2⟩
  have hYI_degU : ∀ x ∈ YI, 2 ≤ dg G U x := by
    intro x hx
    have h2 : 2 ≤ dg G N x := (mem_filter.1 (hYIY hx)).2
    have heq := dg_sub_eq hUN (fun p hp hadj => hYI_par x hx (mem_filter.2 ⟨hp, hadj⟩))
    omega
  have hYK_par : ∀ x ∈ YK, N.filter (G.Adj x) ∈ WK ∧ dg G N x = 2 := by
    intro x hx
    have hxY : x ∈ Y := hYKY hx
    have hxM : x ∈ M := hYM hxY
    have hx2 : 2 ≤ dg G N x := (mem_filter.1 hxY).2
    have hnot : ¬ (N.filter (G.Adj x) ⊆ I0) := (mem_filter.1 hx).2
    rw [Finset.not_subset] at hnot
    obtain ⟨p, hpF, hpNotI0⟩ := hnot
    rw [mem_filter] at hpF
    rcases par_Y_mem hC hxM hx2 hpF.1 hpF.2 with h0 | ⟨hpK2, hclEq⟩
    · exact absurd (mem_nI0.2 ⟨hpF.1, h0⟩) hpNotI0
    · have hpK : p ∈ K2V := mem_nK2V.2 ⟨hpF.1, hpK2⟩
      have hmemk2 : cl G N p ∈ k2s := mem_image.2 ⟨p, hpK, rfl⟩
      have hmemW : N.filter (G.Adj x) ∈ WK := mem_filter.2 ⟨hclEq ▸ hmemk2, x, hx, rfl⟩
      have hcard2 : dg G N x = 2 := by
        unfold dg
        rw [hclEq]
        unfold cl
        have hne : p ∉ N.filter (G.Adj p) := fun h => G.irrefl (mem_filter.1 h).2
        rw [card_insert_of_notMem hne]
        have hdp1 : (N.filter (G.Adj p)).card = 1 := hpK2.1
        omega
      exact ⟨hmemW, hcard2⟩
  have hY_avoid : ∀ x ∈ Y, ∀ p ∈ N, G.Adj x p → p ∈ U ∨ ∃ E ∈ WK, p ∈ E := by
    intro x hx p hp hxp
    rw [hYpart, mem_union] at hx
    rcases hx with hxI | hxK
    · exact Or.inl (hYI_par x hxI (mem_filter.2 ⟨hp, hxp⟩))
    · exact Or.inr ⟨N.filter (G.Adj x), (hYK_par x hxK).1, mem_filter.2 ⟨hp, hxp⟩⟩
  have hIM : IB G M 5 := by
    intro s hs hi
    have hvs : v ∉ s := fun h => v_ne_M (hs h) rfl
    have := hI (insert v s) (subset_univ _) (by
      intro x hx y hy
      rw [mem_insert] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact G.irrefl
      · exact (memM.1 (hs hy)).2.2
      · exact fun h => (memM.1 (hs hx)).2.2 h.symm
      · exact hi x hx y hy)
    rw [card_insert_of_notMem hvs] at this
    omega
  have hYind : ∀ x ∈ Y, ∀ y ∈ Y, ¬ G.Adj x y := by
    intro x hx y hy hxy
    rw [mem_filter] at hx hy
    exact two_par_iso hC hx.1 hx.2 hy.1 (Nat.ne_of_gt (lt_of_lt_of_le zero_lt_two hy.2)) hxy
  have hY5 : Y.card ≤ 5 := hIM Y hYM hYind
  obtain ⟨S0, hS0N, hS0c, hS0ind, _⟩ := hindN ∅ (empty_subset _) ∅ (empty_subset _)
  change S0.card = d - 2 * t - q - (∅ : Finset (Fin 17)).card -
    (∅ : Finset (Finset (Fin 17))).card at hS0c
  simp only [card_empty, Nat.sub_zero] at hS0c
  have hA6 : d - 2 * t - q ≤ 6 := by
    have := hI S0 (subset_univ _) hS0ind; omega
  have hIN3 : IB G N3 (6 - (d - 2 * t - q)) := by
    intro s hs hi
    have hdisj : Disjoint s S0 := Finset.disjoint_left.2 fun x hx hx' =>
      ne_NM (hS0N hx') (hN3M (hs hx)) rfl
    have hu_ind : ∀ x ∈ s ∪ S0, ∀ y ∈ s ∪ S0, ¬ G.Adj x y := by
      intro x hx y hy
      rw [mem_union] at hx hy
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact hi x hx y hy
      · exact no_nb (mem_filter.1 (hs hx)).2 (hS0N hy)
      · exact fun h => no_nb (mem_filter.1 (hs hy)).2 (hS0N hx) h.symm
      · exact hS0ind x hx y hy
    have := hI (s ∪ S0) (subset_univ _) hu_ind
    rw [card_union_of_disjoint hdisj, hS0c] at this
    omega
  obtain ⟨S1, hS1N, hS1c, hS1ind, hS1av⟩ := hindN U hUI0 WK hWKk2
  change S1.card = d - 2 * t - q - u - w at hS1c
  have hS4 : Y.card + (d - 2 * t - q) - u - w ≤ 6 := by
    have hdisj : Disjoint Y S1 := Finset.disjoint_left.2 fun x hx hx' =>
      ne_NM (hS1N hx') (hYM hx) rfl
    have hu_ind : ∀ x ∈ Y ∪ S1, ∀ y ∈ Y ∪ S1, ¬ G.Adj x y := by
      intro x hx y hy hxy
      rw [mem_union] at hx hy
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact hYind x hx y hy hxy
      · rcases hY_avoid x hx y (hS1N hy) hxy with h1 | ⟨E, hE, h2⟩
        · exact (hS1av y hy).1 h1
        · exact (hS1av y hy).2 E hE h2
      · rcases hY_avoid y hy x (hS1N hx) hxy.symm with h1 | ⟨E, hE, h2⟩
        · exact (hS1av x hx).1 h1
        · exact (hS1av x hx).2 E hE h2
      · exact hS1ind x hx y hy hxy
    have := hI (Y ∪ S1) (subset_univ _) hu_ind
    rw [card_union_of_disjoint hdisj, hS1c] at this
    have hu_le : u ≤ i0 := card_le_card hUI0
    have hw_le : w ≤ k2s.card := card_le_card hWKk2
    omega
  have hpcMM_bm : pc G M M ≤ bvT (16 - d) 5 := by
    have := L2.main hC M.card (by omega) 5 (le_refl 5) M rfl hIM
    rwa [hMcard] at this
  have hpcC1N : pc G C1 N = C1.card := by
    rw [pc_eq_mul_of (fun x hx => (mem_filter.1 hx).2), mul_one]
  have hpcN3N : pc G N3 N = 0 := by
    rw [pc_eq_mul_of (fun x hx => (mem_filter.1 hx).2), mul_zero]
  have hpcMN : pc G M N = C1.card + pc G Y N := by
    conv_lhs => rw [hMpart]
    rw [pc_union_left hd_C1YN3, pc_union_left hd_YN3, hpcC1N, hpcN3N, add_zero]
  have hpcYY : pc G Y Y = 0 := pc_zero_of Y Y hYind
  have hpcC1Y : pc G C1 Y = 0 := pc_zero_of C1 Y fun x hx y hy hxy => by
    rw [mem_filter] at hx hy
    exact two_par_iso hC hy.1 hy.2 hx.1 (show dg G N x ≠ 0 by rw [hx.2]; exact Nat.one_ne_zero)
      hxy.symm
  have hpcYC1 : pc G Y C1 = 0 := by rw [pc_comm, hpcC1Y]
  have hpcMM_eq : pc G M M = pc G C1 C1 + 2 * pc G Y N3 + 2 * pc G C1 N3 + pc G N3 N3 := by
    conv_lhs => rw [hMpart]
    rw [pc_union_left hd_C1YN3, pc_union_left hd_YN3,
      pc_union_right C1 hd_C1YN3, pc_union_right C1 hd_YN3,
      pc_union_right Y hd_C1YN3, pc_union_right Y hd_YN3,
      pc_union_right N3 hd_C1YN3, pc_union_right N3 hd_YN3,
      hpcC1Y, hpcYC1, hpcYY, pc_comm N3 C1, pc_comm N3 Y]
    ring
  have hpcW_eq : pc G W W = 2 * d + 2 * (d - i0 - q) + 2 * C1.card + 2 * pc G Y N + pc G M M := by
    rw [pc_decomp (G := G) hvW, hpcNN, hpcMN]
    ring
  have he1_le : pc G C1 C1 ≤ e12 C1.card := by
    unfold e12
    refine le_min (pc_self_le C1) ?_
    have hP_C1 : ∀ x ∈ C1, ∀ y ∈ C1, ∀ x' ∈ C1, ∀ y' ∈ C1,
        G.Adj x y → G.Adj x x' → G.Adj y y' → x' ≠ y → y' ≠ x → x' ≠ y' → False :=
      fun x hx y hy x' hx' y' hy' => p4N2 hC x (hC1N2 hx) y (hC1N2 hy) x' (hC1N2 hx') y' (hC1N2 hy')
    exact (charge C1 hP_C1).trans (Nat.mul_le_mul_left 2 (card_le_card (filter_subset _ _)))
  have hkY_lb : 2 * Y.card ≤ pc G Y N := by
    have : 2 * Y.card = ∑ _x ∈ Y, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
    rw [this]
    exact sum_le_sum fun x hx => (mem_filter.1 hx).2
  have hkY_ub : pc G Y N ≤ YI.card * u + 2 * YK.card := by
    conv_lhs => rw [hYpart]
    rw [pc_union_left hd_YIK]
    have h1 : pc G YI N ≤ YI.card * u := by
      rw [pc_filter_eq hUN (fun x hx p hp hadj => hYI_par x hx (mem_filter.2 ⟨hp, hadj⟩))]
      exact pc_le_card_mul YI U
    have h2 : pc G YK N = 2 * YK.card := by
      rw [pc_eq_mul_of (fun x hx => (hYK_par x hx).2), mul_comm]
    omega
  have hW_split := W_eq (G := G) hvW
  have hNcap : d + 2 * (d - i0 - q) + C1.card + pc G Y N ≤ d * d := by
    have hle : pc G N W ≤ d * d := pc_le_mul fun x hx => hvmax x (hNW hx)
    have hNv : pc G N {v} = d := by
      rw [pc_comm]
      simp only [pc, dg, sum_singleton]
      exact congrArg card (filter_true_of_mem fun x hx => (memN.1 hx).2)
    have hNW_eq : pc G N W = d + pc G N N + pc G M N := by
      conv_lhs => rw [hW_split]
      rw [pc_union_right N disjV, pc_union_right N disjNM, hNv, pc_comm N M]
      ring
    rw [hNW_eq, hpcNN, hpcMN] at hle
    omega
  have hYcap : pc G Y N + pc G Y N3 ≤ Y.card * d := by
    have hle : pc G Y W ≤ Y.card * d := pc_le_mul fun x hx => hvmax x (hMW (hYM hx))
    have hYv : pc G Y {v} = 0 := pc_zero_of Y {v} fun x hx y hy => by
      rw [mem_singleton.1 hy]; exact fun h => (memM.1 (hYM hx)).2.2 h.symm
    have hYM_eq : pc G Y M = pc G Y N3 := by
      conv_lhs => rw [hMpart]
      rw [pc_union_right Y hd_C1YN3, pc_union_right Y hd_YN3, hpcYC1, hpcYY, zero_add, zero_add]
    have hYW_eq : pc G Y W = pc G Y N + pc G Y N3 := by
      conv_lhs => rw [hW_split]
      rw [pc_union_right Y disjV, pc_union_right Y disjNM, hYv, zero_add, hYM_eq]
    omega
  have hN3cap : pc G Y N3 + pc G C1 N3 + pc G N3 N3 ≤ N3.card * d := by
    have hle : pc G N3 W ≤ N3.card * d := pc_le_mul fun x hx => hvmax x (hMW (hN3M hx))
    have hN3v : pc G N3 {v} = 0 := pc_zero_of N3 {v} fun x hx y hy => by
      rw [mem_singleton.1 hy]; exact fun h => (memM.1 (hN3M hx)).2.2 h.symm
    have hN3M_eq : pc G N3 M = pc G C1 N3 + pc G Y N3 + pc G N3 N3 := by
      conv_lhs => rw [hMpart]
      rw [pc_union_right N3 hd_C1YN3, pc_union_right N3 hd_YN3, pc_comm N3 C1, pc_comm N3 Y]
      ring
    have hN3W_eq : pc G N3 W = pc G Y N3 + pc G C1 N3 + pc G N3 N3 := by
      conv_lhs => rw [hW_split]
      rw [pc_union_right N3 disjV, pc_union_right N3 disjNM, hN3v, hpcN3N, hN3M_eq]
      ring
    omega
  have hok : okOne d i0 t q N3.card u YI.card YK.card (bvT (16 - d) 5) = true := by
    apply okD_spec (okD_all d hd6 hd_le16) (w := w)
    · exact card_le_card hI0N
    · omega
    · omega
    · intro hq0
      have hc0 : Cs.card = 0 := by omega
      have hl0 : Ls.card = 0 := hCs0 hc0
      omega
    · exact hA6
    · omega
    · intro hpos h0
      obtain ⟨z, hz⟩ := card_pos.1 hpos
      have := hIN3 {z} (singleton_subset_iff.2 hz) (by simp)
      simp at this; omega
    · intro h1
      have hIN3_1 : IB G N3 1 := fun s hs hi => by have := hIN3 s hs hi; omega
      exact alpha1_le4 hC hIN3_1
    · exact card_le_card hUI0
    · exact (card_le_card hWKk2).trans (Nat.le_add_right _ _)
    · intro hwq
      have hwle : w ≤ k2s.card := card_le_card hWKk2
      have hc0 : Cs.card = 0 := by omega
      have hl0 : Ls.card = 0 := hCs0 hc0
      omega
    · omega
    · intro hpos
      obtain ⟨x, hx⟩ := card_pos.1 hpos
      exact (hYI_degU x hx).trans (card_le_card (filter_subset _ _))
    · omega
    · intro hpos
      obtain ⟨x, hx⟩ := card_pos.1 hpos
      exact card_pos.2 ⟨N.filter (G.Adj x), (hYK_par x hx).1⟩
    · omega
    · omega
  have hC1_eq : C1.card = 16 - d - N3.card - (YI.card + YK.card) := by omega
  have hNcap_ok : d + 2 * (d - i0 - q) + (16 - d - N3.card - (YI.card + YK.card)) +
      2 * (YI.card + YK.card) ≤ d * d := by omega
  have hpcYN3_split : pc G Y N3 = pc G YI N3 + pc G YK N3 := by
    conv_lhs => rw [hYpart]; exact pc_union_left hd_YIK N3
  have hpcW_eq' : pc G W W = 2 * d + 2 * (d - i0 - q) +
      2 * (16 - d - N3.card - (YI.card + YK.card)) + 2 * pc G Y N + pc G M M := by
    rw [← hC1_eq]; exact hpcW_eq
  have hNcap' : d + 2 * (d - i0 - q) + (16 - d - N3.card - (YI.card + YK.card)) +
      pc G Y N ≤ d * d := by rw [← hC1_eq]; exact hNcap
  have hYcap' : pc G Y N + pc G Y N3 ≤ (YI.card + YK.card) * d := by
    rw [← hYcard]; exact hYcap
  have he1_le' : pc G C1 C1 ≤ e12 (16 - d - N3.card - (YI.card + YK.card)) := by
    rw [← hC1_eq]; exact he1_le
  have h91 : pc G W W ≤ 91 := by
    by_cases hc1 : 6 - (d - 2 * t - q) = 1 ∧ N3.card = 4
    · have hsc := okOne_case1 hok hNcap_ok hc1.1 hc1.2
      have hIN3_1 : IB G N3 1 := fun s hs hi => by have := hIN3 s hs hi; omega
      have hx1 : pc G Y N3 ≤ YI.card + YK.card := by
        rw [← hYcard]
        have := pc_le_mul (A := Y) (B := N3) (d := 1) fun x hx =>
          k4p hC hIN3_1 hc1.2 (Finset.disjoint_left.1 hd_YN3 hx)
        rwa [mul_one] at this
      have hx2 : pc G C1 N3 ≤ 16 - d - N3.card - (YI.card + YK.card) := by
        rw [← hC1_eq]
        have := pc_le_mul (A := C1) (B := N3) (d := 1) fun x hx =>
          k4p hC hIN3_1 hc1.2 (Finset.disjoint_left.1 hd_C1N3 hx)
        rwa [mul_one] at this
      have hx32 : pc G N3 N3 ≤ 12 := by
        have := pc_self_le (G := G) N3; rw [hc1.2] at this; exact this
      exact (score_sound hpcW_eq' hkY_ub hNcap' hYcap' hx1 hpcMM_bm hpcMM_eq he1_le'
        hx2 hx32 hN3cap).trans hsc
    · have hx2_triv : pc G C1 N3 ≤ (16 - d - N3.card - (YI.card + YK.card)) * N3.card := by
        rw [← hC1_eq]; exact pc_le_card_mul C1 N3
      have hUN3 : Disjoint U N3 := Finset.disjoint_left.2 fun x hx hx' =>
        ne_NM (hUN hx) (hN3M hx') rfl
      have hUYI : Disjoint U YI := Finset.disjoint_left.2 fun x hx hx' =>
        ne_NM (hUN hx) (hYM (hYIY hx')) rfl
      have hYIN3 : Disjoint YI N3 := Finset.disjoint_left.2 fun x hx hx' =>
        Finset.disjoint_left.1 hd_YN3 (hYIY hx) hx'
      by_cases hc2 : u ≤ 3 ∧ 2 ≤ YI.card
      · obtain ⟨s, tt, hs, htt, hx1I, hx32⟩ := bound_u3 hC hUN3 hUYI hYIN3 hc2.1 hYI_degU hIN3
        have hsc := okOne_case2 hok hNcap_ok hc1 hc2.1 hc2.2 hs htt
        have hx1K : pc G YK N3 ≤ YK.card * N3.card := pc_le_card_mul YK N3
        have hx1 : pc G Y N3 ≤ s * YI.card + tt + YK.card * N3.card := by omega
        exact (score_sound hpcW_eq' hkY_ub hNcap' hYcap' hx1 hpcMM_bm hpcMM_eq he1_le'
          hx2_triv hx32 hN3cap).trans hsc
      · have hx32_triv : pc G N3 N3 ≤ N3.card * (N3.card - 1) := pc_self_le N3
        by_cases hc3 : 6 - (d - 2 * t - q) = 1 ∧ u = 4 ∧ 2 ≤ YI.card ∧ 1 ≤ N3.card
        · have hsc := okOne_case3 hok hNcap_ok hc1 hc3.1 hc3.2.1 hc3.2.2.1 hc3.2.2.2
          have hIN3_1 : IB G N3 1 := fun s hs hi => by have := hIN3 s hs hi; omega
          have hx1I := bound_u4 hC hUN3 hUYI hYIN3 hIN3_1 hc3.2.1 hc3.2.2.2 hYI_degU
          have hx1K : pc G YK N3 ≤ YK.card * N3.card := pc_le_card_mul YK N3
          have hx1 : pc G Y N3 ≤ max (2 * N3.card) (YI.card + N3.card - 1) + YK.card * N3.card := by
            omega
          exact (score_sound hpcW_eq' hkY_ub hNcap' hYcap' hx1 hpcMM_bm hpcMM_eq he1_le'
            hx2_triv hx32_triv hN3cap).trans hsc
        · have hsc := okOne_case4 hok hNcap_ok hc1 hc2 hc3
          have hx1 : pc G Y N3 ≤ (YI.card + YK.card) * N3.card := by
            rw [← hYcard]; exact pc_le_card_mul Y N3
          exact (score_sound hpcW_eq' hkY_ub hNcap' hYcap' hx1 hpcMM_bm hpcMM_eq he1_le'
            hx2_triv hx32_triv hN3cap).trans hsc
  omega
end L2C
theorem l2stmt6 (G : SimpleGraph (Fin 17)) [DecidableRel G.Adj]
    (hfree : ¬ cycleGraph 5 ⊑ G) (ha : Alpha6 G) :
    ∑ v : Fin 17, G.degree v ≤ 90 := by
  have hI : L2.IB G (univ : Finset (Fin 17)) 6 := by
    intro s _ hi
    by_contra hgt
    obtain ⟨S, hSs, hSc⟩ := exists_subset_card_eq (show 7 ≤ s.card by omega)
    obtain ⟨u, hu, v, hv, huv⟩ := ha S hSc
    exact hi u (hSs hu) v (hSs hv) huv
  have h := L2C.twice_edges_le_17_6 G hfree hI
  refine le_trans (le_of_eq ?_) h
  unfold L2.pc L2.dg
  refine sum_congr rfl fun x _ => ?_
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
end Erdos556N5
end
section
namespace Erdos556N5
def catL : Nat → List Nat
  | 1 => [0]
  | 2 => [0, 6]
  | 3 => [0, 160, 228, 238]
  | 4 => [0, 18432, 26752, 30856, 18450, 27012, 27328, 31432, 27030, 31692, 31710]
  | 5 => [15221248, 16269840, 15254024, 13262848, 15360512, 16409104, 13191552, 14240144, 15393288, 15426304, 16474896, 7594776, 16507672, 13262882, 15360546, 16409138, 15427332, 15428480, 16477072]
  | 6 => [15280049152, 16353791008, 32980011024, 32996789248, 34070531104, 16370568240, 34087308336, 15280311304, 29742958624, 32997051400, 30816829440, 32964315136, 34038056992, 32981092368, 15280315404, 15280315470, 26453487942, 30661575762, 29742958690, 30816829506, 32964315202, 34038057058]
  | 7 => [124133888790016, 128531935301184, 128566295039584, 66490357004400, 249342413816454, 266934600909446, 275730693939846, 280128740451014]
  | 8 => [2170206025945309212, 2170206025945309470, 8120219788758420750, 8685078256686417222]
  | 9 => []
  | _ => []
def wid : Nat → Nat
  | 1 => 12
  | 2 => 16
  | 3 => 20
  | 4 => 28
  | 5 => 32
  | 6 => 36
  | 7 => 40
  | 8 => 24
  | _ => 0
def certD1 : Nat :=
  0x402400
def certD2 : Nat :=
  0x84064804084440828404840280428400
def certD3 : Nat :=
  0xc841484c1280c52840ce40c92480ce084ce840ccc84128c40e8c04e8c4064c81048c0a08c4a840c4c840ec840c8c40a8c4044c80a4c80484c0884c02c8406c8404c8044c8402c4084c4802c0842c8400
def certD4 : Nat :=
  0x10c84300d0843010c84300d0843010c843008d043010c8430c841240108c4300c90430108c4308c41240104c8304c812400c85240c84122010c48300d0483010c4830c90418010c48300d0483010c4830c841140104c8300c508301084c308c41140104c830c841200c805200c841120108c430090c430108c430090c43008d043008d0430c108560c8410e0108c430850c160108c4308c050e0104c8304c090e0084d0e0c8410c01084c30d0842401084c30c9041401048c30c508140c8501e0c8500a01084c3084d02001084c308c501001048c304c90100c8411c0c8410810c842410c84220c904200c904120c508200c508120c8501c0c850080850c200850c1208c501c08c500804c901c04c90080c8501a0c850060104c8310c8420108c0600c904100104c830d0481c0d0804e0c904040104c83090c40e0900c5c08d00440104c8300d084100d084100d084110c841e10c841c10c805c10c841a1040c9c01084c100c508100c508110408dc010c48100d0481010c4811040c9a010c48100d0481010c48110c84180d084140d080540d0840a0d040940d0480a0d0084a0d0840210c84160c8500e0c8104e0c841040c4108e0c481040c085040c8410010c841410c84120d084100d084080d048100d048080d084040d084001084c0e090c40c00d048100d048100d084100d084100d084100d084110c840a10c840810c804810c840610c408401084c100c508100c508110840c4010c48100d0481010c48100d084100d084100d084100d084110c840210c840010c80400104c8110c40800108c4100c90410108c4110840c0010c841008d041010c84100d0841010c84100d0841010c841
def certD5 : Nat :=
  0x14850300150c870014850300114c870014490300150c870014c50300114c870014850300150c8700148503000d14870014490300150c8710c8542a10c85418001485030014d087001485030010d487001449030014d0870014c5030d08541a00148503001490c700148503090c541a00144903050c941a10c8416810c8415600150c8700150c8700114c8700114c8700150c8700150c8700114c8700114c8700150c8700150c87000d1487000d148700150c8700150c8710c8542810c854160014d0870014d0870010d4870010d4870014d0870014d0870d0854280d085416001490c7001490c7090c5428090c5416050c9428050c941610c8542610c8541400144c83001508c700150c83001148c700144c83001508c700150c8310c9441200144c83001508c700150c83001148c700144c83001508c700150c83000d484100144c83001490c70014d083001094c700144c830014c9070014d0830011484100144c83001490c7090c5424090c541000144c83000d4841000d4841000d4841001490430010944300149043114c842a0014d0430010d4430014d043000c54810014904300109443001490430014c48111440caa0014c481000d44810014c48100149043001094430014904310c944240014d0430010d4430014d043000c54810014904300109443001490430014c48110414ca40014c481000d44810014c481001490430014c90700149043114c84280014d0430014c9070014d043000c54810014904300148d07001490430014c48111440ca40014c481000d44810014c481001490430014c90700149043001144810014d0430014c9070014d043000c54810014904300148d07001490430014c481104c94220014c481000d44810014c481150c842a150c8428150c8068150c8426150c8424001484c1000c5481000c54811508c4240014c481000d44810014c481114c84220014c481000d44810014c48114c904240015048100114481001504810d508422001484c1000c5481000c54810950c4220014c481000d44810014c48110c944200014c481000d44810014c481001504c3001144c3001504c3001148c3001504c3001144c3001504c310d4840c001504c3001144c3001504c3001148c3001504c3001144c3001504c310c84148001450c3001054c30014c503001094c3001450c3001054c30014c5030d084148001450c3001490c7001490c310c84152001450c310c4815210c0855210c84146001504c3001144c3001504c3001148c3001504c3001144c3001504c310d4840a001504c3001144c3001504c3001148c3001504c3001144c3001504c310c84142001054c3001054c30014c503001094c3001054c3001054c30014c5030d08414208550c1e0850d41c0810d45c10c8414e0410d49c10c4814e10c0854e10c841400014c503001508c70014c503001148c70014c503001508c70014c50310d4840800144d03001508c700148d03001148c700144d03001508c7000d4841000d48410014c503001490c70014c503001094c70014c5030014c9070014c5030d08540400144d03001490c700148d03000d448100144d03000d4841000d4841000d4841001508c7001508c7001148c7001148c7001508c7001508c710d4841210d48406001508c7001508c7001148c7001148c7001508c7001508c7000d4841000d4841001490c7001490c7001094c7001094c70014c9070014c9070011484100114841001490c7001490c7000d4481000d4481000d4841000d4841000d4841000d4841001450c30014c907001508c310d4841a001450c30014c907001508c310d48404001450c300148d07001508c30014c481001450c300094c41001508c300094c41001450c30014c907001490c300114481001450c30014c9070011484100114841001450c300148d07001490c30014c481001450c300094c4100094c4100094c41001449030014d087000d5087000d5087001449030014d087000d5087000d508700144903000d1487000d1487000d1487001449031054c802000c9441000c9441001449030014d0870c95041c0c91440e001449030014d087000c9441000c944100144903001490c70008d4410008d4410014490300095041000c9441000c94410014d0870014d087000d5087000d50870014d0870014d087000d5087000d5087000d1487000d1487000d1487000d14871054c80e1054c800000c9441000c94410014d0870014d0870c95040e0c9504000014d0870014d087000c9441000c9441001490c7001490c70008d4410008d4410009504100095041000c9441000c94410014c9030014c9070014c903114c84180014c9030014c9070014c903000c548100148d0300148d0700148d030014c481000d4841000d4841000d4841000d48410014c9030014c9070014c90310c944100014c9030014c9070014c903000c548100148d0300148d0700148d030014c481000d4841000d4841000d4841000d48410014c9070014c907114c841a114c84160014c9070014c907000c5481000c548100148d0700148d07000d44810014c481000d4841000d4841000d4841000d48410014c9070014c90700114481001144810014c9070014c907000c5481000c548100148d0700148d07000d44810014c481000d4841000d4841000d4841000d4841150c8418150c8416150c8056150c8414150c8410001484c1000c5481000c54811508c4100014c481000d44810014c481000d4841000d4841000d4841000d484114c9041000150481001144810015048100114841001484c1000c5481000c548100114c410014c481000d44810014c481000d4841000d4841000d4841000d4841001450c3150c8412001490c300144c81001450c300148c41114c085000148c41001450c30014c841001490c30014c841001450c30014c84100094c410014c841001450c3150c840e001490c300144c81001450c300148c410011484100148c41001450c30014c841001490c30014c841001450c30014c84100094c410014c841150c840c114c8408114c804800144c81114c408800148c41000c944100148c41114840c80014c8410008d4410014c841000d48410014c841000d48410014c841150c840a114c8402114c804200144c81114c408200148c41000c944100148c41114840c20014c8410008d4410014c841000d48410014c841000d48410014c841150c8408150c8406114c840400144c81114c480400148c41000c944100148c4111484c040014c8410008d4410014c841000d48410014c841000d48410014c841150c8402150c84000011448100144c810011484100148c41000c944100148c4100114c410014c8410008d4410014c841000d48410014c841000d48410014c841
def certD6 : Nat :=
  0x1894430001498430001894430001950cb00018d44300014d84300018d4430001590cb0001894430001498430001894430001950cb0001914430001518430001914430001590cb0001894430001498430001894430001950cb00018d44300014d84300018d4430001158cb0001894430001498430001894430001950cb150c9840e00018c4810000d848100018c4810001894430001498430001894430001914cb00018d44300014d84300018d4430001518cb0001894430001498430001894430001914cb00019144300015184300019144300018c48100018944300014984300018944300018d50b00018d44300014d84300018d4430000c588100018944300014984300018944300018c481150c8418c00018c4810000d848100018c48100018944300018c9470001894430001950cb00018d44300018c94700018d4430001590cb000189443000188d470001894430001950cb0001914430001909470001914430001590cb00018944300018c9470001894430001950cb00018d44300018c94700018d4430001158cb000189443000188d470001894430001950cb150c9840c00018c4810000d848100018c48100018944300018c9470001894430001914cb00018d44300018c94700018d4430001518cb000189443000188d470001894430001914cb00019144300019094700019144300018c48100018944300018c94700018944300018d50b00018d44300018c94700018d4430000c5881000189443000188d4700018944300018c481150c8580a00018c4810000d848100018c4810001950cb0001950cb0001950cb0001950cb0001590cb0001590cb0001590cb0001590cb0001950cb0001950cb0001950cb0001950cb0001590cb0001590cb0001590cb0001590cb0001950cb0001950cb0001950cb0001950cb0001158cb0001158cb0001158cb0001158cb0001950cb0001950cb0001950cb0001950cb150c9840a00018c4810000d848100018c4810001914cb0001914cb0001914cb0001914cb0001518cb0001518cb0001518cb0001518cb0001914cb0001914cb0001914cb0001914cb114c9840a00018c4810000d848100018c48100018d50b00018d50b00018d50b00018d50b0d509840a0001884c10000c58810000c58810950d840a00018c4810000d848100018c481150c9840800018c4810000d848100018c48100018d44300014d84300018d4430001950cb00018d44300014d84300018d4430001194cb0001914430001518430001914430001950cb0001914430001518430001914430001194cb00018d44300014d84300018d4430001950cb00018d44300014d84300018d4430001158cb000188d43000188d47000188d430001950cb158410c8c00018c4810000d848100018c48100018d44300014d84300018d4430001914cb00018d44300014d84300018d4430000c58810001914430001518430001914430001914cb00019144300015184300019144300018c48100018d44300014d84300018d44300018d50b00018d44300014d84300018d4430000c5881000188d43000188d47000188d4300018c4810000d948100018c4810000d848100018c4810001950430001158430001950430001914cb0001950430001158430001950430001518cb0001950430001158430001950430001914cb00019504300011584300019504300018c481000195043000115843000195043158c9040a0001950430001158430001950430000c588100019504300011584300019504300018c48100019504300011584300019504300018c4810001895030001895070001895030001914cb00018d50300018d50700018d5030001518cb0001895030001895070001895030001914cb118414c8a00018c4810000d848100018c48100018950300018950700018950300019448100018d50300018d50700018d5030000c588100018950300018950700018950300018c4810000d908100018c4810000d848100018c4811950c840e1950c840c1950c804c1950c840a1950c408c1950c480a1950c084a1950c84081884150cc00018c5010001058c10001058c10001098c100018c5010001058c10001058c1188414d0c0001904c10001184c10001904c10001188c10001904c10001184c10001904c11884150ca0001904c10001184c10001904c10001188c10001904c10001184c10001904c1188410d4c0001944c10001584c10001944c10001588c10001944c10001584c10001944c11884114ca00018c5010001058c10001058c10001098c100018c5010001058c10001058c118840d50a0001904c10001184c10001904c10001188c10001904c10001184c10001904c11884150c80001904c10001184c10001904c10001188c10001904c10001184c10001904c100018904300009904300018904300009904300009184300009184300018d0430000d904300018904300009904300018904300009904300009184300009184315018c846150c8418400018904300009944300018904300009944300018508300009584300018d0430000d9443000189043000099443000189043000099443000185083000095843140c85184150c8418200018904300009904300018904300009904300009184300009184300018d0430000d9043000189043000099043000189043000099043000091843000091843100c85584114c841820001890430c85950060001890430c95005840001850830c550098400018d0430c9500582000189043085500d8400018904308d50058200018508304d500982014c85182150c841800001850830000d908300018d0830000d90830001850830000d908300018d0830000d90830001850830000d18830000d18830000d18830001850830001949071518c804400018c8410001850830000d948300018d0830000d94830001850830000d948300018d0830000d94830001850830000d58830001890c30000d588300018508300019490700011884100018c8410001850830000d908300018d0830000d90830001850830000d908300018d0830000d90830001850830000d18830000d18830000d188300018508300019094700015884100018c8410001850830c995040400018d083000151841000185083000188c4100018d083000188c4100018508300018c8410001890c300018c84100018508300018c84100011884100018c84100018550300018c94700018c9030001950cb00018550300018c94700018c9030001590cb000185503000188d47000188d030001950cb0001855030001909470001949030001590cb00018550300018c94700018c9030001950cb00018550300018c94700018c9030001158cb000185503000188d47000188d030001950cb0001855030000d88410001949030000d884100018550300018c94700018c9030001914cb00018550300018c94700018c9030001518cb000185503000188d47000188d030001914cb0001855030001909470000d88410000d884100018550300018c94700018c90300018d50b00018550300018c94700018c9030000c5881000185503000188d47000188d0300018c4810001855030000d88410000d88410000d884100018c94300018c94700018c9430001950cb00018c94300018c94700018c9430001590cb000188d43000188d47000188d430001950cb0001909430001909470001909430001590cb00018c94300018c94700018c9430001950cb00018c94300018c94700018c9430001158cb000188d43000188d47000188d430001950cb0000d88410000d88410000d88410000d884100018c94300018c94700018c9430001914cb00018c94300018c94700018c9430001518cb000188d43000188d47000188d430001914cb0001909430001909470001909430000d884100018c94300018c94700018c94300018d50b00018c94300018c94700018c9430000c5881000188d43000188d47000188d4300018c4810000d88410000d88410000d88410000d884100018c94700018c9470001950cb0001950cb00018c94700018c9470001590cb0001590cb000188d47000188d470001950cb0001950cb0001909470001909470001590cb0001590cb00018c94700018c9470001950cb0001950cb00018c94700018c9470001158cb0001158cb000188d47000188d470001950cb0001950cb0000d88410000d88410000d88410000d884100018c94700018c9470001914cb0001914cb00018c94700018c9470001518cb0001518cb000188d47000188d470001914cb0001914cb0001909470001909470000d88410000d884100018c94700018c94700018d50b00018d50b00018c94700018c9470000c58810000c5881000188d47000188d470000d848100018c4810000d88410000d88410000d88410000d88410001950cb0001950cb0001950cb0001950cb0001590cb0001590cb0001590cb0001590cb0001950cb0001950cb0001950cb0001950cb0001590cb0001590cb0001590cb0001590cb0001950cb0001950cb0001950cb0001950cb0001158cb0001158cb0001158cb0001158cb0001950cb0001950cb0001950cb0001950cb0000d88410000d88410000d88410000d88410001914cb0001914cb0001914cb0001914cb0001518cb0001518cb0001518cb0001518cb0001914cb0001914cb0001914cb0001914cb0000d88410000d88410000d88410000d884100018d50b00018d50b00018d50b00018d50b0001188410001884c10000c58810000c5881000118c4100018c4810000d848100018c4810000d88410000d88410000d88410000d88410001850c30001949070001890c30001589070001850c30001949070001950c3000158d070001850c30001949070001890c30001589070001850c30001949070001950c300018c8410001850c30001949070001890c30001589070001850c30001949070001950c3000158d070001850c30001949070001890c30001589070001850c30001949070001950c300018c8410001850c30001895070001890c30001499070001850c30001909470001914c300014d9070001850c30001895070001890c30001499070001850c30001909470001914c300018c8410001850c30001895070001890c300018d50b0001850c300018d507000118841000188c410001850c30001895070001890c300018c8410001850c300018c841000098c4100018c841000188d43000188d47000188d430001950cb000190d43000190d47000190d430001194cb000188d43000188d47000188d430001950cb000190d43000190d47000190d430001194cb000188d43000188d47000188d430001950cb00018d14300018d14700018d1430001158cb000188d43000188d47000188d430001950cb0000d88410000d88410000d88410000d8841000188d43000188d47000188d430001914cb000190d43000190d47000190d430000c5881000188d43000188d47000188d430001914cb000190d43000190d47000190d430000d8841000188d43000188d47000188d4300018d50b00018d14300018d14700018d1430000c5881000188d43000188d47000188d4300018c4810000d88410000d88410000d88410000d88410001850c30001949070001890c30001589070001850c3000194907000158d07000158d070001850c30001949070001890c30001589070001850c3000194907000098c4100018c8410001850c30001949070001890c30001589070001850c3000194907000158d07000158d070001850c30001949070001890c30001589070001850c3000194907000098c4100018c8410001850c30001499070001890c30001499070001850c300019094700014d90700014d9070001850c30001499070001890c30001499070001850c3000190947000098c4100018c8410001850c30c99504020001890c3000184c810001850c3000188c41000118841000188c410001850c300018c8410001890c300018c8410001850c300018c841000098c4100018c841000194503000158503000194503000158903000194503000158503000194503000158d0300019450300015850300019450300015890300019450300015850300019450300018c841000194503000158503000194503000158903000194503000158503000194503000158d0300019450300015850300019450300015890300019450300015850300019450300018c84100018550300014590300019054300014990300018550300014590300019054300014d90300018550300014590300019054300014990300018550300014590300019054300018c84100018550300018950700018950300018d50b00018550300018d50700018d503000188c4100018550300018950700018950300018c84100018550300018c8410000d884100018c841000194503000158503000194503000158903000194503000158503000194503000158d0300019450300015850300019450300015890300019450300015850300019450300018c841000194503000158503000194503000158903000194503000158503000194503000158d0300019450300015850300019450300015890300019450300015850300019450300018c84100014590300014590300019054300014990300014590300014590300019054300014d90300014590300014590300019054300014990300014590300014590300019054300018c8411950c8406150c85804150c81844000184c81150c41884000188c410000c9841000188c411508418c400018c84100008d84100018c8410000d884100018c8410000d884100018c841000190543000194907000190543000158907000190543000194907000190543000158d0700019054300019490700019054300015890700019054300019490700019054300018c84100018514300019490700018914300015890700018514300019490700018d143000158d070001851430001949070001891430001589070001851430001949070000d884100018c84100019054300018950700019054300014990700019054300019094700019054300014d90700019054300018950700019054300014990700019054300019094700019054300018c84100018514300018950700018914300018d50b00018514300018d50700018d143000188c4100018514300018950700018914300018c84100018514300018c8410000d884100018c841000194907000194907000158907000158907000194907000194907000158d07000158d070001949070001949070001589070001589070001949070001949070000d884100018c841000194907000194907000158907000158907000194907000194907000158d07000158d070001949070001949070001589070001589070001949070001949070000d884100018c84100018950700018950700014990700014990700019094700019094700014d90700014d9070001895070001895070001499070001499070001909470001909470000d884100018c84100018950700018950700018d50b00018d50b00018d50700018d5070000c9841000188c4100018950700018950700008d84100018c8410000d884100018c8410000d884100018c841000185503000190947000194903000194d0b000185503000190947000194903000158d0b000185503000190947000194903000194d0b00018550300019094700019490300018c841000185503000189147000194903000194d0b00018550300018d147000194903000158d0b000185503000189147000194903000194d0b00018550300018c84100019490300018c84100018550300019094700018950300018d50b00018550300019094700018d50300014d90b000185503000190947000189503000190d4b0001855030001909470000d884100018c84100018550300018914700018950300018d50b00018550300018d14700018d503000188c4100018550300018914700018950300018c84100018550300018c8410000d884100018c841000190543000194907000190543000158907000190543000194907000190543000158d0700019054300019490700019054300015890700019054300019490700019054300018c841000194907000194907000158907000158907000194907000194907000158d07000158d070001949070001949070001589070001589070001949070001949070000d884100018c84100019054300014990700019054300014990700019054300019094700019054300014d90700019054300014990700019054300014990700019054300019094700019054300018c841194c85004158c85002000118481000184c81000118841000188c410000c9841000188c41000118c4100018c84100008d84100018c8410000d884100018c8410000d884100018c841000194907000194907000158907000158907000194907000194907000158d07000158d070001949070001949070001589070001589070001949070001949070000d884100018c841000194907000194907000158907000158907000194907000194907000158d07000158d070001949070001949070001589070001589070001949070001949070000d884100018c84100014990700014990700014990700014990700019094700019094700014d90700014d9070001499070001499070001499070001499070001909470001909470000d884100018c841194c850020c9950400000118481000184c81000118841000188c410000c9841000188c41000118c4100018c84100008d84100018c8410000d884100018c8410000d884100018c841
def certD7 : Nat :=
  0x1d8843000019c84300001d8843000019c84300001d88430000099c4300001d884300001d950f00001d8843000019c84300001d8843000019c84300001d88430000099c4300001d8843000019d50f00001d8843000019c84300001d8843000019c84300001d88430000099c4300001d884300001d950f00001d8843000019c84300001d8843000019c84300001d88430000099c4300001d8843000019d50f00001d8843000019c84300001d8843000019c84300001d88430000099c4300001d884300001d950f00001d8843000019c84300001d8843000019c84300001d88430000099c4300001d88430000159d0f00001d8843000019c84300001d8843000019c84300001d88430000099c4300001d884300001d950f00001d8843000019c84300001d8843000019c84300001d88430000099c4300001d884300001d04c100001c98430000189c4300001c9843000018dc8300001c5883000018dc4300001cd84300001d590f00001c98430000189c4300001c98430000191c8300001c58830000191c4300001d18430000195d0f00001c98430000189c4300001c9843000018dc8300001c5883000018dc4300001cd84300001d590f00001c98430000189c4300001c98430000195c8300001c58830000195c4300001d584300001d04c100001c98430000189c4300001c9843000018dc8300001c5883000018dc4300001cd84300001d194f00001c98430000189c4300001c98430000191c8300001c58830000191c4300001d18430000105cc100001c98430000189c4300001c9843000018dc8300001c5883000018dc4300001cd84300001d04c100001c98430000189c4300001c984300001d04c100001c588300001d04c1000011c4c100001d04c100001d8843000009d84300001d8843000009d84300001d88430000099c4300001d884300001d950f00001d8843000009d84300001d8843000009d84300001d88430000099c4300001d8843000019d50f00001d8843000009d84300001d8843000009d84300001d88430000099c4300001d884300001d950f00001d8843000009d84300001d8843000009d84300001d88430000099c4300001d8843000019d50f00001d8843000009d84300001d8843000009d84300001d88430000099c4300001d884300001d950f00001d8843000009d84300001d8843000009d84300001d88430000099c4300001d88430000159d0f00001d8843000009d84300001d8843000009d84300001d88430000099c4300001d884300001d950f00001d8843000009d84300001d8843000009d84300001d88430000099c4300001d884300001d04c100001c984300001cd88700001c9843000018dc8700001c588300001cd88700001cd84300001d590f00001c984300001d188700001c98430000191c8700001c588300001d188700001d18430000195d0f00001c984300001cd88700001c9843000018dc8700001c588300001cd88700001cd84300001d590f00001c984300001d588700001c98430000195c8700001c588300001d588700001d584300001d04c100001c984300001cd88700001c9843000018dc8700001c588300001cd88700001cd84300001d194f00001c984300001d188700001c98430000191c8700001c588300001d188700001d18430000105cc100001c984300001cd88700001c9843000018dc8700001c588300001cd88700001cd84300001d04c100001c984300001d04c100001c984300001d04c100001c588300001d04c1000011c4c100001d04c100001d88430000099c4300001d884300001d0d8b00001d88430000099c4300001d884300001d950f00001d88430000099c4300001d884300001d0d8b00001d88430000099c4300001d8843000019d50f00001d88430000099c4300001d884300001cd18b00001d88430000099c4300001d884300001d950f00001d88430000099c4300001d884300001d4d8b00001d88430000099c4300001d8843000019d50f00001d88430000099c4300001d884300001d0d8b00001d88430000099c4300001d884300001d950f00001d88430000099c4300001d884300001d0d8b00001d88430000099c4300001d88430000159d0f00001d88430000099c4300001d884300001cd18b00001d88430000099c4300001d884300001d950f00001d88430000099c4300001d884300001d04c100001d88430000099c4300001d884300001d04c100001cd88300001cd88700001cd88300001d0d8b00001cd88300001cd88700001cd88300001d590f00001d188300001d188700001d188300001d0d8b00001d188300001d188700001d18830000195d0f00001cd88300001cd88700001cd88300001cd18b00001cd88300001cd88700001cd88300001d590f00001d588300001d588700001d588300001d4d8b00001d588300001d588700001d588300001d04c100001cd88300001cd88700001cd88300001d0d8b00001cd88300001cd88700001cd88300001d194f00001d188300001d188700001d188300001d0d8b00001d188300001d188700001d18830000105cc100001cd88300001cd88700001cd88300001cd18b00001cd88300001cd88700001cd88300001d04c118950dc40600001d04c1000011c4c100001d04c1000011c8c100001d04c1000011c4c100001d04c100001d950f00001d950f00001d950f00001d950f00001d950f00001d950f00001d950f00001d950f000019d50f000019d50f000019d50f000019d50f000019d50f000019d50f000019d50f000019d50f00001d950f00001d950f00001d950f00001d950f00001d950f00001d950f00001d950f00001d950f000019d50f000019d50f000019d50f000019d50f000019d50f000019d50f000019d50f000019d50f00001d950f00001d950f00001d950f00001d950f00001d950f00001d950f00001d950f00001d950f0000159d0f0000159d0f0000159d0f0000159d0f0000159d0f0000159d0f0000159d0f0000159d0f00001d950f00001d950f00001d950f00001d950f00001d950f00001d950f00001d950f00001d950f19d50c840600001d04c1000011c4c100001d04c1000011c8c100001d04c1000011c4c100001d04c100001d590f00001d590f00001d590f00001d590f00001d590f00001d590f00001d590f00001d590f0000195d0f0000195d0f0000195d0f0000195d0f0000195d0f0000195d0f0000195d0f0000195d0f00001d590f00001d590f00001d590f00001d590f00001d590f00001d590f00001d590f00001d590f15d90c840600001d04c1000011c4c100001d04c1000011c8c100001d04c1000011c4c100001d04c100001d194f00001d194f00001d194f00001d194f00001d194f00001d194f00001d194f00001d194f11d94c840600001cc5010000105cc10000105cc10000109cc100001cc5010000105cc10000105cc10dd950840600001d04c1000011c4c100001d04c1000011c8c100001d04c1000011c4c100001d04c11950dc840400001d04c1000011c4c100001d04c1000011c8c100001d04c1000011c4c100001d04c100001d4503000015c50300001d4503000015c90300001d4503000015c50300001d4503000015cd0300001d4503000015c50300001d4503000015c90300001d4503000015c50300001d450300001cc84100001d4503000015c50300001d4503000015c90300001d4503000015c50300001d4503000015cd0300001d4503000015c50300001d4503000015c90300001d4503000015c50300001d450300001cc8410000145d030000145d0300001d05430000149d030000145d030000145d0300001d0543000014dd030000145d030000145d0300001d05430000149d030000145d030000145d0300001d054300001cc84100001d8503000019c50300001d8503000019c90300001d8503000019c50300001d8503000019cd0300001d8503000019c50300001d8503000019c90300001d8503000019c50300001d850300001cc84100001d4503000015c50300001d4503000015c90300001d4503000015c50300001d4503000015cd0300001d4503000015c50300001d4503000015c90300001d4503000015c50300001d450300001cc84100001d4503000015c50300001d4503000015c90300001d4503000015c50300001d4503000015cd0300001d4503000015c50300001d4503000015c90300001d4503000015c50300001d450300001cc8410000145d030000145d0300001d05430000149d030000145d030000145d0300001d0543000014dd030000145d030000145d0300001d05430000149d030000145d030000145d0300001d054300001cc8410c85d950020c85951c000c81951c4000001c4c810c41951c8000001c8c4100000c9c4100001c8c410841951cc000001cc841000008dc4100001cc84100000dc84100001cc84100000dc84100001cc84100001c4943000019c94300001d8943000019c94300001c4943000019cd4300001d8943000019cd4300001c4943000019c94300001d8943000019c94300001c4943000019d14300001d8943000019d14300001c4943000019c94300001d8943000019c94300001c4943000019cd4300001d8943000019cd4300001c4943000019c94300001d8943000019c94300001c494300001d0c8100001d894300000c9c4100001c4943000019c94300001d8943000019c94300001c4943000019cd4300001d8943000019cd4300001c4943000019c94300001d8943000019c94300001c4943000019d14300001d8943000019d14300001c4943000019c94300001d8943000019c94300001c4943000019cd4300001d8943000019cd4300001c4943000019c94300001d8943000019c94300001c4943000009d44100001d894300000c9c4100001c49430000189d430000189d430000189d4300001c4943000018dd4300001d4983000018dd4300001c49430000189d430000189d430000189d4300001c49430000191d4300001d49830000191d4300001c49430000189d430000189d430000189d4300001c4943000018dd4300001d4983000018dd4300001c49430000189d430000189d430000189d4300001c4943000009d84100001d498300000c9c4100001c494300001cd48710c9d9440000001d944100001c494300001cd48700000c9c4100000c9c4100001c494300001c94c7000008dc41000008dc4100001c494300001d148700000c9c4100000c9c4100001c494300001cd4870000091c410000091c4100001c494300001cd48700000c9c4100000c9c4100001c494300001c94c7000008dc41000008dc4100001c4943000009d44100000c9c4100000c9c4100001c498300001cd48700001d498300000dd48700001c498300001cd48700001d498300000dd48700001c498300000d5c8700001d498300000d5c8700001c498300001d148700001d4983000011d48700001c498300001cd48700001d498300000dd48700001c498300001cd48700001d498300000dd48700001c498300000d5c8700001d498300000d5c8700001c498300001d0c8100001d498300000c9c4100001c498300001cd48700000dd88700000dd88700001c498300001cd48700000dd88700000dd88700001c498300001c94c700000d9c8700000d9c8700001c498300001d1487000011d887000011d88700001c498300001cd48700000dd88700000dd88700001c498300001cd48700000dd88700000dd88700001c498300001c94c700000d9c8700000d9c8700001c4983000009d44100000c9c4100000c9c4100001c498300001cd48700001d498300000dd48700001c498300001cd48700001d498300000dd48700001c498300000d5c8700001d498300000d5c8700001c498300001d148700001d4983000011d48700001c498300001cd48700001d498300000dd48700001c498300001cd48700001d498300000dd48700001c498300000d5c8700001d498300000d5c8700001c4983000009d84100001d498300000c9c4100001c498300001cd487000015d84100001d944100001c498300001cd48700000c9c4100000c9c4100001c498300001c94c7000008dc41000008dc4100001c498300001d148700000c9c4100000c9c4100001c498300001cd4870000091c410000091c4100001c498300001cd48700000c9c4100000c9c4100001c498300001c94c7000008dc41000008dc4100001c4983000009d44100000c9c4100000c9c4100001cd48700001cd48700000dd48700000dd48700001cd48700001cd48700000dd48700000dd48700000d5c8700000d5c8700000d5c8700000d5c8700001d148700001d1487000011d487000011d48700001cd48700001cd48700000dd48700000dd48700001cd48700001cd48700000dd48700000dd48700000d5c8700000d5c8700000d5c8700000d5c87000011cc8100001d0c8100000c9c4100000c9c4100001cd48700001cd48700000dd88700000dd88700001cd48700001cd48700000dd88700000dd88700001c94c700001c94c700000d9c8700000d9c8700001d148700001d1487000011d887000011d88700001cd48700001cd48700000dd88700000dd88700001cd48700001cd48700000dd88700000dd88700001c94c700001c94c700000d9c8700000d9c87000009d441000009d44100000c9c4100000c9c4100001cd48700001cd48700000dd48700000dd48700001cd48700001cd48700000dd48700000dd48700000d5c8700000d5c8700000d5c8700000d5c8700001d148700001d1487000011d487000011d48700001cd48700001cd48700000dd48700000dd48700001cd48700001cd48700000dd48700000dd48700000d5c8700000d5c8700000d5c8700000d5c87000009d841000009d84100000c9c4100000c9c4100001cd48700001cd487000019d44100001d944100001cd48700001cd48700000c9c4100000c9c4100001c94c700001c94c7000008dc41000008dc4100001d148700001d148700000c9c4100000c9c4100001cd48700001cd4870000091c410000091c4100001cd48700001cd48700000c9c4100000c9c4100001c94c700001c94c7000008dc41000008dc41000009d441000009d44100000c9c4100000c9c41
def certD8 : Nat :=
  0x2188431a08432188431a084321884309a04321884321d50f2188431a08432188431a084321884309a0432188431e150f2188431a08432188431a084321884309a04321884321d50f2188431a08432188431a084321884309a0432188431e150f2188431a08432188431a084321884309a04321884321d50f2188431a08432188431a084321884309a04321884315e10f2188431a08432188431a084321884309a04321884321d50f2188431a08432188431a084321884309a0432188432104c120984318a04320984319e08320588319e04321d84321d50f20984318a04320984319e08320588319e04321d8431e150f20984318a04320984319e08320588319e04321d84321d50f20984318a04320984319e08320588319e04321d8431e150f20984318a04320984319e08320588319e04321d84321d50f20984318a04320984319e08320588319e04321d84315e10f20984318a04320984319e08320588319e04321d84321d50f20984318a04320984319e08320588319e04321d8432104c12188431a08432188431a084321884309a043218843215d0f2188431a08432188431a084321884309a0432188431d610f2188431a08432188431a084321884309a043218843215d0f2188431a08432188431a084321884309a0432188431da14f2188431a08432188431a084321884309a043218843211d4f2188431a08432188431a084321884309a0432188431da10f2188431a08432188431a084321884309a043218843219d0f2188431a08432188431a084321884309a0432188432104c120984318a04320984320dd8b20588320dd8720dd83215d0f20984318a043209843211d8b205883211d87211d831d610f20984318a04320984320dd8b20588320dd8720dd83215d0f20984318a043209843215d8b205883215d87215d832104c120984318a04320984320dd8b20588320dd8720dd83211d4f20984318a043209843211d8b205883211d87211d831060c120984318a04320984320dd8b20588320dd8720dd832104c120984318a0432098432104c12058832104c11204c12104c120c8430e084320c8430e084320c84308e04320c84321d953208c430ca043208c4321d953204c8321d95321d95321d95320c8430e084320c8430e084320c84308e04320c8431e1953208c430ca043208c431e1953204c831e19531e19531e195320c8430e084320c8430e084320c84308e04320c84321d953208c430ca043208c4321d953204c8321d95321d95321d95320c8430e084320c8430e084320c84308e04320c8431e1953208c430ca043208c431e1953204c831e19531e19531e195320c8430e084320c8430e084320c84308e04320c84321d953208c430ca043208c4321d953204c8321d95321d95321d95320c8430e084320c8430e084320c84308e04320c84319e153208c430ca043208c4319e153204c8319e15319e15319e15320c8430e084320c8430e084320c84308e04320c84321d953208c430ca043208c4321d953204c8321d95321d95321d95320c8430e084320c8430e084320c84308e04320c843214501208c430ca043208c43214501204c8321450116050121450120c8430e084320c8430e084320c84308e04320c843219d53208c430ca043208c43219d53204c83219d53219d53219d5320c8430e084320c8430e084320c84308e04320c8431da153208c430ca043208c431da153204c831da1531da1531da15320c8430e084320c8430e084320c84308e04320c843219d53208c430ca043208c43219d53204c83219d53219d53219d5320c8430e084320c8430e084320c84308e04320c843214501208c430ca043208c43214501204c8321450116050121450120c8430e084320c8430e084320c84308e04320c843215d93208c430ca043208c43215d93204c83215d93215d93215d9320c8430e084320c8430e084320c84308e04320c843146101208c430ca043208c43146101204c8321054114610114610120c8430e084320c8430e084320c84308e04320c843214501208c430ca043208c43214501204c8321450116050121450120c8430e084320c8430e084320c84308e04320c843214501208c430ca043208c43214501204c832145011605012145012094430a14432094430a144309604309604320d4430e14432094430a14432094430a14430960430960432114431214432094430a14432094430a144309604309604320d4430e14432094430a14432094430a1443096043096043210c85210c852094430a18432094430a184320548309a04320d4430e18432094430a18432094430a184320548309a0432114431218432094430a18432094430a184320548309a04320d4430e18432094430a18432094430a184320548309a043210c85215d812094430a14432094430a144309604309604320d4430e14432094430a14432094430a14430960430960432114431214432094430a14432094430a144309604309604320d4430e14432094430a14432094430a1443096043096043210c85219d412094430a1c432094430a1c4320548309e04320d4430e1c432094430a1c432094430a1c4320548309e043211443121c432094430a1c432094430a1c4320548309e04320d4430e1c432094430a1c432094430a1c4320548309e0431da141219d412094430a14432094430a144309604309604320d4430e14432094430a14432094430a14430960430960432114431214432094430a14432094430a144309604309604320d4430e14432094430a14432094430a1443096043096043210c8521d9412094430a18432094430a184320548309a04320d4430e18432094430a18432094430a184320548309a0432114431218432094430a18432094430a184320548309a04320d4430e18432094430a18432094430a184320548309a04319e14121d9412094430a14432094430a144309604309604320d4430e14432094430a14432094430a14430960430960432114431214432094430a14432094430a144309604309604320d4430e14432094430a14432094430a14430960430960431e194121d94120944321d94120944321d94120548321d94120d44321d94120944321d94120944321d94120548321d94121144321d94120944321d94120944321d94120548321d94120d44321d94120944321d94120944321d94120548321d9411e194121d9412054830e148320d4830e14832054830e148320d4830e14832054830d60830d60830d60832054831214832114831214832054830e148320d4830e14832054830e148320d4830e14832054830d60830d60830d6083205483218947210c8520c8412054830e188320d4830e18832054830e188320d4830e18832054830da0832094c30da0832054831218832114831218832054830e188320d4830e18832054830e188320d4830e18832054830da0832094c30da08320548321894716084120c8412054830e148320d4830e14832054830e148320d4830e14832054830d60830d60830d60832054831214832114831214832054830e148320d4830e14832054830e148320d4830e14832054830d60830d60830d60832054832149871a084120c8412054830e1c8320d4830e1c832054830e1c8320d4830e1c832054830de0832094c30de083205483121c83211483121c832054830e1c8320d4830e1c832054830e1c8320d4830e1c832054830de0832094c30de08320548321c94716084120c8412054830e148320d4830e14832054830e148320d4830e14832054830d60830d60830d60832054831214832114831214832054830e148320d4830e14832054830e148320d4830e14832054830d60830d60830d60832054832189471e084120c8412054830e188320d4830e18832054830e188320d4830e18832054830da0832094c30da0832054831218832114831218832054830e188320d4830e18832054830e188320d4830e18832054830da0832094c30da08320548321894716084120c8412054830e148320d4830e14832054830e148320d4830e14832054830d60830d60830d60832054831214832114831214832054830e148320d4830e14832054830e148320d4830e14832054830d60830d60830d60832054832149871a084120c84120548321d94120d483196041205483208c4120d483208c4120548320c8412094c320c84120548320c84121148320c84120548321084120d483210841205483208c4120d483208c4120548320c8412094c320c84120548320c84116084120c841
def certD : Nat → Nat
  | 1 => certD1
  | 2 => certD2
  | 3 => certD3
  | 4 => certD4
  | 5 => certD5
  | 6 => certD6
  | 7 => certD7
  | 8 => certD8
  | _ => 0
end Erdos556N5
end
section
namespace Erdos556N5
def catAdj (k j x y : Nat) : Bool := Nat.testBit ((catL k).getD j 0) (k * x + y)
def ext (k j S x y : Nat) : Bool :=
  if x < k then (if y < k then catAdj k j x y else Nat.testBit S x)
  else (if y < k then Nat.testBit S y else false)
def fld (k n : Nat) : Nat := (certD k >>> (wid k * n)) % 2 ^ wid k
def wv (v a : Nat) : Nat := (v >>> (2 + 4 * a)) % 16
def pv (v x : Nat) : Nat := (v >>> (6 + 4 * x)) % 16
def wcol (v : Nat) : Bool := (v >>> 1) % 2 == 1
def isoJ (v : Nat) : Nat := (v >>> 1) % 32
def witOK (k j S v : Nat) : Bool :=
  (List.range 5).all fun a => decide (wv v a < k + 1) &&
    ((List.range 5).all fun a' => a == a' || wv v a != wv v a') &&
    (ext k j S (wv v a) (wv v ((a + 1) % 5)) == wcol v)
def isoOK (k j S v : Nat) : Bool :=
  decide (isoJ v < (catL (k + 1)).length) &&
  (List.range (k + 1)).all fun x => decide (pv v x < k + 1) &&
    (List.range (k + 1)).all fun y => x == y ||
      (pv v x != pv v y && catAdj (k + 1) (isoJ v) x y == ext k j S (pv v x) (pv v y))
def certOKv (k j S v : Nat) : Bool := if v % 2 == 1 then witOK k j S v else isoOK k j S v
def certOK (k j S : Nat) : Bool := certOKv k j S (fld k (j * 2 ^ k + S))
def checkLevel (k : Nat) : Bool :=
  (List.range (catL k).length).all fun j => (List.range (2 ^ k)).all fun S => certOK k j S
set_option maxRecDepth 100000 in
theorem chk1 : checkLevel 1 = true := by decide
set_option maxRecDepth 100000 in
theorem chk2 : checkLevel 2 = true := by decide
set_option maxRecDepth 100000 in
theorem chk3 : checkLevel 3 = true := by decide
set_option maxRecDepth 100000 in
theorem chk4 : checkLevel 4 = true := by decide
set_option maxRecDepth 100000 in
theorem chk5 : checkLevel 5 = true := by decide
set_option maxRecDepth 100000 in
theorem chk6 : checkLevel 6 = true := by decide
set_option maxRecDepth 100000 in
theorem chk7 : checkLevel 7 = true := by decide
set_option maxRecDepth 100000 in
theorem chk8 : checkLevel 8 = true := by decide
end Erdos556N5
end
section
namespace Erdos556N5
open SimpleGraph
open scoped SimpleGraph
theorem five_cycle_of_fun {V : Type*} {G : SimpleGraph V} (f : Fin 5 → V)
    (hinj : Function.Injective f) (hadj : ∀ i : Fin 5, G.Adj (f i) (f (i + 1))) :
    cycleGraph 5 ⊑ G := by
  refine ⟨⟨⟨f, ?_⟩, hinj⟩⟩
  intro i j hij
  rcases (cycleGraph_adj (n := 3)).mp hij with h | h
  · have hi : i = j + 1 := by rw [← h, add_sub_cancel]
    rw [hi]; exact (hadj j).symm
  · have hj : j = i + 1 := by rw [← h, add_sub_cancel]
    rw [hj]; exact hadj i
def Symm {k : Nat} (c : Fin k → Fin k → Bool) : Prop := ∀ x y, c x y = c y x
def NoMono {k : Nat} (c : Fin k → Fin k → Bool) : Prop :=
  ∀ w : Fin 5 → Fin k, Function.Injective w → ∀ b : Bool, ¬ ∀ i : Fin 5, c (w i) (w (i + 1)) = b
def InCat (k : Nat) (c : Fin k → Fin k → Bool) : Prop :=
  ∃ j < (catL k).length, ∃ σ : Fin k → Fin k, Function.Injective σ ∧
    ∀ x y : Fin k, x ≠ y → c (σ x) (σ y) = catAdj k j x y
theorem checkLevel_sound {k : Nat} (h : checkLevel k = true) {j S : Nat}
    (hj : j < (catL k).length) (hS : S < 2 ^ k) : certOK k j S = true := by
  unfold checkLevel at h
  simp only [List.all_eq_true, List.mem_range] at h
  exact h j hj S hS
theorem wit_sound {k j S v : Nat} (h : witOK k j S v = true) :
    (∀ a < 5, wv v a < k + 1) ∧ (∀ a < 5, ∀ a' < 5, a ≠ a' → wv v a ≠ wv v a') ∧
    ∀ a < 5, ext k j S (wv v a) (wv v ((a + 1) % 5)) = wcol v := by
  unfold witOK at h
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  refine ⟨fun a ha => (h a ha).1.1, fun a ha a' ha' hne => ?_, fun a ha => (h a ha).2⟩
  rcases (h a ha).1.2 a' ha' with h1 | h1
  · exact absurd h1 hne
  · exact h1
theorem iso_sound {k j S v : Nat} (h : isoOK k j S v = true) :
    isoJ v < (catL (k + 1)).length ∧ (∀ x < k + 1, pv v x < k + 1) ∧
    ∀ x < k + 1, ∀ y < k + 1, x ≠ y →
      pv v x ≠ pv v y ∧ catAdj (k + 1) (isoJ v) x y = ext k j S (pv v x) (pv v y) := by
  unfold isoOK at h
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  refine ⟨h.1, fun x hx => (h.2 x hx).1, fun x hx y hy hne => ?_⟩
  rcases (h.2 x hx).2 y hy with h1 | h1
  · exact absurd h1 hne
  · exact h1
theorem exists_mask : ∀ (k : Nat) (b : Nat → Bool), ∃ S < 2 ^ k, ∀ i < k, Nat.testBit S i = b i
  | 0, _ => ⟨0, by simp, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | k + 1, b => by
    obtain ⟨S, hS, hb⟩ := exists_mask k (fun i => b (i + 1))
    refine ⟨2 * S + (if b 0 then 1 else 0), ?_, ?_⟩
    · rw [pow_succ]; split <;> omega
    · intro i hi
      cases i with
      | zero => cases h0 : b 0 <;> simp
      | succ i =>
        rw [Nat.testBit_succ]
        have : (2 * S + (if b 0 then 1 else 0)) / 2 = S := by split <;> omega
        rw [this]; exact hb i (by omega)
theorem ne_add_one5 : ∀ i : Fin 5, i ≠ i + 1 := by decide
theorem val_add_one5 (a : Fin 5) : ((a + 1 : Fin 5) : Nat) = (a.val + 1) % 5 := by
  fin_cases a <;> rfl
theorem step (k : Nat) (hk : checkLevel k = true)
    (ih : ∀ c : Fin k → Fin k → Bool, Symm c → NoMono c → InCat k c)
    (c : Fin (k + 1) → Fin (k + 1) → Bool) (hs : Symm c) (hn : NoMono c) : InCat (k + 1) c := by
  obtain ⟨j, hj, σ, hσi, hσ⟩ := ih (fun x y => c x.castSucc y.castSucc) (fun x y => hs _ _)
    (fun w hw b hb => hn (fun i => (w i).castSucc) ((Fin.castSucc_injective _).comp hw) b hb)
  obtain ⟨S, hS, hSb⟩ := exists_mask k
    (fun i => if h : i < k then c (σ ⟨i, h⟩).castSucc (Fin.last k) else false)
  let τ : Nat → Fin (k + 1) := fun x => if h : x < k then (σ ⟨x, h⟩).castSucc else Fin.last k
  have hτv : ∀ x, (h : x < k) → τ x = (σ ⟨x, h⟩).castSucc := fun x h => dif_pos h
  have hτl : ∀ x, ¬ x < k → τ x = Fin.last k := fun x h => dif_neg h
  have hτi : ∀ x < k + 1, ∀ y < k + 1, τ x = τ y → x = y := by
    intro x hx y hy he
    by_cases h1 : x < k <;> by_cases h2 : y < k
    · rw [hτv x h1, hτv y h2] at he
      have h3 := congrArg Fin.val (hσi (Fin.castSucc_injective _ he))
      simpa using h3
    · rw [hτv x h1, hτl y h2] at he
      have h3 := congrArg Fin.val he
      simp only [Fin.val_castSucc, Fin.val_last] at h3
      have := (σ ⟨x, h1⟩).isLt
      omega
    · rw [hτl x h1, hτv y h2] at he
      have h3 := congrArg Fin.val he
      simp only [Fin.val_castSucc, Fin.val_last] at h3
      have := (σ ⟨y, h2⟩).isLt
      omega
    · omega
  have key : ∀ x < k + 1, ∀ y < k + 1, x ≠ y → c (τ x) (τ y) = ext k j S x y := by
    intro x hx y hy hne
    unfold ext
    by_cases h1 : x < k <;> by_cases h2 : y < k
    · rw [hτv x h1, hτv y h2, if_pos h1, if_pos h2]
      exact hσ ⟨x, h1⟩ ⟨y, h2⟩ (fun h => hne (congrArg Fin.val h))
    · rw [hτv x h1, hτl y h2, if_pos h1, if_neg h2, hSb x h1]
      simp only [dif_pos h1]
    · rw [hτl x h1, hτv y h2, if_neg h1, if_pos h2, hSb y h2, hs]
      simp only [dif_pos h2]
    · omega
  have hc := checkLevel_sound hk hj hS
  unfold certOK certOKv at hc
  generalize fld k (j * 2 ^ k + S) = v at hc
  split at hc
  · obtain ⟨h1, h2, h3⟩ := wit_sound hc
    exfalso
    refine hn (fun a => τ (wv v a.val)) ?_ (wcol v) ?_
    · intro a a' he
      have h4 := hτi _ (h1 a a.isLt) _ (h1 a' a'.isLt) he
      by_contra hne
      exact h2 a a.isLt a' a'.isLt (fun h => hne (Fin.ext h)) h4
    · intro a
      have ha := a.isLt
      show c (τ (wv v a.val)) (τ (wv v (a + 1 : Fin 5).val)) = wcol v
      rw [val_add_one5, key _ (h1 _ ha) _ (h1 _ (Nat.mod_lt _ (by norm_num)))
        (h2 _ ha _ (Nat.mod_lt _ (by norm_num)) (by omega))]
      exact h3 _ ha
  · obtain ⟨h1, h2, h3⟩ := iso_sound hc
    refine ⟨isoJ v, h1, fun x => τ (pv v x.val), ?_, ?_⟩
    · intro x y he
      have h4 := hτi _ (h2 x x.isLt) _ (h2 y y.isLt) he
      by_contra hne
      exact (h3 x x.isLt y y.isLt (fun h => hne (Fin.ext h))).1 h4
    · intro x y hne
      obtain ⟨hp, hcat⟩ := h3 x x.isLt y y.isLt (fun h => hne (Fin.ext h))
      show c (τ (pv v x.val)) (τ (pv v y.val)) = catAdj (k + 1) (isoJ v) x.val y.val
      rw [key _ (h2 x x.isLt) _ (h2 y y.isLt) hp, hcat]
theorem checkAll : ∀ k, 1 ≤ k → k ≤ 8 → checkLevel k = true := by
  intro k h1 h2
  interval_cases k
  exacts [chk1, chk2, chk3, chk4, chk5, chk6, chk7, chk8]
theorem classify : ∀ k, 1 ≤ k → k ≤ 9 →
    ∀ c : Fin k → Fin k → Bool, Symm c → NoMono c → InCat k c := by
  intro k hk1
  induction k, hk1 using Nat.le_induction with
  | base =>
    intro _ c _ _
    exact ⟨0, by decide, id, fun _ _ h => h, fun x y h => absurd (Subsingleton.elim x y) h⟩
  | succ k hk ih =>
    intro hk9
    exact step k (checkAll k hk (by omega)) (ih (by omega))
theorem no_free_nine (c : Fin 9 → Fin 9 → Bool) (hs : Symm c) : ¬ NoMono c := by
  intro hn
  obtain ⟨j, hj, _⟩ := classify 9 (by norm_num) le_rfl c hs hn
  simp [catL] at hj
theorem graph_classify {V : Type*} (R B : SimpleGraph V) {k : Nat} (hk1 : 1 ≤ k) (hk9 : k ≤ 9)
    (f : Fin k → V) (hf : Function.Injective f)
    (hcov : ∀ x y : Fin k, x ≠ y → ¬ R.Adj (f x) (f y) → B.Adj (f x) (f y))
    (hR : ¬ cycleGraph 5 ⊑ R) (hB : ¬ cycleGraph 5 ⊑ B) :
    ∃ j < (catL k).length, ∃ σ : Fin k → Fin k, Function.Injective σ ∧
      ∀ x y : Fin k, x ≠ y → (R.Adj (f (σ x)) (f (σ y)) ↔ catAdj k j x y = true) := by
  classical
  obtain ⟨j, hj, σ, hσi, hσ⟩ := classify k hk1 hk9 (fun x y => decide (R.Adj (f x) (f y)))
    (fun x y => decide_eq_decide.2 (R.adj_comm _ _)) (by
      intro w hw b hb
      cases b
      · apply hB
        refine five_cycle_of_fun (fun i => f (w i)) (hf.comp hw) fun i => ?_
        exact hcov _ _ (fun he => ne_add_one5 i (hw he)) (of_decide_eq_false (hb i))
      · exact hR (five_cycle_of_fun (fun i => f (w i)) (hf.comp hw)
          fun i => of_decide_eq_true (hb i)))
  refine ⟨j, hj, σ, hσi, fun x y h => ?_⟩
  rw [← hσ x y h]
  simp
theorem two_colour_nine {V : Type*} (R B : SimpleGraph V) (f : Fin 9 → V)
    (hf : Function.Injective f)
    (hcov : ∀ x y : Fin 9, x ≠ y → ¬ R.Adj (f x) (f y) → B.Adj (f x) (f y)) :
    cycleGraph 5 ⊑ R ∨ cycleGraph 5 ⊑ B := by
  by_contra h
  obtain ⟨j, hj, _⟩ := graph_classify R B (by norm_num) le_rfl f hf hcov
    (fun h1 => h (Or.inl h1)) (fun h1 => h (Or.inr h1))
  simp [catL] at hj
theorem ramsey_K9 (c : Fin 2 → SimpleGraph (Fin 9))
    (hc : (⊤ : SimpleGraph (Fin 9)).IsEdgeColouring c) : ∃ i, cycleGraph 5 ⊑ c i := by
  rcases two_colour_nine (c 0) (c 1) id Function.injective_id (by
    intro x y hxy hn
    have h1 : (⨆ i, c i).Adj x y := by rw [← hc.1]; exact hxy
    obtain ⟨i, hi⟩ := iSup_adj.mp h1
    fin_cases i
    · exact absurd hi hn
    · exact hi) with h | h
  · exact ⟨0, h⟩
  · exact ⟨1, h⟩
theorem multicolourRamsey_C5_two_le : multicolourRamsey (cycleGraph 5) 2 ≤ 9 :=
  Nat.sInf_le ramsey_K9
end Erdos556N5
end
section
namespace Erdos556N5
namespace L1F
open SimpleGraph
def c5at (m s : Nat) (col : Nat → Nat → Nat) : Bool :=
  (List.range m).any fun a1 => s != a1 && (List.range m).any fun a2 =>
    s != a2 && a1 != a2 && col a1 a2 == col s a1 && (List.range m).any fun a3 =>
      s != a3 && a1 != a3 && a2 != a3 && col a2 a3 == col s a1 && (List.range m).any fun a4 =>
        s != a4 && a1 != a4 && a2 != a4 && a3 != a4 && col a3 a4 == col s a1 &&
          col a4 s == col s a1
theorem nd5 {V : Type*} {a b c d e : V} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) (h4 : a ≠ e)
    (h5 : b ≠ c) (h6 : b ≠ d) (h7 : b ≠ e) (h8 : c ≠ d) (h9 : c ≠ e) (h10 : d ≠ e) :
    [a, b, c, d, e].Nodup := by
  simp [List.nodup_cons, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
theorem c5at_sound {V : Type*} (C : Nat → SimpleGraph V) (g : Nat → V) {m s : Nat}
    {col : Nat → Nat → Nat} (hs : s < m)
    (hg : ∀ a < m, ∀ b < m, a ≠ b → g a ≠ g b)
    (hc : ∀ a < m, ∀ b < m, a ≠ b → (C (col a b)).Adj (g a) (g b))
    (h : c5at m s col = true) : ∃ q, cycleGraph 5 ⊑ C q := by
  unfold c5at at h
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq,
    and_assoc] at h
  obtain ⟨a1, h1, hs1, a2, h2, hs2, h12, e2, a3, h3, hs3, h13, h23, e3, a4, h4, hs4, h14, h24,
    h34, e4, e5⟩ := h
  refine ⟨col s a1, ?_⟩
  have hnd : [g s, g a1, g a2, g a3, g a4].Nodup :=
    nd5 (hg _ hs _ h1 hs1) (hg _ hs _ h2 hs2) (hg _ hs _ h3 hs3) (hg _ hs _ h4 hs4)
      (hg _ h1 _ h2 h12) (hg _ h1 _ h3 h13) (hg _ h1 _ h4 h14) (hg _ h2 _ h3 h23)
      (hg _ h2 _ h4 h24) (hg _ h3 _ h4 h34)
  have j1 := hc s hs a1 h1 hs1
  have j2 := hc a1 h1 a2 h2 h12
  have j3 := hc a2 h2 a3 h3 h23
  have j4 := hc a3 h3 a4 h4 h34
  have j5 := hc a4 h4 s hs (Ne.symm hs4)
  rw [e2] at j2
  rw [e3] at j3
  rw [e4] at j4
  rw [e5] at j5
  refine five_cycle_of_fun (fun i => [g s, g a1, g a2, g a3, g a4][i.val]'(by simp)) ?_ ?_
  · intro i j hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij)
  · intro i
    fin_cases i <;> simp <;> assumption
def allP : Nat → List (List Nat)
  | 0 => [[]]
  | k + 1 => (allP k).flatMap fun l => [0 :: l, 1 :: l, 2 :: l]
theorem mem_allP : ∀ (k : Nat) (l : List Nat), l.length = k → (∀ e ∈ l, e < 3) → l ∈ allP k
  | 0, l, h, _ => by simp [allP, List.length_eq_zero_iff.1 h]
  | k + 1, l, h, h3 => by
    obtain ⟨e, l', rfl⟩ : ∃ e l', l = e :: l' := by
      cases l with
      | nil => simp at h
      | cons e l' => exact ⟨e, l', rfl⟩
    have hl' := mem_allP k l' (by simpa using h) (fun x hx => h3 x (by simp [hx]))
    have he : e < 3 := h3 e (by simp)
    simp only [allP, List.mem_flatMap]
    refine ⟨l', hl', ?_⟩
    interval_cases e <;> simp
def cfg (k j : Nat) (P : List (List Nat)) (e a b : Nat) : Nat :=
  if a < k then (if b < k then (if catAdj k j a b then 0 else 1) else (P.getD (b - k) []).getD a 0)
  else (if b < k then (P.getD (a - k) []).getD b 0 else e)
def fact1 (k j : Nat) (Pr : List Nat → Bool) : Bool :=
  (allP k).all fun l => Pr l || c5at (k + 1) k (cfg k j [l] 0)
def fact2 (k j : Nat) (Q : List Nat → Bool) (Pr : List Nat → List Nat → Nat → Bool) : Bool :=
  (allP k).all fun l1 => !(Q l1) || (allP k).all fun l2 => !(Q l2) ||
    (List.range 3).all fun e => Pr l1 l2 e || c5at (k + 2) k (cfg k j [l1, l2] e) ||
      c5at (k + 2) (k + 1) (cfg k j [l1, l2] e)
section Glue
variable (c : Fin 3 → SimpleGraph (Fin 17)) [∀ q, DecidableRel (c q).Adj]
def code (i : Fin 3) (x y : Fin 17) : Nat :=
  if (c (i + 1)).Adj x y then 0 else if (c (i + 2)).Adj x y then 1 else 2
def pc3 (i : Fin 3) (n : Nat) : Fin 3 := if n = 0 then i + 1 else if n = 1 then i + 2 else i
theorem code_lt (i : Fin 3) (x y : Fin 17) : code c i x y < 3 := by
  unfold code; split_ifs <;> omega
theorem code_spec (hcol : (⊤ : SimpleGraph (Fin 17)).IsEdgeColouring c) (i : Fin 3) {x y : Fin 17}
    (hxy : x ≠ y) : (c (pc3 i (code c i x y))).Adj x y := by
  have hcov : ∃ q, (c q).Adj x y := by
    have h := hcol.1
    have ht : (⊤ : SimpleGraph (Fin 17)).Adj x y := hxy
    rw [h, iSup_adj] at ht
    exact ht
  unfold code pc3
  by_cases h1 : (c (i + 1)).Adj x y
  · simp [h1]
  by_cases h2 : (c (i + 2)).Adj x y
  · simp [h1, h2]
  simp only [h1, h2, if_false]
  obtain ⟨q, hq⟩ := hcov
  have key : ∀ i q : Fin 3, q ≠ i + 1 → q ≠ i + 2 → q = i := by decide
  have hq' : q = i := key i q (fun h => h1 (h ▸ hq)) (fun h => h2 (h ▸ hq))
  subst hq'
  simpa using hq
def prof {k : Nat} (i : Fin 3) (f : Fin k → Fin 17) (σ : Fin k → Fin k) (x : Fin 17) : List Nat :=
  List.ofFn fun t : Fin k => code c i x (f (σ t))
theorem prof_mem {k : Nat} (i : Fin 3) (f : Fin k → Fin 17) (σ : Fin k → Fin k) (x : Fin 17) :
    prof c i f σ x ∈ allP k :=
  mem_allP k _ (by simp [prof]) (by
    intro e he
    simp only [prof, List.mem_ofFn] at he
    obtain ⟨t, rfl⟩ := he
    exact code_lt c i _ _)
theorem prof_get {k : Nat} (i : Fin 3) (f : Fin k → Fin 17) (σ : Fin k → Fin k) (x : Fin 17)
    {a : Nat} (ha : a < k) : (prof c i f σ x).getD a 0 = code c i x (f (σ ⟨a, ha⟩)) := by
  simp [prof, List.getD_eq_getElem?_getD, ha]
structure Base (k : Nat) where
  i : Fin 3
  f : Fin k → Fin 17
  inj : Function.Injective f
  ind : ∀ a b, ¬ (c i).Adj (f a) (f b)
  j : Nat
  σ : Fin k → Fin k
  σinj : Function.Injective σ
  cls : ∀ a b, a ≠ b → ((c (i + 1)).Adj (f (σ a)) (f (σ b)) ↔ catAdj k j a b = true)
variable {c}
theorem base_col (hcol : (⊤ : SimpleGraph (Fin 17)).IsEdgeColouring c) {k : Nat} (B : Base c k)
    {a b : Fin k} (hab : a ≠ b) :
    (c (pc3 B.i (if catAdj k B.j a b then 0 else 1))).Adj (B.f (B.σ a)) (B.f (B.σ b)) := by
  have hne : B.f (B.σ a) ≠ B.f (B.σ b) := fun h => hab (B.σinj (B.inj h))
  have hs := code_spec c hcol B.i hne
  have hcl := B.cls a b hab
  have hi := B.ind (B.σ a) (B.σ b)
  unfold code at hs
  by_cases hc : catAdj k B.j a b = true
  · simp only [hc, if_true]; unfold pc3; simp only [if_true]; exact hcl.2 hc
  · simp only [hc, if_false, Bool.false_eq_true]
    have h1 : ¬ (c (B.i + 1)).Adj (B.f (B.σ a)) (B.f (B.σ b)) := fun h => hc (hcl.1 h)
    simp only [h1, if_false] at hs
    unfold pc3
    split_ifs at hs with h2
    · simpa using h2
    · exact absurd hs (by unfold pc3 at hs ⊢; simpa using hi)
def emb {k : Nat} (B : Base c k) (xs : List (Fin 17)) (a : Nat) : Fin 17 :=
  if h : a < k then B.f (B.σ ⟨a, h⟩) else xs.getD (a - k) 0
theorem emb_ne {k : Nat} (B : Base c k) {xs : List (Fin 17)} (hxs : xs.Nodup)
    (hout : ∀ t, ∀ x ∈ xs, B.f t ≠ x) {a b : Nat} (ha : a < k + xs.length)
    (hb : b < k + xs.length) (hab : a ≠ b) : emb B xs a ≠ emb B xs b := by
  unfold emb
  split_ifs with h1 h2 h2
  · intro h; exact hab (congrArg Fin.val (B.σinj (B.inj h)))
  · rw [List.getD_eq_getElem _ _ (by omega)]
    exact hout _ _ (List.getElem_mem _)
  · rw [List.getD_eq_getElem _ _ (by omega)]
    exact fun h => hout _ _ (List.getElem_mem _) h.symm
  · rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    intro h
    exact hab (by have := (List.Nodup.getElem_inj_iff hxs).1 h; omega)
theorem cfg_adj (hcol : (⊤ : SimpleGraph (Fin 17)).IsEdgeColouring c) {k : Nat} (B : Base c k)
    {xs : List (Fin 17)} (hlen : xs.length ≤ 2) {a b : Nat} (ha : a < k + xs.length)
    (hb : b < k + xs.length) (hab : a ≠ b) (hd : emb B xs a ≠ emb B xs b) {e : Nat}
    (he : xs.length = 2 → e = code c B.i (xs.getD 0 0) (xs.getD 1 0)) :
    (c (pc3 B.i (cfg k B.j (xs.map (prof c B.i B.f B.σ)) e a b))).Adj (emb B xs a) (emb B xs b) := by
  unfold cfg
  by_cases h1 : a < k <;> by_cases h2 : b < k
  · simp only [h1, h2, if_true]
    have hd' := hd
    unfold emb at hd' ⊢
    simp only [h1, h2, dite_true] at hd' ⊢
    exact base_col hcol B (a := ⟨a, h1⟩) (b := ⟨b, h2⟩) (fun h => hab (congrArg Fin.val h))
  · simp only [h1, h2, if_true, if_false]
    have hbk : b - k < xs.length := by omega
    have e : (xs.map (prof c B.i B.f B.σ)).getD (b - k) [] = prof c B.i B.f B.σ (xs[b - k]'hbk) := by
      rw [List.getD_eq_getElem _ _ (by simpa using hbk), List.getElem_map]
    rw [e, prof_get c _ _ _ _ h1]
    have hd' := hd
    unfold emb at hd' ⊢
    simp only [h1, h2, dite_true, dite_false] at hd' ⊢
    rw [List.getD_eq_getElem _ _ hbk] at hd' ⊢
    exact (code_spec c hcol B.i (Ne.symm hd')).symm
  · simp only [h1, h2, if_true, if_false]
    have hak : a - k < xs.length := by omega
    have e : (xs.map (prof c B.i B.f B.σ)).getD (a - k) [] = prof c B.i B.f B.σ (xs[a - k]'hak) := by
      rw [List.getD_eq_getElem _ _ (by simpa using hak), List.getElem_map]
    rw [e, prof_get c _ _ _ _ h2]
    have hd' := hd
    unfold emb at hd' ⊢
    simp only [h1, h2, dite_true, dite_false] at hd' ⊢
    rw [List.getD_eq_getElem _ _ hak] at hd' ⊢
    exact code_spec c hcol B.i hd'
  · simp only [h1, h2, if_false]
    have hd' := hd
    unfold emb at hd' ⊢
    simp only [h1, h2, dite_false] at hd' ⊢
    rw [he (by omega)]
    rcases (show (a = k ∧ b = k + 1) ∨ (a = k + 1 ∧ b = k) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [Nat.sub_self, Nat.add_sub_cancel_left] at hd' ⊢
      exact code_spec c hcol B.i hd'
    · simp only [Nat.sub_self, Nat.add_sub_cancel_left] at hd' ⊢
      exact (code_spec c hcol B.i (Ne.symm hd')).symm
theorem no_c5 (hcol : (⊤ : SimpleGraph (Fin 17)).IsEdgeColouring c)
    (hfree : ∀ q, ¬ cycleGraph 5 ⊑ c q) {k : Nat} (B : Base c k) {xs : List (Fin 17)}
    (hlen : xs.length ≤ 2) (hxs : xs.Nodup) (hout : ∀ t, ∀ x ∈ xs, B.f t ≠ x) {s m e : Nat}
    (hm : m = k + xs.length) (hs : s < m)
    (he : xs.length = 2 → e = code c B.i (xs.getD 0 0) (xs.getD 1 0)) :
    c5at m s (cfg k B.j (xs.map (prof c B.i B.f B.σ)) e) = false := by
  subst hm
  by_contra h
  rw [Bool.not_eq_false] at h
  obtain ⟨q, hq⟩ := c5at_sound (fun n => c (pc3 B.i n)) (emb B xs) hs
    (fun a ha b hb hab => emb_ne B hxs hout ha hb hab)
    (fun a ha b hb hab => cfg_adj hcol B hlen ha hb hab (emb_ne B hxs hout ha hb hab) he) h
  exact hfree _ hq
theorem fact1_sound (hcol : (⊤ : SimpleGraph (Fin 17)).IsEdgeColouring c)
    (hfree : ∀ q, ¬ cycleGraph 5 ⊑ c q) {k : Nat} (B : Base c k) {Pr : List Nat → Bool}
    (h : fact1 k B.j Pr = true) {x : Fin 17} (hx : ∀ t, B.f t ≠ x) :
    Pr (prof c B.i B.f B.σ x) = true := by
  unfold fact1 at h
  rw [List.all_eq_true] at h
  have h1 := h _ (prof_mem c B.i B.f B.σ x)
  have h2 := no_c5 hcol hfree B (xs := [x]) (by simp) (by simp)
    (by simpa using hx) (s := k) (m := k + 1) (e := 0) (by simp) (by omega) (by simp)
  simp only [List.map_cons, List.map_nil] at h2
  rw [Bool.or_eq_true] at h1
  rcases h1 with h1 | h1
  · exact h1
  · rw [h2] at h1; exact absurd h1 (by decide)
theorem fact2_sound (hcol : (⊤ : SimpleGraph (Fin 17)).IsEdgeColouring c)
    (hfree : ∀ q, ¬ cycleGraph 5 ⊑ c q) {k : Nat} (B : Base c k) {Q : List Nat → Bool}
    {Pr : List Nat → List Nat → Nat → Bool} (h : fact2 k B.j Q Pr = true) {x y : Fin 17}
    (hxy : x ≠ y) (hx : ∀ t, B.f t ≠ x) (hy : ∀ t, B.f t ≠ y)
    (hQx : Q (prof c B.i B.f B.σ x) = true) (hQy : Q (prof c B.i B.f B.σ y) = true) :
    Pr (prof c B.i B.f B.σ x) (prof c B.i B.f B.σ y) (code c B.i x y) = true := by
  unfold fact2 at h
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.mem_range] at h
  have hout : ∀ t, ∀ z ∈ [x, y], B.f t ≠ z := by
    intro t z hz; simp at hz; rcases hz with rfl | rfl; exacts [hx t, hy t]
  have hnd : [x, y].Nodup := by simp [hxy]
  have n1 := no_c5 hcol hfree B (xs := [x, y]) (by simp) hnd hout (s := k) (m := k + 2)
    (e := code c B.i x y) (by simp) (by omega) (by simp)
  have n2 := no_c5 hcol hfree B (xs := [x, y]) (by simp) hnd hout (s := k + 1) (m := k + 2)
    (e := code c B.i x y) (by simp) (by omega) (by simp)
  simp only [List.map_cons, List.map_nil] at n1 n2
  rcases h _ (prof_mem c B.i B.f B.σ x) with h | h
  · rw [hQx] at h; exact absurd h (by decide)
  rcases h _ (prof_mem c B.i B.f B.σ y) with h | h
  · rw [hQy] at h; exact absurd h (by decide)
  rcases h _ (code_lt c B.i x y) with (h | h) | h
  · exact h
  · rw [n1] at h; exact absurd h (by decide)
  · rw [n2] at h; exact absurd h (by decide)
end Glue
end L1F
end Erdos556N5
end
section
namespace Erdos556N5
namespace L1F
open SimpleGraph
def c5w (m s : Nat) (col : Nat → Nat → Nat) : Bool :=
  (List.range m).any fun a1 => s != a1 && decide (col s a1 < 3) && (List.range m).any fun a2 =>
    s != a2 && a1 != a2 && col a1 a2 == col s a1 && (List.range m).any fun a3 =>
      s != a3 && a1 != a3 && a2 != a3 && col a2 a3 == col s a1 && (List.range m).any fun a4 =>
        s != a4 && a1 != a4 && a2 != a4 && a3 != a4 && col a3 a4 == col s a1 &&
          col a4 s == col s a1
theorem c5w_sound {V : Type*} (C : Nat → SimpleGraph V) (g : Nat → V) {m s : Nat}
    {col : Nat → Nat → Nat} (hs : s < m)
    (hg : ∀ a < m, ∀ b < m, a ≠ b → g a ≠ g b)
    (hc : ∀ a < m, ∀ b < m, a ≠ b → col a b < 3 → (C (col a b)).Adj (g a) (g b))
    (h : c5w m s col = true) : ∃ q, cycleGraph 5 ⊑ C q := by
  unfold c5w at h
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq,
    decide_eq_true_eq, and_assoc] at h
  obtain ⟨a1, h1, hs1, hq, a2, h2, hs2, h12, e2, a3, h3, hs3, h13, h23, e3, a4, h4, hs4, h14,
    h24, h34, e4, e5⟩ := h
  refine ⟨col s a1, ?_⟩
  have hnd : [g s, g a1, g a2, g a3, g a4].Nodup :=
    nd5 (hg _ hs _ h1 hs1) (hg _ hs _ h2 hs2) (hg _ hs _ h3 hs3) (hg _ hs _ h4 hs4)
      (hg _ h1 _ h2 h12) (hg _ h1 _ h3 h13) (hg _ h1 _ h4 h14) (hg _ h2 _ h3 h23)
      (hg _ h2 _ h4 h24) (hg _ h3 _ h4 h34)
  have j1 := hc s hs a1 h1 hs1 hq
  have j2 := hc a1 h1 a2 h2 h12 (e2 ▸ hq)
  have j3 := hc a2 h2 a3 h3 h23 (e3 ▸ hq)
  have j4 := hc a3 h3 a4 h4 h34 (e4 ▸ hq)
  have j5 := hc a4 h4 s hs (Ne.symm hs4) (e5 ▸ hq)
  rw [e2] at j2
  rw [e3] at j3
  rw [e4] at j4
  rw [e5] at j5
  refine five_cycle_of_fun (fun i => [g s, g a1, g a2, g a3, g a4][i.val]'(by simp)) ?_ ?_
  · intro i j hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij)
  · intro i
    fin_cases i <;> simp <;> assumption
def c5out (k m : Nat) (col : Nat → Nat → Nat) : Bool :=
  (List.range (m - k)).any fun r => c5w m (k + r) col
def cfgW (k j : Nat) (P E : List (List Nat)) (a b : Nat) : Nat :=
  if a < k then (if b < k then (if catAdj k j a b then 0 else 1) else (P.getD (b - k) []).getD a 3)
  else (if b < k then (P.getD (a - k) []).getD b 3 else (E.getD (a - k) []).getD (b - k) 3)
section Glue
variable {c : Fin 3 → SimpleGraph (Fin 17)} [∀ q, DecidableRel (c q).Adj]
def Refines {k : Nat} (B : Base c k) (xs : List (Fin 17)) (P E : List (List Nat)) : Prop :=
  (∀ r (hr : r < xs.length) (t : Fin k), (P.getD r []).getD t 3 < 3 →
      (P.getD r []).getD t 3 = code c B.i xs[r] (B.f (B.σ t))) ∧
  (∀ r (hr : r < xs.length) r' (hr' : r' < xs.length), r ≠ r' → (E.getD r []).getD r' 3 < 3 →
      (E.getD r []).getD r' 3 = code c B.i xs[r] xs[r'])
theorem local_sound (hcol : (⊤ : SimpleGraph (Fin 17)).IsEdgeColouring c)
    (hfree : ∀ q, ¬ cycleGraph 5 ⊑ c q) {k : Nat} (B : Base c k) {xs : List (Fin 17)}
    (hxs : xs.Nodup) (hout : ∀ t, ∀ x ∈ xs, B.f t ≠ x) {P E : List (List Nat)}
    (hR : Refines B xs P E) (h : c5out k (k + xs.length) (cfgW k B.j P E) = true) : False := by
  unfold c5out at h
  rw [List.any_eq_true] at h
  obtain ⟨r, hr, h⟩ := h
  rw [List.mem_range] at hr
  obtain ⟨q, hq⟩ := c5w_sound (fun n => c (pc3 B.i n)) (emb B xs) (s := k + r) (by omega)
    (fun a ha b hb hab => emb_ne B hxs hout ha hb hab) (by
      intro a ha b hb hab hk
      have hd := emb_ne B hxs hout ha hb hab
      unfold cfgW at hk ⊢
      unfold emb at hd ⊢
      by_cases h1 : a < k <;> by_cases h2 : b < k
      · simp only [h1, h2, if_true, dite_true] at hk hd ⊢
        exact base_col hcol B (a := ⟨a, h1⟩) (b := ⟨b, h2⟩) (fun h => hab (congrArg Fin.val h))
      · simp only [h1, h2, if_true, if_false, dite_true, dite_false] at hk hd ⊢
        have hbk : b - k < xs.length := by omega
        rw [List.getD_eq_getElem _ _ hbk] at hd ⊢
        rw [hR.1 (b - k) hbk ⟨a, h1⟩ hk]
        exact (code_spec c hcol B.i (Ne.symm hd)).symm
      · simp only [h1, h2, if_true, if_false, dite_true, dite_false] at hk hd ⊢
        have hak : a - k < xs.length := by omega
        rw [List.getD_eq_getElem _ _ hak] at hd ⊢
        rw [hR.1 (a - k) hak ⟨b, h2⟩ hk]
        exact code_spec c hcol B.i hd
      · simp only [h1, h2, if_false, dite_false] at hk hd ⊢
        have hak : a - k < xs.length := by omega
        have hbk : b - k < xs.length := by omega
        rw [List.getD_eq_getElem _ _ hak, List.getD_eq_getElem _ _ hbk] at hd ⊢
        rw [hR.2 (a - k) hak (b - k) hbk (by omega) hk]
        exact code_spec c hcol B.i hd) h
  exact hfree _ hq
end Glue
end L1F
end Erdos556N5
end
section
namespace Erdos556N5
namespace S6
open SimpleGraph L1F
def enc (l : List Nat) : Nat := l.foldr (fun d acc => d + 3 * acc) 0
def vN : Nat → List Nat
  | 2 => [561, 642, 723, 555, 717, 537, 699, 321, 564, 645, 483, 726, 235, 478, 721, 466, 709, 430, 673, 79, 322, 565, 241, 484, 727, 227, 713, 209, 695, 155, 641, 236, 479, 722, 626, 707, 590, 671, 77, 563, 158, 644, 239, 725, 683, 629, 467, 710, 665, 71, 557, 233, 719, 593, 431, 674, 53, 539, 215, 701, 80, 323, 566, 161, 647, 242, 485, 728]
  | 3 => [711, 693, 396, 639, 477, 720, 705, 669, 75, 561, 237, 723, 681, 384, 627, 465, 708, 663, 69, 555, 231, 717, 348, 591, 429, 672, 51, 537, 213, 699, 78, 321, 564, 159, 402, 645, 240, 483, 726, 397, 640, 478, 721, 385, 628, 466, 709, 349, 592, 430, 673, 79, 322, 565, 160, 403, 646, 241, 484, 727, 713, 695, 398, 641, 479, 722, 707, 671, 77, 563, 239, 725, 683, 386, 629, 467, 710, 665, 71, 557, 233, 719, 350, 593, 431, 674, 53, 539, 215, 701, 80, 323, 566, 161, 404, 647, 242, 485, 728]
  | 4 => [237, 480, 723, 231, 474, 717, 213, 456, 699, 159, 402, 645, 240, 483, 726, 397, 640, 478, 721, 385, 628, 466, 709, 349, 592, 430, 673, 79, 322, 565, 160, 403, 646, 241, 484, 727, 470, 713, 452, 695, 398, 641, 479, 722, 464, 707, 428, 671, 77, 320, 563, 239, 482, 725, 440, 683, 386, 629, 467, 710, 422, 665, 71, 314, 557, 233, 476, 719, 350, 593, 431, 674, 53, 296, 539, 215, 458, 701, 80, 323, 566, 161, 404, 647, 242, 485, 728]
  | 6 => [399, 642, 480, 723, 393, 636, 474, 717, 375, 618, 456, 699, 402, 645, 483, 726, 397, 640, 478, 721, 385, 628, 466, 709, 349, 592, 430, 673, 79, 322, 565, 160, 403, 646, 241, 484, 727, 389, 632, 470, 713, 371, 614, 452, 695, 398, 641, 479, 722, 383, 626, 464, 707, 347, 590, 428, 671, 77, 320, 563, 158, 401, 644, 239, 482, 725, 359, 602, 440, 683, 386, 629, 467, 710, 341, 584, 422, 665, 71, 314, 557, 152, 395, 638, 233, 476, 719, 350, 593, 431, 674, 53, 296, 539, 134, 377, 620, 215, 458, 701, 80, 323, 566, 161, 404, 647, 242, 485, 728]
  | 8 => [225, 468, 711, 207, 693, 153, 639, 234, 477, 720, 237, 723, 231, 474, 717, 213, 699, 159, 645, 240, 483, 726, 235, 721, 706, 508, 670, 562, 238, 724, 709, 511, 673, 565, 241, 727, 227, 470, 713, 209, 695, 155, 641, 236, 479, 722, 707, 509, 671, 563, 239, 725, 683, 629, 467, 710, 260, 503, 422, 665, 314, 557, 233, 476, 719, 269, 512, 593, 431, 674, 539, 215, 701, 323, 566, 161, 647, 242, 485, 728]
  | _ => []
set_option maxRecDepth 100000 in
theorem v2 : fact1 6 2 (fun l => decide (enc l ∈ vN 2)) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v3 : fact1 6 3 (fun l => decide (enc l ∈ vN 3)) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v4 : fact1 6 4 (fun l => decide (enc l ∈ vN 4)) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v6 : fact1 6 6 (fun l => decide (enc l ∈ vN 6)) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v8 : fact1 6 8 (fun l => decide (enc l ∈ vN 8)) = true := by decide +kernel
theorem vok (j : Nat) (hj : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 6 ∨ j = 8) :
    fact1 6 j (fun l => decide (enc l ∈ vN j)) = true := by
  rcases hj with rfl | rfl | rfl | rfl | rfl
  exacts [v2, v3, v4, v6, v8]
variable {c : Fin 3 → SimpleGraph (Fin 17)} [∀ q, DecidableRel (c q).Adj]
theorem vvalid (hcol : (⊤ : SimpleGraph (Fin 17)).IsEdgeColouring c)
    (hfree : ∀ q, ¬ cycleGraph 5 ⊑ c q) (B : Base c 6)
    (hj : B.j = 2 ∨ B.j = 3 ∨ B.j = 4 ∨ B.j = 6 ∨ B.j = 8) {x : Fin 17} (hx : ∀ t, B.f t ≠ x) :
    enc (prof c B.i B.f B.σ x) ∈ vN B.j := by
  have := fact1_sound hcol hfree B (vok B.j hj) hx
  simpa using this
theorem forced_green (hcol : (⊤ : SimpleGraph (Fin 17)).IsEdgeColouring c)
    (hfree : ∀ q, ¬ cycleGraph 5 ⊑ c q) {k : Nat} (B : Base c k) {u v : Fin 17} (huv : u ≠ v)
    (hu : ∀ t, B.f t ≠ u) (hv : ∀ t, B.f t ≠ v)
    (h0 : (c5at (k + 2) k (cfg k B.j [prof c B.i B.f B.σ u, prof c B.i B.f B.σ v] 0) ||
      c5at (k + 2) (k + 1) (cfg k B.j [prof c B.i B.f B.σ u, prof c B.i B.f B.σ v] 0)) = true)
    (h1 : (c5at (k + 2) k (cfg k B.j [prof c B.i B.f B.σ u, prof c B.i B.f B.σ v] 1) ||
      c5at (k + 2) (k + 1) (cfg k B.j [prof c B.i B.f B.σ u, prof c B.i B.f B.σ v] 1)) = true) :
    (c B.i).Adj u v := by
  have hout : ∀ t, ∀ z ∈ [u, v], B.f t ≠ z := by
    intro t z hz; simp at hz; rcases hz with rfl | rfl; exacts [hu t, hv t]
  have hnd : [u, v].Nodup := by simp [huv]
  have n1 := no_c5 hcol hfree B (xs := [u, v]) (by simp) hnd hout (s := k) (m := k + 2)
    (e := code c B.i u v) (by simp) (by omega) (by simp)
  have n2 := no_c5 hcol hfree B (xs := [u, v]) (by simp) hnd hout (s := k + 1) (m := k + 2)
    (e := code c B.i u v) (by simp) (by omega) (by simp)
  simp only [List.map_cons, List.map_nil] at n1 n2
  have hc := code_spec c hcol B.i huv
  have hlt := code_lt c B.i u v
  have h2 : code c B.i u v = 2 := by
    by_contra hne
    have : code c B.i u v = 0 ∨ code c B.i u v = 1 := by omega
    rcases this with h | h
    · rw [h] at n1 n2; rw [n1, n2] at h0; exact absurd h0 (by decide)
    · rw [h] at n1 n2; rw [n1, n2] at h1; exact absurd h1 (by decide)
  rw [h2] at hc
  simpa [pc3] using hc
theorem gr_real (hfree : ∀ q, ¬ cycleGraph 5 ⊑ c q) (q : Fin 3) {x0 x1 x2 x3 x4 : Fin 17}
    (hnd : [x0, x1, x2, x3, x4].Nodup) (h01 : (c q).Adj x0 x1) (h12 : (c q).Adj x1 x2)
    (h23 : (c q).Adj x2 x3) (h34 : (c q).Adj x3 x4) (h40 : (c q).Adj x4 x0) : False := by
  apply hfree q
  refine five_cycle_of_fun (fun i => [x0, x1, x2, x3, x4][i.val]'(by simp)) ?_ ?_
  · intro i j hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij)
  · intro i
    fin_cases i <;> simp <;> assumption
end S6
end Erdos556N5
end
section
namespace Erdos556N5
namespace S8
open SimpleGraph Finset
variable {c : Fin 3 → SimpleGraph (Fin 17)} [∀ q, DecidableRel (c q).Adj]
structure Hyp (c : Fin 3 → SimpleGraph (Fin 17)) where
  P : Fin 3
  Q : Fin 3
  G : Fin 3
  A : Finset (Fin 17)
  B : Finset (Fin 17)
  a0 : Fin 17
  b0 : Fin 17
  cA : A.card = 4
  cB : B.card = 4
  dAB : Disjoint A B
  pA : ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → (c P).Adj a a'
  pB : ∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → (c P).Adj b b'
  qAB : ∀ a ∈ A, ∀ b ∈ B, (c Q).Adj a b ∨ (a = a0 ∧ b = b0)
  gS : ∀ s ∈ A ∪ B, ∀ s' ∈ A ∪ B, ¬ (c G).Adj s s'
  free : ∀ q, ¬ cycleGraph 5 ⊑ c q
  cov : ∀ x y : Fin 17, x ≠ y → (c P).Adj x y ∨ (c Q).Adj x y ∨ (c G).Adj x y
  dPQ : ∀ x y, ¬ ((c P).Adj x y ∧ (c Q).Adj x y)
  dPG : ∀ x y, ¬ ((c P).Adj x y ∧ (c G).Adj x y)
  dQG : ∀ x y, ¬ ((c Q).Adj x y ∧ (c G).Adj x y)
  k9 : ∀ T : Finset (Fin 17), T.card = 9 → (∀ x ∈ T, ∀ y ∈ T, ¬ (c G).Adj x y) → False
def nb (c : Fin 3 → SimpleGraph (Fin 17)) [∀ q, DecidableRel (c q).Adj] (q : Fin 3) (x : Fin 17)
    (T : Finset (Fin 17)) : Finset (Fin 17) :=
  T.filter (fun t => (c q).Adj x t)
theorem mem_nb {q : Fin 3} {x t : Fin 17} {T : Finset (Fin 17)} :
    t ∈ nb c q x T ↔ t ∈ T ∧ (c q).Adj x t := mem_filter
theorem nb_sub (c : Fin 3 → SimpleGraph (Fin 17)) [∀ q, DecidableRel (c q).Adj] (q : Fin 3)
    (x : Fin 17) (T : Finset (Fin 17)) : nb c q x T ⊆ T := filter_subset _ _
theorem inter2 {T U W : Finset (Fin 17)} (hU : U ⊆ T) (hW : W ⊆ T) :
    U.card + W.card ≤ T.card + (U ∩ W).card := by
  have := card_union_add_card_inter U W
  have := card_le_card (union_subset hU hW)
  omega
theorem erase2 (T : Finset (Fin 17)) (a b : Fin 17) : T.card - 2 ≤ ((T.erase a).erase b).card := by
  have := pred_card_le_card_erase (s := T.erase a) (a := b)
  have := pred_card_le_card_erase (s := T) (a := a)
  omega
namespace Hyp
variable (H : Hyp c)
include H
def swap : Hyp c where
  P := H.P
  Q := H.Q
  G := H.G
  A := H.B
  B := H.A
  a0 := H.b0
  b0 := H.a0
  cA := H.cB
  cB := H.cA
  dAB := H.dAB.symm
  pA := H.pB
  pB := H.pA
  qAB := fun b hb a ha => (H.qAB a ha b hb).imp (fun h => h.symm) (fun h => ⟨h.2, h.1⟩)
  gS := fun s hs s' hs' => H.gS s (by rw [union_comm]; exact hs) s' (by rw [union_comm]; exact hs')
  free := H.free
  cov := H.cov
  dPQ := H.dPQ
  dPG := H.dPG
  dQG := H.dQG
  k9 := H.k9
def O : Finset (Fin 17) := (H.A ∪ H.B)ᶜ
theorem swap_O : H.swap.O = H.O := by simp [O, swap, union_comm]
theorem mem_O {x : Fin 17} : x ∈ H.O ↔ x ∉ H.A ∧ x ∉ H.B := by simp [O]
theorem card_O : H.O.card = 9 := by
  rw [O, card_compl, card_union_of_disjoint H.dAB, H.cA, H.cB]; rfl
theorem neAB {a b : Fin 17} (ha : a ∈ H.A) (hb : b ∈ H.B) : a ≠ b :=
  fun h => (disjoint_left.1 H.dAB ha) (h ▸ hb)
theorem neOA {x a : Fin 17} (hx : x ∈ H.O) (ha : a ∈ H.A) : x ≠ a :=
  fun h => ((H.mem_O).1 hx).1 (h ▸ ha)
theorem neOB {x b : Fin 17} (hx : x ∈ H.O) (hb : b ∈ H.B) : x ≠ b :=
  fun h => ((H.mem_O).1 hx).2 (h ▸ hb)
theorem neOS {x s : Fin 17} (hx : x ∈ H.O) (hs : s ∈ H.A ∪ H.B) : x ≠ s := by
  rcases mem_union.1 hs with h | h
  exacts [H.neOA hx h, H.neOB hx h]
theorem cyc (q : Fin 3) {x0 x1 x2 x3 x4 : Fin 17} (hnd : [x0, x1, x2, x3, x4].Nodup)
    (h01 : (c q).Adj x0 x1) (h12 : (c q).Adj x1 x2) (h23 : (c q).Adj x2 x3)
    (h34 : (c q).Adj x3 x4) (h40 : (c q).Adj x4 x0) : False := by
  apply H.free q
  refine five_cycle_of_fun (fun i => [x0, x1, x2, x3, x4][i.val]'(by simp)) ?_ ?_
  · intro i j hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij)
  · intro i
    fin_cases i <;> simp <;> assumption
theorem count3 {x : Fin 17} {T : Finset (Fin 17)} (hx : x ∉ T) :
    (nb c H.P x T).card + (nb c H.Q x T).card + (nb c H.G x T).card = T.card := by
  simp only [nb, card_filter]
  rw [← sum_add_distrib, ← sum_add_distrib, card_eq_sum_ones]
  refine sum_congr rfl fun t ht => ?_
  have hxt : x ≠ t := fun h => hx (h ▸ ht)
  rcases H.cov x t hxt with h | h | h
  · have h1 : ¬ (c H.Q).Adj x t := fun h' => H.dPQ x t ⟨h, h'⟩
    have h2 : ¬ (c H.G).Adj x t := fun h' => H.dPG x t ⟨h, h'⟩
    simp [h, h1, h2]
  · have h1 : ¬ (c H.P).Adj x t := fun h' => H.dPQ x t ⟨h', h⟩
    have h2 : ¬ (c H.G).Adj x t := fun h' => H.dQG x t ⟨h, h'⟩
    simp [h, h1, h2]
  · have h1 : ¬ (c H.P).Adj x t := fun h' => H.dPG x t ⟨h', h⟩
    have h2 : ¬ (c H.Q).Adj x t := fun h' => H.dQG x t ⟨h', h⟩
    simp [h, h1, h2]
theorem isQ {x y : Fin 17} (hxy : x ≠ y) (hP : ¬ (c H.P).Adj x y) (hG : ¬ (c H.G).Adj x y) :
    (c H.Q).Adj x y := by
  rcases H.cov x y hxy with h | h | h
  exacts [absurd h hP, h, absurd h hG]
theorem isP {x y : Fin 17} (hxy : x ≠ y) (hQ : ¬ (c H.Q).Adj x y) (hG : ¬ (c H.G).Adj x y) :
    (c H.P).Adj x y := by
  rcases H.cov x y hxy with h | h | h
  exacts [h, absurd h hQ, absurd h hG]
theorem k4p (q : Fin 3) {T : Finset (Fin 17)} (hT : T.card = 4)
    (hcl : ∀ a ∈ T, ∀ a' ∈ T, a ≠ a' → (c q).Adj a a') {x : Fin 17} (hx : x ∉ T) :
    (nb c q x T).card ≤ 1 := by
  by_contra h
  obtain ⟨a, ha, a', ha', haa'⟩ := one_lt_card.1 (show 1 < (nb c q x T).card by omega)
  rw [mem_nb] at ha ha'
  have h2 : 1 < ((T.erase a).erase a').card := by have := erase2 T a a'; omega
  obtain ⟨b, hb, b', hb', hbb'⟩ := one_lt_card.1 h2
  simp only [mem_erase] at hb hb'
  have nx : ∀ t ∈ T, x ≠ t := fun t ht h => hx (h ▸ ht)
  exact H.cyc q (L1F.nd5 (nx a ha.1) (nx b hb.2.2) (nx b' hb'.2.2) (nx a' ha'.1)
    (Ne.symm hb.2.1) (Ne.symm hb'.2.1) haa' hbb' (hb.1) (hb'.1)) ha.2
    (hcl a ha.1 b hb.2.2 (Ne.symm hb.2.1)) (hcl b hb.2.2 b' hb'.2.2 hbb')
    (hcl b' hb'.2.2 a' ha'.1 hb'.1) ha'.2.symm
theorem clique_le4 (q : Fin 3) {T : Finset (Fin 17)}
    (hcl : ∀ a ∈ T, ∀ a' ∈ T, a ≠ a' → (c q).Adj a a') : T.card ≤ 4 := by
  by_contra h
  obtain ⟨x0, h0⟩ := card_pos.1 (show 0 < T.card by omega)
  have c1 := pred_card_le_card_erase (s := T) (a := x0)
  obtain ⟨x1, h1⟩ := card_pos.1 (show 0 < (T.erase x0).card by omega)
  have c2 := pred_card_le_card_erase (s := T.erase x0) (a := x1)
  obtain ⟨x2, h2⟩ := card_pos.1 (show 0 < ((T.erase x0).erase x1).card by omega)
  have c3 := pred_card_le_card_erase (s := (T.erase x0).erase x1) (a := x2)
  obtain ⟨x3, h3⟩ := card_pos.1 (show 0 < (((T.erase x0).erase x1).erase x2).card by omega)
  have c4 := pred_card_le_card_erase (s := ((T.erase x0).erase x1).erase x2) (a := x3)
  obtain ⟨x4, h4⟩ :=
    card_pos.1 (show 0 < ((((T.erase x0).erase x1).erase x2).erase x3).card by omega)
  simp only [mem_erase] at h1 h2 h3 h4
  have m0 := h0
  have m1 := h1.2
  have m2 := h2.2.2
  have m3 := h3.2.2.2
  have m4 := h4.2.2.2.2
  exact H.cyc q (L1F.nd5 (Ne.symm h1.1) (Ne.symm h2.2.1) (Ne.symm h3.2.2.1) (Ne.symm h4.2.2.2.1)
    (Ne.symm h2.1) (Ne.symm h3.2.1) (Ne.symm h4.2.2.1) (Ne.symm h3.1) (Ne.symm h4.2.1)
    (Ne.symm h4.1))
    (hcl _ m0 _ m1 (Ne.symm h1.1)) (hcl _ m1 _ m2 (Ne.symm h2.1)) (hcl _ m2 _ m3 (Ne.symm h3.1))
    (hcl _ m3 _ m4 (Ne.symm h4.1)) (hcl _ m4 _ m0 h4.2.2.2.1)
theorem k4rule {T : Finset (Fin 17)} (hT : T.card = 4)
    (hcl : ∀ a ∈ T, ∀ a' ∈ T, a ≠ a' → (c H.P).Adj a a') {x y r r' : Fin 17} (hx : x ∉ T)
    (hy : y ∉ T) (hxy : x ≠ y) (e : (c H.P).Adj x y) (hr : r ∈ T) (er : (c H.P).Adj x r)
    (hr' : r' ∈ T) (er' : (c H.P).Adj y r') (hrr' : r ≠ r') : False := by
  obtain ⟨b, hb⟩ := card_pos.1 (show 0 < ((T.erase r).erase r').card by
    have := erase2 T r r'; omega)
  simp only [mem_erase] at hb
  have nx : ∀ z, z ∉ T → ∀ t ∈ T, z ≠ t := fun z hz t ht h => hz (h ▸ ht)
  exact H.cyc H.P (L1F.nd5 (nx x hx r hr) (nx x hx b hb.2.2) (nx x hx r' hr') hxy
    (Ne.symm hb.2.1) hrr' (Ne.symm (nx y hy r hr)) hb.1 (Ne.symm (nx y hy b hb.2.2))
    (Ne.symm (nx y hy r' hr'))) er (hcl r hr b hb.2.2 (Ne.symm hb.2.1))
    (hcl b hb.2.2 r' hr' hb.1) er'.symm e.symm
theorem rA {x : Fin 17} (hx : x ∈ H.O) : (nb c H.P x H.A).card ≤ 1 :=
  H.k4p H.P H.cA H.pA ((H.mem_O).1 hx).1
theorem qside {x a b : Fin 17} (hx : x ∈ H.O) (ha : a ∈ nb c H.Q x H.A)
    (hb : b ∈ nb c H.Q x H.B) : False := by
  rw [mem_nb] at ha hb
  obtain ⟨b', hb'⟩ := card_pos.1 (show 0 < ((H.B.erase b).erase H.b0).card by
    have := erase2 H.B b H.b0; have := H.cB; omega)
  obtain ⟨a', ha'⟩ := card_pos.1 (show 0 < ((H.A.erase a).erase H.a0).card by
    have := erase2 H.A a H.a0; have := H.cA; omega)
  simp only [mem_erase] at ha' hb'
  have q1 : (c H.Q).Adj a b' := (H.qAB a ha.1 b' hb'.2.2).resolve_right (fun h => hb'.1 h.2)
  have q2 : (c H.Q).Adj a' b' := (H.qAB a' ha'.2.2 b' hb'.2.2).resolve_right (fun h => ha'.1 h.1)
  have q3 : (c H.Q).Adj a' b := (H.qAB a' ha'.2.2 b hb.1).resolve_right (fun h => ha'.1 h.1)
  exact H.cyc H.Q (L1F.nd5 (H.neOA hx ha.1) (H.neOB hx hb'.2.2) (H.neOA hx ha'.2.2)
    (H.neOB hx hb.1) (H.neAB ha.1 hb'.2.2) (Ne.symm ha'.2.1) (H.neAB ha.1 hb.1)
    (Ne.symm (H.neAB ha'.2.2 hb'.2.2)) hb'.2.1 (H.neAB ha'.2.2 hb.1)) ha.2 q1 q2.symm q3 hb.2.symm
theorem cover {x : Fin 17} (hx : x ∈ H.O) :
    3 ≤ (nb c H.G x H.A).card ∨ 3 ≤ (nb c H.G x H.B).card := by
  have cA := H.count3 ((H.mem_O).1 hx).1
  have cB := H.count3 ((H.mem_O).1 hx).2
  have rA := H.rA hx
  have rB := H.swap.rA (x := x) (by rw [swap_O]; exact hx)
  change (nb c H.P x H.B).card ≤ 1 at rB
  rw [H.cA] at cA
  rw [H.cB] at cB
  by_contra h
  simp only [not_or, not_le] at h
  obtain ⟨a, ha⟩ := card_pos.1 (show 0 < (nb c H.Q x H.A).card by omega)
  obtain ⟨b, hb⟩ := card_pos.1 (show 0 < (nb c H.Q x H.B).card by omega)
  exact H.qside hx ha hb
theorem gr {u v w s1 s2 : Fin 17} (hu : u ∈ H.O) (hv : v ∈ H.O) (hw : w ∈ H.O) (huv : u ≠ v)
    (huw : u ≠ w) (hvw : v ≠ w) (hs1 : s1 ∈ H.A ∪ H.B) (hs2 : s2 ∈ H.A ∪ H.B) (h12 : s1 ≠ s2)
    (e : (c H.G).Adj u v) (e1 : (c H.G).Adj u s1) (e2 : (c H.G).Adj w s1)
    (e3 : (c H.G).Adj w s2) (e4 : (c H.G).Adj v s2) : False :=
  H.cyc H.G (L1F.nd5 (H.neOS hu hs1) huw (H.neOS hu hs2) huv (Ne.symm (H.neOS hw hs1)) h12
    (Ne.symm (H.neOS hv hs1)) (H.neOS hw hs2) (Ne.symm hvw) (Ne.symm (H.neOS hv hs2)))
    e1 e2.symm e3 e4.symm e.symm
theorem ruleP {T : Finset (Fin 17)} (hT : T ⊆ H.A ∪ H.B) (hc : T.card = 4) {u v w : Fin 17}
    (hu : u ∈ H.O) (hv : v ∈ H.O) (hw : w ∈ H.O) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (gu : 3 ≤ (nb c H.G u T).card) (gv : 3 ≤ (nb c H.G v T).card)
    (gw : 3 ≤ (nb c H.G w T).card) (e : (c H.G).Adj u v) : False := by
  have i1 := inter2 (nb_sub c H.G u T) (nb_sub c H.G w T)
  have i2 := inter2 (nb_sub c H.G w T) (nb_sub c H.G v T)
  obtain ⟨s1, hs1⟩ := card_pos.1 (show 0 < (nb c H.G u T ∩ nb c H.G w T).card by omega)
  obtain ⟨s2, hs2, h21⟩ := exists_mem_ne
    (show 1 < (nb c H.G w T ∩ nb c H.G v T).card by omega) s1
  rw [mem_inter, mem_nb, mem_nb] at hs1 hs2
  exact H.gr hu hv hw huv huw hvw (hT hs1.1.1) (hT hs2.1.1) (Ne.symm h21) e hs1.1.2 hs1.2.2
    hs2.1.2 hs2.2.2
theorem ruleM {u v w : Fin 17} (hu : u ∈ H.O) (hv : v ∈ H.O) (hw : w ∈ H.O) (huv : u ≠ v)
    (huw : u ≠ w) (hvw : v ≠ w) (g1 : 0 < (nb c H.G u H.A ∩ nb c H.G w H.A).card)
    (g2 : 0 < (nb c H.G w H.B ∩ nb c H.G v H.B).card) (e : (c H.G).Adj u v) : False := by
  obtain ⟨s1, hs1⟩ := card_pos.1 g1
  obtain ⟨s2, hs2⟩ := card_pos.1 g2
  rw [mem_inter, mem_nb, mem_nb] at hs1 hs2
  exact H.gr hu hv hw huv huw hvw (mem_union_left _ hs1.1.1) (mem_union_right _ hs2.1.1)
    (H.neAB hs1.1.1 hs2.1.1) e hs1.1.2 hs1.2.2 hs2.1.2 hs2.2.2
theorem ruleD {y y' : Fin 17} (hy : y ∈ H.O) (hy' : y' ∈ H.O) (hne : y ≠ y')
    (h2 : 2 ≤ (nb c H.Q y H.A).card) (h1 : 0 < (nb c H.Q y' H.A).card)
    (e : (c H.Q).Adj y y') : False := by
  obtain ⟨a', ha'⟩ := card_pos.1 h1
  obtain ⟨a, ha, haa'⟩ := exists_mem_ne (show 1 < (nb c H.Q y H.A).card by omega) a'
  obtain ⟨b, hb⟩ := card_pos.1 (show 0 < (H.B.erase H.b0).card by
    have := pred_card_le_card_erase (s := H.B) (a := H.b0); have := H.cB; omega)
  rw [mem_nb] at ha ha'
  rw [mem_erase] at hb
  have q1 : (c H.Q).Adj a b := (H.qAB a ha.1 b hb.2).resolve_right (fun h => hb.1 h.2)
  have q2 : (c H.Q).Adj a' b := (H.qAB a' ha'.1 b hb.2).resolve_right (fun h => hb.1 h.2)
  exact H.cyc H.Q (L1F.nd5 (H.neOA hy ha.1) (H.neOB hy hb.2) (H.neOA hy ha'.1) hne
    (H.neAB ha.1 hb.2) haa' (Ne.symm (H.neOA hy' ha.1)) (Ne.symm (H.neAB ha'.1 hb.2))
    (Ne.symm (H.neOB hy' hb.2)) (Ne.symm (H.neOA hy' ha'.1))) ha.2 q1 q2.symm ha'.2.symm e.symm
theorem lf84 {e e' v b : Fin 17} (he : e ∈ H.O) (he' : e' ∈ H.O) (hv : v ∈ H.O) (hee' : e ≠ e')
    (hev : e ≠ v) (he'v : e' ≠ v) (hb : b ∈ H.B) (eb : (c H.Q).Adj e b)
    (hv2 : 2 ≤ (nb c H.Q v H.A).card) (ve' : (c H.Q).Adj v e') (e'e : (c H.Q).Adj e' e) :
    False := by
  obtain ⟨a, ha, haa⟩ := exists_mem_ne (show 1 < (nb c H.Q v H.A).card by omega) H.a0
  rw [mem_nb] at ha
  have q1 : (c H.Q).Adj a b := (H.qAB a ha.1 b hb).resolve_right (fun h => haa h.1)
  exact H.cyc H.Q (L1F.nd5 (H.neOB he hb) (H.neOA he ha.1) hev hee' (Ne.symm (H.neAB ha.1 hb))
    (Ne.symm (H.neOB hv hb)) (Ne.symm (H.neOB he' hb)) (Ne.symm (H.neOA hv ha.1))
    (Ne.symm (H.neOA he' ha.1)) (Ne.symm he'v)) eb q1.symm ha.2.symm ve' e'e
theorem lf85 {e d b : Fin 17} (he : e ∈ H.O) (hd : d ∈ H.O) (hed : e ≠ d) (hb : b ∈ H.B)
    (eb : (c H.Q).Adj e b) (hd2 : 2 ≤ (nb c H.Q d H.B).card) (ed : (c H.Q).Adj e d) : False := by
  obtain ⟨b', hb', hbb⟩ := exists_mem_ne (show 1 < (nb c H.Q d H.B).card by omega) b
  obtain ⟨a, ha⟩ := card_pos.1 (show 0 < (H.A.erase H.a0).card by
    have := pred_card_le_card_erase (s := H.A) (a := H.a0); have := H.cA; omega)
  rw [mem_nb] at hb'
  rw [mem_erase] at ha
  have q1 : (c H.Q).Adj a b := (H.qAB a ha.2 b hb).resolve_right (fun h => ha.1 h.1)
  have q2 : (c H.Q).Adj a b' := (H.qAB a ha.2 b' hb'.1).resolve_right (fun h => ha.1 h.1)
  exact H.cyc H.Q (L1F.nd5 (H.neOB he hb) (H.neOA he ha.2) (H.neOB he hb'.1) hed
    (Ne.symm (H.neAB ha.2 hb)) (Ne.symm hbb) (Ne.symm (H.neOB hd hb)) (H.neAB ha.2 hb'.1)
    (Ne.symm (H.neOA hd ha.2)) (Ne.symm (H.neOB hd hb'.1))) eb q1.symm q2 hb'.2.symm ed.symm
end Hyp
end S8
end Erdos556N5
end
section
namespace Erdos556N5
namespace S8
open SimpleGraph Finset
variable {c : Fin 3 → SimpleGraph (Fin 17)} [∀ q, DecidableRel (c q).Adj]
namespace Hyp
variable (H : Hyp c)
include H
def X : Finset (Fin 17) := H.O.filter (fun x => 3 ≤ (nb c H.G x H.A).card)
def Y : Finset (Fin 17) := H.O.filter (fun x => 3 ≤ (nb c H.G x H.B).card)
theorem swapX : H.swap.X = H.Y := by unfold X Y; rw [swap_O]; rfl
theorem swapY : H.swap.Y = H.X := by unfold X Y; rw [swap_O]; rfl
theorem XO {x : Fin 17} (h : x ∈ H.X) : x ∈ H.O := (mem_filter.1 h).1
theorem YO {x : Fin 17} (h : x ∈ H.Y) : x ∈ H.O := (mem_filter.1 h).1
theorem gX {x : Fin 17} (h : x ∈ H.X) : 3 ≤ (nb c H.G x H.A).card := (mem_filter.1 h).2
theorem gY {x : Fin 17} (h : x ∈ H.Y) : 3 ≤ (nb c H.G x H.B).card := (mem_filter.1 h).2
theorem XY {x : Fin 17} (hx : x ∈ H.O) : x ∈ H.X ∨ x ∈ H.Y := by
  rcases H.cover hx with h | h
  · exact Or.inl (mem_filter.2 ⟨hx, h⟩)
  · exact Or.inr (mem_filter.2 ⟨hx, h⟩)
theorem K9O (h : ∀ u ∈ H.O, ∀ v ∈ H.O, ¬ (c H.G).Adj u v) : False := H.k9 H.O H.card_O h
theorem third {T : Finset (Fin 17)} (h : 3 ≤ T.card) (u v : Fin 17) :
    ∃ w ∈ T, w ≠ u ∧ w ≠ v := by
  obtain ⟨w, hw⟩ := card_pos.1 (show 0 < ((T.erase u).erase v).card by
    have := erase2 T u v; omega)
  simp only [mem_erase] at hw
  exact ⟨w, hw.2.2, hw.2.1, hw.1⟩
theorem indX (h3 : 3 ≤ H.X.card) : ∀ u ∈ H.X, ∀ v ∈ H.X, ¬ (c H.G).Adj u v := by
  intro u hu v hv e
  obtain ⟨w, hw, hwu, hwv⟩ := third H h3 u v
  exact H.ruleP subset_union_left H.cA (H.XO hu) (H.XO hv) (H.XO hw) e.ne
    (Ne.symm hwu) (Ne.symm hwv) (H.gX hu) (H.gX hv) (H.gX hw) e
theorem indY (h3 : 3 ≤ H.Y.card) : ∀ u ∈ H.Y, ∀ v ∈ H.Y, ¬ (c H.G).Adj u v := by
  intro u hu v hv e
  obtain ⟨w, hw, hwu, hwv⟩ := third H h3 u v
  exact H.ruleP subset_union_right H.cB (H.YO hu) (H.YO hv) (H.YO hw) e.ne
    (Ne.symm hwu) (Ne.symm hwv) (H.gY hu) (H.gY hv) (H.gY hw) e
theorem inter_pos {U W T : Finset (Fin 17)} (hU : U ⊆ T) (hW : W ⊆ T) (h : T.card < U.card + W.card) :
    0 < (U ∩ W).card := by
  have := inter2 hU hW; omega
theorem crossM {u v z : Fin 17} (hzX : z ∈ H.X) (hzY : z ∈ H.Y) (hu : u ∈ H.X) (hv : v ∈ H.Y)
    (huv : u ≠ v) (huz : u ≠ z) (hvz : v ≠ z) : ¬ (c H.G).Adj u v := by
  intro e
  refine H.ruleM (H.XO hu) (H.YO hv) (H.XO hzX) huv huz hvz ?_ ?_ e
  · exact inter_pos H (nb_sub c _ _ _) (nb_sub c _ _ _) (by have := H.gX hu; have := H.gX hzX; rw [H.cA]; omega)
  · exact inter_pos H (nb_sub c _ _ _) (nb_sub c _ _ _) (by have := H.gY hzY; have := H.gY hv; rw [H.cB]; omega)
theorem cardXY : H.O.card ≤ H.X.card + H.Y.card := by
  have hO : H.O ⊆ H.X ∪ H.Y := fun x hx => mem_union.2 (H.XY hx)
  have := card_le_card hO
  have := card_union_le H.X H.Y
  omega
theorem case1a {z : Fin 17} (hzX : z ∈ H.X) (hzY : z ∈ H.Y) (hX : 3 ≤ H.X.card)
    (hY : 3 ≤ H.Y.card) : False := by
  apply H.K9O
  intro u hu v hv e
  have huv : u ≠ v := e.ne
  rcases H.XY hu with huX | huY <;> rcases H.XY hv with hvX | hvY
  · exact H.indX hX u huX v hvX e
  · by_cases h1 : u ∈ H.Y
    · exact H.indY hY u h1 v hvY e
    by_cases h2 : v ∈ H.X
    · exact H.indX hX u huX v h2 e
    exact H.crossM hzX hzY huX hvY huv (fun h => h1 (h ▸ hzY)) (fun h => h2 (h ▸ hzX)) e
  · by_cases h1 : v ∈ H.Y
    · exact H.indY hY u huY v h1 e
    by_cases h2 : u ∈ H.X
    · exact H.indX hX u h2 v hvX e
    exact H.crossM hzX hzY hvX huY (Ne.symm huv) (fun h => h1 (h ▸ hzY))
      (fun h => h2 (h ▸ hzX)) e.symm
  · exact H.indY hY u huY v hvY e
theorem case1b {z : Fin 17} (hzX : z ∈ H.X) (hzY : z ∈ H.Y) (hX : H.X.card ≤ 2) : False := by
  have hY7 : 7 ≤ H.Y.card := by have := H.cardXY; have := H.card_O; omega
  have iY := H.indY (by omega)
  by_cases hsub : H.X ⊆ H.Y
  · apply H.K9O
    intro u hu v hv
    have mY : ∀ x ∈ H.O, x ∈ H.Y := fun x hx => (H.XY hx).elim (fun h => hsub h) id
    exact iY u (mY u hu) v (mY v hv)
  obtain ⟨u, huX, huY⟩ := not_subset.1 hsub
  have huz : u ≠ z := fun h => huY (h ▸ hzY)
  have hOY : ∀ x ∈ H.O, x ≠ u → x ∈ H.Y := by
    intro x hx hxu
    rcases H.XY hx with h | h
    · by_contra hxY
      have hxz : x ≠ z := fun h' => hxY (h' ▸ hzY)
      have hsub3 : ({u, z, x} : Finset (Fin 17)) ⊆ H.X := by
        intro t ht
        simp only [mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl | rfl <;> assumption
      have hc3 : ({u, z, x} : Finset (Fin 17)).card = 3 := by
        rw [card_insert_of_notMem (by simp [huz, Ne.symm hxu]), card_pair (Ne.symm hxz)]
      have := card_le_card hsub3
      omega
    · exact h
  have cross : ∀ y ∈ H.Y, y ≠ z → ¬ (c H.G).Adj u y := fun y hy hyz =>
    H.crossM hzX hzY huX hy (fun h => huY (h ▸ hy)) huz hyz
  by_cases huz' : (c H.G).Adj u z
  · have hD : ∀ w ∈ H.Y.erase z, 2 ≤ (nb c H.Q w H.A).card := by
      intro w hw
      rw [mem_erase] at hw
      have hwu : w ≠ u := fun h => huY (h ▸ hw.2)
      have hwO := H.YO hw.2
      have hempty : (nb c H.G u H.A ∩ nb c H.G w H.A).card = 0 := by
        by_contra hne
        obtain ⟨s1, hs1⟩ := card_pos.1 (Nat.pos_of_ne_zero hne)
        obtain ⟨s2, hs2⟩ := card_pos.1 (inter_pos H (nb_sub c H.G w H.B) (nb_sub c H.G z H.B)
          (by have := H.gY hw.2; have := H.gY hzY; rw [H.cB]; omega))
        rw [mem_inter, mem_nb, mem_nb] at hs1 hs2
        exact H.gr (H.XO huX) (H.XO hzX) hwO huz (Ne.symm hwu) (Ne.symm hw.1)
          (mem_union_left _ hs1.1.1) (mem_union_right _ hs2.1.1) (H.neAB hs1.1.1 hs2.1.1) huz'
          hs1.1.2 hs1.2.2 hs2.1.2 hs2.2.2
      have i := inter2 (nb_sub c H.G u H.A) (nb_sub c H.G w H.A)
      have cnt := H.count3 ((H.mem_O).1 hwO).1
      have r := H.rA hwO
      have gu := H.gX huX
      rw [H.cA] at cnt i
      omega
    have hcl : ∀ a ∈ H.Y.erase z, ∀ a' ∈ H.Y.erase z, a ≠ a' → (c H.P).Adj a a' := by
      intro a ha a' ha' hne
      have haY := (mem_erase.1 ha).2
      have ha'Y := (mem_erase.1 ha').2
      refine H.isP hne ?_ (iY a haY a' ha'Y)
      intro hq
      exact H.ruleD (H.YO haY) (H.YO ha'Y) hne (hD a ha) (by have := hD a' ha'; omega) hq
    have := H.clique_le4 H.P hcl
    have := card_erase_of_mem hzY
    omega
  · apply H.K9O
    intro a ha b hb e
    have hab : a ≠ b := e.ne
    by_cases hau : a = u
    · subst hau
      have hbY := hOY b hb (Ne.symm hab)
      by_cases hbz : b = z
      · subst hbz; exact huz' e
      · exact cross b hbY hbz e
    by_cases hbu : b = u
    · subst hbu
      have haY := hOY a ha hau
      by_cases haz : a = z
      · subst haz; exact huz' e.symm
      · exact cross a haY haz e.symm
    exact iY a (hOY a ha hau) b (hOY b hb hbu) e
theorem rB {x : Fin 17} (hx : x ∈ H.O) : (nb c H.P x H.B).card ≤ 1 :=
  H.swap.rA (x := x) (by rw [swap_O]; exact hx)
theorem out1 {v b1 b2 : Fin 17} (hv : 3 ≤ (nb c H.G v H.B).card) (hb1 : b1 ∈ H.B) (hb2 : b2 ∈ H.B)
    (n1 : ¬ (c H.G).Adj v b1) (n2 : ¬ (c H.G).Adj v b2) : b1 = b2 := by
  by_contra hne
  have hd : Disjoint ({b1, b2} : Finset (Fin 17)) (nb c H.G v H.B) := by
    rw [Finset.disjoint_left]
    intro t ht ht'
    simp only [mem_insert, mem_singleton] at ht
    rw [mem_nb] at ht'
    rcases ht with rfl | rfl
    exacts [n1 ht'.2, n2 ht'.2]
  have hs : ({b1, b2} : Finset (Fin 17)) ∪ nb c H.G v H.B ⊆ H.B := by
    refine union_subset ?_ (nb_sub c _ _ _)
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl <;> assumption
  have := card_le_card hs
  rw [card_union_of_disjoint hd, card_pair hne, H.cB] at this
  omega
theorem case2 (hXY : ∀ x ∈ H.X, x ∉ H.Y) (hX5 : 5 ≤ H.X.card) : False := by
  have iX := H.indX (by omega)
  have hXYc : H.X.card + H.Y.card = 9 := by
    have hdisj : Disjoint H.X H.Y := Finset.disjoint_left.2 hXY
    have hU : H.X ∪ H.Y = H.O :=
      subset_antisymm (union_subset (filter_subset _ _) (filter_subset _ _))
        (fun x hx => mem_union.2 (H.XY hx))
    rw [← card_union_of_disjoint hdisj, hU, H.card_O]
  have hxB : ∀ x ∈ H.X, 1 ≤ (nb c H.Q x H.B).card ∧ (nb c H.G x H.B).card ≤ 2 := by
    intro x hx
    have hxO := H.XO hx
    have hg : (nb c H.G x H.B).card ≤ 2 := by
      by_contra h
      exact hXY x hx (mem_filter.2 ⟨hxO, by omega⟩)
    have cnt := H.count3 ((H.mem_O).1 hxO).2
    have r := H.rB hxO
    rw [H.cB] at cnt
    exact ⟨by omega, hg⟩
  set D := H.X.filter (fun x => 2 ≤ (nb c H.Q x H.B).card) with hDdef
  set E := H.X.filter (fun x => ¬ 2 ≤ (nb c H.Q x H.B).card) with hEdef
  have hDE : D.card + E.card = H.X.card := card_filter_add_card_filter_not _
  have hDX : D ⊆ H.X := filter_subset _ _
  have hEX : E ⊆ H.X := filter_subset _ _
  have hDcl : ∀ a ∈ D, ∀ a' ∈ D, a ≠ a' → (c H.P).Adj a a' := by
    intro a ha a' ha' hne
    have ha2 := (mem_filter.1 ha).2
    have ha'2 := (mem_filter.1 ha').2
    refine H.isP hne ?_ (iX a (hDX ha) a' (hDX ha'))
    intro hq
    exact H.swap.ruleD (y := a) (y' := a') (by rw [swap_O]; exact H.XO (hDX ha))
      (by rw [swap_O]; exact H.XO (hDX ha')) hne ha2 (lt_of_lt_of_le zero_lt_two ha'2) hq
  have hD4 : D.card ≤ 4 := H.clique_le4 H.P hDcl
  have hE : ∀ e ∈ E, (nb c H.Q e H.B).card = 1 ∧ (nb c H.P e H.B).card = 1 ∧
      (nb c H.G e H.B).card = 2 := by
    intro e he
    have heX := hEX he
    have h2 := (mem_filter.1 he).2
    have cnt := H.count3 ((H.mem_O).1 (H.XO heX)).2
    have r := H.rB (H.XO heX)
    have hb := hxB e heX
    rw [H.cB] at cnt
    omega
  have hXYnG : ∀ u ∈ H.X, ∀ v ∈ H.Y, ¬ (c H.G).Adj u v := by
    intro u hu v hv e
    have huv : u ≠ v := fun h => hXY u hu (h ▸ hv)
    by_cases hEx : ∃ w ∈ E, w ≠ u
    · obtain ⟨w, hw, hwu⟩ := hEx
      have hwX := hEX hw
      have hwv : v ≠ w := fun h => hXY w hwX (h ▸ hv)
      refine H.ruleM (H.XO hu) (H.YO hv) (H.XO hwX) huv (Ne.symm hwu) hwv ?_ ?_ e
      · exact inter_pos H (nb_sub c _ _ _) (nb_sub c _ _ _)
          (by have := H.gX hu; have := H.gX hwX; rw [H.cA]; omega)
      · exact inter_pos H (nb_sub c _ _ _) (nb_sub c _ _ _)
          (by have := (hE w hw).2.2; have := H.gY hv; rw [H.cB]; omega)
    · simp only [not_exists, not_and, not_not] at hEx
      have hE1 : E.card ≤ 1 := card_le_one.2 fun a ha b hb => (hEx a ha).trans (hEx b hb).symm
      have hY4 : H.Y.card = 4 := by omega
      obtain ⟨e0, he0⟩ := card_pos.1 (show 0 < E.card by omega)
      have hu : u ∈ E := hEx e0 he0 ▸ he0
      obtain ⟨w, hw, hwv⟩ := exists_mem_ne (show 1 < H.Y.card by omega) v
      have hwu : u ≠ w := fun h => hXY u (hEX hu) (h ▸ hw)
      obtain ⟨s1, hs1⟩ := card_pos.1 (inter_pos H (nb_sub c H.G u H.B) (nb_sub c H.G w H.B)
        (by have := (hE u hu).2.2; have := H.gY hw; rw [H.cB]; omega))
      obtain ⟨s2, hs2, h21⟩ := exists_mem_ne (show 1 < (nb c H.G w H.B ∩ nb c H.G v H.B).card by
        have i2 := inter2 (nb_sub c H.G w H.B) (nb_sub c H.G v H.B)
        have := H.gY hw; have := H.gY hv; rw [H.cB] at i2; omega) s1
      rw [mem_inter, mem_nb, mem_nb] at hs1 hs2
      exact H.gr (H.XO (hEX hu)) (H.YO hv) (H.YO hw) huv hwu (Ne.symm hwv)
        (mem_union_right _ hs1.1.1) (mem_union_right _ hs2.1.1) (Ne.symm h21) e hs1.1.2
        hs1.2.2 hs2.1.2 hs2.2.2
  by_cases hY3 : 3 ≤ H.Y.card
  · have iY := H.indY hY3
    apply H.K9O
    intro u hu v hv e
    rcases H.XY hu with huX | huY <;> rcases H.XY hv with hvX | hvY
    · exact iX u huX v hvX e
    · exact hXYnG u huX v hvY e
    · exact hXYnG v hvX u huY e.symm
    · exact iY u huY v hvY e
  by_cases hYG : ∃ v ∈ H.Y, ∃ v' ∈ H.Y, (c H.G).Adj v v'
  swap
  · simp only [not_exists, not_and] at hYG
    apply H.K9O
    intro u hu v hv e
    rcases H.XY hu with huX | huY <;> rcases H.XY hv with hvX | hvY
    · exact iX u huX v hvX e
    · exact hXYnG u huX v hvY e
    · exact hXYnG v hvX u huY e.symm
    · exact hYG u huY v hvY e
  obtain ⟨v, hv, v', hv', evv'⟩ := hYG
  have hvv' : v ≠ v' := evv'.ne
  have hvO := H.YO hv
  have hv'O := H.YO hv'
  have hY2 : 2 ≤ H.Y.card := one_lt_card.2 ⟨v, hv, v', hv', hvv'⟩
  have hE3 : 3 ≤ E.card := by omega
  have hEv : ∀ e ∈ E, e ≠ v ∧ e ≠ v' := fun e he =>
    ⟨fun h => hXY e (hEX he) (h ▸ hv), fun h => hXY e (hEX he) (h ▸ hv')⟩
  have hgr : ∀ e ∈ E, ∀ s s', s ∈ H.A ∪ H.B → s' ∈ H.A ∪ H.B → s ≠ s' → (c H.G).Adj v s →
      (c H.G).Adj e s → (c H.G).Adj e s' → (c H.G).Adj v' s' → False := by
    intro e he s s' hs hs' hss e1 e2 e3 e4
    exact H.gr hvO hv'O (H.XO (hEX he)) hvv' (Ne.symm (hEv e he).1) (Ne.symm (hEv e he).2)
      hs hs' hss evv' e1 e2 e3 e4
  have gv := H.gY hv
  have gv' := H.gY hv'
  obtain ⟨e0, he0⟩ := card_pos.1 (show 0 < E.card by omega)
  have ht : ∃ t ∈ H.B, ¬ (c H.G).Adj v t ∧ ¬ (c H.G).Adj v' t := by
    by_contra hno
    simp only [not_exists, not_and, not_not] at hno
    obtain ⟨s1, hs1, s2, hs2, h12⟩ := one_lt_card.1 (show 1 < (nb c H.G e0 H.B).card by
      have := (hE e0 he0).2.2; omega)
    rw [mem_nb] at hs1 hs2
    by_cases a1 : (c H.G).Adj v s1
    · by_cases b2 : (c H.G).Adj v' s2
      · exact hgr e0 he0 s1 s2 (mem_union_right _ hs1.1) (mem_union_right _ hs2.1) h12 a1
          hs1.2 hs2.2 b2
      · have a2 : (c H.G).Adj v s2 := by
          by_contra a2; exact b2 (hno s2 hs2.1 a2)
        by_cases b1 : (c H.G).Adj v' s1
        · exact hgr e0 he0 s2 s1 (mem_union_right _ hs2.1) (mem_union_right _ hs1.1)
            (Ne.symm h12) a2 hs2.2 hs1.2 b1
        · exact h12 (H.out1 gv' hs1.1 hs2.1 b1 b2)
    · have b1 : (c H.G).Adj v' s1 := hno s1 hs1.1 a1
      by_cases a2 : (c H.G).Adj v s2
      · exact hgr e0 he0 s2 s1 (mem_union_right _ hs2.1) (mem_union_right _ hs1.1)
          (Ne.symm h12) a2 hs2.2 hs1.2 b1
      · exact h12 (H.out1 gv hs1.1 hs2.1 a1 a2)
  obtain ⟨t, htB, nvt, nv't⟩ := ht
  have hvB : ∀ b ∈ H.B, b ≠ t → (c H.G).Adj v b := fun b hb hbt => by
    by_contra h; exact hbt (H.out1 gv hb htB h nvt)
  have hv'B : ∀ b ∈ H.B, b ≠ t → (c H.G).Adj v' b := fun b hb hbt => by
    by_contra h; exact hbt (H.out1 gv' hb htB h nv't)
  have htE : ∀ e ∈ E, (c H.G).Adj e t := by
    intro e he
    by_contra hne
    obtain ⟨s1, hs1, s2, hs2, h12⟩ := one_lt_card.1 (show 1 < (nb c H.G e H.B).card by
      have := (hE e he).2.2; omega)
    rw [mem_nb] at hs1 hs2
    have h1t : s1 ≠ t := fun h => hne (h ▸ hs1.2)
    have h2t : s2 ≠ t := fun h => hne (h ▸ hs2.2)
    exact hgr e he s1 s2 (mem_union_right _ hs1.1) (mem_union_right _ hs2.1) h12
      (hvB s1 hs1.1 h1t) hs1.2 hs2.2 (hv'B s2 hs2.1 h2t)
  have hvA : 2 ≤ (nb c H.Q v H.A).card := by
    have hempty : (nb c H.G e0 H.A ∩ nb c H.G v H.A).card = 0 := by
      by_contra hne
      obtain ⟨s, hs⟩ := card_pos.1 (Nat.pos_of_ne_zero hne)
      rw [mem_inter, mem_nb, mem_nb] at hs
      obtain ⟨s', hs', hs't⟩ := exists_mem_ne (show 1 < (nb c H.G e0 H.B).card by
        have := (hE e0 he0).2.2; omega) t
      rw [mem_nb] at hs'
      exact hgr e0 he0 s s' (mem_union_left _ hs.1.1) (mem_union_right _ hs'.1)
        (H.neAB hs.1.1 hs'.1) hs.2.2 hs.1.2 hs'.2 (hv'B s' hs'.1 hs't)
    have i := inter2 (nb_sub c H.G e0 H.A) (nb_sub c H.G v H.A)
    have g0 := H.gX (hEX he0)
    have cnt := H.count3 ((H.mem_O).1 hvO).1
    have r := H.rA hvO
    rw [H.cA] at cnt i
    omega
  have hvt : (c H.P).Adj v t := by
    refine H.isP (H.neOB hvO htB) ?_ nvt
    intro hq
    obtain ⟨a, ha⟩ := card_pos.1 (show 0 < (nb c H.Q v H.A).card by omega)
    exact H.qside hvO ha (mem_nb.2 ⟨htB, hq⟩)
  have hr : ∀ e ∈ E, ∃ r ∈ H.B, (c H.P).Adj e r ∧ r ≠ t := by
    intro e he
    obtain ⟨r, hr⟩ := card_pos.1 (show 0 < (nb c H.P e H.B).card by have := (hE e he).2.1; omega)
    rw [mem_nb] at hr
    exact ⟨r, hr.1, hr.2, fun h => H.dPG e t ⟨h ▸ hr.2, htE e he⟩⟩
  have hvE : ∀ e ∈ E, (c H.Q).Adj v e := by
    intro e he
    have heO := H.XO (hEX he)
    refine H.isQ (Ne.symm (hEv e he).1) ?_ (fun h => hXYnG e (hEX he) v hv h.symm)
    intro hp
    obtain ⟨r, hrB, er, hrt⟩ := hr e he
    exact H.k4rule H.cB H.pB ((H.mem_O).1 hvO).2 ((H.mem_O).1 heO).2 (Ne.symm (hEv e he).1)
      hp htB hvt hrB er (Ne.symm hrt)
  have hEcl : ∀ a ∈ E, ∀ a' ∈ E, a ≠ a' → (c H.P).Adj a a' := by
    intro a ha a' ha' hne
    refine H.isP hne ?_ (iX a (hEX ha) a' (hEX ha'))
    intro hq
    obtain ⟨b, hb⟩ := card_pos.1 (show 0 < (nb c H.Q a H.B).card by have := (hE a ha).1; omega)
    rw [mem_nb] at hb
    exact H.lf84 (H.XO (hEX ha)) (H.XO (hEX ha')) hvO hne (hEv a ha).1 (hEv a' ha').1 hb.1 hb.2
      hvA (hvE a' ha') hq.symm
  obtain ⟨r, hrB, er0, -⟩ := hr e0 he0
  have hEr : ∀ e ∈ E, (c H.P).Adj e r := by
    intro e he
    by_cases hee : e = e0
    · subst hee; exact er0
    obtain ⟨r', hr'B, er', -⟩ := hr e he
    by_cases hrr : r' = r
    · exact hrr ▸ er'
    exfalso
    exact H.k4rule H.cB H.pB ((H.mem_O).1 (H.XO (hEX he0))).2 ((H.mem_O).1 (H.XO (hEX he))).2
      (Ne.symm hee) (hEcl e0 he0 e he (Ne.symm hee)) hrB er0 hr'B er' (Ne.symm hrr)
  have hrE : r ∉ E := fun h => H.neOB (H.XO (hEX h)) hrB rfl
  have hcl' : ∀ a ∈ insert r E, ∀ a' ∈ insert r E, a ≠ a' → (c H.P).Adj a a' := by
    intro a ha a' ha' hne
    rw [mem_insert] at ha ha'
    rcases ha with rfl | ha <;> rcases ha' with rfl | ha'
    · exact absurd rfl hne
    · exact (hEr a' ha').symm
    · exact hEr a ha
    · exact hEcl a ha a' ha' hne
  have hE4 := H.clique_le4 H.P hcl'
  rw [card_insert_of_notMem hrE] at hE4
  have hD4' : D.card = 4 := by omega
  have he0D : e0 ∉ D := fun h => (mem_filter.1 he0).2 (mem_filter.1 h).2
  have hpD := H.k4p H.P hD4' hDcl he0D
  have cnt := H.count3 he0D
  have hgD : (nb c H.G e0 D).card = 0 := by
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro d hd
    rw [mem_nb] at hd
    exact iX e0 (hEX he0) d (hDX hd.1) hd.2
  obtain ⟨d, hd⟩ := card_pos.1 (show 0 < (nb c H.Q e0 D).card by omega)
  rw [mem_nb] at hd
  obtain ⟨b, hb⟩ := card_pos.1 (show 0 < (nb c H.Q e0 H.B).card by have := (hE e0 he0).1; omega)
  rw [mem_nb] at hb
  exact H.lf85 (H.XO (hEX he0)) (H.XO (hDX hd.1)) (fun h => he0D (h ▸ hd.1)) hb.1 hb.2
    (mem_filter.1 hd.1).2 hd.2
theorem false : False := by
  by_cases hXY : ∃ z ∈ H.X, z ∈ H.Y
  · obtain ⟨z, hzX, hzY⟩ := hXY
    by_cases hX : 3 ≤ H.X.card
    · by_cases hY : 3 ≤ H.Y.card
      · exact H.case1a hzX hzY hX hY
      · exact H.swap.case1b (z := z) (by rw [swapX]; exact hzY) (by rw [swapY]; exact hzX)
          (by rw [swapX]; omega)
    · exact H.case1b hzX hzY (by omega)
  · simp only [not_exists, not_and] at hXY
    have := H.cardXY
    have := H.card_O
    by_cases hX : 5 ≤ H.X.card
    · exact H.case2 hXY hX
    · refine H.swap.case2 ?_ (by rw [swapX]; omega)
      intro x hx hx'
      rw [swapX] at hx
      rw [swapY] at hx'
      exact hXY x hx' hx
end Hyp
end S8
end Erdos556N5
end
section
namespace Erdos556N5
namespace S8
open SimpleGraph Finset
variable {c : Fin 3 → SimpleGraph (Fin 17)}
theorem cover_of (hcol : (⊤ : SimpleGraph (Fin 17)).IsEdgeColouring c) {x y : Fin 17}
    (h : x ≠ y) : ∃ q, (c q).Adj x y := by
  have ht : (⊤ : SimpleGraph (Fin 17)).Adj x y := h
  rw [hcol.1, iSup_adj] at ht
  exact ht
theorem disj_of (hcol : (⊤ : SimpleGraph (Fin 17)).IsEdgeColouring c) {q q' : Fin 3} (h : q ≠ q')
    (x y : Fin 17) : ¬ ((c q).Adj x y ∧ (c q').Adj x y) := by
  rintro ⟨h1, h2⟩
  exact (SimpleGraph.disjoint_left.1 (hcol.2 q q' h)) x y h1 h2
theorem k9_of (hcol : (⊤ : SimpleGraph (Fin 17)).IsEdgeColouring c)
    (hfree : ∀ q, ¬ cycleGraph 5 ⊑ c q) {P Q G : Fin 3} (hall : ∀ q, q = P ∨ q = Q ∨ q = G)
    (T : Finset (Fin 17)) (hT : T.card = 9) (hind : ∀ x ∈ T, ∀ y ∈ T, ¬ (c G).Adj x y) : False := by
  rcases two_colour_nine (c P) (c Q) (T.orderEmbOfFin hT) (T.orderEmbOfFin hT).injective (by
    intro x y hxy hP
    have hne : T.orderEmbOfFin hT x ≠ T.orderEmbOfFin hT y :=
      fun h => hxy ((T.orderEmbOfFin hT).injective h)
    obtain ⟨q, hq⟩ := cover_of hcol hne
    rcases hall q with rfl | rfl | rfl
    · exact absurd hq hP
    · exact hq
    · exact absurd hq (hind _ (T.orderEmbOfFin_mem hT x) _ (T.orderEmbOfFin_mem hT y))) with h | h
  exacts [hfree P h, hfree Q h]
theorem build [∀ q, DecidableRel (c q).Adj] (hcol : (⊤ : SimpleGraph (Fin 17)).IsEdgeColouring c)
    (hfree : ∀ q, ¬ cycleGraph 5 ⊑ c q) {P Q G : Fin 3} (hall : ∀ q, q = P ∨ q = Q ∨ q = G)
    (hPQ : P ≠ Q) (hPG : P ≠ G) (hQG : Q ≠ G) (g : Fin 8 → Fin 17) (hg : Function.Injective g)
    (hind : ∀ p p', ¬ (c G).Adj (g p) (g p')) (PA PB : Finset (Fin 8)) (a0p b0p : Fin 8)
    (hPA : PA.card = 4) (hPB : PB.card = 4) (hd : Disjoint PA PB)
    (hA : ∀ p ∈ PA, ∀ p' ∈ PA, p ≠ p' → (c P).Adj (g p) (g p'))
    (hB : ∀ p ∈ PB, ∀ p' ∈ PB, p ≠ p' → (c P).Adj (g p) (g p'))
    (hAB : ∀ p ∈ PA, ∀ q ∈ PB, (c Q).Adj (g p) (g q) ∨ (p = a0p ∧ q = b0p)) : False := by
  have cov : ∀ x y : Fin 17, x ≠ y → (c P).Adj x y ∨ (c Q).Adj x y ∨ (c G).Adj x y := by
    intro x y hxy
    obtain ⟨q, hq⟩ := cover_of hcol hxy
    rcases hall q with rfl | rfl | rfl
    exacts [Or.inl hq, Or.inr (Or.inl hq), Or.inr (Or.inr hq)]
  let H : Hyp c :=
    { P := P, Q := Q, G := G, A := PA.image g, B := PB.image g, a0 := g a0p, b0 := g b0p
      cA := by rw [card_image_of_injective _ hg, hPA]
      cB := by rw [card_image_of_injective _ hg, hPB]
      dAB := (disjoint_image hg).2 hd
      pA := by
        intro a ha a' ha' hne
        obtain ⟨p, hp, rfl⟩ := mem_image.1 ha
        obtain ⟨p', hp', rfl⟩ := mem_image.1 ha'
        exact hA p hp p' hp' (fun h => hne (h ▸ rfl))
      pB := by
        intro a ha a' ha' hne
        obtain ⟨p, hp, rfl⟩ := mem_image.1 ha
        obtain ⟨p', hp', rfl⟩ := mem_image.1 ha'
        exact hB p hp p' hp' (fun h => hne (h ▸ rfl))
      qAB := by
        intro a ha b hb
        obtain ⟨p, hp, rfl⟩ := mem_image.1 ha
        obtain ⟨q, hq, rfl⟩ := mem_image.1 hb
        rcases hAB p hp q hq with h | ⟨rfl, rfl⟩
        exacts [Or.inl h, Or.inr ⟨rfl, rfl⟩]
      gS := by
        intro s hs s' hs'
        rw [← image_union] at hs hs'
        obtain ⟨p, -, rfl⟩ := mem_image.1 hs
        obtain ⟨p', -, rfl⟩ := mem_image.1 hs'
        exact hind p p'
      free := hfree
      cov := cov
      dPQ := disj_of hcol hPQ
      dPG := disj_of hcol hPG
      dQG := disj_of hcol hQG
      k9 := k9_of hcol hfree hall }
  exact H.false
theorem three (i : Fin 3) : ∀ q, q = i + 1 ∨ q = i + 2 ∨ q = i := by
  revert i; decide
theorem three' (i : Fin 3) : ∀ q, q = i + 2 ∨ q = i + 1 ∨ q = i := by
  revert i; decide
theorem ne12 (i : Fin 3) : i + 1 ≠ i + 2 := by revert i; decide
theorem ne10 (i : Fin 3) : i + 1 ≠ i := by revert i; decide
theorem ne20 (i : Fin 3) : i + 2 ≠ i := by revert i; decide
theorem stage8 (hcol : (⊤ : SimpleGraph (Fin 17)).IsEdgeColouring c)
    (hfree : ∀ q, ¬ cycleGraph 5 ⊑ c q) (i : Fin 3) (S : Finset (Fin 17)) (hS : S.card = 8)
    (hind : ∀ x ∈ S, ∀ y ∈ S, ¬ (c i).Adj x y) : False := by
  classical
  have hfS : ∀ p, S.orderEmbOfFin hS p ∈ S := S.orderEmbOfFin_mem hS
  have hcov : ∀ x y : Fin 8, x ≠ y → ¬ (c (i + 1)).Adj (S.orderEmbOfFin hS x) (S.orderEmbOfFin hS y) →
      (c (i + 2)).Adj (S.orderEmbOfFin hS x) (S.orderEmbOfFin hS y) := by
    intro x y hxy h1
    have hne : S.orderEmbOfFin hS x ≠ S.orderEmbOfFin hS y :=
      fun h => hxy ((S.orderEmbOfFin hS).injective h)
    obtain ⟨q, hq⟩ := cover_of hcol hne
    rcases three i q with rfl | rfl | rfl
    · exact absurd hq h1
    · exact hq
    · exact absurd hq (hind _ (hfS x) _ (hfS y))
  obtain ⟨j, hj, σ, hσ, hcls⟩ := graph_classify (c (i + 1)) (c (i + 2)) (k := 8) (by norm_num)
    (by norm_num) (S.orderEmbOfFin hS) (S.orderEmbOfFin hS).injective hcov (hfree _) (hfree _)
  set g : Fin 8 → Fin 17 := fun p => S.orderEmbOfFin hS (σ p) with hgdef
  have hg : Function.Injective g := (S.orderEmbOfFin hS).injective.comp hσ
  have hgi : ∀ p p', ¬ (c i).Adj (g p) (g p') := fun p p' => hind _ (hfS _) _ (hfS _)
  have hred : ∀ p p' : Fin 8, p ≠ p' → catAdj 8 j p p' = true → (c (i + 1)).Adj (g p) (g p') :=
    fun p p' h h1 => (hcls p p' h).2 h1
  have hblue : ∀ p p' : Fin 8, p ≠ p' → catAdj 8 j p p' = false → (c (i + 2)).Adj (g p) (g p') :=
    fun p p' h h1 => hcov _ _ (fun h' => h (hσ h')) (fun h2 => by
      have := (hcls p p' h).1 h2; rw [h1] at this; exact absurd this (by decide))
  have hj4 : j < 4 := by simpa [catL] using hj
  interval_cases j
  ·
    refine build hcol hfree (three' i) (ne12 i).symm (ne20 i) (ne10 i) g hg hgi {0, 5, 6, 7}
      {1, 2, 3, 4} 0 1 (by decide) (by decide) (by decide) ?_ ?_ ?_
    · intro p hp p' hp' hne; exact hblue p p' hne (by revert p p'; decide)
    · intro p hp p' hp' hne; exact hblue p p' hne (by revert p p'; decide)
    · intro p hp q hq
      have key : ∀ p ∈ ({0, 5, 6, 7} : Finset (Fin 8)), ∀ q ∈ ({1, 2, 3, 4} : Finset (Fin 8)),
          catAdj 8 0 p q = true ∨ (p = 0 ∧ q = 1) := by decide
      rcases key p hp q hq with h | h
      · exact Or.inl (hred p q (fun e => by subst e; revert p; decide) h)
      · exact Or.inr h
  ·
    refine build hcol hfree (three' i) (ne12 i).symm (ne20 i) (ne10 i) g hg hgi {0, 5, 6, 7}
      {1, 2, 3, 4} 0 1 (by decide) (by decide) (by decide) ?_ ?_ ?_
    · intro p hp p' hp' hne; exact hblue p p' hne (by revert p p'; decide)
    · intro p hp p' hp' hne; exact hblue p p' hne (by revert p p'; decide)
    · intro p hp q hq
      have key : ∀ p ∈ ({0, 5, 6, 7} : Finset (Fin 8)), ∀ q ∈ ({1, 2, 3, 4} : Finset (Fin 8)),
          catAdj 8 1 p q = true := by decide
      exact Or.inl (hred p q (fun e => by subst e; revert p; decide) (key p hp q hq))
  ·
    refine build hcol hfree (three i) (ne12 i) (ne10 i) (ne20 i) g hg hgi {0, 1, 2, 3}
      {4, 5, 6, 7} 0 4 (by decide) (by decide) (by decide) ?_ ?_ ?_
    · intro p hp p' hp' hne; exact hred p p' hne (by revert p p'; decide)
    · intro p hp p' hp' hne; exact hred p p' hne (by revert p p'; decide)
    · intro p hp q hq
      have key : ∀ p ∈ ({0, 1, 2, 3} : Finset (Fin 8)), ∀ q ∈ ({4, 5, 6, 7} : Finset (Fin 8)),
          catAdj 8 2 p q = false := by decide
      exact Or.inl (hblue p q (fun e => by subst e; revert p; decide) (key p hp q hq))
  ·
    refine build hcol hfree (three i) (ne12 i) (ne10 i) (ne20 i) g hg hgi {0, 1, 2, 6}
      {3, 4, 5, 7} 6 7 (by decide) (by decide) (by decide) ?_ ?_ ?_
    · intro p hp p' hp' hne; exact hred p p' hne (by revert p p'; decide)
    · intro p hp p' hp' hne; exact hred p p' hne (by revert p p'; decide)
    · intro p hp q hq
      have key : ∀ p ∈ ({0, 1, 2, 6} : Finset (Fin 8)), ∀ q ∈ ({3, 4, 5, 7} : Finset (Fin 8)),
          catAdj 8 3 p q = false ∨ (p = 6 ∧ q = 7) := by decide
      rcases key p hp q hq with h | h
      · exact Or.inl (hblue p q (fun e => by subst e; revert p; decide) h)
      · exact Or.inr h
end S8
end Erdos556N5
end
section
namespace Erdos556N5
namespace S6
open SimpleGraph L1F
variable {c : Fin 3 → SimpleGraph (Fin 17)} [∀ q, DecidableRel (c q).Adj]
theorem exists_base (hcol : (⊤ : SimpleGraph (Fin 17)).IsEdgeColouring c)
    (hfree : ∀ q, ¬ cycleGraph 5 ⊑ c q) (i : Fin 3) (S : Finset (Fin 17)) (hS : S.card = 6)
    (hind : ∀ x ∈ S, ∀ y ∈ S, ¬ (c i).Adj x y) :
    ∃ B : Base c 6, B.i = i ∧ B.j < 22 ∧ (∀ t, B.f t ∈ S) ∧ (∀ x ∈ S, ∃ t, B.f t = x) := by
  have hfS : ∀ p, S.orderEmbOfFin hS p ∈ S := S.orderEmbOfFin_mem hS
  have hcov : ∀ x y : Fin 6, x ≠ y → ¬ (c (i + 1)).Adj (S.orderEmbOfFin hS x) (S.orderEmbOfFin hS y) →
      (c (i + 2)).Adj (S.orderEmbOfFin hS x) (S.orderEmbOfFin hS y) := by
    intro x y hxy h1
    have hne : S.orderEmbOfFin hS x ≠ S.orderEmbOfFin hS y :=
      fun h => hxy ((S.orderEmbOfFin hS).injective h)
    obtain ⟨q, hq⟩ := S8.cover_of hcol hne
    rcases S8.three i q with rfl | rfl | rfl
    · exact absurd hq h1
    · exact hq
    · exact absurd hq (hind _ (hfS x) _ (hfS y))
  obtain ⟨j, hj, σ, hσ, hcls⟩ := graph_classify (c (i + 1)) (c (i + 2)) (k := 6) (by norm_num)
    (by norm_num) (S.orderEmbOfFin hS) (S.orderEmbOfFin hS).injective hcov (hfree _) (hfree _)
  refine ⟨⟨i, S.orderEmbOfFin hS, (S.orderEmbOfFin hS).injective,
    fun a b => hind _ (hfS a) _ (hfS b), j, σ, hσ, hcls⟩, rfl, by simpa [catL] using hj, hfS, ?_⟩
  intro x hx
  have hr : x ∈ Set.range (S.orderEmbOfFin hS) := by rw [Finset.range_orderEmbOfFin]; exact hx
  obtain ⟨t, ht⟩ := hr
  exact ⟨t, ht⟩
end S6
end Erdos556N5
end
section
namespace Erdos556N5
namespace RedR
open SimpleGraph L1F
def pos (j : Nat) : Fin 6 → Fin 7 :=
  match j with
  | 3 => ![1, 4, 5, 6, 2, 3]
  | 4 => ![0, 1, 2, 4, 5, 6]
  | 5 => ![0, 1, 2, 3, 4, 5]
  | 6 => ![0, 1, 2, 3, 4, 5]
  | 7 => ![0, 1, 2, 3, 4, 5]
  | _ => ![1, 2, 3, 4, 5, 6]
def tgt (j : Nat) : Nat := if j < 4 then 15 else 16
theorem pos_inj : ∀ j < 8, ∀ a b : Fin 6, pos j a = pos j b → a = b := by decide
theorem pos_cat : ∀ j < 8, ∀ a b : Fin 6, a ≠ b →
    catAdj 7 j (pos j a) (pos j b) = catAdj 6 (tgt j) a b := by decide
variable {c : Fin 3 → SimpleGraph (Fin 17)} [∀ q, DecidableRel (c q).Adj]
theorem exists_base7 (hcol : (⊤ : SimpleGraph (Fin 17)).IsEdgeColouring c)
    (hfree : ∀ q, ¬ cycleGraph 5 ⊑ c q) (i : Fin 3) (S : Finset (Fin 17)) (hS : S.card = 7)
    (hind : ∀ x ∈ S, ∀ y ∈ S, ¬ (c i).Adj x y) :
    ∃ B : Base c 7, B.i = i ∧ B.j < 8 ∧ (∀ t, B.f t ∈ S) := by
  have hfS : ∀ p, S.orderEmbOfFin hS p ∈ S := S.orderEmbOfFin_mem hS
  have hcov : ∀ x y : Fin 7, x ≠ y → ¬ (c (i + 1)).Adj (S.orderEmbOfFin hS x) (S.orderEmbOfFin hS y) →
      (c (i + 2)).Adj (S.orderEmbOfFin hS x) (S.orderEmbOfFin hS y) := by
    intro x y hxy h1
    have hne : S.orderEmbOfFin hS x ≠ S.orderEmbOfFin hS y :=
      fun h => hxy ((S.orderEmbOfFin hS).injective h)
    obtain ⟨q, hq⟩ := S8.cover_of hcol hne
    rcases S8.three i q with rfl | rfl | rfl
    · exact absurd hq h1
    · exact hq
    · exact absurd hq (hind _ (hfS x) _ (hfS y))
  obtain ⟨j, hj, σ, hσ, hcls⟩ := graph_classify (c (i + 1)) (c (i + 2)) (k := 7) (by norm_num)
    (by norm_num) (S.orderEmbOfFin hS) (S.orderEmbOfFin hS).injective hcov (hfree _) (hfree _)
  exact ⟨⟨i, S.orderEmbOfFin hS, (S.orderEmbOfFin hS).injective,
    fun a b => hind _ (hfS a) _ (hfS b), j, σ, hσ, hcls⟩, rfl, by simpa [catL] using hj, hfS⟩
theorem redR (B : Base c 7) (hj : B.j < 8) :
    ∃ B6 : Base c 6, B6.i = B.i ∧ (B6.j = 15 ∨ B6.j = 16) ∧ ∀ t, ∃ t', B6.f t = B.f t' := by
  refine ⟨⟨B.i, fun a => B.f (B.σ (pos B.j a)), fun a b h => pos_inj B.j hj a b
    (B.σinj (B.inj h)), fun a b => B.ind _ _, tgt B.j, id, fun a b h => h, ?_⟩, rfl, ?_, ?_⟩
  · intro a b hab
    have hne : pos B.j a ≠ pos B.j b := fun h => hab (pos_inj B.j hj a b h)
    simp only [id]
    rw [B.cls _ _ hne, pos_cat B.j hj a b hab]
  · unfold tgt; split_ifs <;> simp
  · intro t; exact ⟨B.σ (pos B.j t), rfl⟩
end RedR
end Erdos556N5
end
open Classical in
theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H2_R1_H1_R1.H1 := by
  refine ⟨fun G hno halpha => Erdos556N5.l2stmt6 G hno halpha, ?_⟩
  intro c hcol hfree i S hS hind
  obtain ⟨B7, hB7i, hB7j, _⟩ := Erdos556N5.RedR.exists_base7 hcol hfree i S hS hind
  obtain ⟨B6, hB6i, hB6j, _⟩ := Erdos556N5.RedR.redR B7 hB7j
  have hi : B6.i = i := hB6i.trans hB7i
  let g : Fin 6 → Fin 17 := fun p => B6.f (B6.σ p)
  have hg : Function.Injective g := B6.inj.comp B6.σinj
  have hgi : ∀ p q : Fin 6, ¬ (c i).Adj (g p) (g q) := fun p q => hi ▸ B6.ind (B6.σ p) (B6.σ q)
  have hred : ∀ p q : Fin 6, p ≠ q → Erdos556N5.catAdj 6 B6.j p q = true → (c (i + 1)).Adj (g p) (g q) := by
    intro p q hne ht
    have hcls := B6.cls p q hne
    rw [hi] at hcls
    exact hcls.2 ht
  have hblue : ∀ p q : Fin 6, p ≠ q → Erdos556N5.catAdj 6 B6.j p q = false → (c (i + 2)).Adj (g p) (g q) := by
    intro p q hne hf
    have hcls := B6.cls p q hne
    rw [hi] at hcls
    have hn1 : ¬ (c (i + 1)).Adj (g p) (g q) := fun h => by
      have ht := hcls.1 h; rw [hf] at ht; exact Bool.false_ne_true ht
    obtain ⟨col, hcol_adj⟩ := Erdos556N5.S8.cover_of hcol (fun h => hne (hg h))
    rcases Erdos556N5.S8.three i col with rfl | rfl | rfl
    · exact absurd hcol_adj hn1
    · exact hcol_adj
    · exact absurd hcol_adj (hgi p q)
  have mk : ∀ (R Bl G : Fin 3), (∀ q, q = R ∨ q = Bl ∨ q = G) →
      R ≠ Bl → R ≠ G → Bl ≠ G →
      ∀ (PA PB : Finset (Fin 6)), PA.card = 3 → PB.card = 3 → Disjoint PA PB →
      (∀ p ∈ PA, ∀ p' ∈ PA, p ≠ p' → (c R).Adj (g p) (g p')) →
      (∀ p ∈ PB, ∀ p' ∈ PB, p ≠ p' → (c R).Adj (g p) (g p')) →
      (∀ p ∈ PA, ∀ q ∈ PB, (c Bl).Adj (g p) (g q)) →
      (∀ p p', ¬ (c G).Adj (g p) (g p')) →
      ∃ (R' Bl' G' : Fin 3) (A B : Finset (Fin 17)),
        A.card = 3 ∧ B.card = 3 ∧ Disjoint A B ∧
        (∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → (c R').Adj a a') ∧
        (∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → (c R').Adj b b') ∧
        (∀ a ∈ A, ∀ b ∈ B, (c Bl').Adj a b) ∧
        (∀ s ∈ A ∪ B, ∀ s' ∈ A ∪ B, ¬ (c G').Adj s s') ∧
        (∀ x y : Fin 17, x ≠ y → (c R').Adj x y ∨ (c Bl').Adj x y ∨ (c G').Adj x y) ∧
        (∀ x y, ¬ ((c R').Adj x y ∧ (c Bl').Adj x y)) ∧
        (∀ x y, ¬ ((c R').Adj x y ∧ (c G').Adj x y)) ∧
        (∀ x y, ¬ ((c Bl').Adj x y ∧ (c G').Adj x y)) ∧
        (∀ q (T : Finset (Fin 17)), 8 ≤ T.card → (∀ x ∈ T, ∀ y ∈ T, ¬ (c q).Adj x y) → False) := by
    intro R Bl G hall hRBl hRG hBlG PA PB hPA hPB hd hA hB hAB hGind
    refine ⟨R, Bl, G, PA.image g, PB.image g, ?_, ?_, (Finset.disjoint_image hg).2 hd, ?_, ?_, ?_, ?_, ?_,
      Erdos556N5.S8.disj_of hcol hRBl, Erdos556N5.S8.disj_of hcol hRG, Erdos556N5.S8.disj_of hcol hBlG, ?_⟩
    · rw [Finset.card_image_of_injective _ hg, hPA]
    · rw [Finset.card_image_of_injective _ hg, hPB]
    · intro a ha a' ha' hne
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨p', hp', rfl⟩ := Finset.mem_image.1 ha'
      exact hA p hp p' hp' (fun h => hne (h ▸ rfl))
    · intro a ha a' ha' hne
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨p', hp', rfl⟩ := Finset.mem_image.1 ha'
      exact hB p hp p' hp' (fun h => hne (h ▸ rfl))
    · intro a ha b hb
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hb
      exact hAB p hp q hq
    · intro s hs s' hs'
      rw [← Finset.image_union] at hs hs'
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hs
      obtain ⟨p', -, rfl⟩ := Finset.mem_image.1 hs'
      exact hGind p p'
    · intro x y hxy
      obtain ⟨q, hq⟩ := Erdos556N5.S8.cover_of hcol hxy
      rcases hall q with rfl | rfl | rfl
      exacts [Or.inl hq, Or.inr (Or.inl hq), Or.inr (Or.inr hq)]
    · intro q T hT hindT
      obtain ⟨T8, hT8sub, hT8c⟩ := Finset.exists_subset_card_eq hT
      exact Erdos556N5.S8.stage8 hcol hfree q T8 hT8c (fun x hx y hy => hindT x (hT8sub hx) y (hT8sub hy))
  rcases hB6j with hj15 | hj16
  · refine mk (i + 2) (i + 1) i (Erdos556N5.S8.three' i) (Erdos556N5.S8.ne12 i).symm (Erdos556N5.S8.ne20 i)
      (Erdos556N5.S8.ne10 i) {0, 4, 5} {1, 2, 3} (by decide) (by decide) (by decide) ?_ ?_ ?_ hgi
    · intro p hp p' hp' hne
      have key : ∀ p ∈ ({0, 4, 5} : Finset (Fin 6)), ∀ p' ∈ ({0, 4, 5} : Finset (Fin 6)),
          p ≠ p' → Erdos556N5.catAdj 6 15 p p' = false := by decide
      exact hblue p p' hne (hj15.symm ▸ key p hp p' hp' hne)
    · intro p hp p' hp' hne
      have key : ∀ p ∈ ({1, 2, 3} : Finset (Fin 6)), ∀ p' ∈ ({1, 2, 3} : Finset (Fin 6)),
          p ≠ p' → Erdos556N5.catAdj 6 15 p p' = false := by decide
      exact hblue p p' hne (hj15.symm ▸ key p hp p' hp' hne)
    · intro p hp q hq
      have key : ∀ p ∈ ({0, 4, 5} : Finset (Fin 6)), ∀ q ∈ ({1, 2, 3} : Finset (Fin 6)),
          p ≠ q ∧ Erdos556N5.catAdj 6 15 p q = true := by decide
      exact hred p q (key p hp q hq).1 (hj15.symm ▸ (key p hp q hq).2)
  · refine mk (i + 1) (i + 2) i (Erdos556N5.S8.three i) (Erdos556N5.S8.ne12 i) (Erdos556N5.S8.ne10 i)
      (Erdos556N5.S8.ne20 i) {0, 1, 2} {3, 4, 5} (by decide) (by decide) (by decide) ?_ ?_ ?_ hgi
    · intro p hp p' hp' hne
      have key : ∀ p ∈ ({0, 1, 2} : Finset (Fin 6)), ∀ p' ∈ ({0, 1, 2} : Finset (Fin 6)),
          p ≠ p' → Erdos556N5.catAdj 6 16 p p' = true := by decide
      exact hred p p' hne (hj16.symm ▸ key p hp p' hp' hne)
    · intro p hp p' hp' hne
      have key : ∀ p ∈ ({3, 4, 5} : Finset (Fin 6)), ∀ p' ∈ ({3, 4, 5} : Finset (Fin 6)),
          p ≠ p' → Erdos556N5.catAdj 6 16 p p' = true := by decide
      exact hred p p' hne (hj16.symm ▸ key p hp p' hp' hne)
    · intro p hp q hq
      have key : ∀ p ∈ ({0, 1, 2} : Finset (Fin 6)), ∀ q ∈ ({3, 4, 5} : Finset (Fin 6)),
          p ≠ q ∧ Erdos556N5.catAdj 6 16 p q = false := by decide
      exact hblue p q (key p hp q hq).1 (hj16.symm ▸ (key p hp q hq).2)
