import OMAReductions.R_Erdos556_erdos_556_R1_H2_R1_H2_R1
import Mathlib

-- Step Erdos556.erdos_556.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos556.erdos_556.R1.H2.R1.H2.R1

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
namespace D6H
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
def CW (G : SimpleGraph V) (S : Finset V) (m : ℕ) (f : ℕ → V) : Prop :=
  0 < m ∧ (∀ i, f (i + m) = f i) ∧ (∀ i, f i ∈ S) ∧ (∀ i, G.Adj (f i) (f (i + 1)))
theorem mod_succ_lt {k q : ℕ} (h : k % q + 1 < q) : (k + 1) % q = k % q + 1 := by
  have e := Nat.div_add_mod k q
  rw [show k + 1 = q * (k / q) + (k % q + 1) by omega, Nat.mul_add_mod, Nat.mod_eq_of_lt h]
theorem mod_succ_eq {k q : ℕ} (hq : 0 < q) (h : q ≤ k % q + 1) : (k + 1) % q = 0 := by
  have e := Nat.div_add_mod k q
  have := Nat.mod_lt k hq
  rw [show k + 1 = q * (k / q + 1) by rw [Nat.mul_add]; omega, Nat.mul_mod_right]
theorem cw_arc {S : Finset V} {f : ℕ → V} (hS : ∀ i, f i ∈ S)
    (hA : ∀ i, G.Adj (f i) (f (i + 1))) {a q : ℕ} (hq : 0 < q)
    (hc : G.Adj (f (a + (q - 1))) (f a)) : CW G S q (fun k => f (a + k % q)) := by
  refine ⟨hq, fun i => by simp, fun i => hS _, fun k => ?_⟩
  have hk := Nat.mod_lt k hq
  rcases Nat.lt_or_ge (k % q + 1) q with h | h
  · simp only [mod_succ_lt h]
    exact hA _
  · simp only [mod_succ_eq hq h, Nat.add_zero]
    rw [show k % q = q - 1 by omega]
    exact hc
theorem cw_out {S : Finset V} {f : ℕ → V} (hS : ∀ i, f i ∈ S)
    (hA : ∀ i, G.Adj (f i) (f (i + 1))) {x : V} (hx : x ∈ S) {a d : ℕ}
    (h1 : G.Adj (f (a + d)) x) (h2 : G.Adj x (f a)) :
    CW G S (d + 2) (fun k => if k % (d + 2) ≤ d then f (a + k % (d + 2)) else x) := by
  refine ⟨by omega, fun i => by simp, fun i => by dsimp only; split_ifs <;> simp_all, fun k => ?_⟩
  dsimp only
  have hk := Nat.mod_lt k (show 0 < d + 2 by omega)
  rcases Nat.lt_or_ge (k % (d + 2) + 1) (d + 2) with h | h
  · rw [mod_succ_lt h]
    rcases Nat.lt_or_ge (k % (d + 2)) d with h' | h'
    · simp only [show k % (d + 2) ≤ d by omega, show k % (d + 2) + 1 ≤ d by omega, if_true]
      exact hA _
    · have e : k % (d + 2) = d := by omega
      simp only [e, le_refl, if_true, show ¬ d + 1 ≤ d by omega, if_false]
      exact h1
  · rw [mod_succ_eq (by omega) h]
    have e : k % (d + 2) = d + 1 := by omega
    simp only [e, show ¬ d + 1 ≤ d by omega, if_false, Nat.zero_le, if_true, Nat.add_zero]
    exact h2
theorem cw_shift {S : Finset V} {m : ℕ} {f : ℕ → V} (h : CW G S m f) (i c : ℕ) :
    f (i + c * m) = f i := by
  induction c with
  | zero => simp
  | succ c ih => rw [Nat.succ_mul, ← Nat.add_assoc, h.2.1, ih]
theorem cw_mod {S : Finset V} {m : ℕ} {f : ℕ → V} (h : CW G S m f) (i : ℕ) :
    f i = f (i % m) := by
  conv_lhs => rw [← Nat.mod_add_div i m, Nat.mul_comm]
  exact cw_shift h _ _
theorem odd_walk {S : Finset V} (hno : ¬ Bip G S) : ∃ m f, Odd m ∧ CW G S m f := by
  have hnc : ¬ (G.induce (S : Set V)).Colorable 2 := by
    rintro ⟨C⟩
    apply hno
    refine ⟨fun v => if hv : v ∈ S then decide (C ⟨v, hv⟩ = 0) else false, ?_⟩
    intro u hu v hv huv
    have hne : C ⟨u, hu⟩ ≠ C ⟨v, hv⟩ := C.valid (by simpa using huv)
    simp only [hu, hv, dite_true]
    intro he
    apply hne
    have h1 := Fin.isLt (C ⟨u, hu⟩)
    have h2 := Fin.isLt (C ⟨v, hv⟩)
    by_cases a : C ⟨u, hu⟩ = 0 <;> by_cases b : C ⟨v, hv⟩ = 0 <;> simp_all <;> omega
  rw [two_colorable_iff_forall_loop_even] at hnc
  push Not at hnc
  obtain ⟨u, w, hw⟩ := hnc
  have hodd : Odd w.length := Nat.not_even_iff_odd.1 hw
  have hL : 0 < w.length := hodd.pos
  refine ⟨w.length, fun i => (w.getVert (i % w.length) : V), hodd, hL, fun i => by simp,
    fun i => (w.getVert _).2, fun k => ?_⟩
  have hk := Nat.mod_lt k hL
  rcases Nat.lt_or_ge (k % w.length + 1) w.length with h | h
  · simp only [mod_succ_lt h]
    exact w.adj_getVert_succ hk
  · simp only [mod_succ_eq hL h]
    have := w.adj_getVert_succ hk
    rw [show k % w.length + 1 = w.length by omega, Walk.getVert_length] at this
    rw [Walk.getVert_zero]
    exact this
def MinOdd (G : SimpleGraph V) (S : Finset V) (m : ℕ) (f : ℕ → V) : Prop :=
  Odd m ∧ CW G S m f ∧ ∀ m' g, m' < m → Odd m' → ¬ CW G S m' g
theorem odd_min {S : Finset V} (hno : ¬ Bip G S) : ∃ m f, MinOdd G S m f := by
  classical
  have hex : ∃ m, Odd m ∧ ∃ f, CW G S m f := by
    obtain ⟨m, f, h1, h2⟩ := odd_walk hno; exact ⟨m, h1, f, h2⟩
  obtain ⟨hm1, f, hf⟩ := Nat.find_spec hex
  exact ⟨Nat.find hex, f, hm1, hf, fun m' g hlt ho hg => Nat.find_min hex hlt ⟨ho, g, hg⟩⟩
variable {S : Finset V} {m : ℕ} {f : ℕ → V}
theorem min_three (h : MinOdd G S m f) : 3 ≤ m := by
  obtain ⟨ho, ⟨hm, hp, -, hA⟩, -⟩ := h
  rcases ho with ⟨k, rfl⟩
  rcases k with _ | k
  · have := hA 0; rw [show (0 : ℕ) + 1 = 0 + (2 * 0 + 1) by rfl, hp] at this
    exact absurd rfl (G.ne_of_adj this)
  · omega
theorem min_inj (h : MinOdd G S m f) {i j : ℕ} (hij : i < j) (hj : j < m) : f i ≠ f j := by
  intro he
  obtain ⟨ho, hc, hmin⟩ := h
  obtain ⟨hm, hp, hS, hA⟩ := hc
  have c1 := cw_arc hS hA (a := i) (q := j - i) (by omega) (by
    have := hA (i + (j - i - 1))
    rw [show i + (j - i - 1) + 1 = j by omega, ← he] at this
    exact this)
  have c2 := cw_arc hS hA (a := j) (q := m - (j - i)) (by omega) (by
    have := hA (j + (m - (j - i) - 1))
    rw [show j + (m - (j - i) - 1) + 1 = i + m by omega, hp, he] at this
    exact this)
  rcases Nat.even_or_odd (j - i) with e | e
  · have : Odd (m - (j - i)) := by
      rcases ho with ⟨a, ha⟩; rcases e with ⟨b, hb⟩; exact ⟨a - b, by omega⟩
    exact hmin _ _ (by omega) this c2
  · exact hmin _ _ (by omega) e c1
theorem min_chord (h : MinOdd G S m f) {i j : ℕ} (hij : i + 1 < j) (hj : j < m)
    (hne : ¬ (i = 0 ∧ j = m - 1)) : ¬ G.Adj (f i) (f j) := by
  intro hc
  obtain ⟨ho, hcw, hmin⟩ := h
  obtain ⟨hm, hp, hS, hA⟩ := hcw
  have c1 := cw_arc hS hA (a := i) (q := j - i + 1) (by omega) (by
    rw [show i + (j - i + 1 - 1) = j by omega]; exact hc.symm)
  have c2 := cw_arc hS hA (a := j) (q := m - (j - i) + 1) (by omega) (by
    rw [show j + (m - (j - i) + 1 - 1) = i + m by omega, hp]; exact hc)
  rcases Nat.even_or_odd (j - i) with e | e
  · have : Odd (j - i + 1) := e.add_one
    exact hmin _ _ (by omega) this c1
  · have : Odd (m - (j - i) + 1) := by
      rcases ho with ⟨a, ha⟩; rcases e with ⟨b, hb⟩; exact ⟨a - b, by omega⟩
    exact hmin _ _ (by omega) this c2
theorem min_out_arc (h : MinOdd G S m f) {x : V} (hx : x ∈ S) {a d : ℕ} (hd : Odd d)
    (h1 : G.Adj (f (a + d)) x) (h2 : G.Adj x (f a)) : m ≤ d + 2 := by
  by_contra hlt
  obtain ⟨ho, ⟨hm, hp, hS, hA⟩, hmin⟩ := h
  exact hmin _ _ (by omega) (by rcases hd with ⟨b, hb⟩; exact ⟨b + 1, by omega⟩)
    (cw_out hS hA hx h1 h2)
theorem min_out (h : MinOdd G S m f) (h5 : 5 ≤ m) {x : V} (hx : x ∈ S) {i j k : ℕ}
    (hij : i < j) (hjk : j < k) (hk : k < m) (hi : G.Adj x (f i)) (hj : G.Adj x (f j))
    (hk' : G.Adj x (f k)) : False := by
  have hp := h.2.1.2.1
  have tri : ∀ a, G.Adj x (f a) → G.Adj x (f (a + 1)) → False := fun a ha hb => by
    have := min_out_arc h hx (a := a) (d := 1) odd_one hb.symm ha
    omega
  have hm := h.1
  rcases Nat.even_or_odd (j - i) with e1 | e1
  · rcases Nat.even_or_odd (k - j) with e2 | e2
    ·
      have e3 : Odd (i + m - k) := by
        rcases hm with ⟨a, ha⟩; rcases e1 with ⟨b, hb⟩; rcases e2 with ⟨c, hc⟩
        exact ⟨a - b - c, by omega⟩
      have := min_out_arc h hx (a := k) (d := i + m - k) e3
        (by rw [show k + (i + m - k) = i + m by omega, hp]; exact hi.symm) hk'
      have hj1 : j = i + 1 := by omega
      exact tri i hi (hj1 ▸ hj)
    · have := min_out_arc h hx (a := j) (d := k - j) e2
        (by rw [show j + (k - j) = k by omega]; exact hk'.symm) hj
      have hj1 : j = i + 1 := by
        rcases e1 with ⟨b, hb⟩; omega
      exact tri i hi (hj1 ▸ hj)
  · have := min_out_arc h hx (a := i) (d := j - i) e1
      (by rw [show i + (j - i) = j by omega]; exact hj.symm) hi
    have hk1 : k = j + 1 := by omega
    exact tri j hj (hk1 ▸ hk')
theorem min_out3 (h : MinOdd G S m f) (h5 : 5 ≤ m) {x : V} (hx : x ∈ S) {i j k : ℕ}
    (hi' : i < m) (hj' : j < m) (hk' : k < m) (h1 : i ≠ j) (h2 : i ≠ k) (h3 : j ≠ k)
    (hi : G.Adj x (f i)) (hj : G.Adj x (f j)) (hk : G.Adj x (f k)) : False := by
  rcases lt_or_gt_of_ne h1 with a | a <;> rcases lt_or_gt_of_ne h2 with b | b <;>
    rcases lt_or_gt_of_ne h3 with c | c
  · exact min_out h h5 hx a c hk' hi hj hk
  · exact min_out h h5 hx b c hj' hi hk hj
  · omega
  · exact min_out h h5 hx b a hj' hk hi hj
  · exact min_out h h5 hx a b hk' hj hi hk
  · omega
  · exact min_out h h5 hx c b hi' hj hk hi
  · exact min_out h h5 hx c a hi' hk hj hi
theorem sum_cross (A B : Finset V) : ∑ a ∈ A, dS G B a = ∑ b ∈ B, dS G A b := by
  simp only [dS, card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => by
    by_cases h : G.Adj a b
    · simp [h, h.symm]
    · have h' : ¬ G.Adj b a := fun e => h e.symm
      simp [h, h']
def cyc (m : ℕ) (f : ℕ → V) : Finset V := (range m).image f
theorem cyc_card (h : MinOdd G S m f) : (cyc m f).card = m := by
  rw [cyc, card_image_of_injOn, card_range]
  intro i hi j hj he
  simp only [coe_range, Set.mem_Iio] at hi hj
  by_contra hne
  rcases lt_or_gt_of_ne hne with a | a
  · exact min_inj h a hj he
  · exact min_inj h a hi he.symm
theorem cyc_sub (h : MinOdd G S m f) : cyc m f ⊆ S := by
  intro v hv
  obtain ⟨i, -, rfl⟩ := mem_image.1 hv
  exact h.2.1.2.2.1 i
theorem cyc_in (h : MinOdd G S m f) {i : ℕ} (hi : i < m) : dS G (cyc m f) (f i) ≤ 2 := by
  have h3 := min_three h
  have hp := h.2.1.2.1
  have hsub : (cyc m f).filter (G.Adj (f i)) ⊆ {f ((i + 1) % m), f ((i + m - 1) % m)} := by
    intro v hv
    rw [mem_filter] at hv
    have hadj := hv.2
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hv.1
    rw [mem_range] at hj
    simp only [mem_insert, mem_singleton]
    by_contra hc
    push Not at hc
    have hij : i ≠ j := fun e => G.ne_of_adj hadj (by rw [e])
    rcases lt_or_gt_of_ne hij with a | a
    · have : i + 1 ≠ j := fun e => hc.1 (by rw [← e, Nat.mod_eq_of_lt (by omega)])
      have : ¬ (i = 0 ∧ j = m - 1) := fun ⟨e1, e2⟩ => hc.2 (by
        rw [e1, e2, show 0 + m - 1 = m - 1 by omega, Nat.mod_eq_of_lt (by omega)])
      exact min_chord h (by omega) hj this hadj
    · have : j + 1 ≠ i := fun e => hc.2 (by
        rw [← e, show j + 1 + m - 1 = j + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj])
      have : ¬ (j = 0 ∧ i = m - 1) := fun ⟨e1, e2⟩ => hc.1 (by
        rw [e1, e2, show m - 1 + 1 = m by omega, Nat.mod_self])
      exact min_chord h (by omega) hi this hadj.symm
  exact (card_le_card hsub).trans card_le_two
theorem cyc_out (h : MinOdd G S m f) (h5 : 5 ≤ m) {x : V} (hx : x ∈ S) (hxc : x ∉ cyc m f) :
    dS G (cyc m f) x ≤ 2 := by
  by_contra hc
  push Not at hc
  obtain ⟨a, ha, b, hb, c, hc', hab, hac, hbc⟩ := two_lt_card.1 hc
  simp only [mem_filter, cyc, mem_image, mem_range] at ha hb hc'
  obtain ⟨⟨i, hi, rfl⟩, ha⟩ := ha
  obtain ⟨⟨j, hj, rfl⟩, hb⟩ := hb
  obtain ⟨⟨k, hk, rfl⟩, hc'⟩ := hc'
  exact min_out3 h h5 hx hi hj hk (fun e => hab (by rw [e])) (fun e => hac (by rw [e]))
    (fun e => hbc (by rw [e])) ha hb hc'
theorem aes (h : MinOdd G S m f) (h9 : 9 ≤ m) (hdeg : ∀ v ∈ S, 6 ≤ dS G S v) :
    3 * m ≤ S.card := by
  set C := cyc m f
  have hCS := cyc_sub h
  have hCc := cyc_card h
  have hlow : ∀ c ∈ C, 4 ≤ dS G (S \ C) c := by
    intro c hc
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hc
    rw [mem_range] at hi
    have h6 := hdeg _ (hCS hc)
    have h2 : dS G C (f i) ≤ 2 := cyc_in h hi
    have : dS G S (f i) = dS G C (f i) + dS G (S \ C) (f i) := by
      rw [← dS_union disjoint_sdiff, union_sdiff_of_subset hCS]
    omega
  have hhigh : ∀ x ∈ S \ C, dS G C x ≤ 2 := fun x hx =>
    cyc_out h (by omega) (mem_sdiff.1 hx).1 (mem_sdiff.1 hx).2
  have e := sum_cross (G := G) C (S \ C)
  have l1 : 4 * m ≤ ∑ c ∈ C, dS G (S \ C) c := by
    rw [← hCc, mul_comm, ← smul_eq_mul, ← sum_const]; exact sum_le_sum hlow
  have l2 : ∑ x ∈ S \ C, dS G C x ≤ 2 * (S \ C).card := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]; exact sum_le_sum hhigh
  have l3 : (S \ C).card = S.card - m := by rw [card_sdiff_of_subset hCS, hCc]
  have l4 : m ≤ S.card := hCc ▸ card_le_card hCS
  omega
section C5
variable (hfree : ¬ cycleGraph 7 ⊑ G) (h5 : MinOdd G S 5 f)
def Out (S : Finset V) (f : ℕ → V) : Finset V := S \ cyc 5 f
theorem f_mem_cyc (h5 : MinOdd G S 5 f) (j : ℕ) : f j ∈ cyc 5 f := by
  rw [cw_mod h5.2.1 j]
  exact mem_image.2 ⟨j % 5, mem_range.2 (Nat.mod_lt _ (by norm_num)), rfl⟩
theorem out_ne (h5 : MinOdd G S 5 f) {u : V} (hu : u ∈ Out S f) (j : ℕ) : u ≠ f j := by
  rintro rfl
  exact (mem_sdiff.1 hu).2 (f_mem_cyc h5 j)
theorem zinj (h5 : MinOdd G S 5 f) (i : ℕ) : Function.Injective (fun s : Fin 5 => f (i + s)) := by
  intro s s' hs
  simp only at hs
  rw [cw_mod h5.2.1, cw_mod h5.2.1 (i + s')] at hs
  have a := Nat.mod_lt (i + s) (show 0 < 5 by norm_num)
  have b := Nat.mod_lt (i + s') (show 0 < 5 by norm_num)
  have : (i + s) % 5 = (i + s') % 5 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with c | c
    · exact min_inj h5 c b hs
    · exact min_inj h5 c a hs.symm
  have := s.2; have := s'.2
  exact Fin.ext (by omega)
include hfree h5
theorem r2 (i : ℕ) {a b : V} (ha : a ∈ Out S f) (hb : b ∈ Out S f) (h1 : G.Adj a (f i))
    (h2 : G.Adj b (f (i + 1))) : ¬ G.Adj a b := by
  intro hab
  have hA := h5.2.1.2.2.2
  have hp := h5.2.1.2.1
  have hnd : [a, b, f (i + 1), f (i + 2), f (i + 3), f (i + 4), f i].Nodup := by
    have := nodup_app_map (fun s : Fin 5 => f (i + s)) (zinj h5 i) [a, b] [1, 2, 3, 4, 0]
      (by simp [G.ne_of_adj hab]) (by
        intro w hw s
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · exact out_ne h5 ha _
        · exact out_ne h5 hb _) (by decide)
    simpa using this
  refine c7 hfree hnd hab h2 ?_ ?_ ?_ ?_ h1.symm
  · exact hA (i + 1)
  · exact hA (i + 2)
  · exact hA (i + 3)
  · have := hA (i + 4); rw [show i + 4 + 1 = i + 5 by omega, hp] at this
    simpa using this
theorem r3 (i : ℕ) {a w b : V} (ha : a ∈ Out S f) (hw : w ∈ Out S f) (hb : b ∈ Out S f)
    (hab : a ≠ b) (h1 : G.Adj a (f i)) (h2 : G.Adj b (f (i + 2))) (hwa : G.Adj w a)
    (hwb : G.Adj w b) : False := by
  have hA := h5.2.1.2.2.2
  have hp := h5.2.1.2.1
  have hnd : [a, w, b, f (i + 2), f (i + 3), f (i + 4), f i].Nodup := by
    have := nodup_app_map (fun s : Fin 5 => f (i + s)) (zinj h5 i) [a, w, b] [2, 3, 4, 0]
      (by simp [hab, (G.ne_of_adj hwa).symm, G.ne_of_adj hwb]) (by
        intro u hu s
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl
        · exact out_ne h5 ha _
        · exact out_ne h5 hw _
        · exact out_ne h5 hb _) (by decide)
    simpa using this
  refine c7 hfree hnd hwa.symm hwb h2 ?_ ?_ ?_ h1.symm
  · exact hA (i + 2)
  · exact hA (i + 3)
  · have := hA (i + 4); rw [show i + 4 + 1 = i + 5 by omega, hp] at this
    simpa using this
theorem lemL3 (i : ℕ) {p p' q q' : V} (hp1 : p ∈ Out S f) (hp2 : p' ∈ Out S f)
    (hq1 : q ∈ Out S f) (hq2 : q' ∈ Out S f) (hpp : p ≠ p') (hqq : q ≠ q') (hnp : ¬ G.Adj p p')
    (a1 : G.Adj p' (f i)) (a2 : G.Adj q p) (a3 : G.Adj q p') (a4 : G.Adj p q')
    (a5 : G.Adj q' (f (i + 3))) : False := by
  have hA := h5.2.1.2.2.2
  have hp := h5.2.1.2.1
  have e1 := G.ne_of_adj a2; have e2 := G.ne_of_adj a3; have e3 := G.ne_of_adj a4
  have e4 : p' ≠ q' := fun e => hnp (e ▸ a4)
  have hnd : [p', q, p, q', f (i + 3), f (i + 4), f i].Nodup := by
    have := nodup_app_map (fun s : Fin 5 => f (i + s)) (zinj h5 i) [p', q, p, q'] [3, 4, 0]
      (by simp [e1, e2, e3, e4, hpp, hqq, e1.symm, e2.symm, hpp.symm]) (by
        intro u hu s
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl | rfl
        · exact out_ne h5 hp2 _
        · exact out_ne h5 hq1 _
        · exact out_ne h5 hp1 _
        · exact out_ne h5 hq2 _) (by decide)
    simpa using this
  refine c7 hfree hnd a3.symm a2 a4 a5 ?_ ?_ a1.symm
  · exact hA (i + 3)
  · have := hA (i + 4); rw [show i + 4 + 1 = i + 5 by omega, hp] at this
    simpa using this
theorem lemL2 (i : ℕ) {p p' q q' : V} (hp1 : p ∈ Out S f) (hp2 : p' ∈ Out S f)
    (hq1 : q ∈ Out S f) (hq2 : q' ∈ Out S f) (hpp : p ≠ p') (hqq : q ≠ q') (hnp : ¬ G.Adj p p')
    (a1 : G.Adj p' (f i)) (a2 : G.Adj q p) (a3 : G.Adj q p') (a4 : G.Adj p q')
    (a5 : G.Adj q' (f (i + 2))) : False := by
  have hA := h5.2.1.2.2.2
  have e1 := G.ne_of_adj a2; have e2 := G.ne_of_adj a3; have e3 := G.ne_of_adj a4
  have e4 : p' ≠ q' := fun e => hnp (e ▸ a4)
  have hnd : [p', q, p, q', f (i + 2), f (i + 1), f i].Nodup := by
    have := nodup_app_map (fun s : Fin 5 => f (i + s)) (zinj h5 i) [p', q, p, q'] [2, 1, 0]
      (by simp [e1, e2, e3, e4, hpp, hqq, e1.symm, e2.symm, hpp.symm]) (by
        intro u hu s
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl | rfl
        · exact out_ne h5 hp2 _
        · exact out_ne h5 hq1 _
        · exact out_ne h5 hp1 _
        · exact out_ne h5 hq2 _) (by decide)
    simpa using this
  refine c7 hfree hnd a3.symm a2 a4 a5 ?_ ?_ a1.symm
  · simpa using (hA (i + 1)).symm
  · simpa using (hA i).symm
end C5
section C5b
def cz (f : ℕ → V) (k : ZMod 5) : V := f k.val
theorem cpos (h5 : MinOdd G S 5 f) (k : ZMod 5) (s : ℕ) : f (k.val + s) = cz f (k + s) := by
  unfold cz
  rw [cw_mod h5.2.1 (k.val + s), ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
theorem cz_adj (h5 : MinOdd G S 5 f) (k : ZMod 5) : G.Adj (cz f k) (cz f (k + 1)) := by
  have := h5.2.1.2.2.2 k.val
  rw [cpos h5 k 1, Nat.cast_one] at this
  exact this
theorem cz_inj (h5 : MinOdd G S 5 f) : Function.Injective (cz f) := by
  intro k k' hk
  have := zinj h5 0 (a₁ := ⟨k.val, k.val_lt⟩) (a₂ := ⟨k'.val, k'.val_lt⟩) (by simpa [cz] using hk)
  exact ZMod.val_injective _ (by simpa using congrArg Fin.val this)
theorem cz_mem (h5 : MinOdd G S 5 f) (k : ZMod 5) : cz f k ∈ cyc 5 f := f_mem_cyc h5 _
def pos (G : SimpleGraph V) [DecidableRel G.Adj] (f : ℕ → V) (u : V) : Finset (ZMod 5) :=
  univ.filter (fun k => G.Adj u (cz f k))
theorem mem_pos {u : V} {k : ZMod 5} : k ∈ pos G f u ↔ G.Adj u (cz f k) := by simp [pos]
theorem dS_cyc (h5 : MinOdd G S 5 f) (u : V) : dS G (cyc 5 f) u = (pos G f u).card := by
  have e : (cyc 5 f).filter (G.Adj u) = (pos G f u).image (cz f) := by
    ext v
    simp only [mem_filter, pos, mem_image, mem_univ, true_and, cyc, mem_range]
    constructor
    · rintro ⟨⟨i, hi, rfl⟩, ha⟩
      refine ⟨(i : ZMod 5), ?_, ?_⟩ <;> simp only [cz, ZMod.val_natCast, Nat.mod_eq_of_lt hi] <;>
        assumption
    · rintro ⟨k, ha, rfl⟩
      exact ⟨⟨k.val, k.val_lt, rfl⟩, ha⟩
  unfold dS
  rw [e, card_image_of_injective _ (cz_inj h5)]
theorem F1 : ∀ a b : ZMod 5, a ≠ b → b ≠ a + 1 → a ≠ b + 1 → b = a + 2 ∨ a = b + 2 := by decide
theorem F3 : ∀ a a' : ZMod 5, ∃ u ∈ ({a, a + 2} : Finset (ZMod 5)),
    ∃ u' ∈ ({a', a' + 2} : Finset (ZMod 5)), u' = u + 2 ∨ u = u' + 2 := by decide
theorem F4 : ∀ j k : ZMod 5, j ≠ k → j ≠ k + 1 → k ≠ j + 1 → j = k + 2 ∨ j = k + 3 := by decide
variable (hfree : ¬ cycleGraph 7 ⊑ G) (h5 : MinOdd G S 5 f)
  (htf : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, G.Adj a b → G.Adj b c → ¬ G.Adj a c)
include h5 htf in
theorem tri (k : ZMod 5) {u : V} (hu : u ∈ S) (h1 : G.Adj u (cz f k))
    (h2 : G.Adj u (cz f (k + 1))) : False :=
  htf u hu _ (cyc_sub h5 (cz_mem h5 k)) _ (cyc_sub h5 (cz_mem h5 _)) h1 (cz_adj h5 k) h2
include h5 htf in
theorem tri2 (k : ZMod 5) {u v : V} (hu : u ∈ S) (hv : v ∈ S) (huv : G.Adj u v)
    (h1 : G.Adj u (cz f k)) (h2 : G.Adj v (cz f k)) : False :=
  htf u hu v hv _ (cyc_sub h5 (cz_mem h5 k)) huv h2 h1
include hfree h5 in
theorem r2z (k : ZMod 5) {a b : V} (ha : a ∈ Out S f) (hb : b ∈ Out S f)
    (h1 : G.Adj a (cz f k)) (h2 : G.Adj b (cz f (k + 1))) : ¬ G.Adj a b := by
  have := r2 hfree h5 k.val ha hb h1 (by rw [cpos h5 k 1, Nat.cast_one]; exact h2)
  exact this
include hfree h5 in
theorem r3z (k : ZMod 5) {a w b : V} (ha : a ∈ Out S f) (hw : w ∈ Out S f) (hb : b ∈ Out S f)
    (hab : a ≠ b) (h1 : G.Adj a (cz f k)) (h2 : G.Adj b (cz f (k + 2))) (hwa : G.Adj w a)
    (hwb : G.Adj w b) : False :=
  r3 hfree h5 k.val ha hw hb hab h1 (by rw [cpos h5 k 2]; exact_mod_cast h2) hwa hwb
theorem out_S {u : V} (hu : u ∈ Out S f) : u ∈ S := (mem_sdiff.1 hu).1
include hfree h5 htf in
theorem two_pos {x : V} (hx : x ∈ Out S f) {a b : ZMod 5} (hab : a ≠ b)
    (ha : G.Adj x (cz f a)) (hb : G.Adj x (cz f b)) :
    ∃ a0, G.Adj x (cz f a0) ∧ G.Adj x (cz f (a0 + 2)) := by
  rcases eq_or_ne b (a + 1) with e | e
  · exact (tri h5 htf a (out_S hx) ha (e ▸ hb)).elim
  rcases eq_or_ne a (b + 1) with e' | e'
  · exact (tri h5 htf b (out_S hx) hb (e' ▸ ha)).elim
  rcases F1 a b hab e e' with e2 | e2
  · exact ⟨a, ha, e2 ▸ hb⟩
  · exact ⟨b, hb, e2 ▸ ha⟩
include hfree h5 htf in
theorem tfact {x y : V} (hx : x ∈ Out S f) (hy : y ∈ Out S f) {a : ZMod 5}
    (ha : G.Adj x (cz f a)) (ha2 : G.Adj x (cz f (a + 2))) (hxy : G.Adj x y) (c : ZMod 5)
    (hc : G.Adj y (cz f c)) : False := by
  obtain ⟨t, rfl⟩ : ∃ t, c = a + t := ⟨c - a, by ring⟩
  have ht : ∀ t : ZMod 5, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by decide
  rcases ht t with rfl | rfl | rfl | rfl | rfl
  · rw [add_zero] at hc
    exact tri2 h5 htf a (out_S hx) (out_S hy) hxy ha hc
  · exact r2z hfree h5 a hx hy ha hc hxy
  · exact tri2 h5 htf (a + 2) (out_S hx) (out_S hy) hxy ha2 hc
  · rw [show a + 3 = a + 2 + 1 by ring] at hc
    exact r2z hfree h5 (a + 2) hx hy ha2 hc hxy
  · have e : a + 4 + 1 = a := by rw [add_assoc, show (4 : ZMod 5) + 1 = 0 by decide, add_zero]
    exact r2z hfree h5 (a + 4) hy hx hc (by rw [e]; exact ha) hxy.symm
include hfree h5 htf in
theorem nbpos {q u : V} (hq : q ∈ Out S f) (hu : u ∈ Out S f) (hqu : G.Adj q u) {k j : ZMod 5}
    (hk : G.Adj q (cz f k)) (hj : G.Adj u (cz f j)) : j = k + 2 ∨ j = k + 3 := by
  refine F4 j k ?_ ?_ ?_
  · rintro rfl; exact tri2 h5 htf j (out_S hq) (out_S hu) hqu hk hj
  · rintro rfl; exact r2z hfree h5 k hq hu hk hj hqu
  · intro e; exact r2z hfree h5 j hu hq hj (e ▸ hk) hqu.symm
include hfree h5 htf in
theorem c5p (hdeg : ∀ v ∈ S, 6 ≤ dS G S v) (hn : S.card ≤ 25) : False := by
  have hOd : Out S f = S \ cyc 5 f := rfl
  have hCS : (cyc 5 f) ⊆ S := cyc_sub h5
  have hOS : (Out S f) ⊆ S := sdiff_subset
  have hsplit : ∀ u, dS G S u = dS G (cyc 5 f) u + dS G (Out S f) u := fun u => by
    rw [hOd, ← dS_union disjoint_sdiff, union_sdiff_of_subset hCS]
  have hcard : S.card = 5 + (Out S f).card := by
    rw [hOd, card_sdiff_of_subset hCS, cyc_card h5]; have := card_le_card hCS
    rw [cyc_card h5] at this; omega
  have hp2 : ∀ u ∈ (Out S f), (pos G f u).card ≤ 2 := fun u hu => by
    rw [← dS_cyc h5]; exact cyc_out h5 le_rfl (out_S hu) (mem_sdiff.1 hu).2
  set T := (Out S f).filter (fun u => (pos G f u).card = 2)
  set P := (Out S f).filter (fun u => (pos G f u).card = 1)
  set R := (Out S f).filter (fun u => (pos G f u).card = 0)
  have hO : (Out S f).card = P.card + T.card + R.card := by
    have e1 : T.card + ((Out S f).filter fun u => ¬ (pos G f u).card = 2).card = (Out S f).card :=
      card_filter_add_card_filter_not _
    have e2 := card_filter_add_card_filter_not
      (s := (Out S f).filter fun u => ¬ (pos G f u).card = 2) (fun u => (pos G f u).card = 1)
    have e3 : ((Out S f).filter fun u => ¬ (pos G f u).card = 2).filter
        (fun u => ¬ (pos G f u).card = 1) = R := by
      ext u; simp only [mem_filter, R]; constructor
      · rintro ⟨⟨hu, h1⟩, h2⟩; exact ⟨hu, by have := hp2 u hu; omega⟩
      · rintro ⟨hu, h0⟩; exact ⟨⟨hu, by omega⟩, by omega⟩
    have e4 : ((Out S f).filter fun u => ¬ (pos G f u).card = 2).filter
        (fun u => (pos G f u).card = 1) = P := by
      ext u; simp only [mem_filter, P]; constructor
      · rintro ⟨⟨hu, -⟩, h1⟩; exact ⟨hu, h1⟩
      · rintro ⟨hu, h1⟩; exact ⟨⟨hu, by omega⟩, h1⟩
    rw [e3, e4] at e2
    omega
  have hslot : 20 ≤ P.card + 2 * T.card := by
    have e1 : ∑ u ∈ (Out S f), (pos G f u).card = ∑ k : ZMod 5, dS G (Out S f) (cz f k) := by
      simp only [pos, card_filter, dS]
      rw [sum_comm]
      exact sum_congr rfl fun k _ => sum_congr rfl fun u _ => by
        by_cases h : G.Adj u (cz f k)
        · simp [h, h.symm]
        · have h' : ¬ G.Adj (cz f k) u := fun e => h e.symm
          simp [h, h']
    have e2 : ∀ k : ZMod 5, 4 ≤ dS G (Out S f) (cz f k) := fun k => by
      have h6 := hdeg _ (hCS (cz_mem h5 k))
      have h2 := cyc_in h5 k.val_lt
      have := hsplit (cz f k)
      unfold cz at *
      omega
    have e3 : 20 ≤ ∑ k : ZMod 5, dS G (Out S f) (cz f k) := by
      have := sum_le_sum (s := (univ : Finset (ZMod 5))) (fun k _ => e2 k)
      simpa using this
    have e4 : ∑ u ∈ (Out S f), (pos G f u).card = P.card + 2 * T.card := by
      rw [card_eq_sum_ones P, card_eq_sum_ones T, sum_filter, sum_filter, mul_sum,
        ← sum_add_distrib]
      exact sum_congr rfl fun u hu => by
        have := hp2 u hu
        split_ifs <;> omega
    exact le_of_le_of_eq e3 (e1.symm.trans e4)
  have hTR : ∀ x ∈ T, ∀ y ∈ (Out S f), G.Adj x y → y ∈ R := by
    intro x hx y hy hxy
    obtain ⟨hxO, hx2⟩ := mem_filter.1 hx
    obtain ⟨a, b, hab, he⟩ := card_eq_two.1 hx2
    have ha : G.Adj x (cz f a) := (mem_pos.1 (he ▸ mem_insert_self a {b}))
    have hb : G.Adj x (cz f b) :=
      (mem_pos.1 (he ▸ mem_insert_of_mem (mem_singleton_self b)))
    obtain ⟨a0, h1, h2⟩ := two_pos hfree h5 htf hxO hab ha hb
    refine mem_filter.2 ⟨hy, card_eq_zero.2 (eq_empty_of_forall_notMem fun c hc => ?_)⟩
    exact tfact hfree h5 htf hxO hy h1 h2 hxy c (mem_pos.1 hc)
  have hT4 : ∀ x ∈ T, 4 ≤ dS G R x := by
    intro x hx
    obtain ⟨hxO, hx2⟩ := mem_filter.1 hx
    have h6 := hdeg x (hOS hxO)
    have := hsplit x
    rw [dS_cyc h5, hx2] at this
    have hRO : dS G (Out S f) x ≤ dS G R x := by
      unfold dS
      exact card_le_card fun y hy => by
        obtain ⟨hyO, hxy⟩ := mem_filter.1 hy
        exact mem_filter.2 ⟨hTR x hx y hyO hxy, hxy⟩
    omega
  have hR1 : ∀ w ∈ R, dS G T w ≤ 1 := by
    intro w hw
    have hwO := (mem_filter.1 hw).1
    refine card_le_one.2 fun x hx x' hx' => ?_
    by_contra hne
    obtain ⟨hxT, hwx⟩ := mem_filter.1 hx
    obtain ⟨hx'T, hwx'⟩ := mem_filter.1 hx'
    have get : ∀ z ∈ T, ∃ a0, G.Adj z (cz f a0) ∧ G.Adj z (cz f (a0 + 2)) := fun z hz => by
      obtain ⟨hzO, hz2⟩ := mem_filter.1 hz
      obtain ⟨a, b, hab, he⟩ := card_eq_two.1 hz2
      exact two_pos hfree h5 htf hzO hab (mem_pos.1 (he ▸ mem_insert_self a {b}))
        (mem_pos.1 (he ▸ mem_insert_of_mem (mem_singleton_self b)))
    obtain ⟨a, ha1, ha2⟩ := get x hxT
    obtain ⟨a', ha1', ha2'⟩ := get x' hx'T
    obtain ⟨u, hu, u', hu', e⟩ := F3 a a'
    have hxu : G.Adj x (cz f u) := by
      simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption
    have hxu' : G.Adj x' (cz f u') := by
      simp only [mem_insert, mem_singleton] at hu'; rcases hu' with rfl | rfl <;> assumption
    have hxO := (mem_filter.1 hxT).1
    have hx'O := (mem_filter.1 hx'T).1
    rcases e with rfl | rfl
    · exact r3z hfree h5 u hxO hwO hx'O hne hxu hxu' hwx hwx'
    · exact r3z hfree h5 u' hx'O hwO hxO (Ne.symm hne) hxu' hxu hwx' hwx
  have hcount : 4 * T.card ≤ R.card := by
    have e := sum_cross (G := G) T R
    have l1 : 4 * T.card ≤ ∑ x ∈ T, dS G R x := by
      rw [mul_comm, ← smul_eq_mul, ← sum_const]; exact sum_le_sum hT4
    have l2 : ∑ w ∈ R, dS G T w ≤ R.card := by
      rw [card_eq_sum_ones]; exact sum_le_sum hR1
    omega
  have hT0 : T.card = 0 := by omega
  have hR0 : R.card = 0 := by omega
  have hPO : 0 < (Out S f).card := by omega
  obtain ⟨q, hqO⟩ := card_pos.1 hPO
  have one : ∀ u ∈ (Out S f), (pos G f u).card = 1 := fun u hu => by
    have h2 := hp2 u hu
    have hT' : u ∉ T := fun h => by rw [card_eq_zero.1 hT0] at h; simp at h
    have hR' : u ∉ R := fun h => by rw [card_eq_zero.1 hR0] at h; simp at h
    have n2 : (pos G f u).card ≠ 2 := fun e => hT' (mem_filter.2 ⟨hu, e⟩)
    have n0 : (pos G f u).card ≠ 0 := fun e => hR' (mem_filter.2 ⟨hu, e⟩)
    omega
  have five : ∀ u ∈ (Out S f), 5 ≤ dS G (Out S f) u := fun u hu => by
    have h6 := hdeg u (hOS hu)
    have := hsplit u
    rw [dS_cyc h5, one u hu] at this
    omega
  have posof : ∀ u ∈ (Out S f), ∃ k, G.Adj u (cz f k) := fun u hu => by
    obtain ⟨k, hk⟩ := card_eq_one.1 (one u hu)
    exact ⟨k, (mem_pos.1 (hk ▸ mem_singleton_self k))⟩
  obtain ⟨k, hk⟩ := posof q hqO
  have uniq : ∀ j : ZMod 5, ((Out S f).filter (fun u => G.Adj u (cz f j) ∧ G.Adj q u)).card ≤ 1 := by
    intro j
    refine card_le_one.2 fun p hp p' hp' => ?_
    by_contra hne
    simp only [mem_filter] at hp hp'
    obtain ⟨hpO, hpj, hqp⟩ := hp
    obtain ⟨hp'O, hp'j, hqp'⟩ := hp'
    have hnp : ¬ G.Adj p p' := fun e => tri2 h5 htf j (out_S hpO) (out_S hp'O) e hpj hp'j
    have : 1 < dS G (Out S f) p := by have := five p hpO; omega
    obtain ⟨q2, hq2, hq2ne⟩ := exists_mem_ne this q
    obtain ⟨hq2O, hpq2⟩ := mem_filter.1 hq2
    obtain ⟨j2, hj2⟩ := posof q2 hq2O
    rcases nbpos hfree h5 htf hpO hq2O hpq2 hpj hj2 with e | e
    · subst e
      exact lemL2 hfree h5 j.val hpO hp'O hqO hq2O hne (Ne.symm hq2ne) hnp hp'j hqp hqp'
        hpq2 (by rw [cpos h5 j 2]; exact_mod_cast hj2)
    · subst e
      exact lemL3 hfree h5 j.val hpO hp'O hqO hq2O hne (Ne.symm hq2ne) hnp hp'j hqp hqp'
        hpq2 (by rw [cpos h5 j 3]; exact_mod_cast hj2)
  have hsub : (Out S f).filter (G.Adj q) ⊆ (Out S f).filter (fun u => G.Adj u (cz f (k + 2)) ∧ G.Adj q u) ∪
      (Out S f).filter (fun u => G.Adj u (cz f (k + 3)) ∧ G.Adj q u) := by
    intro u hu
    obtain ⟨huO, hqu⟩ := mem_filter.1 hu
    obtain ⟨j, hj⟩ := posof u huO
    rcases nbpos hfree h5 htf hqO huO hqu hk hj with rfl | rfl
    · exact mem_union_left _ (mem_filter.2 ⟨huO, hj, hqu⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨huO, hj, hqu⟩)
  have := (card_le_card hsub).trans (card_union_le _ _)
  have h5' := five q hqO
  have u1 := uniq (k + 2)
  have u2 := uniq (k + 3)
  unfold dS at h5'
  omega
end C5b
theorem d6_tf (hfree : ¬ cycleGraph 7 ⊑ G) (hdeg : ∀ v ∈ S, 6 ≤ dS G S v) (hn : S.card ≤ 25)
    (htf : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, G.Adj a b → G.Adj b c → ¬ G.Adj a c) : Bip G S := by
  by_contra hno
  obtain ⟨m, f, h⟩ := odd_min hno
  have h3 := min_three h
  have hcw := h.2.1
  obtain ⟨-, hp, hS, hA⟩ := hcw
  rcases h.1 with ⟨k, hk⟩
  have hk' : k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k := by omega
  rcases hk' with rfl | rfl | rfl | hk4
  ·
    simp only [show 2 * 1 + 1 = 3 from rfl] at hk
    subst hk
    have e : f 3 = f 0 := by simpa using hp 0
    exact htf _ (hS 0) _ (hS 1) _ (hS 2) (hA 0) (hA 1) (by rw [← e]; exact (hA 2).symm)
  ·
    simp only [show 2 * 2 + 1 = 5 from rfl] at hk
    subst hk
    exact c5p hfree h htf hdeg hn
  ·
    simp only [show 2 * 3 + 1 = 7 from rfl] at hk
    subst hk
    have hnd : [f 0, f 1, f 2, f 3, f 4, f 5, f 6].Nodup := by
      have := (List.nodup_range (n := 7)).map_on (f := f) (fun i hi j hj e => by
        rw [List.mem_range] at hi hj
        by_contra hne
        rcases lt_or_gt_of_ne hne with a | a
        · exact min_inj h a hj e
        · exact min_inj h a hi e.symm)
      simpa [List.range_succ] using this
    have e : f 7 = f 0 := by simpa using hp 0
    exact c7 hfree hnd (hA 0) (hA 1) (hA 2) (hA 3) (hA 4) (hA 5) (by rw [← e]; exact hA 6)
  ·
    have := aes h (by omega) hdeg
    omega
end D6H
end Erdos556N7
end
section
namespace Erdos556N7
namespace D6HTri
open SimpleGraph
section Balls
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
def IsCliqueOn (G : SimpleGraph V) (S K : Finset V) : Prop :=
  K ⊆ S ∧ ∀ u ∈ K, ∀ v ∈ K, u ≠ v → G.Adj u v
def ball (G : SimpleGraph V) [DecidableRel G.Adj] (S H : Finset V) (u : V) : Finset V :=
  insert u ((S \ H).filter (G.Adj u))
omit [Fintype V] in
theorem ball_sub {S H : Finset V} {u : V} (hu : u ∈ S \ H) : ball G S H u ⊆ S \ H := by
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact hu
  · exact (Finset.mem_filter.mp hx).1
theorem dS_split {S H : Finset V} (hHS : H ⊆ S) (u : V) :
    dS G S u = dS G H u + dS G (S \ H) u := by
  calc dS G S u = dS G (H ∪ (S \ H)) u := by rw [Finset.union_sdiff_of_subset hHS]
    _ = dS G H u + dS G (S \ H) u := dS_union Finset.disjoint_sdiff u
theorem ball_card {S H : Finset V} (hHS : H ⊆ S) {u : V} (hdeg : 6 ≤ dS G S u) :
    7 ≤ (ball G S H u).card + dS G H u := by
  have hd := dS_split (G := G) hHS u
  have hnu : u ∉ (S \ H).filter (G.Adj u) := fun h =>
    G.loopless.irrefl u (Finset.mem_filter.mp h).2
  have hbc : (ball G S H u).card = dS G (S \ H) u + 1 := by
    unfold ball dS
    rw [Finset.card_insert_of_notMem hnu, add_comm]
  omega
omit [Fintype V] in
theorem disjoint_ball {S H : Finset V} {u v : V} (hne : u ≠ v) (h1 : ¬ G.Adj u v)
    (h2 : ∀ x ∈ S \ H, ¬ (G.Adj u x ∧ G.Adj x v)) :
    Disjoint (ball G S H u) (ball G S H v) := by
  rw [Finset.disjoint_left]
  intro z hzu hzv
  rcases Finset.mem_insert.mp hzu with rfl | hzu <;> rcases Finset.mem_insert.mp hzv with hzv | hzv
  · exact hne hzv
  · exact h1 (Finset.mem_filter.mp hzv).2.symm
  · exact h1 (hzv ▸ (Finset.mem_filter.mp hzu).2)
  · obtain ⟨hzO, huz⟩ := Finset.mem_filter.mp hzu
    obtain ⟨-, hvz⟩ := Finset.mem_filter.mp hzv
    exact h2 z hzO ⟨huz, hvz.symm⟩
omit [Fintype V] in
theorem card_balls {S H I : Finset V} (hHS : H ⊆ S) (u : V → V)
    (hu : ∀ i ∈ I, u i ∈ S \ H)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (ball G S H (u i)) (ball G S H (u j))) :
    H.card + ∑ i ∈ I, (ball G S H (u i)).card ≤ S.card := by
  set B := I.biUnion (fun i => ball G S H (u i))
  have hBsub : B ⊆ S \ H := Finset.biUnion_subset.mpr (fun i hi => ball_sub (hu i hi))
  have hHB : Disjoint H B := Finset.disjoint_sdiff.mono_right hBsub
  have hsub : H ∪ B ⊆ S := Finset.union_subset hHS (hBsub.trans Finset.sdiff_subset)
  have hBcard : B.card = ∑ i ∈ I, (ball G S H (u i)).card :=
    Finset.card_biUnion (fun i hi j hj hne => hdisj i hi j hj hne)
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hHB, hBcard] at h1
  exact h1
omit [Fintype V] in
theorem card_balls_extra {S H I : Finset V} (hHS : H ⊆ S) (u0 : V) (hu0 : u0 ∈ S \ H) (u : V → V)
    (hu : ∀ i ∈ I, u i ∈ S \ H)
    (hdisj0 : ∀ i ∈ I, Disjoint (ball G S H u0) (ball G S H (u i)))
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (ball G S H (u i)) (ball G S H (u j))) :
    H.card + (ball G S H u0).card + ∑ i ∈ I, (ball G S H (u i)).card ≤ S.card := by
  set B := I.biUnion (fun i => ball G S H (u i))
  have hBsub : B ⊆ S \ H := Finset.biUnion_subset.mpr (fun i hi => ball_sub (hu i hi))
  have h0sub : ball G S H u0 ⊆ S \ H := ball_sub hu0
  have h0B : Disjoint (ball G S H u0) B := Finset.disjoint_left.mpr (fun z hz hB => by
    obtain ⟨i, hi, hzi⟩ := Finset.mem_biUnion.mp hB
    exact Finset.disjoint_left.mp (hdisj0 i hi) hz hzi)
  have hHB : Disjoint H (ball G S H u0 ∪ B) :=
    Finset.disjoint_sdiff.mono_right (Finset.union_subset h0sub hBsub)
  have hsub : H ∪ (ball G S H u0 ∪ B) ⊆ S :=
    Finset.union_subset hHS ((Finset.union_subset h0sub hBsub).trans Finset.sdiff_subset)
  have hBcard : B.card = ∑ i ∈ I, (ball G S H (u i)).card :=
    Finset.card_biUnion (fun i hi j hj hne => hdisj i hi j hj hne)
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hHB, Finset.card_union_of_disjoint h0B, hBcard] at h1
  omega
def Path3H (G : SimpleGraph V) (H : Finset V) (a b : V) : Prop :=
  ∃ x1 x2, x1 ∈ H ∧ x2 ∈ H ∧ [a, x1, x2, b].Nodup ∧ G.Adj a x1 ∧ G.Adj x1 x2 ∧ G.Adj x2 b
def Path4H (G : SimpleGraph V) (H : Finset V) (a b : V) : Prop :=
  ∃ x1 x2 x3, x1 ∈ H ∧ x2 ∈ H ∧ x3 ∈ H ∧ [a, x1, x2, x3, b].Nodup ∧
    G.Adj a x1 ∧ G.Adj x1 x2 ∧ G.Adj x2 x3 ∧ G.Adj x3 b
def Path5H (G : SimpleGraph V) (H : Finset V) (a b : V) : Prop :=
  ∃ x1 x2 x3 x4, x1 ∈ H ∧ x2 ∈ H ∧ x3 ∈ H ∧ x4 ∈ H ∧ [a, x1, x2, x3, x4, b].Nodup ∧
    G.Adj a x1 ∧ G.Adj x1 x2 ∧ G.Adj x2 x3 ∧ G.Adj x3 x4 ∧ G.Adj x4 b
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem no_attach2_of_path5 (hfree : ¬ cycleGraph 7 ⊑ G) {H : Finset V} {w p q : V}
    (hw : w ∉ H) (hp : p ∈ H) (hq : q ∈ H) (hwp : G.Adj w p) (hwq : G.Adj w q)
    (h5 : Path5H G H p q) : False := by
  obtain ⟨x1, x2, x3, x4, h1, h2, h3, h4, hnd, e1, e2, e3, e4, e5⟩ := h5
  have hnd' : [w, p, x1, x2, x3, x4, q].Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_, hnd⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨fun e => hw (e ▸ hp), fun e => hw (e ▸ h1), fun e => hw (e ▸ h2),
      fun e => hw (e ▸ h3), fun e => hw (e ▸ h4), fun e => hw (e ▸ hq)⟩
  exact c7 hfree hnd' hwp e1 e2 e3 e4 e5 hwq.symm
omit [Fintype V] in
theorem disjoint_ball_of_path34 (hfree : ¬ cycleGraph 7 ⊑ G) {S H : Finset V} {u v p q : V}
    (hu : u ∈ S \ H) (hv : v ∈ S \ H) (hne : u ≠ v)
    (hp : p ∈ H) (hq : q ∈ H) (hup : G.Adj u p) (hvq : G.Adj v q)
    (h3 : Path3H G H p q) (h4 : Path4H G H p q) :
    Disjoint (ball G S H u) (ball G S H v) := by
  have huH : u ∉ H := (Finset.mem_sdiff.mp hu).2
  have hvH : v ∉ H := (Finset.mem_sdiff.mp hv).2
  refine disjoint_ball hne ?_ ?_
  · intro huv
    obtain ⟨x1, x2, x3, h1, h2, h3', hnd, e1, e2, e3, e4⟩ := h4
    have hnd1 : [u, p, x1, x2, x3, q].Nodup := by
      rw [List.nodup_cons]
      refine ⟨?_, hnd⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun e => huH (e ▸ hp), fun e => huH (e ▸ h1), fun e => huH (e ▸ h2),
        fun e => huH (e ▸ h3'), fun e => huH (e ▸ hq)⟩
    have hnd2 : [v, u, p, x1, x2, x3, q].Nodup := by
      rw [List.nodup_cons]
      refine ⟨?_, hnd1⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨hne.symm, fun e => hvH (e ▸ hp), fun e => hvH (e ▸ h1), fun e => hvH (e ▸ h2),
        fun e => hvH (e ▸ h3'), fun e => hvH (e ▸ hq)⟩
    exact c7 hfree hnd2 huv.symm hup e1 e2 e3 e4 hvq.symm
  · intro x hx ⟨hux, hxv⟩
    have hxH : x ∉ H := (Finset.mem_sdiff.mp hx).2
    have huxne : u ≠ x := G.ne_of_adj hux
    have hxvne : x ≠ v := G.ne_of_adj hxv
    obtain ⟨x1, x2, h1, h2, hnd, e1, e2, e3⟩ := h3
    have hnd1 : [u, p, x1, x2, q].Nodup := by
      rw [List.nodup_cons]
      refine ⟨?_, hnd⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun e => huH (e ▸ hp), fun e => huH (e ▸ h1), fun e => huH (e ▸ h2),
        fun e => huH (e ▸ hq)⟩
    have hnd2 : [x, u, p, x1, x2, q].Nodup := by
      rw [List.nodup_cons]
      refine ⟨?_, hnd1⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨huxne.symm, fun e => hxH (e ▸ hp), fun e => hxH (e ▸ h1), fun e => hxH (e ▸ h2),
        fun e => hxH (e ▸ hq)⟩
    have hnd3 : [v, x, u, p, x1, x2, q].Nodup := by
      rw [List.nodup_cons]
      refine ⟨?_, hnd2⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨hxvne.symm, hne.symm, fun e => hvH (e ▸ hp), fun e => hvH (e ▸ h1),
        fun e => hvH (e ▸ h2), fun e => hvH (e ▸ hq)⟩
    exact c7 hfree hnd3 hxv.symm hux.symm hup e1 e2 e3 hvq.symm
omit [Fintype V] [DecidableRel G.Adj] in
private theorem clique_path3 {S K : Finset V} (hK : IsCliqueOn G S K) (h5 : 5 ≤ K.card)
    {p q : V} (hp : p ∈ K) (hq : q ∈ K) (hne : p ≠ q) : Path3H G K p q := by
  have hc : 3 ≤ ((K.erase p).erase q).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hq⟩),
      Finset.card_erase_of_mem hp]
    omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < ((K.erase p).erase q).card by omega)
  have haq := Finset.ne_of_mem_erase ha
  have hap := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ha)
  have haK := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha)
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (show 0 < (((K.erase p).erase q).erase a).card by
    rw [Finset.card_erase_of_mem ha]; omega)
  have hba := Finset.ne_of_mem_erase hb
  have hbq := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hb)
  have hbp := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb))
  have hbK := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb))
  refine ⟨a, b, haK, hbK, ?_, hK.2 p hp a haK hap.symm, hK.2 a haK b hbK hba.symm,
    hK.2 b hbK q hq hbq⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
  exact ⟨⟨hap.symm, hbp.symm, hne⟩, ⟨hba.symm, haq⟩, hbq, not_false⟩
omit [Fintype V] [DecidableRel G.Adj] in
private theorem clique_path4 {S K : Finset V} (hK : IsCliqueOn G S K) (h5 : 5 ≤ K.card)
    {p q : V} (hp : p ∈ K) (hq : q ∈ K) (hne : p ≠ q) : Path4H G K p q := by
  have hc : 3 ≤ ((K.erase p).erase q).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hq⟩),
      Finset.card_erase_of_mem hp]
    omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < ((K.erase p).erase q).card by omega)
  have haq := Finset.ne_of_mem_erase ha
  have hap := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ha)
  have haK := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha)
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (show 0 < (((K.erase p).erase q).erase a).card by
    rw [Finset.card_erase_of_mem ha]; omega)
  have hba := Finset.ne_of_mem_erase hb
  have hbq := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hb)
  have hbp := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb))
  have hbK := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb))
  obtain ⟨c, hc'⟩ := Finset.card_pos.mp (show 0 < ((((K.erase p).erase q).erase a).erase b).card by
    rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]; omega)
  have hcb := Finset.ne_of_mem_erase hc'
  have hca := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc')
  have hcq := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc'))
  have hcp := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc')))
  have hcK := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc')))
  refine ⟨a, b, c, haK, hbK, hcK, ?_, hK.2 p hp a haK hap.symm, hK.2 a haK b hbK hba.symm,
    hK.2 b hbK c hcK hcb.symm, hK.2 c hcK q hq hcq⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
  exact ⟨⟨hap.symm, hbp.symm, hcp.symm, hne⟩, ⟨hba.symm, hca.symm, haq⟩, ⟨hcb.symm, hbq⟩, hcq, not_false⟩
omit [Fintype V] [DecidableRel G.Adj] in
private theorem clique_path5 {S K : Finset V} (hK : IsCliqueOn G S K) (h6 : 6 ≤ K.card)
    {p q : V} (hp : p ∈ K) (hq : q ∈ K) (hne : p ≠ q) : Path5H G K p q := by
  have hc : 4 ≤ ((K.erase p).erase q).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hq⟩),
      Finset.card_erase_of_mem hp]
    omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < ((K.erase p).erase q).card by omega)
  have haq := Finset.ne_of_mem_erase ha
  have hap := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ha)
  have haK := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha)
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (show 0 < (((K.erase p).erase q).erase a).card by
    rw [Finset.card_erase_of_mem ha]; omega)
  have hba := Finset.ne_of_mem_erase hb
  have hbq := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hb)
  have hbp := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb))
  have hbK := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb))
  obtain ⟨c, hc'⟩ := Finset.card_pos.mp (show 0 < ((((K.erase p).erase q).erase a).erase b).card by
    rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]; omega)
  have hcb := Finset.ne_of_mem_erase hc'
  have hca := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc')
  have hcq := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc'))
  have hcp := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc')))
  have hcK := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc')))
  obtain ⟨d, hd⟩ := Finset.card_pos.mp (show 0 < (((((K.erase p).erase q).erase a).erase b).erase c).card by
    rw [Finset.card_erase_of_mem hc', Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]; omega)
  have hdc := Finset.ne_of_mem_erase hd
  have hdb := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hd)
  have hda := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hd))
  have hdq := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hd)))
  have hdp := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hd))))
  have hdK := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hd))))
  refine ⟨a, b, c, d, haK, hbK, hcK, hdK, ?_, hK.2 p hp a haK hap.symm, hK.2 a haK b hbK hba.symm,
    hK.2 b hbK c hcK hcb.symm, hK.2 c hcK d hdK hdc.symm, hK.2 d hdK q hq hdq⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
  exact ⟨⟨hap.symm, hbp.symm, hcp.symm, hdp.symm, hne⟩,
    ⟨hba.symm, hca.symm, hda.symm, haq⟩, ⟨hcb.symm, hdb.symm, hbq⟩, ⟨hdc.symm, hcq⟩, hdq, not_false⟩
theorem no_K6 {S : Finset V} (hfree : ¬ cycleGraph 7 ⊑ G) (hdeg : ∀ v ∈ S, 6 ≤ dS G S v)
    (hn : S.card ≤ 25) {K : Finset V} (hK : IsCliqueOn G S K) (hK6 : K.card = 6) : False := by
  have huniq : ∀ w ∈ S \ K, ∀ p ∈ K, ∀ q ∈ K, G.Adj w p → G.Adj w q → p = q := by
    intro w hw p hp q hq hwp hwq
    by_contra hne
    exact no_attach2_of_path5 hfree (Finset.mem_sdiff.mp hw).2 hp hq hwp hwq
      (clique_path5 hK (by omega) hp hq hne)
  have hd1 : ∀ w ∈ S \ K, dS G K w ≤ 1 := fun w hw =>
    Finset.card_le_one.mpr (fun p hp q hq =>
      huniq w hw p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1
        (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2)
  have hex : ∀ k ∈ K, ∃ u ∈ S \ K, G.Adj k u := by
    intro k hk
    have hd := dS_split (G := G) hK.1 k
    have hdk : dS G K k ≤ 5 := by
      have hsub : K.filter (G.Adj k) ⊆ K.erase k := fun y hy =>
        Finset.mem_erase.mpr ⟨(G.ne_of_adj (Finset.mem_filter.mp hy).2).symm, (Finset.mem_filter.mp hy).1⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hk, hK6] at this
      exact this
    have := hdeg k (hK.1 hk)
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < dS G (S \ K) k by omega)
    exact ⟨u, (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2⟩
  classical
  let u : V → V := fun k => if hk : k ∈ K then (hex k hk).choose else k
  have hu_mem : ∀ k ∈ K, u k ∈ S \ K := fun k hk => by simp only [u, dif_pos hk]; exact (hex k hk).choose_spec.1
  have hu_adj : ∀ k ∈ K, G.Adj k (u k) := fun k hk => by simp only [u, dif_pos hk]; exact (hex k hk).choose_spec.2
  have hdisj : ∀ k ∈ K, ∀ k' ∈ K, k ≠ k' → Disjoint (ball G S K (u k)) (ball G S K (u k')) := by
    intro k hk k' hk' hne
    have hune : u k ≠ u k' := fun e => hne (huniq (u k) (hu_mem k hk) k hk k' hk'
      (hu_adj k hk).symm (e ▸ (hu_adj k' hk').symm))
    exact disjoint_ball_of_path34 hfree (hu_mem k hk) (hu_mem k' hk') hune hk hk'
      (hu_adj k hk).symm (hu_adj k' hk').symm
      (clique_path3 hK (by omega) hk hk' hne) (clique_path4 hK (by omega) hk hk' hne)
  have hbc : ∀ k ∈ K, 6 ≤ (ball G S K (u k)).card := by
    intro k hk
    have h1 := ball_card hK.1 (hdeg (u k) (Finset.sdiff_subset (hu_mem k hk)))
    have h2 := hd1 (u k) (hu_mem k hk)
    omega
  have htot := card_balls hK.1 u hu_mem hdisj
  have hsum : 6 * K.card ≤ ∑ k ∈ K, (ball G S K (u k)).card := by
    calc 6 * K.card = ∑ _k ∈ K, 6 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ k ∈ K, (ball G S K (u k)).card := Finset.sum_le_sum hbc
  omega
omit [Fintype V] in
private theorem k5_claim1 {S K : Finset V} (hfree : ¬ cycleGraph 7 ⊑ G) (hK : IsCliqueOn G S K)
    (hK5 : K.card = 5) {w1 w2 : V} (hw1 : w1 ∈ S \ K) (hw2 : w2 ∈ S \ K) (hne : w1 ≠ w2)
    (h1 : 2 ≤ dS G K w1) (h2 : 2 ≤ dS G K w2)
    (hu : 3 ≤ (K.filter (G.Adj w1) ∪ K.filter (G.Adj w2)).card) : False := by
  set S1 := K.filter (G.Adj w1)
  set S2 := K.filter (G.Adj w2)
  have hS1c : 2 ≤ S1.card := h1
  have hS2c : 2 ≤ S2.card := h2
  have hw1K : w1 ∉ K := (Finset.mem_sdiff.mp hw1).2
  have hw2K : w2 ∉ K := (Finset.mem_sdiff.mp hw2).2
  have mS1 : ∀ z ∈ S1, z ∈ K ∧ G.Adj w1 z := fun z hz => Finset.mem_filter.mp hz
  have mS2 : ∀ z ∈ S2, z ∈ K ∧ G.Adj w2 z := fun z hz => Finset.mem_filter.mp hz
  by_cases hd : Disjoint S1 S2
  · obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < S1.card by omega)
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (show 0 < (S1.erase a).card by
      rw [Finset.card_erase_of_mem ha]; omega)
    have hba := Finset.ne_of_mem_erase hb
    have hb1 := Finset.mem_of_mem_erase hb
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (show 0 < S2.card by omega)
    obtain ⟨d, hd'⟩ := Finset.card_pos.mp (show 0 < (S2.erase c).card by
      rw [Finset.card_erase_of_mem hc]; omega)
    have hdc := Finset.ne_of_mem_erase hd'
    have hd2 := Finset.mem_of_mem_erase hd'
    have hac : a ≠ c := fun e => Finset.disjoint_left.mp hd ha (e ▸ hc)
    have had : a ≠ d := fun e => Finset.disjoint_left.mp hd ha (e ▸ hd2)
    have hbc : b ≠ c := fun e => Finset.disjoint_left.mp hd hb1 (e ▸ hc)
    have hbd : b ≠ d := fun e => Finset.disjoint_left.mp hd hb1 (e ▸ hd2)
    have h4sub : ({a, b, c, d} : Finset V) ⊆ K := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact (mS1 _ ha).1
      · exact (mS1 _ hb1).1
      · exact (mS2 _ hc).1
      · exact (mS2 _ hd2).1
    have h4c : ({a, b, c, d} : Finset V).card ≤ 4 := Finset.card_le_four
    obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < (K \ {a, b, c, d}).card by
      rw [Finset.card_sdiff_of_subset h4sub]; omega)
    obtain ⟨heK, he4⟩ := Finset.mem_sdiff.mp he
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he4
    obtain ⟨hea, heb, hec, hed⟩ := he4
    have hnd : [w1, a, e, c, w2, d, b].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
      exact ⟨⟨fun h => hw1K (h ▸ (mS1 _ ha).1), fun h => hw1K (h ▸ heK),
          fun h => hw1K (h ▸ (mS2 _ hc).1), hne, fun h => hw1K (h ▸ (mS2 _ hd2).1),
          fun h => hw1K (h ▸ (mS1 _ hb1).1)⟩,
        ⟨Ne.symm hea, hac, fun h => hw2K (h ▸ (mS1 _ ha).1), had, hba.symm⟩,
        ⟨hec, fun h => hw2K (h ▸ heK), hed, heb⟩,
        ⟨fun h => hw2K (h ▸ (mS2 _ hc).1), hdc.symm, hbc.symm⟩,
        ⟨fun h => hw2K (h ▸ (mS2 _ hd2).1), fun h => hw2K (h ▸ (mS1 _ hb1).1)⟩,
        hbd.symm, not_false⟩
    exact c7 hfree hnd (mS1 _ ha).2 (hK.2 a (mS1 _ ha).1 e heK (Ne.symm hea))
      (hK.2 e heK c (mS2 _ hc).1 hec) (mS2 _ hc).2.symm (mS2 _ hd2).2
      (hK.2 d (mS2 _ hd2).1 b (mS1 _ hb1).1 hbd.symm) (mS1 _ hb1).2.symm
  · have close : ∀ u v : V, u ∈ S \ K → v ∈ S \ K → u ≠ v →
        ∀ a ∈ K, ∀ b ∈ K, ∀ d ∈ K, a ≠ b → a ≠ d → b ≠ d →
        G.Adj u a → G.Adj u b → G.Adj v a → G.Adj v d → False := by
      intro u v huK hvK huv a haK b hbK d hdK hab had hbd hua hub hva hvd
      have hu' : u ∉ K := (Finset.mem_sdiff.mp huK).2
      have hv' : v ∉ K := (Finset.mem_sdiff.mp hvK).2
      have h3sub : ({a, b, d} : Finset V) ⊆ K := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      have h3c : ({a, b, d} : Finset V).card = 3 := Finset.card_eq_three.mpr ⟨a, b, d, hab, had, hbd, rfl⟩
      have hrem : (K \ {a, b, d}).card = 2 := by rw [Finset.card_sdiff_of_subset h3sub, hK5, h3c]
      obtain ⟨x, y, hxy, hxyeq⟩ := Finset.card_eq_two.mp hrem
      have hx : x ∈ K \ {a, b, d} := by rw [hxyeq]; simp
      have hy : y ∈ K \ {a, b, d} := by rw [hxyeq]; simp
      obtain ⟨hxK, hx3⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨hyK, hy3⟩ := Finset.mem_sdiff.mp hy
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx3 hy3
      have hnd : [u, b, x, y, d, v, a].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
        exact ⟨⟨fun h => hu' (h ▸ hbK), fun h => hu' (h ▸ hxK), fun h => hu' (h ▸ hyK),
            fun h => hu' (h ▸ hdK), huv, fun h => hu' (h ▸ haK)⟩,
          ⟨Ne.symm hx3.2.1, Ne.symm hy3.2.1, hbd, fun h => hv' (h ▸ hbK), hab.symm⟩,
          ⟨hxy, hx3.2.2, fun h => hv' (h ▸ hxK), hx3.1⟩,
          ⟨hy3.2.2, fun h => hv' (h ▸ hyK), hy3.1⟩,
          ⟨fun h => hv' (h ▸ hdK), had.symm⟩, fun h => hv' (h ▸ haK), not_false⟩
      exact c7 hfree hnd hub (hK.2 b hbK x hxK (Ne.symm hx3.2.1)) (hK.2 x hxK y hyK hxy)
        (hK.2 y hyK d hdK hy3.2.2) hvd.symm hva hua.symm
    rw [Finset.not_disjoint_iff] at hd
    obtain ⟨a, ha1, ha2⟩ := hd
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (show 0 < (S1.erase a).card by
      rw [Finset.card_erase_of_mem ha1]; omega)
    have hba := Finset.ne_of_mem_erase hb
    have hb1 := Finset.mem_of_mem_erase hb
    have hrem_pos : 0 < ((S1 ∪ S2) \ {a, b}).card := by
      have hsub : ({a, b} : Finset V) ⊆ S1 ∪ S2 := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_union_left _ ha1
        · exact Finset.mem_union_left _ hb1
      have h2c : ({a, b} : Finset V).card = 2 := Finset.card_pair hba.symm
      rw [Finset.card_sdiff_of_subset hsub, h2c]; omega
    obtain ⟨d, hd'⟩ := Finset.card_pos.mp hrem_pos
    obtain ⟨hdU, hdab⟩ := Finset.mem_sdiff.mp hd'
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hdab
    rcases Finset.mem_union.mp hdU with hd1 | hd2
    · obtain ⟨c, hc⟩ := Finset.card_pos.mp (show 0 < (S2.erase a).card by
        rw [Finset.card_erase_of_mem ha2]; omega)
      have hca := Finset.ne_of_mem_erase hc
      have hc2 := Finset.mem_of_mem_erase hc
      by_cases hcd : c = d
      · exact close w2 w1 hw2 hw1 hne.symm a (mS1 _ ha1).1 c (mS2 _ hc2).1 b (mS1 _ hb1).1
          hca.symm hba.symm (hcd ▸ hdab.2) (mS2 _ ha2).2 (mS2 _ hc2).2 (mS1 _ ha1).2 (mS1 _ hb1).2
      · exact close w2 w1 hw2 hw1 hne.symm a (mS1 _ ha1).1 c (mS2 _ hc2).1 d (mS1 _ hd1).1
          hca.symm (Ne.symm hdab.1) hcd (mS2 _ ha2).2 (mS2 _ hc2).2 (mS1 _ ha1).2 (mS1 _ hd1).2
    · exact close w1 w2 hw1 hw2 hne a (mS1 _ ha1).1 b (mS1 _ hb1).1 d (mS2 _ hd2).1
        hba.symm (Ne.symm hdab.1) (Ne.symm hdab.2) (mS1 _ ha1).2 (mS1 _ hb1).2 (mS2 _ ha2).2 (mS2 _ hd2).2
theorem no_K5 {S : Finset V} (hfree : ¬ cycleGraph 7 ⊑ G) (hdeg : ∀ v ∈ S, 6 ≤ dS G S v)
    (hn : S.card ≤ 25) {K : Finset V} (hK : IsCliqueOn G S K) (hK5 : K.card = 5) : False := by
  have hdeg_out : ∀ k ∈ K, 2 ≤ dS G (S \ K) k := by
    intro k hk
    have hd := dS_split (G := G) hK.1 k
    have hdk : dS G K k ≤ 4 := by
      have hsub : K.filter (G.Adj k) ⊆ K.erase k := fun y hy =>
        Finset.mem_erase.mpr ⟨(G.ne_of_adj (Finset.mem_filter.mp hy).2).symm, (Finset.mem_filter.mp hy).1⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hk, hK5] at this
      exact this
    have := hdeg k (hK.1 hk)
    omega
  set M := (S \ K).filter (fun w => 2 ≤ dS G K w)
  have hM_mem : ∀ w ∈ M, w ∈ S \ K ∧ 2 ≤ dS G K w := fun w hw => Finset.mem_filter.mp hw
  by_cases hM1 : M.card ≤ 1
  ·
    have hex : ∀ k ∈ K, ∃ u ∈ S \ K, G.Adj k u ∧ dS G K u ≤ 1 := by
      intro k hk
      have h2 := hdeg_out k hk
      have hsub : ((S \ K).filter (G.Adj k)) ⊆ (((S \ K).filter (G.Adj k)) \ M) ∪ M :=
        fun y hy => by by_cases hm : y ∈ M <;> simp [hy, hm]
      have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      unfold dS at h2
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < (((S \ K).filter (G.Adj k)) \ M).card by omega)
      obtain ⟨huF, huM⟩ := Finset.mem_sdiff.mp hu
      obtain ⟨huO, hku⟩ := Finset.mem_filter.mp huF
      have hd1 : dS G K u ≤ 1 := by
        by_contra h
        exact huM (Finset.mem_filter.mpr ⟨huO, by omega⟩)
      exact ⟨u, huO, hku, hd1⟩
    classical
    let u : V → V := fun k => if hk : k ∈ K then (hex k hk).choose else k
    have hu_mem : ∀ k ∈ K, u k ∈ S \ K := fun k hk => by simp only [u, dif_pos hk]; exact (hex k hk).choose_spec.1
    have hu_adj : ∀ k ∈ K, G.Adj k (u k) := fun k hk => by simp only [u, dif_pos hk]; exact (hex k hk).choose_spec.2.1
    have hu_d1 : ∀ k ∈ K, dS G K (u k) ≤ 1 := fun k hk => by simp only [u, dif_pos hk]; exact (hex k hk).choose_spec.2.2
    have hdisj : ∀ k ∈ K, ∀ k' ∈ K, k ≠ k' → Disjoint (ball G S K (u k)) (ball G S K (u k')) := by
      intro k hk k' hk' hne
      have hune : u k ≠ u k' := by
        intro e
        have hle1 := hu_d1 k hk
        have h1 : k ∈ K.filter (G.Adj (u k)) := Finset.mem_filter.mpr ⟨hk, (hu_adj k hk).symm⟩
        have h2 : k' ∈ K.filter (G.Adj (u k)) := Finset.mem_filter.mpr ⟨hk', e ▸ (hu_adj k' hk').symm⟩
        exact hne (Finset.card_le_one.mp hle1 k h1 k' h2)
      exact disjoint_ball_of_path34 hfree (hu_mem k hk) (hu_mem k' hk') hune hk hk'
        (hu_adj k hk).symm (hu_adj k' hk').symm
        (clique_path3 hK (by omega) hk hk' hne) (clique_path4 hK (by omega) hk hk' hne)
    have hbc : ∀ k ∈ K, 6 ≤ (ball G S K (u k)).card := by
      intro k hk
      have h1 := ball_card hK.1 (hdeg (u k) (Finset.sdiff_subset (hu_mem k hk)))
      have h2 := hu_d1 k hk
      omega
    have htot := card_balls hK.1 u hu_mem hdisj
    have hsum : 6 * K.card ≤ ∑ k ∈ K, (ball G S K (u k)).card := by
      calc 6 * K.card = ∑ _k ∈ K, 6 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ k ∈ K, (ball G S K (u k)).card := Finset.sum_le_sum hbc
    omega
  ·
    obtain ⟨w1, hw1M⟩ := Finset.card_pos.mp (show 0 < M.card by omega)
    obtain ⟨w2, hw2'⟩ := Finset.card_pos.mp (show 0 < (M.erase w1).card by
      rw [Finset.card_erase_of_mem hw1M]; omega)
    have h21 := Finset.ne_of_mem_erase hw2'
    have hw2M := Finset.mem_of_mem_erase hw2'
    obtain ⟨hw1O, hw1d⟩ := hM_mem w1 hw1M
    obtain ⟨hw2O, hw2d⟩ := hM_mem w2 hw2M
    set A := K.filter (G.Adj w1) with hAdef
    have hAsub : A ⊆ K := Finset.filter_subset _ _
    have hA_ge2 : 2 ≤ A.card := hw1d
    have hAu2 : (A ∪ K.filter (G.Adj w2)).card ≤ 2 := by
      by_contra h
      exact k5_claim1 hfree hK hK5 hw1O hw2O h21.symm hw1d hw2d (by rw [← hAdef]; omega)
    have hA2 : A.card = 2 := by
      have h1 : A.card ≤ (A ∪ K.filter (G.Adj w2)).card := Finset.card_le_card Finset.subset_union_left
      omega
    have hM_sub_A : ∀ w ∈ M, K.filter (G.Adj w) ⊆ A := by
      intro w hwM
      by_cases hww1 : w = w1
      · subst hww1; exact Finset.Subset.refl A
      · obtain ⟨hwO, hwd⟩ := hM_mem w hwM
        have hu2 : (A ∪ K.filter (G.Adj w)).card ≤ 2 := by
          by_contra h
          exact k5_claim1 hfree hK hK5 hw1O hwO (Ne.symm hww1) hw1d hwd (by rw [← hAdef]; omega)
        have heq : A = A ∪ K.filter (G.Adj w) :=
          Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
        intro z hz
        rw [heq]; exact Finset.mem_union_right A hz
    have hex : ∀ k ∈ K \ A, ∃ u ∈ S \ K, G.Adj k u ∧ dS G K u ≤ 1 := by
      intro k hk
      obtain ⟨hkK, hkA⟩ := Finset.mem_sdiff.mp hk
      have h2 := hdeg_out k hkK
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < dS G (S \ K) k by omega)
      obtain ⟨huO, hku⟩ := Finset.mem_filter.mp hu
      have hd1 : dS G K u ≤ 1 := by
        by_contra h
        have huM : u ∈ M := Finset.mem_filter.mpr ⟨huO, by omega⟩
        exact hkA (hM_sub_A u huM (Finset.mem_filter.mpr ⟨hkK, hku.symm⟩))
      exact ⟨u, huO, hku, hd1⟩
    classical
    let u : V → V := fun k => if hk : k ∈ K \ A then (hex k hk).choose else k
    have hu_mem : ∀ k ∈ K \ A, u k ∈ S \ K := fun k hk => by simp only [u, dif_pos hk]; exact (hex k hk).choose_spec.1
    have hu_adj : ∀ k ∈ K \ A, G.Adj k (u k) := fun k hk => by simp only [u, dif_pos hk]; exact (hex k hk).choose_spec.2.1
    have hu_d1 : ∀ k ∈ K \ A, dS G K (u k) ≤ 1 := fun k hk => by simp only [u, dif_pos hk]; exact (hex k hk).choose_spec.2.2
    obtain ⟨a, haA⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
    obtain ⟨haK, hw1a⟩ := Finset.mem_filter.mp haA
    have hdisj0 : ∀ k ∈ K \ A, Disjoint (ball G S K w1) (ball G S K (u k)) := by
      intro k hk
      obtain ⟨hkK, hkA⟩ := Finset.mem_sdiff.mp hk
      have hne_ak : a ≠ k := fun e => hkA (e ▸ haA)
      have hne_w : w1 ≠ u k := fun e => by have := hu_d1 k hk; rw [← e] at this; omega
      exact disjoint_ball_of_path34 hfree hw1O (hu_mem k hk) hne_w haK hkK
        hw1a (hu_adj k hk).symm
        (clique_path3 hK (by omega) haK hkK hne_ak) (clique_path4 hK (by omega) haK hkK hne_ak)
    have hdisj : ∀ k ∈ K \ A, ∀ k' ∈ K \ A, k ≠ k' →
        Disjoint (ball G S K (u k)) (ball G S K (u k')) := by
      intro k hk k' hk' hne
      have hkK := (Finset.mem_sdiff.mp hk).1
      have hk'K := (Finset.mem_sdiff.mp hk').1
      have hune : u k ≠ u k' := by
        intro e
        have hle1 := hu_d1 k hk
        have h1 : k ∈ K.filter (G.Adj (u k)) := Finset.mem_filter.mpr ⟨hkK, (hu_adj k hk).symm⟩
        have h2 : k' ∈ K.filter (G.Adj (u k)) := Finset.mem_filter.mpr ⟨hk'K, e ▸ (hu_adj k' hk').symm⟩
        exact hne (Finset.card_le_one.mp hle1 k h1 k' h2)
      exact disjoint_ball_of_path34 hfree (hu_mem k hk) (hu_mem k' hk') hune hkK hk'K
        (hu_adj k hk).symm (hu_adj k' hk').symm
        (clique_path3 hK (by omega) hkK hk'K hne) (clique_path4 hK (by omega) hkK hk'K hne)
    have hbw1 : 5 ≤ (ball G S K w1).card := by
      have h1 := ball_card hK.1 (hdeg w1 (Finset.sdiff_subset hw1O))
      have hw1eq : dS G K w1 = 2 := hA2
      omega
    have hbc : ∀ k ∈ K \ A, 6 ≤ (ball G S K (u k)).card := by
      intro k hk
      have h1 := ball_card hK.1 (hdeg (u k) (Finset.sdiff_subset (hu_mem k hk)))
      have h2 := hu_d1 k hk
      omega
    have hKA3 : (K \ A).card = 3 := by rw [Finset.card_sdiff_of_subset hAsub, hK5, hA2]
    have htot := card_balls_extra hK.1 w1 hw1O u hu_mem hdisj0 hdisj
    have hsum : 6 * (K \ A).card ≤ ∑ k ∈ K \ A, (ball G S K (u k)).card := by
      calc 6 * (K \ A).card = ∑ _k ∈ K \ A, 6 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ k ∈ K \ A, (ball G S K (u k)).card := Finset.sum_le_sum hbc
    omega
theorem no_clique_ge5 {S : Finset V} (hfree : ¬ cycleGraph 7 ⊑ G) (hdeg : ∀ v ∈ S, 6 ≤ dS G S v)
    (hn : S.card ≤ 25) {K : Finset V} (hK : IsCliqueOn G S K) (h5 : 5 ≤ K.card) : False := by
  obtain ⟨K', hsub, hc5⟩ := Finset.exists_subset_card_eq h5
  exact no_K5 hfree hdeg hn ⟨hsub.trans hK.1, fun u hu v hv => hK.2 u (hsub hu) v (hsub hv)⟩ hc5
theorem no_tri_apex3 {S : Finset V} (hfree : ¬ cycleGraph 7 ⊑ G) (hdeg : ∀ v ∈ S, 6 ≤ dS G S v)
    (hn : S.card ≤ 25) {x y z : V} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : G.Adj x z)
    (hap : 3 ≤ (S.filter (fun w => G.Adj w x ∧ G.Adj w y ∧ G.Adj w z)).card) : False := by
  set T : Finset V := {x, y, z}
  set I := S.filter (fun w => G.Adj w x ∧ G.Adj w y ∧ G.Adj w z)
  set H := T ∪ I
  have hxy_ne : x ≠ y := G.ne_of_adj hxy
  have hyz_ne : y ≠ z := G.ne_of_adj hyz
  have hxz_ne : x ≠ z := G.ne_of_adj hxz
  have hT3 : T.card = 3 := Finset.card_eq_three.mpr ⟨x, y, z, hxy_ne, hxz_ne, hyz_ne, rfl⟩
  have hI_mem : ∀ i ∈ I, i ∈ S ∧ G.Adj i x ∧ G.Adj i y ∧ G.Adj i z := fun i hi => by
    obtain ⟨hS, h1, h2, h3⟩ := Finset.mem_filter.mp hi
    exact ⟨hS, h1, h2, h3⟩
  have hdTI : Disjoint T I := Finset.disjoint_left.mpr (fun w hwT hwI => by
    obtain ⟨-, hwx, hwy, hwz⟩ := hI_mem w hwI
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hwT
    rcases hwT with rfl | rfl | rfl
    · exact G.loopless.irrefl _ hwx
    · exact G.loopless.irrefl _ hwy
    · exact G.loopless.irrefl _ hwz)
  have hHS : H ⊆ S := Finset.union_subset (by
    intro w hw; simp only [T, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption) (Finset.filter_subset _ _)
  have hI_indep : ∀ i1 ∈ I, ∀ i2 ∈ I, ¬ G.Adj i1 i2 := by
    intro i1 h1 i2 h2 hadj
    obtain ⟨h1S, h1x, h1y, h1z⟩ := hI_mem i1 h1
    obtain ⟨h2S, h2x, h2y, h2z⟩ := hI_mem i2 h2
    have h12 : i1 ≠ i2 := G.ne_of_adj hadj
    have h1T : i1 ∉ T := fun h => Finset.disjoint_left.mp hdTI h h1
    have h2T : i2 ∉ T := fun h => Finset.disjoint_left.mp hdTI h h2
    set K5 : Finset V := insert i1 (insert i2 T)
    have hK5c : K5.card = 5 := by
      rw [Finset.card_insert_of_notMem (by simp [h12, h1T]),
        Finset.card_insert_of_notMem h2T, hT3]
    refine no_K5 hfree hdeg hn ⟨?_, ?_⟩ hK5c
    · intro w hw
      simp only [K5, T, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl <;> assumption
    · intro u hu v hv huv
      simp only [K5, T, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl | rfl <;>
        first
        | exact absurd rfl huv
        | exact hadj | exact hadj.symm
        | exact h1x | exact h1x.symm | exact h1y | exact h1y.symm | exact h1z | exact h1z.symm
        | exact h2x | exact h2x.symm | exact h2y | exact h2y.symm | exact h2z | exact h2z.symm
        | exact hxy | exact hxy.symm | exact hyz | exact hyz.symm | exact hxz | exact hxz.symm
  have neTI : ∀ {t i : V}, t ∈ T → i ∈ I → t ≠ i := fun ht hi e =>
    Finset.disjoint_left.mp hdTI ht (e ▸ hi)
  have hxT : x ∈ T := by simp [T]
  have hyT : y ∈ T := by simp [T]
  have hzT : z ∈ T := by simp [T]
  have hxH : x ∈ H := Finset.mem_union_left I hxT
  have hyH : y ∈ H := Finset.mem_union_left I hyT
  have hzH : z ∈ H := Finset.mem_union_left I hzT
  have hP3_ii : ∀ i ∈ I, ∀ i' ∈ I, i ≠ i' → Path3H G H i i' := by
    intro i hi i' hi' hne
    obtain ⟨-, hix, -, -⟩ := hI_mem i hi
    obtain ⟨-, -, hi'y, -⟩ := hI_mem i' hi'
    refine ⟨x, y, hxH, hyH, ?_, hix, hxy, hi'y.symm⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    exact ⟨⟨(neTI hxT hi).symm, (neTI hyT hi).symm, hne⟩,
      ⟨hxy_ne, neTI hxT hi'⟩, neTI hyT hi', not_false⟩
  have hP4_ii : ∀ i ∈ I, ∀ i' ∈ I, i ≠ i' → Path4H G H i i' := by
    intro i hi i' hi' hne
    obtain ⟨i2, hi2⟩ := Finset.card_pos.mp (show 0 < ((I.erase i).erase i').card by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hi'⟩),
        Finset.card_erase_of_mem hi]; omega)
    have hi2i' := Finset.ne_of_mem_erase hi2
    have hi2i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi2)
    have hi2I := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi2)
    obtain ⟨-, hix, -, -⟩ := hI_mem i hi
    obtain ⟨-, hi2x, hi2y, -⟩ := hI_mem i2 hi2I
    obtain ⟨-, -, hi'y, -⟩ := hI_mem i' hi'
    refine ⟨x, i2, y, hxH, Finset.mem_union_right T hi2I, hyH, ?_, hix, hi2x.symm, hi2y, hi'y.symm⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    exact ⟨⟨(neTI hxT hi).symm, hi2i.symm, (neTI hyT hi).symm, hne⟩,
      ⟨neTI hxT hi2I, hxy_ne, neTI hxT hi'⟩, ⟨(neTI hyT hi2I).symm, hi2i'⟩, neTI hyT hi', not_false⟩
  have hP5_ii : ∀ i ∈ I, ∀ i' ∈ I, i ≠ i' → Path5H G H i i' := by
    intro i hi i' hi' hne
    obtain ⟨i2, hi2⟩ := Finset.card_pos.mp (show 0 < ((I.erase i).erase i').card by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hi'⟩),
        Finset.card_erase_of_mem hi]; omega)
    have hi2i' := Finset.ne_of_mem_erase hi2
    have hi2i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi2)
    have hi2I := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi2)
    obtain ⟨-, hix, -, -⟩ := hI_mem i hi
    obtain ⟨-, hi2x, hi2y, -⟩ := hI_mem i2 hi2I
    obtain ⟨-, -, -, hi'z⟩ := hI_mem i' hi'
    refine ⟨x, i2, y, z, hxH, Finset.mem_union_right T hi2I, hyH, hzH, ?_,
      hix, hi2x.symm, hi2y, hyz, hi'z.symm⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    exact ⟨⟨(neTI hxT hi).symm, hi2i.symm, (neTI hyT hi).symm, (neTI hzT hi).symm, hne⟩,
      ⟨neTI hxT hi2I, hxy_ne, hxz_ne, neTI hxT hi'⟩,
      ⟨(neTI hyT hi2I).symm, (neTI hzT hi2I).symm, hi2i'⟩,
      ⟨hyz_ne, neTI hyT hi'⟩, neTI hzT hi', not_false⟩
  have hP345_ti : ∀ t1 t2 t3, t1 ∈ T → t2 ∈ T → t3 ∈ T →
      t1 ≠ t2 → t1 ≠ t3 → t2 ≠ t3 → G.Adj t1 t2 → G.Adj t2 t3 → G.Adj t1 t3 →
      ∀ i ∈ I, Path3H G H t1 i ∧ Path4H G H t1 i ∧ Path5H G H t1 i := by
    intro t1 t2 t3 ht1 ht2 ht3 h12 h13 h23 e12 e23 e13 i hi
    have hIadj : ∀ j ∈ I, ∀ t ∈ T, G.Adj j t := by
      intro j hj t ht
      obtain ⟨-, hjx, hjy, hjz⟩ := hI_mem j hj
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> assumption
    obtain ⟨i1, hi1⟩ := Finset.card_pos.mp (show 0 < (I.erase i).card by
      rw [Finset.card_erase_of_mem hi]; omega)
    have hi1i := Finset.ne_of_mem_erase hi1
    have hi1I := Finset.mem_of_mem_erase hi1
    obtain ⟨i2, hi2⟩ := Finset.card_pos.mp (show 0 < ((I.erase i).erase i1).card by
      rw [Finset.card_erase_of_mem hi1, Finset.card_erase_of_mem hi]; omega)
    have hi2i1 := Finset.ne_of_mem_erase hi2
    have hi2i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi2)
    have hi2I := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi2)
    have ht1H := Finset.mem_union_left I ht1
    have ht2H := Finset.mem_union_left I ht2
    have ht3H := Finset.mem_union_left I ht3
    have hi1H := Finset.mem_union_right T hi1I
    have hi2H := Finset.mem_union_right T hi2I
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨i1, t2, hi1H, ht2H, ?_, (hIadj i1 hi1I t1 ht1).symm, hIadj i1 hi1I t2 ht2, (hIadj i hi t2 ht2).symm⟩
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
      exact ⟨⟨neTI ht1 hi1I, h12, neTI ht1 hi⟩, ⟨(neTI ht2 hi1I).symm, hi1i⟩, neTI ht2 hi, not_false⟩
    · refine ⟨t3, i1, t2, ht3H, hi1H, ht2H, ?_, e13, (hIadj i1 hi1I t3 ht3).symm,
        hIadj i1 hi1I t2 ht2, (hIadj i hi t2 ht2).symm⟩
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
      exact ⟨⟨h13, neTI ht1 hi1I, h12, neTI ht1 hi⟩, ⟨neTI ht3 hi1I, h23.symm, neTI ht3 hi⟩,
        ⟨(neTI ht2 hi1I).symm, hi1i⟩, neTI ht2 hi, not_false⟩
    · refine ⟨i2, t3, i1, t2, hi2H, ht3H, hi1H, ht2H, ?_, (hIadj i2 hi2I t1 ht1).symm,
        hIadj i2 hi2I t3 ht3, (hIadj i1 hi1I t3 ht3).symm, hIadj i1 hi1I t2 ht2, (hIadj i hi t2 ht2).symm⟩
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
      exact ⟨⟨neTI ht1 hi2I, h13, neTI ht1 hi1I, h12, neTI ht1 hi⟩,
        ⟨(neTI ht3 hi2I).symm, hi2i1, (neTI ht2 hi2I).symm, hi2i⟩,
        ⟨neTI ht3 hi1I, h23.symm, neTI ht3 hi⟩, ⟨(neTI ht2 hi1I).symm, hi1i⟩, neTI ht2 hi, not_false⟩
  have hP5_ti : ∀ t ∈ T, ∀ i ∈ I, Path5H G H t i := by
    intro t ht i hi
    have ht' : t = x ∨ t = y ∨ t = z := by
      simpa only [T, Finset.mem_insert, Finset.mem_singleton] using ht
    rcases ht' with htx | hty | htz
    · rw [htx]; exact (hP345_ti x y z hxT hyT hzT hxy_ne hxz_ne hyz_ne hxy hyz hxz i hi).2.2
    · rw [hty]; exact (hP345_ti y x z hyT hxT hzT hxy_ne.symm hyz_ne hxz_ne hxy.symm hxz hyz i hi).2.2
    · rw [htz]; exact (hP345_ti z x y hzT hxT hyT hxz_ne.symm hyz_ne.symm hxy_ne hxz.symm hxy hyz.symm i hi).2.2
  have huniq_I : ∀ w ∈ S \ H, ∀ i ∈ I, G.Adj w i → ∀ h ∈ H, G.Adj w h → h = i := by
    intro w hw i hi hwi h hh hwh
    have hwH : w ∉ H := (Finset.mem_sdiff.mp hw).2
    rcases Finset.mem_union.mp hh with ht | hi'
    · exfalso
      exact no_attach2_of_path5 hfree hwH (Finset.mem_union_left I ht) (Finset.mem_union_right T hi)
        hwh hwi (hP5_ti h ht i hi)
    · by_contra hne
      exact no_attach2_of_path5 hfree hwH (Finset.mem_union_right T hi) (Finset.mem_union_right T hi')
        hwi hwh (hP5_ii i hi h hi' (Ne.symm hne))
  have hex : ∀ i ∈ I, ∃ o ∈ S \ H, G.Adj i o := by
    intro i hi
    have hd := dS_split (G := G) hHS i
    have hdI : dS G I i = 0 := by
      unfold dS; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun j hj => hI_indep i hi j hj
    have hdH : dS G H i ≤ 3 := by
      rw [show H = T ∪ I from rfl, dS_union hdTI, hdI, add_zero]
      exact (dS_le_card T i).trans (le_of_eq hT3)
    have := hdeg i (hI_mem i hi).1
    obtain ⟨o, ho⟩ := Finset.card_pos.mp (show 0 < dS G (S \ H) i by omega)
    exact ⟨o, (Finset.mem_filter.mp ho).1, (Finset.mem_filter.mp ho).2⟩
  classical
  let o : V → V := fun i => if hi : i ∈ I then (hex i hi).choose else i
  have ho_mem : ∀ i ∈ I, o i ∈ S \ H := fun i hi => by simp only [o, dif_pos hi]; exact (hex i hi).choose_spec.1
  have ho_adj : ∀ i ∈ I, G.Adj i (o i) := fun i hi => by simp only [o, dif_pos hi]; exact (hex i hi).choose_spec.2
  have ho_d1 : ∀ i ∈ I, dS G H (o i) ≤ 1 := fun i hi =>
    Finset.card_le_one.mpr (fun a ha b hb => by
      have ea := huniq_I (o i) (ho_mem i hi) i hi (ho_adj i hi).symm a
        (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2
      have eb := huniq_I (o i) (ho_mem i hi) i hi (ho_adj i hi).symm b
        (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hb).2
      exact ea.trans eb.symm)
  have hdisj_I : ∀ i ∈ I, ∀ i' ∈ I, i ≠ i' → Disjoint (ball G S H (o i)) (ball G S H (o i')) := by
    intro i hi i' hi' hne
    have hone : o i ≠ o i' := fun e => hne.symm (huniq_I (o i) (ho_mem i hi) i hi (ho_adj i hi).symm
      i' (Finset.mem_union_right T hi') (e ▸ (ho_adj i' hi').symm))
    exact disjoint_ball_of_path34 hfree (ho_mem i hi) (ho_mem i' hi') hone
      (Finset.mem_union_right T hi) (Finset.mem_union_right T hi')
      (ho_adj i hi).symm (ho_adj i' hi').symm
      (hP3_ii i hi i' hi' hne) (hP4_ii i hi i' hi' hne)
  have hbo : ∀ i ∈ I, 6 ≤ (ball G S H (o i)).card := by
    intro i hi
    have h1 := ball_card hHS (hdeg (o i) (Finset.sdiff_subset (ho_mem i hi)))
    have h2 := ho_d1 i hi
    omega
  have hHcard : H.card = 3 + I.card := by rw [Finset.card_union_of_disjoint hdTI, hT3]
  have hsumI : 6 * I.card ≤ ∑ i ∈ I, (ball G S H (o i)).card := by
    calc 6 * I.card = ∑ _i ∈ I, 6 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ I, (ball G S H (o i)).card := Finset.sum_le_sum hbo
  by_cases hI4 : 4 ≤ I.card
  · have htot := card_balls hHS o ho_mem hdisj_I
    omega
  ·
    have hI3 : I.card = 3 := by omega
    have hdxH : dS G H x ≤ 5 := by
      have hsub : H.filter (G.Adj x) ⊆ H.erase x := fun w hw =>
        Finset.mem_erase.mpr ⟨(G.ne_of_adj (Finset.mem_filter.mp hw).2).symm, (Finset.mem_filter.mp hw).1⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hxH, hHcard, hI3] at this
      exact this
    have hdx := dS_split (G := G) hHS x
    have hxdeg := hdeg x hx
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < dS G (S \ H) x by omega)
    obtain ⟨huO, hxu⟩ := Finset.mem_filter.mp hu
    have huS : u ∈ S := (Finset.mem_sdiff.mp huO).1
    have huH : u ∉ H := (Finset.mem_sdiff.mp huO).2
    have huI0 : dS G I u = 0 := by
      unfold dS; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i hi hui
      have := huniq_I u huO i hi hui x hxH hxu.symm
      exact neTI hxT hi this
    have huT2 : dS G T u ≤ 2 := by
      have hnotall : ¬ (G.Adj u x ∧ G.Adj u y ∧ G.Adj u z) := fun h =>
        huH (Finset.mem_union_right T (Finset.mem_filter.mpr ⟨huS, h⟩))
      by_cases huy : G.Adj u y
      · have hnuz : ¬ G.Adj u z := fun huz => hnotall ⟨hxu.symm, huy, huz⟩
        have hsub : T.filter (G.Adj u) ⊆ {x, y} := by
          intro w hw
          obtain ⟨hwT, huw⟩ := Finset.mem_filter.mp hw
          simp only [T, Finset.mem_insert, Finset.mem_singleton] at hwT ⊢
          rcases hwT with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd huw hnuz
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
      · have hsub : T.filter (G.Adj u) ⊆ {x, z} := by
          intro w hw
          obtain ⟨hwT, huw⟩ := Finset.mem_filter.mp hw
          simp only [T, Finset.mem_insert, Finset.mem_singleton] at hwT ⊢
          rcases hwT with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact absurd huw huy
          · exact Or.inr rfl
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
    have huH2 : dS G H u ≤ 2 := by
      rw [show H = T ∪ I from rfl, dS_union hdTI, huI0, add_zero]
      exact huT2
    have hbu : 5 ≤ (ball G S H u).card := by
      have h1 := ball_card hHS (hdeg u huS)
      omega
    have hdisj0 : ∀ i ∈ I, Disjoint (ball G S H u) (ball G S H (o i)) := by
      intro i hi
      have hne_u : u ≠ o i := fun e => by
        have := huniq_I (o i) (ho_mem i hi) i hi (ho_adj i hi).symm x hxH (e ▸ hxu.symm)
        exact neTI hxT hi this
      have hp34 := hP345_ti x y z hxT hyT hzT hxy_ne hxz_ne hyz_ne hxy hyz hxz i hi
      exact disjoint_ball_of_path34 hfree huO (ho_mem i hi) hne_u hxH (Finset.mem_union_right T hi)
        hxu.symm (ho_adj i hi).symm hp34.1 hp34.2.1
    have htot := card_balls_extra hHS u huO o ho_mem hdisj0 hdisj_I
    omega
end Balls
end D6HTri
end Erdos556N7
end
section
namespace Erdos556N7
namespace D6O1
open SimpleGraph D6HTri
section O1
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
def IsK5e (G : SimpleGraph V) (S : Finset V) (a b c d u : V) : Prop :=
  a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ d ∈ S ∧ u ∈ S ∧
  [a, b, c, d, u].Nodup ∧
  G.Adj a b ∧ G.Adj a c ∧ G.Adj b c ∧
  G.Adj a d ∧ G.Adj b d ∧ G.Adj c d ∧
  G.Adj a u ∧ G.Adj b u ∧ G.Adj c u
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem path3H_symm {H : Finset V} {p q : V} (h : Path3H G H p q) : Path3H G H q p := by
  obtain ⟨r1, r2, hr1, hr2, hnd, h1, h2, h3⟩ := h
  refine ⟨r2, r1, hr2, hr1, ?_, h3.symm, h2.symm, h1.symm⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true, ← ne_eq] at hnd ⊢
  exact ⟨⟨Ne.symm hnd.2.2, Ne.symm hnd.2.1.2, Ne.symm hnd.1.2.2⟩,
         ⟨Ne.symm hnd.2.1.1, Ne.symm hnd.1.2.1⟩, Ne.symm hnd.1.1⟩
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem path4H_symm {H : Finset V} {p q : V} (h : Path4H G H p q) : Path4H G H q p := by
  obtain ⟨r1, r2, r3, hr1, hr2, hr3, hnd, h1, h2, h3, h4⟩ := h
  refine ⟨r3, r2, r1, hr3, hr2, hr1, ?_, h4.symm, h3.symm, h2.symm, h1.symm⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true, ← ne_eq] at hnd ⊢
  exact ⟨⟨Ne.symm hnd.2.2.2, Ne.symm hnd.2.2.1.2, Ne.symm hnd.2.1.2.2, Ne.symm hnd.1.2.2.2⟩,
         ⟨Ne.symm hnd.2.2.1.1, Ne.symm hnd.2.1.2.1, Ne.symm hnd.1.2.2.1⟩,
         ⟨Ne.symm hnd.2.1.1, Ne.symm hnd.1.2.1⟩, Ne.symm hnd.1.1⟩
omit [Fintype V] in
private theorem card_five {a b c d u : V} (hnd : [a, b, c, d, u].Nodup) :
    ({a, b, c, d, u} : Finset V).card = 5 := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true, ← ne_eq] at hnd
  rcases hnd with ⟨⟨hab, hac, had, hau⟩, ⟨hbc, hbd, hbu⟩, ⟨hcd, hcu⟩, hdu⟩
  rw [Finset.card_insert_of_notMem (by simp [hab, hac, had, hau]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd, hbu]),
      Finset.card_insert_of_notMem (by simp [hcd, hcu]),
      Finset.card_insert_of_notMem (by simp [hdu]),
      Finset.card_singleton]
omit [Fintype V] in
private theorem card_four {a b c d : V} (hnd : [a, b, c, d].Nodup) :
    ({a, b, c, d} : Finset V).card = 4 := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true, ← ne_eq] at hnd
  rcases hnd with ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd⟩
  rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd]),
      Finset.card_insert_of_notMem (by simp [hcd]),
      Finset.card_singleton]
omit [Fintype V] [DecidableRel G.Adj] in
private theorem k5e_p34 {a b c d u : V}
    (hnd : [a, b, c, d, u].Nodup)
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c)
    (had : G.Adj a d) (hbd : G.Adj b d) (hcd : G.Adj c d)
    (hau : G.Adj a u) (hbu : G.Adj b u) (hcu : G.Adj c u)
    {p q : V} (hp : p ∈ ({a, b, c, d, u} : Finset V)) (hq : q ∈ ({a, b, c, d, u} : Finset V))
    (hpq : p ≠ q) :
    Path3H G {a, b, c, d, u} p q ∧ Path4H G {a, b, c, d, u} p q := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true, ← ne_eq] at hnd
  rcases hnd with ⟨⟨nab, nac, nad, nau⟩, ⟨nbc, nbd, nbu⟩, ⟨ncd, ncu⟩, ndu⟩
  set H : Finset V := {a, b, c, d, u}
  have haH : a ∈ H := by simp [H]
  have hbH : b ∈ H := by simp [H]
  have hcH : c ∈ H := by simp [H]
  have hdH : d ∈ H := by simp [H]
  have huH : u ∈ H := by simp [H]
  have mk34 : ∀ x y r1 r2 s1 s2 s3,
      r1 ∈ H → r2 ∈ H → s1 ∈ H → s2 ∈ H → s3 ∈ H →
      x ≠ r1 → x ≠ r2 → x ≠ y → r1 ≠ r2 → r1 ≠ y → r2 ≠ y →
      G.Adj x r1 → G.Adj r1 r2 → G.Adj r2 y →
      x ≠ s1 → x ≠ s2 → x ≠ s3 → s1 ≠ s2 → s1 ≠ s3 → s1 ≠ y →
      s2 ≠ s3 → s2 ≠ y → s3 ≠ y →
      G.Adj x s1 → G.Adj s1 s2 → G.Adj s2 s3 → G.Adj s3 y →
      Path3H G H x y ∧ Path4H G H x y := by
    intro x y r1 r2 s1 s2 s3 hr1 hr2 hs1 hs2 hs3
      xr1 xr2 xy r12 r1y r2y e1 e2 e3 xs1 xs2 xs3 s12 s13 s1y s23 s2y s3y f1 f2 f3 f4
    refine ⟨⟨r1, r2, hr1, hr2, ?_, e1, e2, e3⟩, ⟨s1, s2, s3, hs1, hs2, hs3, ?_, f1, f2, f3, f4⟩⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true, ← ne_eq]
      exact ⟨⟨xr1, xr2, xy⟩, ⟨r12, r1y⟩, r2y⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true, ← ne_eq]
      exact ⟨⟨xs1, xs2, xs3, xy⟩, ⟨s12, s13, s1y⟩, ⟨s23, s2y⟩, s3y⟩
  have p_ab := mk34 a b c d d c u hcH hdH hdH hcH huH nac nad nab ncd nbc.symm nbd.symm hac hcd hbd.symm
    nad nac nau ncd.symm ndu nbd.symm ncu nbc.symm nbu.symm had hcd.symm hcu hbu.symm
  have p_ac := mk34 a c b d d b u hbH hdH hdH hbH huH nab nad nac nbd nbc ncd.symm hab hbd hcd.symm
    nad nab nau nbd.symm ndu ncd.symm nbu nbc ncu.symm had hbd.symm hbu hcu.symm
  have p_ad := mk34 a d b c u b c hbH hcH huH hbH hcH nab nac nad nbc nbd ncd hab hbc hcd
    nau nab nac nbu.symm ncu.symm ndu.symm nbc nbd ncd hau hbu.symm hbc hcd
  have p_au := mk34 a u b c d b c hbH hcH hdH hbH hcH nab nac nau nbc nbu ncu hab hbc hcu
    nad nab nac nbd.symm ncd.symm ndu nbc nbu ncu had hbd.symm hbc hcu
  have p_bc := mk34 b c a d d a u haH hdH hdH haH huH nab.symm nbd nbc nad nac ncd.symm hab.symm had hcd.symm
    nbd nab.symm nbu nad.symm ndu ncd.symm nau nac ncu.symm hbd had.symm hau hcu.symm
  have p_bd := mk34 b d a c u a c haH hcH huH haH hcH nab.symm nbc nbd nac nad ncd hab.symm hac hcd
    nbu nab.symm nbc nau.symm ncu.symm ndu.symm nac nad ncd hbu hau.symm hac hcd
  have p_bu := mk34 b u a c d a c haH hcH hdH haH hcH nab.symm nbc nbu nac nau ncu hab.symm hac hcu
    nbd nab.symm nbc nad.symm ncd.symm ndu nac nau ncu hbd had.symm hac hcu
  have p_cd := mk34 c d a b u a b haH hbH huH haH hbH nac.symm nbc.symm ncd nab nad nbd hac.symm hab hbd
    ncu nac.symm nbc.symm nau.symm nbu.symm ndu.symm nab nad nbd hcu hau.symm hab hbd
  have p_cu := mk34 c u a b d a b haH hbH hdH haH hbH nac.symm nbc.symm ncu nab nau nbu hac.symm hab hbu
    ncd nac.symm nbc.symm nad.symm nbd.symm ndu nab nau nbu hcd had.symm hab hbu
  have p_du := mk34 d u a b a b c haH hbH haH hbH hcH nad.symm nbd.symm ndu nab nau nbu had.symm hab hbu
    nad.symm nbd.symm ncd.symm nab nac nau nbc nbu ncu had.symm hab hbc hcu
  have sym : ∀ {x y}, (Path3H G H x y ∧ Path4H G H x y) → (Path3H G H y x ∧ Path4H G H y x) :=
    fun h => ⟨path3H_symm h.1, path4H_symm h.2⟩
  simp only [H, Finset.mem_insert, Finset.mem_singleton] at hp hq
  rcases hp with hpa | hpb | hpc | hpd | hpu <;> rcases hq with hqa | hqb | hqc | hqd | hqu
  all_goals first
    | (rw [hpa, hqa] at hpq; exact absurd rfl hpq)
    | (rw [hpa, hqb]; exact p_ab)
    | (rw [hpa, hqc]; exact p_ac)
    | (rw [hpa, hqd]; exact p_ad)
    | (rw [hpa, hqu]; exact p_au)
    | (rw [hpb, hqa]; exact sym p_ab)
    | (rw [hpb, hqb]; exact absurd rfl (by rw [hpb, hqb] at hpq; exact hpq))
    | (rw [hpb, hqc]; exact p_bc)
    | (rw [hpb, hqd]; exact p_bd)
    | (rw [hpb, hqu]; exact p_bu)
    | (rw [hpc, hqa]; exact sym p_ac)
    | (rw [hpc, hqb]; exact sym p_bc)
    | (rw [hpc, hqc]; exact absurd rfl (by rw [hpc, hqc] at hpq; exact hpq))
    | (rw [hpc, hqd]; exact p_cd)
    | (rw [hpc, hqu]; exact p_cu)
    | (rw [hpd, hqa]; exact sym p_ad)
    | (rw [hpd, hqb]; exact sym p_bd)
    | (rw [hpd, hqc]; exact sym p_cd)
    | (rw [hpd, hqd]; exact absurd rfl (by rw [hpd, hqd] at hpq; exact hpq))
    | (rw [hpd, hqu]; exact p_du)
    | (rw [hpu, hqa]; exact sym p_au)
    | (rw [hpu, hqb]; exact sym p_bu)
    | (rw [hpu, hqc]; exact sym p_cu)
    | (rw [hpu, hqd]; exact sym p_du)
    | (rw [hpu, hqu]; exact absurd rfl (by rw [hpu, hqu] at hpq; exact hpq))
omit [Fintype V] [DecidableRel G.Adj] in
private theorem k5e_no_two_du (hfree : ¬ cycleGraph 7 ⊑ G) {a b c d u w1 w2 : V}
    (hnd : [a, b, c, d, u].Nodup)
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c)
    (had : G.Adj a d) (hbd : G.Adj b d) (hcd : G.Adj c d)
    (hw1 : w1 ∉ ({a, b, c, d, u} : Finset V)) (hw2 : w2 ∉ ({a, b, c, d, u} : Finset V))
    (hne : w1 ≠ w2)
    (h1u : G.Adj w1 u) (h2d : G.Adj w2 d) (h2u : G.Adj w2 u)
    (h1t : G.Adj w1 a ∨ G.Adj w1 b ∨ G.Adj w1 c)
    (h2t : G.Adj w2 a ∨ G.Adj w2 b ∨ G.Adj w2 c) : False := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true, ← ne_eq] at hnd
  rcases hnd with ⟨⟨nab, nac, nad, nau⟩, ⟨nbc, nbd, nbu⟩, ⟨ncd, ncu⟩, ndu⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw1 hw2
  rcases hw1 with ⟨n1a, n1b, n1c, n1d, n1u⟩
  rcases hw2 with ⟨n2a, n2b, n2c, n2d, n2u⟩
  have same : ∀ x y z,
      x ≠ y → x ≠ z → x ≠ d → x ≠ u → y ≠ z → y ≠ d → y ≠ u → z ≠ d → z ≠ u →
      w1 ≠ x → w1 ≠ y → w1 ≠ z → w2 ≠ x → w2 ≠ y → w2 ≠ z →
      G.Adj x y → G.Adj y z → G.Adj z d → G.Adj w1 x → False := by
    intro x y z xy xz xd xu yz yd yu zd zu w1x w1y w1z w2x w2y w2z hxy hyz hzd h1x
    have hnd7 : [w1, x, y, z, d, w2, u].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true, ← ne_eq]
      exact ⟨⟨w1x, w1y, w1z, n1d, hne, n1u⟩, ⟨xy, xz, xd, Ne.symm w2x, xu⟩,
             ⟨yz, yd, Ne.symm w2y, yu⟩, ⟨zd, Ne.symm w2z, zu⟩, ⟨Ne.symm n2d, ndu⟩, n2u⟩
    exact c7 hfree hnd7 h1x hxy hyz hzd h2d.symm h2u h1u.symm
  have diff : ∀ x y z,
      x ≠ y → x ≠ z → x ≠ d → x ≠ u → y ≠ z → y ≠ d → y ≠ u → z ≠ d → z ≠ u →
      w1 ≠ x → w1 ≠ y → w1 ≠ z → w2 ≠ x → w2 ≠ y → w2 ≠ z →
      G.Adj x z → G.Adj z d → G.Adj d y → G.Adj w1 x → G.Adj w2 y → False := by
    intro x y z xy xz xd xu yz yd yu zd zu w1x w1y w1z w2x w2y w2z hxz hzd hdy h1x h2y
    have hnd7 : [w1, x, z, d, y, w2, u].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true, ← ne_eq]
      exact ⟨⟨w1x, w1z, n1d, w1y, hne, n1u⟩, ⟨xz, xd, xy, Ne.symm w2x, xu⟩,
             ⟨zd, Ne.symm yz, Ne.symm w2z, zu⟩, ⟨Ne.symm yd, Ne.symm n2d, ndu⟩, ⟨Ne.symm w2y, yu⟩, n2u⟩
    exact c7 hfree hnd7 h1x hxz hzd hdy h2y.symm h2u h1u.symm
  rcases h1t with h1a | h1b | h1c <;> rcases h2t with h2a | h2b | h2c
  · exact same a b c nab nac nad nau nbc nbd nbu ncd ncu n1a n1b n1c n2a n2b n2c hab hbc hcd h1a
  · exact diff a b c nab nac nad nau nbc nbd nbu ncd ncu n1a n1b n1c n2a n2b n2c hac hcd hbd.symm h1a h2b
  · exact diff a c b nac nab nad nau nbc.symm ncd ncu nbd nbu n1a n1c n1b n2a n2c n2b hab hbd hcd.symm h1a h2c
  · exact diff b a c nab.symm nbc nbd nbu nac nad nau ncd ncu n1b n1a n1c n2b n2a n2c hbc hcd had.symm h1b h2a
  · exact same b a c nab.symm nbc nbd nbu nac nad nau ncd ncu n1b n1a n1c n2b n2a n2c hab.symm hac hcd h1b
  · exact diff b c a nbc nab.symm nbd nbu nac.symm ncd ncu nad nau n1b n1c n1a n2b n2c n2a hab.symm had hcd.symm h1b h2c
  · exact diff c a b nac.symm nbc.symm ncd ncu nab nad nau nbd nbu n1c n1a n1b n2c n2a n2b hbc.symm hbd had.symm h1c h2a
  · exact diff c b a nbc.symm nac.symm ncd ncu nab.symm nbd nbu nad nau n1c n1b n1a n2c n2b n2a hac.symm had hbd.symm h1c h2b
  · exact same c a b nac.symm nbc.symm ncd ncu nab nad nau nbd nbu n1c n1a n1b n2c n2a n2b hac.symm hab hbd h1c
omit [Fintype V] [DecidableRel G.Adj] in
private theorem k5e_no_du_two (hfree : ¬ cycleGraph 7 ⊑ G) {x y z e f w1 w2 : V}
    (hnd : [x, y, z, e, f].Nodup)
    (hxy : G.Adj x y) (hxz : G.Adj x z)
    (hye : G.Adj y e) (hze : G.Adj z e)
    (hxf : G.Adj x f) (hzf : G.Adj z f)
    (hw1 : w1 ∉ ({x, y, z, e, f} : Finset V)) (hw2 : w2 ∉ ({x, y, z, e, f} : Finset V))
    (hne : w1 ≠ w2)
    (h1f : G.Adj w1 f) (h2e : G.Adj w2 e)
    (h1t : G.Adj w1 x ∨ G.Adj w1 y ∨ G.Adj w1 z)
    (h2y : G.Adj w2 y) (h2z : G.Adj w2 z) : False := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true, ← ne_eq] at hnd
  rcases hnd with ⟨⟨nxy, nxz, nxe, nxf⟩, ⟨nyz, nye, nyf⟩, ⟨nze, nzf⟩, nef⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw1 hw2
  rcases hw1 with ⟨n1x, n1y, n1z, n1e, n1f⟩
  rcases hw2 with ⟨n2x, n2y, n2z, n2e, n2f⟩
  rcases h1t with h1x | h1y | h1z
  · have hnd7 : [w1, x, y, w2, e, z, f].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true, ← ne_eq]
      exact ⟨⟨n1x, n1y, hne, n1e, n1z, n1f⟩, ⟨nxy, Ne.symm n2x, nxe, nxz, nxf⟩,
             ⟨Ne.symm n2y, nye, nyz, nyf⟩, ⟨n2e, n2z, n2f⟩, ⟨Ne.symm nze, nef⟩, nzf⟩
    exact c7 hfree hnd7 h1x hxy h2y.symm h2e hze.symm hzf h1f.symm
  · have hnd7 : [w1, f, x, z, w2, e, y].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true, ← ne_eq]
      exact ⟨⟨n1f, n1x, n1z, hne, n1e, n1y⟩, ⟨Ne.symm nxf, Ne.symm nzf, Ne.symm n2f, Ne.symm nef, Ne.symm nyf⟩,
             ⟨nxz, Ne.symm n2x, nxe, nxy⟩, ⟨Ne.symm n2z, nze, Ne.symm nyz⟩, ⟨n2e, n2y⟩, Ne.symm nye⟩
    exact c7 hfree hnd7 h1f hxf.symm hxz h2z.symm h2e hye.symm h1y.symm
  · have hnd7 : [w1, f, x, y, w2, e, z].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true, ← ne_eq]
      exact ⟨⟨n1f, n1x, n1y, hne, n1e, n1z⟩, ⟨Ne.symm nxf, Ne.symm nyf, Ne.symm n2f, Ne.symm nef, Ne.symm nzf⟩,
             ⟨nxy, Ne.symm n2x, nxe, nxz⟩, ⟨Ne.symm n2y, nye, nyz⟩, ⟨n2e, n2z⟩, Ne.symm nze⟩
    exact c7 hfree hnd7 h1f hxf.symm hxy h2y.symm h2e hze.symm h1z.symm
private theorem k5e_no_two_two {S : Finset V} (hfree : ¬ cycleGraph 7 ⊑ G)
    (hdeg : ∀ v ∈ S, 6 ≤ dS G S v) (hn : S.card ≤ 25)
    {x y z e f w1 w2 : V}
    (hxS : x ∈ S) (hyS : y ∈ S) (hzS : z ∈ S) (heS : e ∈ S)
    (hw1S : w1 ∈ S) (hw2S : w2 ∈ S)
    (hnd : [x, y, z, e, f].Nodup)
    (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z)
    (hxe : G.Adj x e) (hye : G.Adj y e) (hze : G.Adj z e)
    (hxf : G.Adj x f) (hyf : G.Adj y f) (hzf : G.Adj z f)
    (hw1 : w1 ∉ ({x, y, z, e, f} : Finset V)) (hw2 : w2 ∉ ({x, y, z, e, f} : Finset V))
    (hne : w1 ≠ w2)
    (h1e : G.Adj w1 e) (h1x : G.Adj w1 x) (h1y : G.Adj w1 y)
    (h2 : (G.Adj w2 e ∨ G.Adj w2 f) ∧
      ((G.Adj w2 x ∧ G.Adj w2 y) ∨ (G.Adj w2 x ∧ G.Adj w2 z) ∨ (G.Adj w2 y ∧ G.Adj w2 z))) :
    False := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true, ← ne_eq] at hnd
  rcases hnd with ⟨⟨nxy, nxz, nxe, nxf⟩, ⟨nyz, nye, nyf⟩, ⟨nze, nzf⟩, nef⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw1 hw2
  rcases hw1 with ⟨n1x, n1y, n1z, n1e, n1f⟩
  rcases hw2 with ⟨n2x, n2y, n2z, n2e, n2f⟩
  rcases h2 with ⟨h2e | h2f, ⟨h2x, h2y⟩ | ⟨h2x, h2z⟩ | ⟨h2y, h2z⟩⟩
  · have hsub : ({z, w1, w2} : Finset V) ⊆ S.filter (fun v => G.Adj v x ∧ G.Adj v y ∧ G.Adj v e) := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hzS, hxz.symm, hyz.symm, hze⟩
      · exact Finset.mem_filter.mpr ⟨hw1S, h1x, h1y, h1e⟩
      · exact Finset.mem_filter.mpr ⟨hw2S, h2x, h2y, h2e⟩
    have hc3 : ({z, w1, w2} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [Ne.symm n1z, Ne.symm n2z]),
          Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton]
    have hle := Finset.card_le_card hsub
    exact no_tri_apex3 hfree hdeg hn hxS hyS heS hxy hye hxe (by omega)
  · have hnd7 : [w1, y, f, z, w2, e, x].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true, ← ne_eq]
      exact ⟨⟨n1y, n1f, n1z, hne, n1e, n1x⟩, ⟨nyf, nyz, Ne.symm n2y, nye, Ne.symm nxy⟩,
             ⟨Ne.symm nzf, Ne.symm n2f, Ne.symm nef, Ne.symm nxf⟩, ⟨Ne.symm n2z, nze, Ne.symm nxz⟩,
             ⟨n2e, n2x⟩, Ne.symm nxe⟩
    exact c7 hfree hnd7 h1y hyf hzf.symm h2z.symm h2e hxe.symm h1x.symm
  · have hnd7 : [w1, x, f, z, w2, e, y].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true, ← ne_eq]
      exact ⟨⟨n1x, n1f, n1z, hne, n1e, n1y⟩, ⟨nxf, nxz, Ne.symm n2x, nxe, nxy⟩,
             ⟨Ne.symm nzf, Ne.symm n2f, Ne.symm nef, Ne.symm nyf⟩, ⟨Ne.symm n2z, nze, Ne.symm nyz⟩,
             ⟨n2e, n2y⟩, Ne.symm nye⟩
    exact c7 hfree hnd7 h1x hxf hzf.symm h2z.symm h2e hye.symm h1y.symm
  · have hnd7 : [w1, e, z, x, w2, f, y].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true, ← ne_eq]
      exact ⟨⟨n1e, n1z, n1x, hne, n1f, n1y⟩, ⟨Ne.symm nze, Ne.symm nxe, Ne.symm n2e, nef, Ne.symm nye⟩,
             ⟨Ne.symm nxz, Ne.symm n2z, nzf, Ne.symm nyz⟩, ⟨Ne.symm n2x, nxf, nxy⟩, ⟨n2f, n2y⟩, Ne.symm nyf⟩
    exact c7 hfree hnd7 h1e hze.symm hxz.symm h2x.symm h2f hyf.symm h1y.symm
  · have hnd7 : [w1, y, e, z, w2, f, x].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true, ← ne_eq]
      exact ⟨⟨n1y, n1e, n1z, hne, n1f, n1x⟩, ⟨nye, nyz, Ne.symm n2y, nyf, Ne.symm nxy⟩,
             ⟨Ne.symm nze, Ne.symm n2e, nef, Ne.symm nxe⟩, ⟨Ne.symm n2z, nzf, Ne.symm nxz⟩,
             ⟨n2f, n2x⟩, Ne.symm nxf⟩
    exact c7 hfree hnd7 h1y hye hze.symm h2z.symm h2f hxf.symm h1x.symm
  · have hnd7 : [w1, x, e, z, w2, f, y].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true, ← ne_eq]
      exact ⟨⟨n1x, n1e, n1z, hne, n1f, n1y⟩, ⟨nxe, nxz, Ne.symm n2x, nxf, nxy⟩,
             ⟨Ne.symm nze, Ne.symm n2e, nef, Ne.symm nye⟩, ⟨Ne.symm n2z, nzf, Ne.symm nyz⟩,
             ⟨n2f, n2y⟩, Ne.symm nyf⟩
    exact c7 hfree hnd7 h1x hxe hze.symm h2z.symm h2f hyf.symm h1y.symm
private theorem k5e_ge3_cases {a b c d u w : V} (hnd : [a, b, c, d, u].Nodup)
    (hnot3 : ¬ (G.Adj w a ∧ G.Adj w b ∧ G.Adj w c))
    (h3 : 3 ≤ dS G {a, b, c, d, u} w) :
    (G.Adj w d ∧ G.Adj w u ∧ (G.Adj w a ∨ G.Adj w b ∨ G.Adj w c)) ∨
    ((G.Adj w d ∨ G.Adj w u) ∧
      ((G.Adj w a ∧ G.Adj w b) ∨ (G.Adj w a ∧ G.Adj w c) ∨ (G.Adj w b ∧ G.Adj w c))) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true, ← ne_eq] at hnd
  rcases hnd with ⟨⟨nab, nac, nad, nau⟩, ⟨nbc, nbd, nbu⟩, ⟨ncd, ncu⟩, ndu⟩
  rw [dS_eq_sum] at h3
  rw [Finset.sum_insert (by simp [nab, nac, nad, nau]),
      Finset.sum_insert (by simp [nbc, nbd, nbu]),
      Finset.sum_insert (by simp [ncd, ncu]),
      Finset.sum_insert (by simp [ndu]),
      Finset.sum_singleton] at h3
  by_cases ha : G.Adj w a <;> by_cases hb : G.Adj w b <;> by_cases hc : G.Adj w c <;>
    by_cases hd : G.Adj w d <;> by_cases hu : G.Adj w u <;> simp_all
private theorem k5e_ge4_du {a b c d u w : V} (hnd : [a, b, c, d, u].Nodup)
    (hnot3 : ¬ (G.Adj w a ∧ G.Adj w b ∧ G.Adj w c))
    (h4 : 4 ≤ dS G {a, b, c, d, u} w) :
    dS G {a, b, c, d, u} w = 4 ∧ G.Adj w d ∧ G.Adj w u := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true, ← ne_eq] at hnd
  rcases hnd with ⟨⟨nab, nac, nad, nau⟩, ⟨nbc, nbd, nbu⟩, ⟨ncd, ncu⟩, ndu⟩
  rw [dS_eq_sum] at h4 ⊢
  rw [Finset.sum_insert (by simp [nab, nac, nad, nau]),
      Finset.sum_insert (by simp [nbc, nbd, nbu]),
      Finset.sum_insert (by simp [ncd, ncu]),
      Finset.sum_insert (by simp [ndu]),
      Finset.sum_singleton] at h4 ⊢
  by_cases ha : G.Adj w a <;> by_cases hb : G.Adj w b <;> by_cases hc : G.Adj w c <;>
    by_cases hd : G.Adj w d <;> by_cases hu : G.Adj w u <;> simp_all
private theorem k4_ge3_cases {a b c d w : V} (hnd : [a, b, c, d].Nodup)
    (h3 : 3 ≤ dS G {a, b, c, d} w) :
    (G.Adj w a ∧ G.Adj w b ∧ G.Adj w c) ∨
    (G.Adj w a ∧ G.Adj w b ∧ G.Adj w d) ∨
    (G.Adj w a ∧ G.Adj w c ∧ G.Adj w d) ∨
    (G.Adj w b ∧ G.Adj w c ∧ G.Adj w d) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true, ← ne_eq] at hnd
  rcases hnd with ⟨⟨nab, nac, nad⟩, ⟨nbc, nbd⟩, ncd⟩
  rw [dS_eq_sum] at h3
  rw [Finset.sum_insert (by simp [nab, nac, nad]),
      Finset.sum_insert (by simp [nbc, nbd]),
      Finset.sum_insert (by simp [ncd]),
      Finset.sum_singleton] at h3
  by_cases ha : G.Adj w a <;> by_cases hb : G.Adj w b <;>
    by_cases hc : G.Adj w c <;> by_cases hd : G.Adj w d <;> simp_all
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem nodup5_mk {x1 x2 x3 x4 x5 : V}
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h14 : x1 ≠ x4) (h15 : x1 ≠ x5)
    (h23 : x2 ≠ x3) (h24 : x2 ≠ x4) (h25 : x2 ≠ x5)
    (h34 : x3 ≠ x4) (h35 : x3 ≠ x5) (h45 : x4 ≠ x5) : [x1, x2, x3, x4, x5].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true, ← ne_eq]
  exact ⟨⟨h12, h13, h14, h15⟩, ⟨h23, h24, h25⟩, ⟨h34, h35⟩, h45⟩
theorem no_K5e {S : Finset V} (hfree : ¬ cycleGraph 7 ⊑ G) (hdeg : ∀ v ∈ S, 6 ≤ dS G S v)
    (hn : S.card ≤ 25) {a b c d u : V} (hk : IsK5e G S a b c d u) : False := by
  obtain ⟨haS, hbS, hcS, hdS, huS, hnd, hab, hac, hbc, had, hbd, hcd, hau, hbu, hcu⟩ := hk
  set H : Finset V := {a, b, c, d, u}
  have hHS : H ⊆ S := by
    intro v hv; simp only [H, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hH5 : H.card = 5 := card_five hnd
  have hnd' := hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true, ← ne_eq] at hnd'
  rcases hnd' with ⟨⟨nab, nac, nad, nau⟩, ⟨nbc, nbd, nbu⟩, ⟨ncd, ncu⟩, ndu⟩
  have hndu : ¬ G.Adj d u := by
    intro hdu
    apply no_K5 hfree hdeg hn (K := H) ⟨hHS, ?_⟩ hH5
    intro x hx y hy hxy
    simp only [H, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact absurd rfl hxy | assumption | exact SimpleGraph.Adj.symm ‹_›
  have hnot3 : ∀ w ∈ S \ H, ¬ (G.Adj w a ∧ G.Adj w b ∧ G.Adj w c) := by
    intro w hw ⟨hwa, hwb, hwc⟩
    have hwS := (Finset.mem_sdiff.mp hw).1
    have hwH := (Finset.mem_sdiff.mp hw).2
    simp only [H, Finset.mem_insert, Finset.mem_singleton, not_or] at hwH
    have hsub : ({d, u, w} : Finset V) ⊆ S.filter (fun v => G.Adj v a ∧ G.Adj v b ∧ G.Adj v c) := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hdS, had.symm, hbd.symm, hcd.symm⟩
      · exact Finset.mem_filter.mpr ⟨huS, hau.symm, hbu.symm, hcu.symm⟩
      · exact Finset.mem_filter.mpr ⟨hwS, hwa, hwb, hwc⟩
    have hc3 : ({d, u, w} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [ndu, Ne.symm hwH.2.2.2.1]),
          Finset.card_insert_of_notMem (by simp [Ne.symm hwH.2.2.2.2]), Finset.card_singleton]
    have hle := Finset.card_le_card hsub
    exact no_tri_apex3 hfree hdeg hn haS hbS hcS hab hbc hac (by omega)
  have huniq3 : ∀ w1 ∈ S \ H, ∀ w2 ∈ S \ H, 3 ≤ dS G H w1 → 3 ≤ dS G H w2 → w1 = w2 := by
    intro w1 hw1 w2 hw2 h31 h32
    by_contra hne
    have hw1S := (Finset.mem_sdiff.mp hw1).1
    have hw2S := (Finset.mem_sdiff.mp hw2).1
    have hw1H := (Finset.mem_sdiff.mp hw1).2
    have hw2H := (Finset.mem_sdiff.mp hw2).2
    have c1 := k5e_ge3_cases (G := G) hnd (hnot3 w1 hw1) h31
    have c2 := k5e_ge3_cases (G := G) hnd (hnot3 w2 hw2) h32
    have call_du_two : ∀ (v1 v2 : V), v1 ∉ H → v2 ∉ H → v1 ≠ v2 →
        (G.Adj v1 d ∧ G.Adj v1 u ∧ (G.Adj v1 a ∨ G.Adj v1 b ∨ G.Adj v1 c)) →
        ((G.Adj v2 d ∨ G.Adj v2 u) ∧
          ((G.Adj v2 a ∧ G.Adj v2 b) ∨ (G.Adj v2 a ∧ G.Adj v2 c) ∨ (G.Adj v2 b ∧ G.Adj v2 c))) →
        False := by
      intro v1 v2 hv1 hv2 hvn ⟨h1d, h1u, h1t⟩ ⟨h2e, h2p⟩
      rcases h2e with h2d | h2u <;> rcases h2p with ⟨h2a, h2b⟩ | ⟨h2a, h2c⟩ | ⟨h2b, h2c⟩
      · exact k5e_no_du_two hfree (x := c) (y := a) (z := b) (e := d) (f := u)
          (nodup5_mk nac.symm nbc.symm ncd ncu nab nad nau nbd nbu ndu)
          hac.symm hbc.symm had hbd hcu hbu
          (by intro h; apply hv1; simp only [H, Finset.mem_insert, Finset.mem_singleton] at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp)
          (by intro h; apply hv2; simp only [H, Finset.mem_insert, Finset.mem_singleton] at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp)
          hvn h1u h2d (Or.elim h1t (fun h => Or.inr (Or.inl h)) (fun h => Or.elim h (fun h => Or.inr (Or.inr h)) Or.inl)) h2a h2b
      · exact k5e_no_du_two hfree (x := b) (y := a) (z := c) (e := d) (f := u)
          (nodup5_mk nab.symm nbc nbd nbu nac nad nau ncd ncu ndu)
          hab.symm hbc had hcd hbu hcu
          (by intro h; apply hv1; simp only [H, Finset.mem_insert, Finset.mem_singleton] at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp)
          (by intro h; apply hv2; simp only [H, Finset.mem_insert, Finset.mem_singleton] at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp)
          hvn h1u h2d (Or.elim h1t (fun h => Or.inr (Or.inl h)) (fun h => Or.elim h Or.inl (fun h => Or.inr (Or.inr h)))) h2a h2c
      · exact k5e_no_du_two hfree (x := a) (y := b) (z := c) (e := d) (f := u)
          hnd hab hac hbd hcd hau hcu hv1 hv2 hvn h1u h2d h1t h2b h2c
      · exact k5e_no_du_two hfree (x := c) (y := a) (z := b) (e := u) (f := d)
          (nodup5_mk nac.symm nbc.symm ncu ncd nab nau nad nbu nbd ndu.symm)
          hac.symm hbc.symm hau hbu hcd hbd
          (by intro h; apply hv1; simp only [H, Finset.mem_insert, Finset.mem_singleton] at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp)
          (by intro h; apply hv2; simp only [H, Finset.mem_insert, Finset.mem_singleton] at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp)
          hvn h1d h2u (Or.elim h1t (fun h => Or.inr (Or.inl h)) (fun h => Or.elim h (fun h => Or.inr (Or.inr h)) Or.inl)) h2a h2b
      · exact k5e_no_du_two hfree (x := b) (y := a) (z := c) (e := u) (f := d)
          (nodup5_mk nab.symm nbc nbu nbd nac nau nad ncu ncd ndu.symm)
          hab.symm hbc hau hcu hbd hcd
          (by intro h; apply hv1; simp only [H, Finset.mem_insert, Finset.mem_singleton] at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp)
          (by intro h; apply hv2; simp only [H, Finset.mem_insert, Finset.mem_singleton] at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp)
          hvn h1d h2u (Or.elim h1t (fun h => Or.inr (Or.inl h)) (fun h => Or.elim h Or.inl (fun h => Or.inr (Or.inr h)))) h2a h2c
      · exact k5e_no_du_two hfree (x := a) (y := b) (z := c) (e := u) (f := d)
          (nodup5_mk nab nac nau nad nbc nbu nbd ncu ncd ndu.symm)
          hab hac hbu hcu had hcd
          (by intro h; apply hv1; simp only [H, Finset.mem_insert, Finset.mem_singleton] at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp)
          (by intro h; apply hv2; simp only [H, Finset.mem_insert, Finset.mem_singleton] at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp)
          hvn h1d h2u h1t h2b h2c
    rcases c1 with h1du | ⟨h1e, h1p⟩
    · rcases c2 with h2du | h2t
      · exact k5e_no_two_du hfree hnd hab hac hbc had hbd hcd hw1H hw2H hne
          h1du.2.1 h2du.1 h2du.2.1 h1du.2.2 h2du.2.2
      · exact call_du_two w1 w2 hw1H hw2H hne h1du h2t
    · rcases c2 with h2du | h2t
      · exact call_du_two w2 w1 hw2H hw1H (Ne.symm hne) h2du ⟨h1e, h1p⟩
      · rcases h1e with h1d | h1u <;> rcases h1p with ⟨h1a, h1b⟩ | ⟨h1a, h1c⟩ | ⟨h1b, h1c⟩
        · exact k5e_no_two_two hfree hdeg hn haS hbS hcS hdS hw1S hw2S hnd
            hab hac hbc had hbd hcd hau hbu hcu hw1H hw2H hne h1d h1a h1b h2t
        · exact k5e_no_two_two hfree hdeg hn haS hcS hbS hdS hw1S hw2S
            (nodup5_mk nac nab nad nau nbc.symm ncd ncu nbd nbu ndu)
            hac hab hbc.symm had hcd hbd hau hcu hbu
            (by intro h; apply hw1H; simp only [H, Finset.mem_insert, Finset.mem_singleton] at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp)
            (by intro h; apply hw2H; simp only [H, Finset.mem_insert, Finset.mem_singleton] at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp)
            hne h1d h1a h1c ⟨h2t.1, by rcases h2t.2 with ⟨x,y⟩ | ⟨x,y⟩ | ⟨x,y⟩; exact Or.inr (Or.inl ⟨x,y⟩); exact Or.inl ⟨x,y⟩; exact Or.inr (Or.inr ⟨y,x⟩)⟩
        · exact k5e_no_two_two hfree hdeg hn hbS hcS haS hdS hw1S hw2S
            (nodup5_mk nbc nab.symm nbd nbu nac.symm ncd ncu nad nau ndu)
            hbc hab.symm hac.symm hbd hcd had hbu hcu hau
            (by intro h; apply hw1H; simp only [H, Finset.mem_insert, Finset.mem_singleton] at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp)
            (by intro h; apply hw2H; simp only [H, Finset.mem_insert, Finset.mem_singleton] at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp)
            hne h1d h1b h1c ⟨h2t.1, by rcases h2t.2 with ⟨x,y⟩ | ⟨x,y⟩ | ⟨x,y⟩; exact Or.inr (Or.inl ⟨y,x⟩); exact Or.inr (Or.inr ⟨y,x⟩); exact Or.inl ⟨x,y⟩⟩
        · exact k5e_no_two_two hfree hdeg hn haS hbS hcS huS hw1S hw2S
            (nodup5_mk nab nac nau nad nbc nbu nbd ncu ncd ndu.symm)
            hab hac hbc hau hbu hcu had hbd hcd
            (by intro h; apply hw1H; simp only [H, Finset.mem_insert, Finset.mem_singleton] at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp)
            (by intro h; apply hw2H; simp only [H, Finset.mem_insert, Finset.mem_singleton] at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp)
            hne h1u h1a h1b ⟨h2t.1.symm, h2t.2⟩
        · exact k5e_no_two_two hfree hdeg hn haS hcS hbS huS hw1S hw2S
            (nodup5_mk nac nab nau nad nbc.symm ncu ncd nbu nbd ndu.symm)
            hac hab hbc.symm hau hcu hbu had hcd hbd
            (by intro h; apply hw1H; simp only [H, Finset.mem_insert, Finset.mem_singleton] at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp)
            (by intro h; apply hw2H; simp only [H, Finset.mem_insert, Finset.mem_singleton] at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp)
            hne h1u h1a h1c ⟨h2t.1.symm, by rcases h2t.2 with ⟨x,y⟩ | ⟨x,y⟩ | ⟨x,y⟩; exact Or.inr (Or.inl ⟨x,y⟩); exact Or.inl ⟨x,y⟩; exact Or.inr (Or.inr ⟨y,x⟩)⟩
        · exact k5e_no_two_two hfree hdeg hn hbS hcS haS huS hw1S hw2S
            (nodup5_mk nbc nab.symm nbu nbd nac.symm ncu ncd nau nad ndu.symm)
            hbc hab.symm hac.symm hbu hcu hau hbd hcd had
            (by intro h; apply hw1H; simp only [H, Finset.mem_insert, Finset.mem_singleton] at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp)
            (by intro h; apply hw2H; simp only [H, Finset.mem_insert, Finset.mem_singleton] at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp)
            hne h1u h1b h1c ⟨h2t.1.symm, by rcases h2t.2 with ⟨x,y⟩ | ⟨x,y⟩ | ⟨x,y⟩; exact Or.inr (Or.inl ⟨y,x⟩); exact Or.inr (Or.inr ⟨y,x⟩); exact Or.inl ⟨x,y⟩⟩
  set M : Finset V := (S \ H).filter (fun w => 2 ≤ dS G H w)
  let C : V → Finset V := fun p => (S \ H).filter (fun w => dS G H w = 1 ∧ G.Adj p w)
  set I : Finset V := H.filter (fun p => (C p).Nonempty)
  classical
  let rep : V → V := fun p => if hp : p ∈ I then (Finset.mem_filter.mp hp).2.choose else p
  have hrep_mem : ∀ p ∈ I, rep p ∈ C p := fun p hp => by
    simp only [rep, dif_pos hp]; exact (Finset.mem_filter.mp hp).2.choose_spec
  have hrep_O : ∀ p ∈ I, rep p ∈ S \ H := fun p hp => (Finset.mem_filter.mp (hrep_mem p hp)).1
  have hrep_d1 : ∀ p ∈ I, dS G H (rep p) = 1 := fun p hp => (Finset.mem_filter.mp (hrep_mem p hp)).2.1
  have hrep_adj : ∀ p ∈ I, G.Adj (rep p) p := fun p hp => (Finset.mem_filter.mp (hrep_mem p hp)).2.2.symm
  have hp34 : ∀ p ∈ H, ∀ q ∈ H, p ≠ q → Path3H G H p q ∧ Path4H G H p q :=
    fun p hp q hq hpq => k5e_p34 hnd hab hac hbc had hbd hcd hau hbu hcu hp hq hpq
  have hdisj_att : ∀ w1 ∈ S \ H, ∀ w2 ∈ S \ H, w1 ≠ w2 →
      ∀ p ∈ H, ∀ q ∈ H, p ≠ q → G.Adj w1 p → G.Adj w2 q →
      Disjoint (ball G S H w1) (ball G S H w2) := by
    intro w1 hw1 w2 hw2 hne p hp q hq hpq h1 h2
    have := hp34 p hp q hq hpq
    exact disjoint_ball_of_path34 hfree hw1 hw2 hne hp hq h1 h2 this.1 this.2
  have hdisj_MM : ∀ w1 ∈ M, ∀ w2 ∈ M, w1 ≠ w2 → Disjoint (ball G S H w1) (ball G S H w2) := by
    intro w1 hw1 w2 hw2 hne
    obtain ⟨hw1O, hd1⟩ := Finset.mem_filter.mp hw1
    obtain ⟨hw2O, hd2⟩ := Finset.mem_filter.mp hw2
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (show 0 < (H.filter (G.Adj w1)).card by unfold dS at hd1; omega)
    obtain ⟨hpH, h1p⟩ := Finset.mem_filter.mp hp
    have hq_ex : ∃ q ∈ H.filter (G.Adj w2), q ≠ p := by
      by_contra hall; push Not at hall
      have := Finset.card_le_card (show H.filter (G.Adj w2) ⊆ {p} from fun q hq => Finset.mem_singleton.mpr (hall q hq))
      unfold dS at hd2; simp at this; omega
    obtain ⟨q, hq, hqp⟩ := hq_ex
    obtain ⟨hqH, h2q⟩ := Finset.mem_filter.mp hq
    exact hdisj_att w1 hw1O w2 hw2O hne p hpH q hqH hqp.symm h1p h2q
  have hdisj_II : ∀ p ∈ I, ∀ q ∈ I, p ≠ q → Disjoint (ball G S H (rep p)) (ball G S H (rep q)) := by
    intro p hp q hq hpq
    have hne : rep p ≠ rep q := by
      intro e
      have hsub : ({p, q} : Finset V) ⊆ H.filter (G.Adj (rep p)) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hxp | hxq
        · rw [hxp]; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, hrep_adj p hp⟩
        · rw [hxq]; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).1, e ▸ hrep_adj q hq⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_pair hpq] at this
      have hd1 := hrep_d1 p hp
      unfold dS at hd1; omega
    exact hdisj_att (rep p) (hrep_O p hp) (rep q) (hrep_O q hq) hne
      p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1 hpq (hrep_adj p hp) (hrep_adj q hq)
  have hdisj_MI : ∀ w ∈ M, ∀ p ∈ I, Disjoint (ball G S H w) (ball G S H (rep p)) := by
    intro w hw p hp
    obtain ⟨hwO, hdw⟩ := Finset.mem_filter.mp hw
    have hne : w ≠ rep p := fun e => by have := hrep_d1 p hp; rw [← e] at this; omega
    have hq_ex : ∃ q ∈ H.filter (G.Adj w), q ≠ p := by
      by_contra hall; push Not at hall
      have := Finset.card_le_card (show H.filter (G.Adj w) ⊆ {p} from fun q hq => Finset.mem_singleton.mpr (hall q hq))
      unfold dS at hdw; simp at this; omega
    obtain ⟨q, hq, hqp⟩ := hq_ex
    obtain ⟨hqH, hwq⟩ := Finset.mem_filter.mp hq
    exact hdisj_att w hwO (rep p) (hrep_O p hp) hne q hqH p (Finset.mem_filter.mp hp).1 hqp hwq (hrep_adj p hp)
  have htot : H.card + ∑ w ∈ M, (ball G S H w).card + ∑ p ∈ I, (ball G S H (rep p)).card ≤ S.card := by
    set BM := M.biUnion (fun w => ball G S H w)
    set BI := I.biUnion (fun p => ball G S H (rep p))
    have hBMsub : BM ⊆ S \ H := Finset.biUnion_subset.mpr (fun w hw => ball_sub (Finset.mem_filter.mp hw).1)
    have hBIsub : BI ⊆ S \ H := Finset.biUnion_subset.mpr (fun p hp => ball_sub (hrep_O p hp))
    have hMBI : Disjoint BM BI := Finset.disjoint_left.mpr (fun z hzM hzI => by
      obtain ⟨w, hw, hzw⟩ := Finset.mem_biUnion.mp hzM
      obtain ⟨p, hp, hzp⟩ := Finset.mem_biUnion.mp hzI
      exact Finset.disjoint_left.mp (hdisj_MI w hw p hp) hzw hzp)
    have hHBI : Disjoint H (BM ∪ BI) := Finset.disjoint_sdiff.mono_right (Finset.union_subset hBMsub hBIsub)
    have hsub : H ∪ (BM ∪ BI) ⊆ S := Finset.union_subset hHS ((Finset.union_subset hBMsub hBIsub).trans Finset.sdiff_subset)
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hHBI, Finset.card_union_of_disjoint hMBI,
        Finset.card_biUnion hdisj_MM, Finset.card_biUnion hdisj_II] at h1
    omega
  have hd_H : ∀ p ∈ H, dS G H p = if p = d ∨ p = u then 3 else 4 := by
    intro p hp
    rw [dS_eq_sum]
    rw [Finset.sum_insert (by simp [nab, nac, nad, nau]),
        Finset.sum_insert (by simp [nbc, nbd, nbu]),
        Finset.sum_insert (by simp [ncd, ncu]),
        Finset.sum_insert (by simp [ndu]), Finset.sum_singleton]
    simp only [H, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · simp [SimpleGraph.irrefl, hab, hac, had, hau, nad, nau]
    · simp [SimpleGraph.irrefl, hab.symm, hbc, hbd, hbu, nbd, nbu]
    · simp [SimpleGraph.irrefl, hac.symm, hbc.symm, hcd, hcu, ncd, ncu]
    · simp [SimpleGraph.irrefl, had.symm, hbd.symm, hcd.symm, hndu]
    · have hnud : ¬ G.Adj p d := fun h => hndu h.symm
      simp [SimpleGraph.irrefl, hau.symm, hbu.symm, hcu.symm, hnud]
  have hslot : ∀ p ∈ H,
      (if p = d ∨ p = u then 3 else 2) ≤
      dS G M p + if p ∈ I then (if p = d ∨ p = u then 3 else 2) else 0 := by
    intro p hp
    by_cases hpI : p ∈ I
    · simp [hpI]
    · simp only [hpI, if_false, add_zero]
      have h1 := dS_split (G := G) hHS p
      have h2 := hdeg p (hHS hp)
      have h3 := hd_H p hp
      have hsub : (S \ H).filter (G.Adj p) ⊆ M.filter (G.Adj p) := by
        intro w hw
        obtain ⟨hwO, hpw⟩ := Finset.mem_filter.mp hw
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hwO, ?_⟩, hpw⟩
        have hd1 : 1 ≤ dS G H w := Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hpw.symm⟩⟩
        by_contra hlt
        exact hpI (Finset.mem_filter.mpr ⟨hp, ⟨w, Finset.mem_filter.mpr ⟨hwO, by omega, hpw⟩⟩⟩)
      have h4 := Finset.card_le_card hsub
      unfold dS at h1 h2 h3 h4 ⊢
      split_ifs at h3 ⊢ <;> omega
  have hdouble : ∑ p ∈ H, dS G M p = ∑ w ∈ M, dS G H w := by
    simp only [dS_eq_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun w _ => Finset.sum_congr rfl (fun p _ => ?_))
    by_cases h : G.Adj p w
    · simp [h, h.symm]
    · have h' : ¬ G.Adj w p := fun e => h e.symm; simp [h, h']
  have hBI : ∀ p ∈ I, 12 ≤ 2 * (ball G S H (rep p)).card := by
    intro p hp
    have h1 := ball_card hHS (hdeg (rep p) (Finset.sdiff_subset (hrep_O p hp)))
    have h2 := hrep_d1 p hp
    omega
  set M3 : Finset V := M.filter (fun w => 3 ≤ dS G H w)
  have hM3_le1 : M3.card ≤ 1 := Finset.card_le_one.mpr (fun w1 hw1 w2 hw2 => by
    obtain ⟨hw1M, h31⟩ := Finset.mem_filter.mp hw1
    obtain ⟨hw2M, h32⟩ := Finset.mem_filter.mp hw2
    exact huniq3 w1 (Finset.mem_filter.mp hw1M).1 w2 (Finset.mem_filter.mp hw2M).1 h31 h32)
  have hBM2 : ∀ w ∈ M \ M3, 5 * dS G H w ≤ 2 * (ball G S H w).card := by
    intro w hw
    obtain ⟨hwM, hw3⟩ := Finset.mem_sdiff.mp hw
    obtain ⟨hwO, hd2⟩ := Finset.mem_filter.mp hwM
    have hlt3 : dS G H w < 3 := by
      by_contra hge; exact hw3 (Finset.mem_filter.mpr ⟨hwM, by omega⟩)
    have h1 := ball_card hHS (hdeg w (Finset.sdiff_subset hwO))
    omega
  have hper_p : ∀ p ∈ H,
      5 * (if p = d ∨ p = u then 3 else 2) ≤
      5 * dS G M p + (if p ∈ I then 2 * (ball G S H (rep p)).card else 0) +
      (if (p = d ∨ p = u) ∧ dS G M p = 0 then 3 else 0) := by
    intro p hp
    by_cases hpI : p ∈ I
    · have hbi := hBI p hpI
      by_cases hdu : p = d ∨ p = u
      · by_cases hm0 : dS G M p = 0 <;> simp [hpI, hdu, hm0] <;> omega
      · simp [hpI, hdu]; omega
    · have hs := hslot p hp
      simp only [hpI, if_false, add_zero] at hs ⊢
      split_ifs at hs ⊢ <;> omega
  have hsum_dem : ∑ p ∈ H, (if p = d ∨ p = u then 3 else 2) = 12 := by
    rw [Finset.sum_insert (by simp [nab, nac, nad, nau]),
        Finset.sum_insert (by simp [nbc, nbd, nbu]),
        Finset.sum_insert (by simp [ncd, ncu]),
        Finset.sum_insert (by simp [ndu]), Finset.sum_singleton]
    simp [nad, nau, nbd, nbu, ncd, ncu]
  have hsum_I : ∑ p ∈ H, (if p ∈ I then 2 * (ball G S H (rep p)).card else 0) =
      2 * ∑ p ∈ I, (ball G S H (rep p)).card := by
    rw [← Finset.sum_filter, show H.filter (fun p => p ∈ I) = I from by ext p; simp [I], ← Finset.mul_sum]
  have hsum_p := Finset.sum_le_sum hper_p
  rw [← Finset.mul_sum, hsum_dem, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, hdouble, hsum_I] at hsum_p
  have hdef_eq : ∑ p ∈ H, (if (p = d ∨ p = u) ∧ dS G M p = 0 then 3 else 0) =
      (if dS G M d = 0 then 3 else 0) + (if dS G M u = 0 then 3 else 0) := by
    rw [Finset.sum_insert (by simp [nab, nac, nad, nau]),
        Finset.sum_insert (by simp [nbc, nbd, nbu]),
        Finset.sum_insert (by simp [ncd, ncu]),
        Finset.sum_insert (by simp [ndu]), Finset.sum_singleton]
    simp [nad, nau, nbd, nbu, ncd, ncu]
  rw [hdef_eq] at hsum_p
  rcases Finset.eq_empty_or_nonempty M3 with hM3e | ⟨w0, hw0⟩
  · have hM2 : M \ M3 = M := by simp [hM3e]
    have hbm : 5 * ∑ w ∈ M, dS G H w ≤ 2 * ∑ w ∈ M, (ball G S H w).card := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum (fun w hw => hBM2 w (by rwa [hM2]))
    have hdef6 : (if dS G M d = 0 then 3 else 0) + (if dS G M u = 0 then 3 else 0) ≤ 6 := by
      split_ifs <;> omega
    omega
  · have hM3s : M3 = {w0} := by
      ext x; simp only [Finset.mem_singleton]
      exact ⟨fun hx => Finset.card_le_one.mp hM3_le1 x hx w0 hw0, fun e => e ▸ hw0⟩
    have hw0M : w0 ∈ M := (Finset.mem_filter.mp hw0).1
    have hw0O : w0 ∈ S \ H := (Finset.mem_filter.mp hw0M).1
    have hw0_3 : 3 ≤ dS G H w0 := (Finset.mem_filter.mp hw0).2
    have hbm_rest : 5 * ∑ w ∈ M.erase w0, dS G H w ≤ 2 * ∑ w ∈ M.erase w0, (ball G S H w).card := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum (fun w hw => hBM2 w (by
        rw [hM3s, Finset.sdiff_singleton_eq_erase]; exact hw))
    have hsum_M_d : ∑ w ∈ M, dS G H w = dS G H w0 + ∑ w ∈ M.erase w0, dS G H w :=
      (Finset.add_sum_erase M _ hw0M).symm
    have hsum_M_b : ∑ w ∈ M, (ball G S H w).card = (ball G S H w0).card + ∑ w ∈ M.erase w0, (ball G S H w).card :=
      (Finset.add_sum_erase M _ hw0M).symm
    have hbw0 := ball_card hHS (hdeg w0 (Finset.sdiff_subset hw0O))
    by_cases h4 : 4 ≤ dS G H w0
    · obtain ⟨hd4, hwd, hwu⟩ := k5e_ge4_du (G := G) hnd (hnot3 w0 hw0O) h4
      change dS G H w0 = 4 at hd4
      have hdm_d : 0 < dS G M d := Finset.card_pos.mpr ⟨w0, Finset.mem_filter.mpr ⟨hw0M, hwd.symm⟩⟩
      have hdm_u : 0 < dS G M u := Finset.card_pos.mpr ⟨w0, Finset.mem_filter.mpr ⟨hw0M, hwu.symm⟩⟩
      have hdef0 : (if dS G M d = 0 then 3 else 0) + (if dS G M u = 0 then 3 else 0) = 0 := by
        simp [Nat.ne_of_gt hdm_d, Nat.ne_of_gt hdm_u]
      omega
    · have hd3 : dS G H w0 = 3 := by omega
      have hdu_w0 : G.Adj w0 d ∨ G.Adj w0 u := by
        rcases k5e_ge3_cases (G := G) hnd (hnot3 w0 hw0O) hw0_3 with h | h
        · exact Or.inl h.1
        · exact h.1
      have hdef3 : (if dS G M d = 0 then 3 else 0) + (if dS G M u = 0 then 3 else 0) ≤ 3 := by
        rcases hdu_w0 with hwd | hwu
        · have hdm : 0 < dS G M d := Finset.card_pos.mpr ⟨w0, Finset.mem_filter.mpr ⟨hw0M, hwd.symm⟩⟩
          simp [Nat.ne_of_gt hdm]; split_ifs <;> omega
        · have hdm : 0 < dS G M u := Finset.card_pos.mpr ⟨w0, Finset.mem_filter.mpr ⟨hw0M, hwu.symm⟩⟩
          simp [Nat.ne_of_gt hdm]; split_ifs <;> omega
      omega
theorem mindeg_le2_nbhd {S U : Finset V} (hfree : ¬ cycleGraph 7 ⊑ G)
    (hnoK5e : ∀ a b c d u, ¬ IsK5e G S a b c d u)
    {u : V} (hu : u ∈ S) (hUS : U ⊆ S) (hU : U.Nonempty)
    (hUadj : ∀ x ∈ U, G.Adj u x) :
    ∃ w ∈ U, dS G U w ≤ 2 := by
  by_contra hall
  push Not at hall
  have hge3 : ∀ w ∈ U, 3 ≤ dS G U w := fun w hw => hall w hw
  have huU : u ∉ U := fun h => G.loopless.irrefl u (hUadj u h)
  let Plen : ℕ → Prop := fun k =>
    ∃ f : ℕ → V, (∀ i ≤ k, f i ∈ U) ∧ (∀ i ≤ k, ∀ j ≤ k, f i = f j → i = j) ∧
      (∀ i < k, G.Adj (f i) (f (i + 1)))
  have hP0 : Plen 0 := by
    obtain ⟨x0, hx0⟩ := hU
    exact ⟨fun _ => x0, fun i _ => hx0, fun i hi j hj _ => by omega, fun i hi => by omega⟩
  have hnoP5 : ¬ Plen 5 := by
    rintro ⟨f, hfU, hfinj, hfadj⟩
    have hnd : [u, f 0, f 1, f 2, f 3, f 4, f 5].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true, ← ne_eq]
      refine ⟨⟨fun e => huU (e ▸ hfU 0 (by omega)), fun e => huU (e ▸ hfU 1 (by omega)),
               fun e => huU (e ▸ hfU 2 (by omega)), fun e => huU (e ▸ hfU 3 (by omega)),
               fun e => huU (e ▸ hfU 4 (by omega)), fun e => huU (e ▸ hfU 5 (by omega))⟩,
              ⟨fun e => by have := hfinj 0 (by omega) 1 (by omega) e; omega,
               fun e => by have := hfinj 0 (by omega) 2 (by omega) e; omega,
               fun e => by have := hfinj 0 (by omega) 3 (by omega) e; omega,
               fun e => by have := hfinj 0 (by omega) 4 (by omega) e; omega,
               fun e => by have := hfinj 0 (by omega) 5 (by omega) e; omega⟩,
              ⟨fun e => by have := hfinj 1 (by omega) 2 (by omega) e; omega,
               fun e => by have := hfinj 1 (by omega) 3 (by omega) e; omega,
               fun e => by have := hfinj 1 (by omega) 4 (by omega) e; omega,
               fun e => by have := hfinj 1 (by omega) 5 (by omega) e; omega⟩,
              ⟨fun e => by have := hfinj 2 (by omega) 3 (by omega) e; omega,
               fun e => by have := hfinj 2 (by omega) 4 (by omega) e; omega,
               fun e => by have := hfinj 2 (by omega) 5 (by omega) e; omega⟩,
              ⟨fun e => by have := hfinj 3 (by omega) 4 (by omega) e; omega,
               fun e => by have := hfinj 3 (by omega) 5 (by omega) e; omega⟩,
              fun e => by have := hfinj 4 (by omega) 5 (by omega) e; omega⟩
    exact c7 hfree hnd (hUadj (f 0) (hfU 0 (by omega))) (hfadj 0 (by omega)) (hfadj 1 (by omega))
      (hfadj 2 (by omega)) (hfadj 3 (by omega)) (hfadj 4 (by omega)) (hUadj (f 5) (hfU 5 (by omega))).symm
  classical
  set k := Nat.findGreatest Plen 5
  have hPk : Plen k := Nat.findGreatest_spec (m := 0) (Nat.zero_le 5) hP0
  have hk5 : k ≤ 5 := Nat.findGreatest_le 5
  have hk4 : k ≤ 4 := by
    by_contra h; have heq : k = 5 := by omega
    exact hnoP5 (heq ▸ hPk)
  have hnoPsucc : ¬ Plen (k + 1) := fun h => by
    have := Nat.le_findGreatest (by omega : k + 1 ≤ 5) h
    omega
  obtain ⟨f, hfU, hfinj, hfadj⟩ := hPk
  have hnb0 : ∀ w ∈ U, G.Adj (f 0) w → ∃ i, 1 ≤ i ∧ i ≤ k ∧ w = f i := by
    intro w hw hfw
    by_contra hnot
    push Not at hnot
    have hnotall : ∀ i ≤ k, w ≠ f i := by
      intro i hi
      by_cases hi0 : i = 0
      · subst hi0; exact (G.ne_of_adj hfw).symm
      · exact hnot i (by omega) hi
    apply hnoPsucc
    refine ⟨fun i => if i = 0 then w else f (i - 1), ?_, ?_, ?_⟩
    · intro i hi; by_cases h0 : i = 0
      · simp [h0, hw]
      · simp [h0, hfU (i - 1) (by omega)]
    · intro i hi j hj e
      by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0 <;> simp only [hi0, hj0, if_true, if_false] at e
      · omega
      · exact absurd e (hnotall (j - 1) (by omega))
      · exact absurd e.symm (hnotall (i - 1) (by omega))
      · have := hfinj (i - 1) (by omega) (j - 1) (by omega) e; omega
    · intro i hi
      by_cases hi0 : i = 0
      · subst hi0; simpa using hfw.symm
      · simp only [hi0, if_false, show i + 1 ≠ 0 by omega, Nat.add_sub_cancel]
        have := hfadj (i - 1) (by omega)
        rwa [show i - 1 + 1 = i by omega] at this
  have hnbk : ∀ w ∈ U, G.Adj (f k) w → ∃ i, i < k ∧ w = f i := by
    intro w hw hfw
    by_contra hnot
    push Not at hnot
    have hnotall : ∀ i ≤ k, w ≠ f i := by
      intro i hi
      by_cases hik : i = k
      · subst hik; exact (G.ne_of_adj hfw).symm
      · exact hnot i (by omega)
    apply hnoPsucc
    refine ⟨fun i => if i ≤ k then f i else w, ?_, ?_, ?_⟩
    · intro i hi; by_cases hle : i ≤ k
      · simp [hle, hfU i hle]
      · simp [hle, hw]
    · intro i hi j hj e
      by_cases hik : i ≤ k <;> by_cases hjk : j ≤ k <;> simp only [hik, hjk, if_true, if_false] at e
      · exact hfinj i hik j hjk e
      · exact absurd e.symm (hnotall i hik)
      · exact absurd e (hnotall j hjk)
      · omega
    · intro i hi
      by_cases hik : i + 1 ≤ k
      · simp only [show i ≤ k by omega, hik, if_true]; exact hfadj i (by omega)
      · have hik' : i = k := by omega
        subst hik'
        simp [hfw]
  have hk3 : 3 ≤ k := by
    have hsub : U.filter (G.Adj (f 0)) ⊆ (Finset.Icc 1 k).image f := by
      intro w hw
      obtain ⟨hwU, hfw⟩ := Finset.mem_filter.mp hw
      obtain ⟨i, hi1, hik, rfl⟩ := hnb0 w hwU hfw
      exact Finset.mem_image.mpr ⟨i, Finset.mem_Icc.mpr ⟨hi1, hik⟩, rfl⟩
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_image_le (f := f) (s := Finset.Icc 1 k)
    have h3 : (Finset.Icc 1 k).card = k := by simp
    have h4 := hge3 (f 0) (hfU 0 (by omega))
    unfold dS at h4; omega
  have hnd_u : ∀ (x0 x1 x2 x3 : ℕ), x0 ≤ k → x1 ≤ k → x2 ≤ k → x3 ≤ k →
      [x0, x1, x2, x3].Nodup → [u, f x0, f x1, f x2, f x3].Nodup := by
    intro x0 x1 x2 x3 h0 h1 h2 h3 hnx
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true, ← ne_eq] at hnx ⊢
    refine ⟨⟨fun e => huU (e ▸ hfU x0 h0), fun e => huU (e ▸ hfU x1 h1),
             fun e => huU (e ▸ hfU x2 h2), fun e => huU (e ▸ hfU x3 h3)⟩,
            ⟨fun e => hnx.1.1 (hfinj x0 h0 x1 h1 e), fun e => hnx.1.2.1 (hfinj x0 h0 x2 h2 e),
             fun e => hnx.1.2.2 (hfinj x0 h0 x3 h3 e)⟩,
            ⟨fun e => hnx.2.1.1 (hfinj x1 h1 x2 h2 e), fun e => hnx.2.1.2 (hfinj x1 h1 x3 h3 e)⟩,
            fun e => hnx.2.2 (hfinj x2 h2 x3 h3 e)⟩
  have hmk : ∀ (x0 x1 x2 x3 : ℕ), x0 ≤ k → x1 ≤ k → x2 ≤ k → x3 ≤ k →
      [x0, x1, x2, x3].Nodup →
      G.Adj (f x0) (f x1) → G.Adj (f x0) (f x2) → G.Adj (f x0) (f x3) →
      G.Adj (f x1) (f x2) → G.Adj (f x1) (f x3) → False := by
    intro x0 x1 x2 x3 h0 h1 h2 h3 hnx e01 e02 e03 e12 e13
    exact hnoK5e u (f x0) (f x1) (f x2) (f x3)
      ⟨hu, hUS (hfU x0 h0), hUS (hfU x1 h1), hUS (hfU x2 h2), hUS (hfU x3 h3),
       hnd_u x0 x1 x2 x3 h0 h1 h2 h3 hnx,
       hUadj _ (hfU x0 h0), hUadj _ (hfU x1 h1), e01,
       hUadj _ (hfU x2 h2), e02, e12, hUadj _ (hfU x3 h3), e03, e13⟩
  rcases Nat.eq_or_lt_of_le hk3 with hk3eq | hk4'
  · have h0sub : U.filter (G.Adj (f 0)) ⊆ {f 1, f 2, f 3} := by
      intro w hw; obtain ⟨hwU, hfw⟩ := Finset.mem_filter.mp hw
      obtain ⟨i, hi1, hi3, rfl⟩ := hnb0 w hwU hfw
      have : i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases this with rfl | rfl | rfl <;> simp
    have h0eq : U.filter (G.Adj (f 0)) = {f 1, f 2, f 3} := by
      apply Finset.eq_of_subset_of_card_le h0sub
      have h4 := hge3 (f 0) (hfU 0 (by omega))
      unfold dS at h4
      have hle : ({f 1, f 2, f 3} : Finset V).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
      omega
    have h02 : G.Adj (f 0) (f 2) := (Finset.mem_filter.mp (h0eq ▸ (by simp : f 2 ∈ ({f 1, f 2, f 3} : Finset V)))).2
    have h03 : G.Adj (f 0) (f 3) := (Finset.mem_filter.mp (h0eq ▸ (by simp : f 3 ∈ ({f 1, f 2, f 3} : Finset V)))).2
    exact hmk 0 2 1 3 (by omega) (by omega) (by omega) (by omega) (by decide)
      h02 (hfadj 0 (by omega)) h03 (hfadj 1 (by omega)).symm (hfadj 2 (by omega))
  · have hk_eq : k = 4 := by omega
    have h0sub : U.filter (G.Adj (f 0)) ⊆ {f 1, f 2, f 3, f 4} := by
      intro w hw; obtain ⟨hwU, hfw⟩ := Finset.mem_filter.mp hw
      obtain ⟨i, hi1, hi4, rfl⟩ := hnb0 w hwU hfw
      have : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> simp
    have h4sub : U.filter (G.Adj (f 4)) ⊆ {f 0, f 1, f 2, f 3} := by
      intro w hw; obtain ⟨hwU, hfw⟩ := Finset.mem_filter.mp hw
      obtain ⟨i, hi4, rfl⟩ := hnbk w hwU (hk_eq.symm ▸ hfw)
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> simp
    have h0_sum : (if G.Adj (f 0) (f 2) then 1 else 0) + (if G.Adj (f 0) (f 3) then 1 else 0) +
        (if G.Adj (f 0) (f 4) then 1 else 0) ≥ 2 := by
      have h1 := hge3 (f 0) (hfU 0 (by omega))
      have h2 : dS G U (f 0) ≤ dS G {f 1, f 2, f 3, f 4} (f 0) := Finset.card_le_card (fun w hw => Finset.mem_filter.mpr ⟨h0sub hw, (Finset.mem_filter.mp hw).2⟩)
      rw [dS_eq_sum (S := {f 1, f 2, f 3, f 4})] at h2
      have hn12 : f 1 ≠ f 2 := fun e => by have := hfinj 1 (by omega) 2 (by omega) e; omega
      have hn13 : f 1 ≠ f 3 := fun e => by have := hfinj 1 (by omega) 3 (by omega) e; omega
      have hn14 : f 1 ≠ f 4 := fun e => by have := hfinj 1 (by omega) 4 (by omega) e; omega
      have hn23 : f 2 ≠ f 3 := fun e => by have := hfinj 2 (by omega) 3 (by omega) e; omega
      have hn24 : f 2 ≠ f 4 := fun e => by have := hfinj 2 (by omega) 4 (by omega) e; omega
      have hn34 : f 3 ≠ f 4 := fun e => by have := hfinj 3 (by omega) 4 (by omega) e; omega
      rw [Finset.sum_insert (by simp [hn12, hn13, hn14]),
          Finset.sum_insert (by simp [hn23, hn24]),
          Finset.sum_insert (by simp [hn34]), Finset.sum_singleton] at h2
      have e01 : G.Adj (f 0) (f 1) := hfadj 0 (by omega)
      simp only [e01, if_true] at h2
      omega
    have h4_sum : (if G.Adj (f 4) (f 0) then 1 else 0) + (if G.Adj (f 4) (f 1) then 1 else 0) +
        (if G.Adj (f 4) (f 2) then 1 else 0) ≥ 2 := by
      have h1 := hge3 (f 4) (hfU 4 (by omega))
      have h2 : dS G U (f 4) ≤ dS G {f 0, f 1, f 2, f 3} (f 4) := Finset.card_le_card (fun w hw => Finset.mem_filter.mpr ⟨h4sub hw, (Finset.mem_filter.mp hw).2⟩)
      rw [dS_eq_sum (S := {f 0, f 1, f 2, f 3})] at h2
      have hn01 : f 0 ≠ f 1 := fun e => by have := hfinj 0 (by omega) 1 (by omega) e; omega
      have hn02 : f 0 ≠ f 2 := fun e => by have := hfinj 0 (by omega) 2 (by omega) e; omega
      have hn03 : f 0 ≠ f 3 := fun e => by have := hfinj 0 (by omega) 3 (by omega) e; omega
      have hn12 : f 1 ≠ f 2 := fun e => by have := hfinj 1 (by omega) 2 (by omega) e; omega
      have hn13 : f 1 ≠ f 3 := fun e => by have := hfinj 1 (by omega) 3 (by omega) e; omega
      have hn23 : f 2 ≠ f 3 := fun e => by have := hfinj 2 (by omega) 3 (by omega) e; omega
      rw [Finset.sum_insert (by simp [hn01, hn02, hn03]),
          Finset.sum_insert (by simp [hn12, hn13]),
          Finset.sum_insert (by simp [hn23]), Finset.sum_singleton] at h2
      have e43 : G.Adj (f 4) (f 3) := (hfadj 3 (by omega)).symm
      simp only [e43, if_true] at h2
      omega
    have e01 := hfadj 0 (by omega)
    have e12 := hfadj 1 (by omega)
    have e23 := hfadj 2 (by omega)
    have e34 := hfadj 3 (by omega)
    by_cases h02 : G.Adj (f 0) (f 2)
    · by_cases h03 : G.Adj (f 0) (f 3)
      · exact hmk 0 2 1 3 (by omega) (by omega) (by omega) (by omega) (by decide) h02 e01 h03 e12.symm e23
      · have h04 : G.Adj (f 0) (f 4) := by by_contra h; simp [h02, h03, h] at h0_sum
        by_cases h42 : G.Adj (f 4) (f 2)
        · exact hmk 0 2 1 4 (by omega) (by omega) (by omega) (by omega) (by decide) h02 e01 h04 e12.symm h42.symm
        · have h41 : G.Adj (f 4) (f 1) := by by_contra h; simp [h04.symm, h, h42] at h4_sum
          exact hmk 0 1 2 4 (by omega) (by omega) (by omega) (by omega) (by decide) e01 h02 h04 e12 h41.symm
    · have h03 : G.Adj (f 0) (f 3) := by by_contra h; simp [h02, h] at h0_sum; split_ifs at h0_sum <;> omega
      have h04 : G.Adj (f 0) (f 4) := by by_contra h; simp [h02, h03, h] at h0_sum
      by_cases h41 : G.Adj (f 4) (f 1)
      · exact hmk 0 4 1 3 (by omega) (by omega) (by omega) (by omega) (by decide) h04 e01 h03 h41 e34.symm
      · have h42 : G.Adj (f 4) (f 2) := by by_contra h; simp [h04.symm, h41, h] at h4_sum
        exact hmk 3 4 0 2 (by omega) (by omega) (by omega) (by omega) (by decide) e34 h03.symm e23.symm h04.symm h42
omit [Fintype V] [DecidableRel G.Adj] in
private theorem k4_paths {a b c d : V} (hnd : [a, b, c, d].Nodup)
    (hab : G.Adj a b) (hac : G.Adj a c) (had : G.Adj a d)
    (hbc : G.Adj b c) (hbd : G.Adj b d) (hcd : G.Adj c d)
    {p q : V} (hp : p ∈ ({a, b, c, d} : Finset V)) (hq : q ∈ ({a, b, c, d} : Finset V))
    (hpq : p ≠ q) :
    G.Adj p q ∧
    (∃ r ∈ ({a, b, c, d} : Finset V), r ≠ p ∧ r ≠ q ∧ G.Adj p r ∧ G.Adj r q) ∧
    Path3H G {a, b, c, d} p q := by
  have hadj : ∀ x ∈ ({a, b, c, d} : Finset V), ∀ y ∈ ({a, b, c, d} : Finset V), x ≠ y → G.Adj x y := by
    intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
    all_goals first | exact absurd rfl hxy | assumption | exact SimpleGraph.Adj.symm ‹_›
  have hrem : (({a, b, c, d} : Finset V).erase p |>.erase q).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpq.symm, hq⟩),
        Finset.card_erase_of_mem hp, card_four hnd]
  obtain ⟨r1, r2, hr12, hset⟩ := Finset.card_eq_two.mp hrem
  have hr1m : r1 ∈ (({a, b, c, d} : Finset V).erase p).erase q := by rw [hset]; simp
  have hr2m : r2 ∈ (({a, b, c, d} : Finset V).erase p).erase q := by rw [hset]; simp
  have hr1q : r1 ≠ q := (Finset.mem_erase.mp hr1m).1
  have hr1p : r1 ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hr1m).2).1
  have hr1K : r1 ∈ ({a, b, c, d} : Finset V) := (Finset.mem_erase.mp (Finset.mem_erase.mp hr1m).2).2
  have hr2q : r2 ≠ q := (Finset.mem_erase.mp hr2m).1
  have hr2p : r2 ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hr2m).2).1
  have hr2K : r2 ∈ ({a, b, c, d} : Finset V) := (Finset.mem_erase.mp (Finset.mem_erase.mp hr2m).2).2
  refine ⟨hadj p hp q hq hpq,
          ⟨r1, hr1K, hr1p, hr1q, hadj p hp r1 hr1K hr1p.symm, hadj r1 hr1K q hq hr1q⟩,
          ⟨r1, r2, hr1K, hr2K, ?_, hadj p hp r1 hr1K hr1p.symm, hadj r1 hr1K r2 hr2K hr12,
           hadj r2 hr2K q hq hr2q⟩⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true, ← ne_eq]
  exact ⟨⟨hr1p.symm, hr2p.symm, hpq⟩, ⟨hr12, hr1q⟩, hr2q⟩
omit [Fintype V] [DecidableRel G.Adj] in
private theorem k4_no_p234 {K : Finset V} (hfree : ¬ cycleGraph 7 ⊑ G)
    {a b c d : V} (hK : K = {a, b, c, d}) (hnd : [a, b, c, d].Nodup)
    (hab : G.Adj a b) (hac : G.Adj a c) (had : G.Adj a d)
    (hbc : G.Adj b c) (hbd : G.Adj b d) (hcd : G.Adj c d)
    {p q : V} (hp : p ∈ K) (hq : q ∈ K) (hpq : p ≠ q) :
    (∀ u1 u2 u3, u1 ∉ K → u2 ∉ K → u3 ∉ K → [u1, u2, u3].Nodup →
      G.Adj u1 p → G.Adj u1 u2 → G.Adj u2 u3 → G.Adj u3 q → False) ∧
    (∀ u1 u2 u3 u4, u1 ∉ K → u2 ∉ K → u3 ∉ K → u4 ∉ K → [u1, u2, u3, u4].Nodup →
      G.Adj u1 p → G.Adj u1 u2 → G.Adj u2 u3 → G.Adj u3 u4 → G.Adj u4 q → False) ∧
    (∀ u1 u2 u3 u4 u5, u1 ∉ K → u2 ∉ K → u3 ∉ K → u4 ∉ K → u5 ∉ K → [u1, u2, u3, u4, u5].Nodup →
      G.Adj u1 p → G.Adj u1 u2 → G.Adj u2 u3 → G.Adj u3 u4 → G.Adj u4 u5 → G.Adj u5 q → False) := by
  subst hK
  obtain ⟨hpq_adj, ⟨r1, hr1K, hr1p, hr1q, hpr1, hr1q_adj⟩, ⟨s1, s2, hs1K, hs2K, hsnd, hps1, hs12, hs2q⟩⟩ :=
    k4_paths hnd hab hac had hbc hbd hcd hp hq hpq
  refine ⟨?_, ?_, ?_⟩
  · intro u1 u2 u3 hu1 hu2 hu3 hndu h1p h12 h23 h3q
    have hnd7 : [u1, u2, u3, q, s2, s1, p].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true, ← ne_eq] at hndu hsnd ⊢
      exact ⟨⟨hndu.1.1, hndu.1.2, fun e => hu1 (e ▸ hq), fun e => hu1 (e ▸ hs2K),
               fun e => hu1 (e ▸ hs1K), fun e => hu1 (e ▸ hp)⟩,
              ⟨hndu.2, fun e => hu2 (e ▸ hq), fun e => hu2 (e ▸ hs2K),
               fun e => hu2 (e ▸ hs1K), fun e => hu2 (e ▸ hp)⟩,
              ⟨fun e => hu3 (e ▸ hq), fun e => hu3 (e ▸ hs2K),
               fun e => hu3 (e ▸ hs1K), fun e => hu3 (e ▸ hp)⟩,
              ⟨Ne.symm hsnd.2.2, Ne.symm hsnd.2.1.2, Ne.symm hsnd.1.2.2⟩,
              ⟨Ne.symm hsnd.2.1.1, Ne.symm hsnd.1.2.1⟩, Ne.symm hsnd.1.1⟩
    exact c7 hfree hnd7 h12 h23 h3q hs2q.symm hs12.symm hps1.symm h1p.symm
  · intro u1 u2 u3 u4 hu1 hu2 hu3 hu4 hndu h1p h12 h23 h34 h4q
    have hnd7 : [u1, u2, u3, u4, q, r1, p].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true, ← ne_eq] at hndu ⊢
      exact ⟨⟨hndu.1.1, hndu.1.2.1, hndu.1.2.2, fun e => hu1 (e ▸ hq), fun e => hu1 (e ▸ hr1K),
               fun e => hu1 (e ▸ hp)⟩,
              ⟨hndu.2.1.1, hndu.2.1.2, fun e => hu2 (e ▸ hq), fun e => hu2 (e ▸ hr1K),
               fun e => hu2 (e ▸ hp)⟩,
              ⟨hndu.2.2, fun e => hu3 (e ▸ hq), fun e => hu3 (e ▸ hr1K), fun e => hu3 (e ▸ hp)⟩,
              ⟨fun e => hu4 (e ▸ hq), fun e => hu4 (e ▸ hr1K), fun e => hu4 (e ▸ hp)⟩,
              ⟨hr1q.symm, hpq.symm⟩, hr1p⟩
    exact c7 hfree hnd7 h12 h23 h34 h4q hr1q_adj.symm hpr1.symm h1p.symm
  · intro u1 u2 u3 u4 u5 hu1 hu2 hu3 hu4 hu5 hndu h1p h12 h23 h34 h45 h5q
    have hnd7 : [u1, u2, u3, u4, u5, q, p].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true, ← ne_eq] at hndu ⊢
      exact ⟨⟨hndu.1.1, hndu.1.2.1, hndu.1.2.2.1, hndu.1.2.2.2,
               fun e => hu1 (e ▸ hq), fun e => hu1 (e ▸ hp)⟩,
              ⟨hndu.2.1.1, hndu.2.1.2.1, hndu.2.1.2.2,
               fun e => hu2 (e ▸ hq), fun e => hu2 (e ▸ hp)⟩,
              ⟨hndu.2.2.1.1, hndu.2.2.1.2, fun e => hu3 (e ▸ hq), fun e => hu3 (e ▸ hp)⟩,
              ⟨hndu.2.2.2, fun e => hu4 (e ▸ hq), fun e => hu4 (e ▸ hp)⟩,
              ⟨fun e => hu5 (e ▸ hq), fun e => hu5 (e ▸ hp)⟩, hpq.symm⟩
    exact c7 hfree hnd7 h12 h23 h34 h45 h5q hpq_adj.symm h1p.symm
private theorem k4_dK_le2 {S : Finset V} (hnoK5e : ∀ x1 x2 x3 x4 x5, ¬ IsK5e G S x1 x2 x3 x4 x5)
    {a b c d : V} (haS : a ∈ S) (hbS : b ∈ S) (hcS : c ∈ S) (hdS : d ∈ S)
    (hnd : [a, b, c, d].Nodup)
    (hab : G.Adj a b) (hac : G.Adj a c) (had : G.Adj a d)
    (hbc : G.Adj b c) (hbd : G.Adj b d) (hcd : G.Adj c d)
    {w : V} (hw : w ∈ S \ {a, b, c, d}) : dS G {a, b, c, d} w ≤ 2 := by
  by_contra h3
  have hwS := (Finset.mem_sdiff.mp hw).1
  have hwK := (Finset.mem_sdiff.mp hw).2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at hwK
  rcases hwK with ⟨nwa, nwb, nwc, nwd⟩
  have hnd' := hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true, ← ne_eq] at hnd'
  rcases hnd' with ⟨⟨nab, nac, nad⟩, ⟨nbc, nbd⟩, ncd⟩
  rcases k4_ge3_cases (G := G) (w := w) hnd (by omega) with ⟨hwa, hwb, hwc⟩ | ⟨hwa, hwb, hwd⟩ |
    ⟨hwa, hwc, hwd⟩ | ⟨hwb, hwc, hwd⟩
  · exact hnoK5e a b c d w ⟨haS, hbS, hcS, hdS, hwS,
      nodup5_mk nab nac nad nwa.symm nbc nbd nwb.symm ncd nwc.symm nwd.symm,
      hab, hac, hbc, had, hbd, hcd, hwa.symm, hwb.symm, hwc.symm⟩
  · exact hnoK5e a b d c w ⟨haS, hbS, hdS, hcS, hwS,
      nodup5_mk nab nad nac nwa.symm nbd nbc nwb.symm ncd.symm nwd.symm nwc.symm,
      hab, had, hbd, hac, hbc, hcd.symm, hwa.symm, hwb.symm, hwd.symm⟩
  · exact hnoK5e a c d b w ⟨haS, hcS, hdS, hbS, hwS,
      nodup5_mk nac nad nab nwa.symm ncd nbc.symm nwc.symm nbd.symm nwd.symm nwb.symm,
      hac, had, hcd, hab, hbc.symm, hbd.symm, hwa.symm, hwc.symm, hwd.symm⟩
  · exact hnoK5e b c d a w ⟨hbS, hcS, hdS, haS, hwS,
      nodup5_mk nbc nbd nab.symm nwb.symm ncd nac.symm nwc.symm nad.symm nwd.symm nwa.symm,
      hbc, hbd, hcd, hab.symm, hac.symm, had.symm, hwb.symm, hwc.symm, hwd.symm⟩
private theorem no_k4_cross_edge {S : Finset V} (hfree : ¬ cycleGraph 7 ⊑ G)
    (hdeg : ∀ v ∈ S, 6 ≤ dS G S v) (hn : S.card ≤ 25)
    (hnoK5e : ∀ x1 x2 x3 x4 x5, ¬ IsK5e G S x1 x2 x3 x4 x5)
    {a b c d u v : V}
    (haS : a ∈ S) (hbS : b ∈ S) (hcS : c ∈ S) (hdS : d ∈ S)
    (hnd : [a, b, c, d].Nodup)
    (hab : G.Adj a b) (hac : G.Adj a c) (had : G.Adj a d)
    (hbc : G.Adj b c) (hbd : G.Adj b d) (hcd : G.Adj c d)
    (huO : u ∈ S \ {a, b, c, d}) (hvO : v ∈ S \ {a, b, c, d})
    (huv : G.Adj u v) (hua : G.Adj u a) (hvb : G.Adj v b) : False := by
  set K : Finset V := {a, b, c, d}
  have hKS : K ⊆ S := by
    intro x hx; simp only [K, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hK4 : K.card = 4 := card_four hnd
  have hnd' := hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true, ← ne_eq] at hnd'
  rcases hnd' with ⟨⟨nab, nac, nad⟩, ⟨nbc, nbd⟩, ncd⟩
  have huS := (Finset.mem_sdiff.mp huO).1
  have huK := (Finset.mem_sdiff.mp huO).2
  have hvS := (Finset.mem_sdiff.mp hvO).1
  have hvK := (Finset.mem_sdiff.mp hvO).2
  have huv_ne : u ≠ v := G.ne_of_adj huv
  have hdK_le2 : ∀ w ∈ S \ K, dS G K w ≤ 2 :=
    fun w hw => k4_dK_le2 hnoK5e haS hbS hcS hdS hnd hab hac had hbc hbd hcd hw
  have nop := fun {p q} (hp : p ∈ K) (hq : q ∈ K) (hpq : p ≠ q) =>
    k4_no_p234 hfree rfl hnd hab hac had hbc hbd hcd hp hq hpq
  set U' : Finset V := ((S \ K).filter (G.Adj u)).erase v
  set V' : Finset V := ((S \ K).filter (G.Adj v)).erase u
  set Wu : Finset V := (S \ K).filter (fun t => t ≠ u ∧ t ≠ v ∧ t ∉ U' ∧ ∃ w ∈ U', G.Adj w t)
  set Wv : Finset V := (S \ K).filter (fun t => t ≠ u ∧ t ≠ v ∧ t ∉ V' ∧ ∃ y ∈ V', G.Adj y t)
  have hU'O : ∀ w ∈ U', w ∈ S \ K := fun w hw => (Finset.mem_filter.mp (Finset.mem_erase.mp hw).2).1
  have hV'O : ∀ y ∈ V', y ∈ S \ K := fun y hy => (Finset.mem_filter.mp (Finset.mem_erase.mp hy).2).1
  have hU'adj : ∀ w ∈ U', G.Adj u w := fun w hw => (Finset.mem_filter.mp (Finset.mem_erase.mp hw).2).2
  have hV'adj : ∀ y ∈ V', G.Adj v y := fun y hy => (Finset.mem_filter.mp (Finset.mem_erase.mp hy).2).2
  have hU'ne : ∀ w ∈ U', w ≠ u ∧ w ≠ v := fun w hw =>
    ⟨(G.ne_of_adj (hU'adj w hw)).symm, (Finset.mem_erase.mp hw).1⟩
  have hV'ne : ∀ y ∈ V', y ≠ u ∧ y ≠ v := fun y hy =>
    ⟨(Finset.mem_erase.mp hy).1, (G.ne_of_adj (hV'adj y hy)).symm⟩
  have hdUV : Disjoint U' V' := Finset.disjoint_left.mpr (fun w hwU hwV =>
    (nop (by simp [K]) (by simp [K]) nab).1 u w v huK (Finset.mem_sdiff.mp (hU'O w hwU)).2 hvK
      (by simp [List.nodup_cons, huv_ne, (hU'ne w hwU).1.symm, (hU'ne w hwU).2])
      hua (hU'adj w hwU) (hV'adj w hwV).symm hvb)
  have hnoUV : ∀ w ∈ U', ∀ y ∈ V', ¬ G.Adj w y := by
    intro w hwU y hyV hwy
    have hwy_ne : w ≠ y := G.ne_of_adj hwy
    exact (nop (by simp [K]) (by simp [K]) nab).2.1 u w y v huK
      (Finset.mem_sdiff.mp (hU'O w hwU)).2 (Finset.mem_sdiff.mp (hV'O y hyV)).2 hvK
      (by simp [List.nodup_cons, huv_ne, (hU'ne w hwU).1.symm, (hU'ne w hwU).2,
                (hV'ne y hyV).1.symm, (hV'ne y hyV).2, hwy_ne])
      hua (hU'adj w hwU) hwy (hV'adj y hyV).symm hvb
  have hdWW : Disjoint Wu Wv := Finset.disjoint_left.mpr (fun t htU htV => by
    obtain ⟨htO, htu, htv, htU', w, hwU, hwt⟩ := Finset.mem_filter.mp htU
    obtain ⟨-, -, -, htV', y, hyV, hyt⟩ := Finset.mem_filter.mp htV
    have hwy : w ≠ y := fun e => Finset.disjoint_left.mp hdUV hwU (e ▸ hyV)
    have htw : t ≠ w := (G.ne_of_adj hwt).symm
    have hty : t ≠ y := (G.ne_of_adj hyt).symm
    exact (nop (by simp [K]) (by simp [K]) nab).2.2 u w t y v huK
      (Finset.mem_sdiff.mp (hU'O w hwU)).2 (Finset.mem_sdiff.mp htO).2
      (Finset.mem_sdiff.mp (hV'O y hyV)).2 hvK
      (by simp [List.nodup_cons, huv_ne, (hU'ne w hwU).1.symm, (hU'ne w hwU).2,
                (hV'ne y hyV).1.symm, (hV'ne y hyV).2, htu.symm, htv, htw.symm, hty, hwy])
      hua (hU'adj w hwU) hwt hyt.symm (hV'adj y hyV).symm hvb)
  have hNK_U : ∀ z ∈ U' ∪ Wu, ∀ p ∈ K, ∀ q ∈ K, p ≠ q → G.Adj v q → ¬ G.Adj z p := by
    intro z hz p hp q hq hpq hvq hzp
    rcases Finset.mem_union.mp hz with hzU | hzW
    · exact (nop hp hq hpq).1 z u v (Finset.mem_sdiff.mp (hU'O z hzU)).2 huK hvK
        (by simp [List.nodup_cons, (hU'ne z hzU).1, (hU'ne z hzU).2, huv_ne])
        hzp (hU'adj z hzU).symm huv hvq
    · obtain ⟨hzO, hzu, hzv, -, w, hwU, hwz⟩ := Finset.mem_filter.mp hzW
      have hzw : z ≠ w := (G.ne_of_adj hwz).symm
      exact (nop hp hq hpq).2.1 z w u v (Finset.mem_sdiff.mp hzO).2
        (Finset.mem_sdiff.mp (hU'O w hwU)).2 huK hvK
        (by simp [List.nodup_cons, hzw, hzu, hzv, (hU'ne w hwU).1, (hU'ne w hwU).2, huv_ne])
        hzp hwz.symm (hU'adj w hwU).symm huv hvq
  have hNK_V : ∀ z ∈ V' ∪ Wv, ∀ p ∈ K, ∀ q ∈ K, p ≠ q → G.Adj u q → ¬ G.Adj z p := by
    intro z hz p hp q hq hpq huq hzp
    rcases Finset.mem_union.mp hz with hzV | hzW
    · exact (nop hp hq hpq).1 z v u (Finset.mem_sdiff.mp (hV'O z hzV)).2 hvK huK
        (by simp [List.nodup_cons, (hV'ne z hzV).1, (hV'ne z hzV).2, huv_ne.symm])
        hzp (hV'adj z hzV).symm huv.symm huq
    · obtain ⟨hzO, hzu, hzv, -, y, hyV, hyz⟩ := Finset.mem_filter.mp hzW
      have hzy : z ≠ y := (G.ne_of_adj hyz).symm
      exact (nop hp hq hpq).2.1 z y v u (Finset.mem_sdiff.mp hzO).2
        (Finset.mem_sdiff.mp (hV'O y hyV)).2 hvK huK
        (by simp [List.nodup_cons, hzy, hzu, hzv, (hV'ne y hyV).1, (hV'ne y hyV).2, huv_ne.symm])
        hzp hyz.symm (hV'adj y hyV).symm huv.symm huq
  have hdK_U : ∀ z ∈ U' ∪ Wu, dS G K z + dS G K v ≤ 2 := by
    intro z hz
    have hdv1 : 1 ≤ dS G K v := Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨by simp [K], hvb⟩⟩
    have hdv2 : dS G K v ≤ 2 := hdK_le2 v hvO
    by_cases hdv_eq2 : dS G K v = 2
    · have hdz0 : dS G K z = 0 := by
        unfold dS; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p hp hzp
        have hex : ∃ q ∈ K.filter (G.Adj v), q ≠ p := by
          by_contra h; push Not at h
          have := Finset.card_le_card (show K.filter (G.Adj v) ⊆ {p} from fun q hq => Finset.mem_singleton.mpr (h q hq))
          unfold dS at hdv_eq2; simp at this; omega
        obtain ⟨q, hq, hqp⟩ := hex
        obtain ⟨hqK, hvq⟩ := Finset.mem_filter.mp hq
        exact hNK_U z hz p hp q hqK hqp.symm hvq hzp
      omega
    · have hdz1 : dS G K z ≤ 1 := by
        have hsub : K.filter (G.Adj z) ⊆ {b} := by
          intro p hp; obtain ⟨hpK, hzp⟩ := Finset.mem_filter.mp hp
          rw [Finset.mem_singleton]
          by_contra hpb
          exact hNK_U z hz p hpK b (by simp [K]) hpb hvb hzp
        exact (Finset.card_le_card hsub).trans (by simp)
      omega
  have hdK_V : ∀ z ∈ V' ∪ Wv, dS G K z + dS G K u ≤ 2 := by
    intro z hz
    have hdu1 : 1 ≤ dS G K u := Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨by simp [K], hua⟩⟩
    have hdu2 : dS G K u ≤ 2 := hdK_le2 u huO
    by_cases hdu_eq2 : dS G K u = 2
    · have hdz0 : dS G K z = 0 := by
        unfold dS; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p hp hzp
        have hex : ∃ q ∈ K.filter (G.Adj u), q ≠ p := by
          by_contra h; push Not at h
          have := Finset.card_le_card (show K.filter (G.Adj u) ⊆ {p} from fun q hq => Finset.mem_singleton.mpr (h q hq))
          unfold dS at hdu_eq2; simp at this; omega
        obtain ⟨q, hq, hqp⟩ := hex
        obtain ⟨hqK, huq⟩ := Finset.mem_filter.mp hq
        exact hNK_V z hz p hp q hqK hqp.symm huq hzp
      omega
    · have hdz1 : dS G K z ≤ 1 := by
        have hsub : K.filter (G.Adj z) ⊆ {a} := by
          intro p hp; obtain ⟨hpK, hzp⟩ := Finset.mem_filter.mp hp
          rw [Finset.mem_singleton]
          by_contra hpa
          exact hNK_V z hz p hpK a (by simp [K]) hpa hua hzp
        exact (Finset.card_le_card hsub).trans (by simp)
      omega
  have hU'_card : U'.card + dS G K u ≥ 5 := by
    have h1 := dS_split (G := G) hKS u
    have h2 := hdeg u huS
    have hv_in : v ∈ (S \ K).filter (G.Adj u) := Finset.mem_filter.mpr ⟨hvO, huv⟩
    have hc : U'.card = dS G (S \ K) u - 1 := Finset.card_erase_of_mem hv_in
    omega
  have hV'_card : V'.card + dS G K v ≥ 5 := by
    have h1 := dS_split (G := G) hKS v
    have h2 := hdeg v hvS
    have hu_in : u ∈ (S \ K).filter (G.Adj v) := Finset.mem_filter.mpr ⟨huO, huv.symm⟩
    have hc : V'.card = dS G (S \ K) v - 1 := Finset.card_erase_of_mem hu_in
    omega
  have hU'_ne : U'.Nonempty := Finset.card_pos.mp (by have := hdK_le2 u huO; omega)
  have hV'_ne : V'.Nonempty := Finset.card_pos.mp (by have := hdK_le2 v hvO; omega)
  obtain ⟨w0, hw0U, hw0deg⟩ := mindeg_le2_nbhd hfree hnoK5e huS
    (fun x hx => (Finset.mem_sdiff.mp (hU'O x hx)).1) hU'_ne hU'adj
  obtain ⟨y0, hy0V, hy0deg⟩ := mindeg_le2_nbhd hfree hnoK5e hvS
    (fun x hx => (Finset.mem_sdiff.mp (hV'O x hx)).1) hV'_ne hV'adj
  have hWu_card : Wu.card ≥ 1 + dS G K v := by
    have h1 := dS_split (G := G) hKS w0
    have h2 := hdeg w0 (Finset.sdiff_subset (hU'O w0 hw0U))
    have h3 := hdK_U w0 (Finset.mem_union_left _ hw0U)
    have hsub : (S \ K).filter (G.Adj w0) ⊆ {u} ∪ U'.filter (G.Adj w0) ∪ Wu := by
      intro t ht
      obtain ⟨htO, hwt⟩ := Finset.mem_filter.mp ht
      by_cases htu : t = u
      · subst htu; simp
      · by_cases htU : t ∈ U'
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨htU, hwt⟩))
        · have htv : t ≠ v := by
            intro e; subst e
            exact Finset.disjoint_left.mp hdUV hw0U
              (Finset.mem_erase.mpr ⟨(hU'ne w0 hw0U).1, Finset.mem_filter.mpr ⟨hU'O w0 hw0U, hwt.symm⟩⟩)
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨htO, htu, htv, htU, w0, hw0U, hwt⟩)
    have h4 := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    simp only [Finset.card_singleton] at h4
    unfold dS at h1 h2 h3 hw0deg ⊢; omega
  have hWv_card : Wv.card ≥ 1 + dS G K u := by
    have h1 := dS_split (G := G) hKS y0
    have h2 := hdeg y0 (Finset.sdiff_subset (hV'O y0 hy0V))
    have h3 := hdK_V y0 (Finset.mem_union_left _ hy0V)
    have hsub : (S \ K).filter (G.Adj y0) ⊆ {v} ∪ V'.filter (G.Adj y0) ∪ Wv := by
      intro t ht
      obtain ⟨htO, hyt⟩ := Finset.mem_filter.mp ht
      by_cases htv : t = v
      · subst htv; simp
      · by_cases htV : t ∈ V'
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨htV, hyt⟩))
        · have htu : t ≠ u := by
            intro e; subst e
            exact Finset.disjoint_left.mp hdUV
              (Finset.mem_erase.mpr ⟨(hV'ne y0 hy0V).2, Finset.mem_filter.mpr ⟨hV'O y0 hy0V, hyt.symm⟩⟩) hy0V
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨htO, htu, htv, htV, y0, hy0V, hyt⟩)
    have h4 := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    simp only [Finset.card_singleton] at h4
    unfold dS at h1 h2 h3 hy0deg ⊢; omega
  set R2 : Finset V := ({u, v} ∪ U' ∪ V' ∪ Wu ∪ Wv)
  have hR2_sub : R2 ⊆ S \ K := by
    intro t ht
    simp only [R2, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with ((((rfl | rfl) | h) | h) | h) | h
    · exact huO
    · exact hvO
    · exact hU'O t h
    · exact hV'O t h
    · exact (Finset.mem_filter.mp h).1
    · exact (Finset.mem_filter.mp h).1
  have hR2_card : 14 ≤ R2.card := by
    have d1 : Disjoint ({u, v} : Finset V) U' := Finset.disjoint_left.mpr (fun t ht1 ht2 => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht1
      rcases ht1 with htu | htv
      · exact (hU'ne t ht2).1 htu
      · exact (hU'ne t ht2).2 htv)
    have d2 : Disjoint ({u, v} ∪ U') V' := Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_left.mpr (fun t ht1 ht2 => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht1
        rcases ht1 with htu | htv
        · exact (hV'ne t ht2).1 htu
        · exact (hV'ne t ht2).2 htv), hdUV⟩
    have d3 : Disjoint ({u, v} ∪ U' ∪ V') Wu := Finset.disjoint_left.mpr (fun t ht1 ht2 => by
      obtain ⟨-, htu, htv, htU', w, hwU, hwt⟩ := Finset.mem_filter.mp ht2
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at ht1
      rcases ht1 with ((rfl | rfl) | h) | h
      · exact htu rfl
      · exact htv rfl
      · exact htU' h
      · exact hnoUV w hwU t h hwt)
    have d4 : Disjoint ({u, v} ∪ U' ∪ V' ∪ Wu) Wv := Finset.disjoint_left.mpr (fun t ht1 ht2 => by
      obtain ⟨-, htu, htv, htV', y, hyV, hyt⟩ := Finset.mem_filter.mp ht2
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at ht1
      rcases ht1 with (((rfl | rfl) | h) | h) | h
      · exact htu rfl
      · exact htv rfl
      · exact hnoUV t h y hyV hyt.symm
      · exact htV' h
      · exact Finset.disjoint_left.mp hdWW h ht2)
    have hc : R2.card = 2 + U'.card + V'.card + Wu.card + Wv.card := by
      simp only [R2]
      rw [Finset.card_union_of_disjoint d4, Finset.card_union_of_disjoint d3,
          Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1,
          Finset.card_pair huv_ne]
    omega
  have hball_disj : ∀ x ∈ S \ K, x ≠ u → x ≠ v → ∀ r ∈ K, r ≠ a → r ≠ b → G.Adj x r →
      Disjoint (ball G S K x) R2 := by
    intro x hxO hxu hxv r hrK hra hrb hxr
    have hxK := (Finset.mem_sdiff.mp hxO).2
    have hxR2 : x ∉ R2 := by
      intro hmem
      simp only [R2, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with ((((rfl | rfl) | h) | h) | h) | h
      · exact hxu rfl
      · exact hxv rfl
      · exact hNK_U x (Finset.mem_union_left _ h) r hrK b (by simp [K]) hrb hvb hxr
      · exact hNK_V x (Finset.mem_union_left _ h) r hrK a (by simp [K]) hra hua hxr
      · exact hNK_U x (Finset.mem_union_right _ h) r hrK b (by simp [K]) hrb hvb hxr
      · exact hNK_V x (Finset.mem_union_right _ h) r hrK a (by simp [K]) hra hua hxr
    rw [Finset.disjoint_left]
    intro z hzx hzR2
    rcases Finset.mem_insert.mp hzx with rfl | hzx
    · exact hxR2 hzR2
    · obtain ⟨hzO, hxz⟩ := Finset.mem_filter.mp hzx
      have hzK := (Finset.mem_sdiff.mp hzO).2
      have hxz_ne : x ≠ z := G.ne_of_adj hxz
      simp only [R2, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hzR2
      rcases hzR2 with ((((hzu | hzv) | h) | h) | h) | h
      · exact (nop hrK (by simp [K]) hrb).1 x u v hxK huK hvK
          (by simp [List.nodup_cons, hxu, hxv, huv_ne]) hxr (hzu ▸ hxz) huv hvb
      · exact (nop hrK (by simp [K]) hra).1 x v u hxK hvK huK
          (by simp [List.nodup_cons, hxu, hxv, huv_ne.symm]) hxr (hzv ▸ hxz) huv.symm hua
      · exact (nop hrK (by simp [K]) hrb).2.1 x z u v hxK hzK huK hvK
          (by simp [List.nodup_cons, hxz_ne, hxu, hxv, (hU'ne z h).1, (hU'ne z h).2, huv_ne])
          hxr hxz (hU'adj z h).symm huv hvb
      · exact (nop hrK (by simp [K]) hra).2.1 x z v u hxK hzK hvK huK
          (by simp [List.nodup_cons, hxz_ne, hxu, hxv, (hV'ne z h).1, (hV'ne z h).2, huv_ne.symm])
          hxr hxz (hV'adj z h).symm huv.symm hua
      · obtain ⟨-, hzu, hzv, -, w, hwU, hwz⟩ := Finset.mem_filter.mp h
        have hxw : x ≠ w := fun e => hxR2 (by simp [R2, e, hwU])
        have hzw : z ≠ w := (G.ne_of_adj hwz).symm
        exact (nop hrK (by simp [K]) hrb).2.2 x z w u v hxK hzK
          (Finset.mem_sdiff.mp (hU'O w hwU)).2 huK hvK
          (by simp [List.nodup_cons, hxz_ne, hxw, hxu, hxv, hzw, hzu, hzv,
                    (hU'ne w hwU).1, (hU'ne w hwU).2, huv_ne])
          hxr hxz hwz.symm (hU'adj w hwU).symm huv hvb
      · obtain ⟨-, hzu, hzv, -, y, hyV, hyz⟩ := Finset.mem_filter.mp h
        have hxy : x ≠ y := fun e => hxR2 (by simp [R2, e, hyV])
        have hzy : z ≠ y := (G.ne_of_adj hyz).symm
        exact (nop hrK (by simp [K]) hra).2.2 x z y v u hxK hzK
          (Finset.mem_sdiff.mp (hV'O y hyV)).2 hvK huK
          (by simp [List.nodup_cons, hxz_ne, hxy, hxu, hxv, hzy, hzu, hzv,
                    (hV'ne y hyV).1, (hV'ne y hyV).2, huv_ne.symm])
          hxr hxz hyz.symm (hV'adj y hyV).symm huv.symm hua
  set Nc : Finset V := ((S \ K).filter (G.Adj c)) \ {u, v}
  set Nd : Finset V := ((S \ K).filter (G.Adj d)) \ {u, v}
  have hdc3 : 3 ≤ dS G (S \ K) c := by
    have h1 := dS_split (G := G) hKS c
    have h2 := hdeg c hcS
    have h3 : dS G K c ≤ 3 := by
      rw [← dS_erase_self]; exact (dS_le_card _ _).trans (by rw [Finset.card_erase_of_mem (by simp [K]), hK4])
    omega
  have hdd3 : 3 ≤ dS G (S \ K) d := by
    have h1 := dS_split (G := G) hKS d
    have h2 := hdeg d hdS
    have h3 : dS G K d ≤ 3 := by
      rw [← dS_erase_self]; exact (dS_le_card _ _).trans (by rw [Finset.card_erase_of_mem (by simp [K]), hK4])
    omega
  have hu_cd : (if G.Adj u c then 1 else 0) + (if G.Adj u d then 1 else 0) ≤ 1 := by
    have h2 := hdK_le2 u huO
    rw [dS_eq_sum] at h2
    rw [Finset.sum_insert (by simp [nab, nac, nad]),
        Finset.sum_insert (by simp [nbc, nbd]),
        Finset.sum_insert (by simp [ncd]), Finset.sum_singleton] at h2
    simp only [hua, if_true] at h2
    split_ifs at h2 ⊢ <;> omega
  have hv_cd : (if G.Adj v c then 1 else 0) + (if G.Adj v d then 1 else 0) ≤ 1 := by
    have h2 := hdK_le2 v hvO
    rw [dS_eq_sum] at h2
    rw [Finset.sum_insert (by simp [nab, nac, nad]),
        Finset.sum_insert (by simp [nbc, nbd]),
        Finset.sum_insert (by simp [ncd]), Finset.sum_singleton] at h2
    simp only [hvb, if_true] at h2
    split_ifs at h2 ⊢ <;> omega
  have hNc_card : Nc.card + (if G.Adj u c then 1 else 0) + (if G.Adj v c then 1 else 0) ≥ 3 := by
    have hsub : (S \ K).filter (G.Adj c) ⊆ Nc ∪ (({u, v} : Finset V).filter (G.Adj c)) := by
      intro x hx
      by_cases hxuv : x ∈ ({u, v} : Finset V)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxuv, (Finset.mem_filter.mp hx).2⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxuv⟩)
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 : (({u, v} : Finset V).filter (G.Adj c)).card =
        (if G.Adj u c then 1 else 0) + (if G.Adj v c then 1 else 0) := by
      rw [← dS, dS_eq_sum, Finset.sum_pair huv_ne]
      by_cases huc : G.Adj u c <;> by_cases hvc : G.Adj v c <;>
        simp [SimpleGraph.adj_comm]
    unfold dS at hdc3; omega
  have hNd_card : Nd.card + (if G.Adj u d then 1 else 0) + (if G.Adj v d then 1 else 0) ≥ 3 := by
    have hsub : (S \ K).filter (G.Adj d) ⊆ Nd ∪ (({u, v} : Finset V).filter (G.Adj d)) := by
      intro x hx
      by_cases hxuv : x ∈ ({u, v} : Finset V)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxuv, (Finset.mem_filter.mp hx).2⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxuv⟩)
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 : (({u, v} : Finset V).filter (G.Adj d)).card =
        (if G.Adj u d then 1 else 0) + (if G.Adj v d then 1 else 0) := by
      rw [← dS, dS_eq_sum, Finset.sum_pair huv_ne]
      by_cases hud : G.Adj u d <;> by_cases hvd : G.Adj v d <;>
        simp [SimpleGraph.adj_comm]
    unfold dS at hdd3; omega
  have hNc_pos : 1 ≤ Nc.card := by split_ifs at hNc_card ⊢ <;> omega
  have hNd_pos : 1 ≤ Nd.card := by split_ifs at hNd_card ⊢ <;> omega
  have hNcd_sum : 4 ≤ Nc.card + Nd.card := by omega
  have hex_cd : ∃ xc ∈ Nc, ∃ xd ∈ Nd, xc ≠ xd := by
    by_cases h2c : 2 ≤ Nc.card
    · obtain ⟨xd, hxd⟩ := Finset.card_pos.mp (by omega : 0 < Nd.card)
      obtain ⟨xc, hxc⟩ := Finset.card_pos.mp (by
        by_cases hmem : xd ∈ Nc
        · rw [Finset.card_erase_of_mem hmem]; omega
        · rw [Finset.erase_eq_of_notMem hmem]; omega : 0 < (Nc.erase xd).card)
      exact ⟨xc, (Finset.mem_erase.mp hxc).2, xd, hxd, (Finset.mem_erase.mp hxc).1⟩
    · have h2d : 2 ≤ Nd.card := by omega
      obtain ⟨xc, hxc⟩ := Finset.card_pos.mp (by omega : 0 < Nc.card)
      obtain ⟨xd, hxd⟩ := Finset.card_pos.mp (by
        by_cases hmem : xc ∈ Nd
        · rw [Finset.card_erase_of_mem hmem]; omega
        · rw [Finset.erase_eq_of_notMem hmem]; omega : 0 < (Nd.erase xc).card)
      exact ⟨xc, hxc, xd, (Finset.mem_erase.mp hxd).2, (Finset.mem_erase.mp hxd).1.symm⟩
  obtain ⟨xc, hxcN, xd, hxdN, hxcd_ne⟩ := hex_cd
  obtain ⟨hxcF, hxcuv⟩ := Finset.mem_sdiff.mp hxcN
  obtain ⟨hxcO, hxc_c⟩ := Finset.mem_filter.mp hxcF
  obtain ⟨hxdF, hxduv⟩ := Finset.mem_sdiff.mp hxdN
  obtain ⟨hxdO, hxd_d⟩ := Finset.mem_filter.mp hxdF
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxcuv hxduv
  have hd_xcR : Disjoint (ball G S K xc) R2 :=
    hball_disj xc hxcO hxcuv.1 hxcuv.2 c (by simp [K]) nac.symm nbc.symm hxc_c.symm
  have hd_xdR : Disjoint (ball G S K xd) R2 :=
    hball_disj xd hxdO hxduv.1 hxduv.2 d (by simp [K]) nad.symm nbd.symm hxd_d.symm
  have hBcd_card : 8 ≤ (ball G S K xc ∪ ball G S K xd).card := by
    have hbc := ball_card hKS (hdeg xc (Finset.sdiff_subset hxcO))
    have hbd := ball_card hKS (hdeg xd (Finset.sdiff_subset hxdO))
    have hkc := hdK_le2 xc hxcO
    have hkd := hdK_le2 xd hxdO
    have hno2 : ∀ w ∈ S \ K, ¬ (G.Adj xc w ∧ G.Adj w xd) := by
      intro w hw ⟨hcw, hwd⟩
      have hcw_ne : xc ≠ w := G.ne_of_adj hcw
      have hwd_ne : w ≠ xd := G.ne_of_adj hwd
      exact (nop (by simp [K]) (by simp [K]) ncd).1 xc w xd
        (Finset.mem_sdiff.mp hxcO).2 (Finset.mem_sdiff.mp hw).2 (Finset.mem_sdiff.mp hxdO).2
        (by simp [List.nodup_cons, hcw_ne, hxcd_ne, hwd_ne]) hxc_c.symm hcw hwd hxd_d.symm
    by_cases hadj : G.Adj xc xd
    · have hinter : ball G S K xc ∩ ball G S K xd ⊆ {xc, xd} := by
        intro z hz
        obtain ⟨hz1, hz2⟩ := Finset.mem_inter.mp hz
        rcases Finset.mem_insert.mp hz1 with rfl | hz1
        · simp
        · rcases Finset.mem_insert.mp hz2 with rfl | hz2
          · simp
          · obtain ⟨hzO, hcz⟩ := Finset.mem_filter.mp hz1
            obtain ⟨-, hdz⟩ := Finset.mem_filter.mp hz2
            exact absurd ⟨hcz, hdz.symm⟩ (hno2 z hzO)
      have hci := (Finset.card_le_card hinter).trans Finset.card_le_two
      have hu := Finset.card_union_add_card_inter (ball G S K xc) (ball G S K xd)
      omega
    · have hdisj := disjoint_ball hxcd_ne hadj hno2
      rw [Finset.card_union_of_disjoint hdisj]
      omega
  have hBcd_sub : ball G S K xc ∪ ball G S K xd ⊆ S \ K :=
    Finset.union_subset (ball_sub hxcO) (ball_sub hxdO)
  have hBcd_R2 : Disjoint (ball G S K xc ∪ ball G S K xd) R2 :=
    Finset.disjoint_union_left.mpr ⟨hd_xcR, hd_xdR⟩
  have hK_rest : Disjoint K (R2 ∪ (ball G S K xc ∪ ball G S K xd)) :=
    Finset.disjoint_sdiff.mono_right (Finset.union_subset hR2_sub hBcd_sub)
  have hsub : K ∪ (R2 ∪ (ball G S K xc ∪ ball G S K xd)) ⊆ S :=
    Finset.union_subset hKS ((Finset.union_subset hR2_sub hBcd_sub).trans Finset.sdiff_subset)
  have htot := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hK_rest, Finset.card_union_of_disjoint hBcd_R2.symm] at htot
  omega
theorem no_K4 {S : Finset V} (hfree : ¬ cycleGraph 7 ⊑ G) (hdeg : ∀ v ∈ S, 6 ≤ dS G S v)
    (hn : S.card ≤ 25) {K : Finset V} (hK : IsCliqueOn G S K) (hK4 : K.card = 4) : False := by
  have hnoK5e : ∀ x1 x2 x3 x4 x5, ¬ IsK5e G S x1 x2 x3 x4 x5 :=
    fun _ _ _ _ _ hk => no_K5e hfree hdeg hn hk
  obtain ⟨hKS, hKadj⟩ := hK
  obtain ⟨a, haK, hK3⟩ : ∃ a ∈ K, (K.erase a).card = 3 := by
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < K.card)
    exact ⟨a, ha, by rw [Finset.card_erase_of_mem ha, hK4]⟩
  obtain ⟨b, hb3, hK2⟩ : ∃ b ∈ K.erase a, ((K.erase a).erase b).card = 2 := by
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (K.erase a).card)
    exact ⟨b, hb, by rw [Finset.card_erase_of_mem hb, hK3]⟩
  obtain ⟨c, d, ncd, hcd_eq⟩ := Finset.card_eq_two.mp hK2
  have hbK : b ∈ K := (Finset.mem_erase.mp hb3).2
  have nba : b ≠ a := (Finset.mem_erase.mp hb3).1
  have hc_in : c ∈ (K.erase a).erase b := by rw [hcd_eq]; simp
  have hd_in : d ∈ (K.erase a).erase b := by rw [hcd_eq]; simp
  have hcK : c ∈ K := (Finset.mem_erase.mp (Finset.mem_erase.mp hc_in).2).2
  have nca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc_in).2).1
  have ncb : c ≠ b := (Finset.mem_erase.mp hc_in).1
  have hdK : d ∈ K := (Finset.mem_erase.mp (Finset.mem_erase.mp hd_in).2).2
  have nda : d ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hd_in).2).1
  have ndb : d ≠ b := (Finset.mem_erase.mp hd_in).1
  have hnd : [a, b, c, d].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true, ← ne_eq]
    exact ⟨⟨nba.symm, nca.symm, nda.symm⟩, ⟨ncb.symm, ndb.symm⟩, ncd⟩
  have hKeq : K = {a, b, c, d} := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      by_cases hxa : x = a
      · simp [hxa]
      · by_cases hxb : x = b
        · simp [hxb]
        · have : x ∈ (K.erase a).erase b := Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hx⟩⟩
          rw [hcd_eq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          tauto
    · rw [card_four hnd, hK4]
  have hab : G.Adj a b := hKadj a haK b hbK nba.symm
  have hac : G.Adj a c := hKadj a haK c hcK nca.symm
  have had : G.Adj a d := hKadj a haK d hdK nda.symm
  have hbc : G.Adj b c := hKadj b hbK c hcK ncb.symm
  have hbd : G.Adj b d := hKadj b hbK d hdK ndb.symm
  have hcd : G.Adj c d := hKadj c hcK d hdK ncd
  have hno_cross : ∀ u ∈ S \ K, ∀ v ∈ S \ K, ∀ p ∈ K, ∀ q ∈ K, p ≠ q →
      G.Adj u p → G.Adj v q → ¬ G.Adj u v := by
    intro u huO v hvO p hpK q hqK hpq hup hvq huv
    have hrem : ((K.erase p).erase q).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpq.symm, hqK⟩),
          Finset.card_erase_of_mem hpK, hK4]
    obtain ⟨r, s, nrs, hrs_eq⟩ := Finset.card_eq_two.mp hrem
    have hr_in : r ∈ (K.erase p).erase q := by rw [hrs_eq]; simp
    have hs_in : s ∈ (K.erase p).erase q := by rw [hrs_eq]; simp
    have hrK : r ∈ K := (Finset.mem_erase.mp (Finset.mem_erase.mp hr_in).2).2
    have nrp : r ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hr_in).2).1
    have nrq : r ≠ q := (Finset.mem_erase.mp hr_in).1
    have hsK : s ∈ K := (Finset.mem_erase.mp (Finset.mem_erase.mp hs_in).2).2
    have nsp : s ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hs_in).2).1
    have nsq : s ≠ q := (Finset.mem_erase.mp hs_in).1
    have hnd2 : [p, q, r, s].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true, ← ne_eq]
      exact ⟨⟨hpq, nrp.symm, nsp.symm⟩, ⟨nrq.symm, nsq.symm⟩, nrs⟩
    have hKeq2 : K = {p, q, r, s} := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        by_cases hxp : x = p
        · simp [hxp]
        · by_cases hxq : x = q
          · simp [hxq]
          · have : x ∈ (K.erase p).erase q := Finset.mem_erase.mpr ⟨hxq, Finset.mem_erase.mpr ⟨hxp, hx⟩⟩
            rw [hrs_eq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; tauto
      · rw [card_four hnd2, hK4]
    exact no_k4_cross_edge hfree hdeg hn hnoK5e (hKS hpK) (hKS hqK) (hKS hrK) (hKS hsK) hnd2
      (hKadj p hpK q hqK hpq) (hKadj p hpK r hrK nrp.symm) (hKadj p hpK s hsK nsp.symm)
      (hKadj q hqK r hrK nrq.symm) (hKadj q hqK s hsK nsq.symm) (hKadj r hrK s hsK nrs)
      (hKeq2 ▸ huO) (hKeq2 ▸ hvO) huv hup hvq
  have hdK_le2 : ∀ w ∈ S \ K, dS G K w ≤ 2 := fun w hw => by
    rw [hKeq] at hw ⊢
    exact k4_dK_le2 hnoK5e (hKS haK) (hKS hbK) (hKS hcK) (hKS hdK) hnd hab hac had hbc hbd hcd hw
  have hdisj_att : ∀ w1 ∈ S \ K, ∀ w2 ∈ S \ K, w1 ≠ w2 →
      ∀ p ∈ K, ∀ q ∈ K, p ≠ q → G.Adj w1 p → G.Adj w2 q →
      Disjoint (ball G S K w1) (ball G S K w2) := by
    intro w1 hw1 w2 hw2 hne p hp q hq hpq h1 h2
    refine disjoint_ball hne (hno_cross w1 hw1 w2 hw2 p hp q hq hpq h1 h2) ?_
    intro x hx ⟨h1x, hx2⟩
    exact (k4_no_p234 hfree hKeq hnd hab hac had hbc hbd hcd hp hq hpq).1 w1 x w2
      (Finset.mem_sdiff.mp hw1).2 (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hw2).2
      (by simp [List.nodup_cons, G.ne_of_adj h1x, hne, G.ne_of_adj hx2]) h1 h1x hx2 h2
  set M : Finset V := (S \ K).filter (fun w => 2 ≤ dS G K w)
  let C : V → Finset V := fun p => (S \ K).filter (fun w => dS G K w = 1 ∧ G.Adj p w)
  set I : Finset V := K.filter (fun p => (C p).Nonempty)
  classical
  let rep : V → V := fun p => if hp : p ∈ I then (Finset.mem_filter.mp hp).2.choose else p
  have hrep_mem : ∀ p ∈ I, rep p ∈ C p := fun p hp => by
    simp only [rep, dif_pos hp]; exact (Finset.mem_filter.mp hp).2.choose_spec
  have hrep_O : ∀ p ∈ I, rep p ∈ S \ K := fun p hp => (Finset.mem_filter.mp (hrep_mem p hp)).1
  have hrep_d1 : ∀ p ∈ I, dS G K (rep p) = 1 := fun p hp => (Finset.mem_filter.mp (hrep_mem p hp)).2.1
  have hrep_adj : ∀ p ∈ I, G.Adj (rep p) p := fun p hp => (Finset.mem_filter.mp (hrep_mem p hp)).2.2.symm
  have hdisj_MM : ∀ w1 ∈ M, ∀ w2 ∈ M, w1 ≠ w2 → Disjoint (ball G S K w1) (ball G S K w2) := by
    intro w1 hw1 w2 hw2 hne
    obtain ⟨hw1O, hd1⟩ := Finset.mem_filter.mp hw1
    obtain ⟨hw2O, hd2⟩ := Finset.mem_filter.mp hw2
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (show 0 < (K.filter (G.Adj w1)).card by unfold dS at hd1; omega)
    obtain ⟨hpK, h1p⟩ := Finset.mem_filter.mp hp
    have hq_ex : ∃ q ∈ K.filter (G.Adj w2), q ≠ p := by
      by_contra hall; push Not at hall
      have := Finset.card_le_card (show K.filter (G.Adj w2) ⊆ {p} from fun q hq => Finset.mem_singleton.mpr (hall q hq))
      unfold dS at hd2; simp at this; omega
    obtain ⟨q, hq, hqp⟩ := hq_ex
    obtain ⟨hqK, h2q⟩ := Finset.mem_filter.mp hq
    exact hdisj_att w1 hw1O w2 hw2O hne p hpK q hqK hqp.symm h1p h2q
  have hdisj_II : ∀ p ∈ I, ∀ q ∈ I, p ≠ q → Disjoint (ball G S K (rep p)) (ball G S K (rep q)) := by
    intro p hp q hq hpq
    have hne : rep p ≠ rep q := by
      intro e
      have hsub : ({p, q} : Finset V) ⊆ K.filter (G.Adj (rep p)) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hxp | hxq
        · rw [hxp]; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, hrep_adj p hp⟩
        · rw [hxq]; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).1, e ▸ hrep_adj q hq⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_pair hpq] at this
      have hd1 := hrep_d1 p hp
      unfold dS at hd1; omega
    exact hdisj_att (rep p) (hrep_O p hp) (rep q) (hrep_O q hq) hne
      p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1 hpq (hrep_adj p hp) (hrep_adj q hq)
  have hdisj_MI : ∀ w ∈ M, ∀ p ∈ I, Disjoint (ball G S K w) (ball G S K (rep p)) := by
    intro w hw p hp
    obtain ⟨hwO, hdw⟩ := Finset.mem_filter.mp hw
    have hne : w ≠ rep p := fun e => by have := hrep_d1 p hp; rw [← e] at this; omega
    have hq_ex : ∃ q ∈ K.filter (G.Adj w), q ≠ p := by
      by_contra hall; push Not at hall
      have := Finset.card_le_card (show K.filter (G.Adj w) ⊆ {p} from fun q hq => Finset.mem_singleton.mpr (hall q hq))
      unfold dS at hdw; simp at this; omega
    obtain ⟨q, hq, hqp⟩ := hq_ex
    obtain ⟨hqK, hwq⟩ := Finset.mem_filter.mp hq
    exact hdisj_att w hwO (rep p) (hrep_O p hp) hne q hqK p (Finset.mem_filter.mp hp).1 hqp hwq (hrep_adj p hp)
  have htot : K.card + ∑ w ∈ M, (ball G S K w).card + ∑ p ∈ I, (ball G S K (rep p)).card ≤ S.card := by
    set BM := M.biUnion (fun w => ball G S K w)
    set BI := I.biUnion (fun p => ball G S K (rep p))
    have hBMsub : BM ⊆ S \ K := Finset.biUnion_subset.mpr (fun w hw => ball_sub (Finset.mem_filter.mp hw).1)
    have hBIsub : BI ⊆ S \ K := Finset.biUnion_subset.mpr (fun p hp => ball_sub (hrep_O p hp))
    have hMBI : Disjoint BM BI := Finset.disjoint_left.mpr (fun z hzM hzI => by
      obtain ⟨w, hw, hzw⟩ := Finset.mem_biUnion.mp hzM
      obtain ⟨p, hp, hzp⟩ := Finset.mem_biUnion.mp hzI
      exact Finset.disjoint_left.mp (hdisj_MI w hw p hp) hzw hzp)
    have hKBI : Disjoint K (BM ∪ BI) := Finset.disjoint_sdiff.mono_right (Finset.union_subset hBMsub hBIsub)
    have hsub : K ∪ (BM ∪ BI) ⊆ S := Finset.union_subset hKS ((Finset.union_subset hBMsub hBIsub).trans Finset.sdiff_subset)
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hKBI, Finset.card_union_of_disjoint hMBI,
        Finset.card_biUnion hdisj_MM, Finset.card_biUnion hdisj_II] at h1
    omega
  have hBM5 : 5 * M.card ≤ ∑ w ∈ M, (ball G S K w).card := by
    calc 5 * M.card = ∑ _w ∈ M, 5 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ w ∈ M, (ball G S K w).card := Finset.sum_le_sum (fun w hw => by
          have hwO := (Finset.mem_filter.mp hw).1
          have h1 := ball_card hKS (hdeg w (Finset.sdiff_subset hwO))
          have h2 := hdK_le2 w hwO
          omega)
  have hBI6 : 6 * I.card ≤ ∑ p ∈ I, (ball G S K (rep p)).card := by
    calc 6 * I.card = ∑ _p ∈ I, 6 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ p ∈ I, (ball G S K (rep p)).card := Finset.sum_le_sum (fun p hp => by
          have h1 := ball_card hKS (hdeg (rep p) (Finset.sdiff_subset (hrep_O p hp)))
          have h2 := hrep_d1 p hp
          omega)
  have hslot : 12 ≤ 2 * M.card + 3 * I.card := by
    have hper : ∀ p ∈ K, 3 ≤ dS G M p + if p ∈ I then 3 else 0 := by
      intro p hp
      by_cases hpI : p ∈ I
      · simp [hpI]
      · simp only [hpI, if_false, add_zero]
        have h1 := dS_split (G := G) hKS p
        have h2 := hdeg p (hKS hp)
        have h3 : dS G K p ≤ 3 := by
          rw [← dS_erase_self]; exact (dS_le_card _ _).trans (by rw [Finset.card_erase_of_mem hp, hK4])
        have hsub : (S \ K).filter (G.Adj p) ⊆ M.filter (G.Adj p) := by
          intro w hw
          obtain ⟨hwO, hpw⟩ := Finset.mem_filter.mp hw
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hwO, ?_⟩, hpw⟩
          have hd1 : 1 ≤ dS G K w := Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hpw.symm⟩⟩
          by_contra hlt
          exact hpI (Finset.mem_filter.mpr ⟨hp, ⟨w, Finset.mem_filter.mpr ⟨hwO, by omega, hpw⟩⟩⟩)
        have h4 := Finset.card_le_card hsub
        unfold dS at h1 h2 h3 h4 ⊢; omega
    have hsum := Finset.sum_le_sum hper
    rw [Finset.sum_const, smul_eq_mul, hK4, Finset.sum_add_distrib] at hsum
    have hdouble : ∑ p ∈ K, dS G M p = ∑ w ∈ M, dS G K w := by
      simp only [dS_eq_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun w _ => Finset.sum_congr rfl (fun p _ => ?_))
      by_cases h : G.Adj p w
      · simp [h, h.symm]
      · have h' : ¬ G.Adj w p := fun e => h e.symm; simp [h, h']
    have hsumM : ∑ w ∈ M, dS G K w ≤ 2 * M.card := by
      calc ∑ w ∈ M, dS G K w ≤ ∑ _w ∈ M, 2 := Finset.sum_le_sum (fun w hw => hdK_le2 w (Finset.mem_filter.mp hw).1)
        _ = 2 * M.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hsumI : ∑ p ∈ K, (if p ∈ I then 3 else 0) = 3 * I.card := by
      rw [← Finset.sum_filter, show K.filter (fun p => p ∈ I) = I from by ext p; simp [I],
          Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  omega
end O1
end D6O1
end Erdos556N7
end
section
namespace Erdos556N7
namespace D6O2Data
structure CoreRec where
  n : Nat
  rows : List Nat
  F : Nat
  T : Nat
  W : Nat
  K : Nat
def cores : List CoreRec := [
  ⟨3, [0x6, 0x5, 0x3], 0x7,
   0xc842000000000000000000000000000000000000000000000,
   0x431080000000000000000000000000000000000000000000000000000000432080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000432180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x410d4880000000490d4900000000d0844000000810d44800000005148c60000000104c8200000009144c60000000108c420000004090d4900000004d08040000008050d4900000008d0404000000c085507000000084c103000000850d40800000041148c60000000500c8200000104814c700000008104c3000000408d1450000000408d0100000049140c60000000508c0200000108414c700000004108c300000081144c60000000900c42000000804d1450000000804d0100000085140c60000000904c02000000840d1450000000840d01⟩,
  ⟨5, [0xa, 0x11, 0x18, 0x15, 0xe], 0x13,
   0x150ca0000000000000000000000000000000000000000000000000000000150ca0000000000000000000000000000000000000000000000000000000150ca0000000000000000000000000000000000000000000000000000000150ca000000000000000000000000000000000000000000000,
   0xd890415263410550c98415263410548d1841526143054d890415326410550c9841542361054d89041532641054d09841532461054c905815432610550c984154326105508d8415423610545908c15162430545908c15162430545908c15142360545908c1561430574001944200000000d89041532641054d0984152364105490d841532461054c9058153624105498d0415432610550c984152364105508d8415234610548d0581526341055890415d000654280000000263410548d18415261430548d90415243610548d184152341605498d04156241057588d041500000001890415d62341054000000036241054c9904154326105508d841542361054c91841532416054d8904153264105504188d56341057400194c200000000d89041532641054d09841532461054c90581532461054c90581536241054c9904156241057588d0415000000018d0415d0006530800000006341057400194c2000000010c98415432610550c984154236105508d8415642305758508c1500000001850c15d614230540000000624105758c9041500000001890415d6234105400000006241057588d0415000000018d0415d632410540000000634105758c9041500000001908c15d000000000000000624105758c9041500000001890415d6234105400000006241057588d0415000000018d0415d632410540000000634105758c9041500000001908c15d614230540000000614305758508c1500000001890415d6324105400000006241057588d041500000001890415d623410540000000634105758c90415000000018d0415d63241054000000064230574000000000000000d09805526430154d0980552463015490d80553246015490c185534260154990c05534260154918c05524360154c9180556034157580c90550000000188c055d00065328000000042630155188c05543260154918c055423601548d1805542306155098c055462301550c980552463015508d80552346015580d055d60324154000000042630155188c05524360154990c05526034154918c055243601548d180552430615490d805526430154980d0552463015490d80552346015580d055d60324154000000062301575890c05500000000990c05562301575890c05500000001098c055462301550c980554236015508d80553246015508c185542630155188c0554326015508d805542360154c9180556034157580c905500000001098c0554623015509840d564301574001950600000000d09805534260154d098055324601558c9055d6032415400000003246015580d055d60324154000000034260154d09805534260154c9180556324157580c905500000000c9180556034157580c90550000000188c055d62430154000000062301575908c0550000000188c055d62430154000000064301575908c055000000018c9055d00000000000000042630155188c0554326015508d80554236015508c185542306155098c055462301550c980554236015508d805564301575908c0550000000180d055d60324154000000042630155188c05562301575890c0550000000190c055d00065418000000063241575840c9150000000190c055d00065418000000062301575890c0550000000188c055d64230154000000062301575890c0550000000190c055d6423015400000006324157580c90550000000190c055d6423015400000006034157580c90550000000188c055d62430154000000062301575908c0550000000188c055d62430154000000064301575908c055000000018c9055d60324154000000064301575908c0550000000180d055d60324154000000062301575890c0550000000188c055d64230154000000062301575890c0550000000190c055d6423015400000006324157400000000000000190c055d642301540000000416032551840c95416032551840c95416032551840c95416032550418c9560142574001950a00000001805095d601432540000000410632550418c95601425759040c9500000001805095d601432540000000430162551840c95430162551840c95610325758c05095000000011840c9561032575840d095000000015040c9d5410327549040dd0000000000000000006542800000004261035509840d5426103559040d5d0006543800000006142357580508d5000000019040d5d6014235400000006142357580508d50000000104188d54106235504188d564103574001950e000000018050d5d6014235400000006410357580508d5000000018050d5d6014235400000004261035509840d5426103559040d5d00065438000000061423575840c915000000019040d5d61032454000000061423575840c915000000019040d5d62410354000000064103574001950e000000018c0515d6230145400000006032457588c05150000000180c915d62301454000000063014575840c915000000018c0515d61032454000000060324575840c9150000000180c915d6103245400000006301457588c05150000000180c915d6230145400000006032457588c0515000000018c0515d0000000000000006301457400000000000000180c915d000000000000000603245740000000000000018c0515d6230145400000006103457588c051500000001840d15d62301454000000063014575840c915000000018c0515d61032454000000061034575840c91500000001840d15d610324540000000541032755040c9d6241037400000000000000188c0515000000018c0515d000000000000000,
   0x100d9449000000118d484f00000c5194090000004d91480f000108d95c0520000118c1484e00000d181448d00001018d484c0000100d8944b000118c9c1451000010d80944a⟩,
  ⟨5, [0x14, 0x18, 0x19, 0x16, 0xf], 0xb,
   0x150820000000000150820000000000150c60000000000000000000000000150820000000000150820000000000000000000000000000000000000000150c60000000000000000000000000150c60000000000000000000000000150ca000000000000000000000000000000000000000000000,
   0xd85081516342054984d01536142054d05881536142055058c81543162055058c8154613205458d08151623405458d08151643205584c815d61432054000000036142054d05881536142054c5908152431605498c501526314054984d015236140548c590152431605498c501562340574001948200000001058c81543162055058c8154613205508c58154136205504c981564320574001950200000000d85081534162054d85081531642054c90581531426054c50981564320575904c815000000018d0815d631420540000000416320550c5881541632055184c8154231605504d88154132605590c815d000654080000000634205758c508150000000190c815d00065408000000061320575850c8150000000184c815d61432054000000061320575850c8150000000184c815d64132054000000061320575850c815000000018d0815d6314205400000006234057588c50150000000190c815d641320540000000634205758c508150000000190c815d641320540000000260431549810c55240631548190c55342061549810c55260431548190c55240631548190c55602315758108c5500000000d881055406231550188c55420631551808c55432061550188c55406231551808c55420631551808c55602315758108c55000000010098c55642315740019506000000009810c55260431549018c55206431548d01855260431549810c55206431549018c5520643155808c55d60423154000000020436155908c55d640231540000000624315758810c5500000000d88105532604154d80905532064154d08185536204154c98105536024154d80905532064155808c55d60423154000000036204154d009855340261558c9055d000653180000000406231550188c55420631551808c55432061550188c55406231551808c55420631551808c55602315758108c55000000010098c5564231574001950600000001890c55d62043154000000040236155908c55d000654180000000602315758108c5500000001808c55d604231540000000602315758108c5500000001808c55d640231540000000602315758108c5500000001808c55d604231540000000602315758108c5500000001808c55d640231540000000602315758108c5500000001808c55d640231540000000602315758108c5500000001890c55d620431540000000642315759008c5500000001890c55d620431540000000632415758c8105500000001908c55d64023154000000036140254d05809536140254c59009534160254c50189531406254c518095634025758c5009500000000c518095604325758104c9500000000d85009531640255850095d61340254000000036140254c5900956140257584d0095000000018d0095d0006532800000004206135508184d54206135508184d5420613558104d5d6204135400000006041357588104d5000000018104d5d0006543800000006041357580904d5000000018104d5d6024135400000006041357580904d50000000100984d54026135500984d56142357585008d5000000019008d5d6140235400000006142357585008d5000000018904d5d62041354000000064023574001950e000000018104d5d6204135400000006041357588104d5000000018104d5d6024135400000006041357580904d5000000018104d5d6024135400000006041357588104d5000000018104d5d6204135400000006041357580904d5000000018104d5d6024135400000006041357580904d5000000018104d5d6024135400000006241357588104d5000000018904d5d6204135400000006241357588104d5000000018508d5d6140235400000006402357585008d5000000018508d5d6140235400000006241357588104d5000000019008d5d000000000000000,
   0xd1894053⟩,
  ⟨5, [0x6, 0x19, 0x19, 0x16, 0xe], 0x1d,
   0x150c60000000000000000000000000150c60000000000000000000000000150ca0000000000000000000000000000000000000000000000000000000150c60000000000000000000000000150c60000000000000000000000000150ca000000000000000000000000000000000000000000000,
   0x36241055098c4154623105498d04152643105490c581536241054c99041534261054d85081542631055188c4154326105508d84154613205458d08151643205450c981516342054590c81561320574001944200000000d89041526431054d09841524361054c91841524316054d89041542631055188c4154326105508d84152346105508c581542631055188c41526341054990c4152431605490d84152346105490c581526341054990c41562310574001948200000001098c415462310550c9841542361054c91841542316055098c4154623105504c981564310574001950e00000000d89041532641054d09841536142054c91841532416054d89041532641054c50981564310575908c415000000018d0415d63241054000000042631055188c4154326105508d84154613205508c581542631055188c4154132605590c415d642310540000000634105758c904150000000190c415d64231054000000062310575890c4150000000188c415d64231054000000062310575890c415000000018d0415d63241054000000064310575908c4150000000184c815d61432054000000062310575890c4150000000188c415d64231054000000062310575890c4150000000190c415d642310540000000634105758c904150000000190c415d64231054000000034260154d1880553426015490d805532460154d08185534260154d18805534260154d90805524360154c918055602315758090c55000000018c8055d000653180000000436201550c980554326015508d8055234601550c81855436201550c980554326015518c8055423601548d18055602315758090c55000000010d880556420157400195060000000090d805523460155808c55d602431540000000243601548d18055602315758090c550000000090d805523460155808c55d6024315400000002436015490d805523460155808c55d602431540000000632015758d0805500000001908055d64320154000000062431574000000000000000d09805534620154d09805536024154c91805534206154d09805534620154d09805536420154d80905532460155808c55d6024315400000006320157400194c600000000d1880556243157588050d5000000018c8055d000653180000000436201550c980554326015508d8055460231550c81855436201550c980554326015518c8055423601551808c55602315758090c55000000010d8805564201574001950600000001890c55d620134540000000632015758d0805500000001908055d00065418000000034160254d18409534160254d05809534610254d05809536014254c51809534106254d90409536014254c518095601325758050c95000000018c4095d00065328000000034610255850c95d620143540000000631025758d0409500000000d1840956310257400194ca000000010d84095431602550c58095436102550c580954316025504d8095460132550c418954631025504d809546013255804c95d60143254000000043610255904095d000654280000000614325758804d15000000010d840956410257590c4095000000018c4095d63410254000000064102574001950a000000018c4095d6341025400000006410257590c409500000001804c95d601432540000000631025758d0409500000001904095d643102540000000601325758050c95000000018c4095d6341025400000006410257590c409500000001804c95d6014325400000006310257590c4095000000018c4095d6341025400000006410257590c409500000001804c95d601432540000000631025758d0409500000001904095d643102540000000614325740000000000000018c4095d6341025400000006410257590c4095000000018c4095d6341025400000006410257590c40950000000109804d54620135509804d54206135508184d54206135509804d54620135509804d560143574001950e000000018050d5d6024135400000006014357590804d5000000018050d5d6024135400000004201635518804d56201357588050d50000000108058d54610235504098d5462013558804d5d62014354000000054320174000000000000000001950e000000018804d5d6024135400000006201357590804d5000000018804d5d6024135400000006102357580904d5000000018408d5d6420135400000006102357580904d5000000018804d5d6024135400000006201357590804d5000000018804d5d6024135400000006014357590804d5000000018050d5d6024135400000006014357590804d5000000018050d5d6024135400000006201357588050d5000000018804d5d6420135400000006201357588050d5000000018408d5d6102435400000006102357590804d5000000018804d5d6201435400000006201357590804d5000000018804d5d6201435400000006432017400000000000000190804d500000001880515d63201454000000062014575808c51500000001880515d602314540000000610245758c8051500000001840915d60231454000000061024575808c51500000001880515d63201454000000062014575808c51500000001880515d602314540000000601345758c8051500000001804d15d63201454000000060134575808c51500000001804d15d602314540000000620145758c8051500000001880515d620134540000000620145758804d1500000001840915d632014540000000610245758408d1500000001880515d632014540000000620145758804d1500000001880515d620134540000000543201740000000000000018c805150000000150c805d000000000000000632014540000000,
   0x85950c14000008590c15000010d9485c160000d18841d5200010d8841d5200010c84159d5⟩,
  ⟨5, [0x16, 0x19, 0x19, 0x16, 0xf], 0x1f,
   0x150420000000000150420000000000150420000000000150420000000000150820000000000150820000000000000000000000000000000000000000150c60000000000000000000000000150c60000000000000000000000000150ca000000000000000000000000000000000000000000000,
   0x3624105498d041526134054d89041534261054d85081516342054588d0151634205584c815d00065108000000036241054d0984152436105490c58153624105498d04152613405490d84152431605498d041562310574001948200000001098c4154326105508d841542316055098c4154132605590c415d00065408000000036241054d09841536142054c90581536241054c50981564310575908c415000000018d0415d632410540000000426310550c984154236105508c58154263105504c9815643105740019502000000018d0415d6324105400000006431057400195020000000188c415d62431054000000062310575890c415000000018d0415d63241054000000061320575850c8150000000188c415d62431054000000062310575890c4150000000190c415d642310540000000634105758c904150000000190c415d64231054000000036240154d09805524360154d08185536240154d0980553642015490d805532460155808c55d604231540000000362401550d880554326015508d8055432061550d880554326015518c8055423601548d18055602315758108c55000000010d880556420157400195060000000098d00552604315490d80552340615498d0055260431548d90055243601548d18055602315758108c550000000098d00556420157590c805500000001890055d62340154000000036240154d09805536024154d08185536240154d09805536420154d80905532460155808c55d60423154000000036240154d188055340261558c8055d000653180000000436201550c98055423601550c81855436201550c980554632015508d805546023155808c55d60423154000000043620155908055d0006541800000006240157588d005500000001008d855642015740019506000000018c8055d6342015400000006240157588d0055000000018c8055d634201540000000602315758108c55000000018c8055d6342015400000006240157588d0055000000018c8055d643201540000000632015758d0805500000001908055d643201540000000602315758108c55000000018c8055d6342015400000006420157590c805500000001890055d623401540000000632015758d0805500000001908055d64320154000000036140254d05809536140254d05809536014254d04189536410254d80509531460255804c95d60413254000000036140254d18409534016254d85009534610255850095d6134025400000006310257400194ca000000010d84095431602550d840954316025504d80954310625518c4095413602551804c95601325758104c95000000010d8409564102574001950a00000001850095d61340254000000043610255904095d6431025400000006140257584d009500000001004d89564102574001950a000000018c4095d6341025400000006140257584d0095000000018c4095d6341025400000006140257584d0095000000018c4095d634102540000000601325758104c95000000018c4095d643102540000000631025758d0409500000001904095d643102540000000601325758104c95000000018c4095d6341025400000006410257590c409500000001850095d613402540000000631025758d0409500000001904095d6431025400000006140257584d0095000000018c4095d6341025400000006410257590c40950000000109804d54260135508184d54206135509804d5426013559004d5d0006543800000006041357580904d5000000019004d5d6420135400000006041357580904d50000000100984d54620135500984d54201635518408d56102357585008d50000000104098d5462013558804d5d62401354000000064013574001950e000000018804d5d6240135400000006201357589004d5000000018104d5d6024135400000006041357580904d5000000018804d5d6240135400000006201357589004d5000000019004d5d6420135400000006041357580904d5000000019004d5d6420135400000006041357580904d5000000018804d5d6240135400000006201357590804d5000000018804d5d6240135400000006102357585008d5000000019004d5d6420135400000006102357585008d5000000018804d5d6240135400000006201357590804d5000000018804d5d6240135400000006401357590804d5000000018c4115d6231045400000006201457588c4115000000018c4115d6132045400000006102457584c8115000000018c4115d6231045400000006201457588c4115000000018c4115d632014540000000631045758c8051500000001804d15d60231454000000060134575808c515000000018c4115d6231045400000006201457588c411500000001880515d6231045400000006310457584c811500000001840915d6132045400000006102457584c8115000000018c4115d6231045400000006201457588c411500000001880515d623104540000000631045758c80515000000018c4115d632014540000000,
   0x0⟩,
  ⟨6, [0x6, 0x11, 0x21, 0x30, 0x2a, 0x1c], 0xe,
   0x1435206494d04194102536548050d900000000000000000000000000000000000000d148059435201654d0409900000000d14805943520164000000000000000d5040995341026400000005341026400000004102536548050d9000000000000000000000000000000,
   0x1cd041a173541064000000025370165c9505a172534164000000054370165c9505a172534164000000075201684000000000000001cd505a173520164000000072541685c94d05900000001d4805a100000000000000045370265c5149a171435264000000045710265c5149a171435264000000074102684000000000000001cd149a173410264000000071452685c50d49900000001c5149a175410264000000071452685c50d49900000001d0409a100000000000000070143685c0950d900000001c950da172014364000000071453685c4094d900000001c514da171025364000000072543685c8050d900000001c950da1720143640000000,
   0x145d900c98000055d18c817000109d940c58000091d58c417⟩,
  ⟨6, [0x24, 0x30, 0x9, 0x34, 0x2a, 0x1b], 0x7,
   0x154320648d0541941532065450c81900000001054c81951432064000000020534164c81505943205165408d05900000000d054099000000000000000000000000000000415023640000000000000000000000000000000000000,
   0x1cd141a173415064000000073450685cd0541900000001c1505a170234164000000070541685c08d0590000000150dc09970532685c150c9900000001c5409a171450264000000074502684001d9520000000114dc09970532685c150c9900000001c5409a171450264000000074502685d05409900000001d1409a174150264000000054370265c14c9a170543264000000071502685c51409900000001d1409a174150264000000074502685d05409900000001d50c9a175143264000000073502685cd1409900000001c14c9a170543264000000071502685c51409900000001d1409a174150264000000074502685d05409900000001d50c9a1751432640000000,
   0x0⟩,
  ⟨6, [0x12, 0x21, 0x38, 0x34, 0xd, 0xe], 0x29,
   0x1532406490d4419342510650c9441900000000000000025340164d490059532401640000000532401640000000351042650054c995104326400000004015236544108d9000000000000000000000000000000,
   0x75240685d4c901900000001d4901a175324064000000070423685c0548d900000001c108da170152364000000075104685c05491900000001c1095a170152464000000073524685cd4411900000001d4411a100000000000000070425685c10c95900000001c1095a170432564000000073425685cd0055900000001d0055a1000000000000000,
   0x151d8c8419000150c9c1858⟩,
  ⟨6, [0x30, 0xc, 0x32, 0x32, 0x2d, 0x1d], 0xf,
   0x1352406484d5019312540650c4941953124064000000025043164d41085900000000000000000000000000000040531265410c49900000001014c4995043126400000004052136541084d9000000000000000000000000000000,
   0x70421685c15085900000001d5085a100076548000000070421685c15085900000001d5085a175042164000000074521685d01485900000001c1085a170542164000000075421685d41085900000001d1485a174052164000000075421685d41085900000001c1085a170542164000000075421685d41085900000001d1485a174052164000000075421685d41085900000001c1509a170431264000000035471264d51c49934571265c4d09a171354264000000073542685cd4109900000001c1509a170431264000000074312685d50c49900000001d0c49a174531264000000075312685d50c49900000001c4d09a171354264000000073542685cd4109900000001c150da170421364000000074213685d5084d900000001d084da174521364000000075213685d5084d900000001c490da171254364000000072543685c9410d900000001c950da1725043640000000,
   0x0⟩,
  ⟨6, [0x6, 0x29, 0x31, 0x32, 0x2c, 0x1e], 0x3f,
   0x15342064950c41934251065094c419524310640000000354201650d48059534201640000000354201650d480595342016400000003451026514c40995431026400000004520136550804d9000000014c40919000000000000000,
   0x70251685c090c5900000001c90c5a172543164000000070251685c090c5900000001c90c5a172543164000000070152685c04d09900000001c4d09a171534264000000071342685c54d09900000001c090da170251364000000072013685c9144d900000001c550da171024364000000072013685c9144d900000001c04d1a170152464000000071024685c4d491900000001c4091a171352464000000072534685c804d1900000001cd491a173102464000000070135685c090d5900000001c8055a172431564000000071025685c4d095900000001c8055a172431564000000073425685cc4095900000001d0c55a1742015640000000,
   0x0⟩,
  ⟨7, [0x48, 0x50, 0x60, 0x21, 0x62, 0x5c, 0x37], 0x1f,
   0x162530749914c1d354160751894c1d61453074000000061453074000000025306174c19505d453061754c1905d60354174000000030645275180d49d0007652800000000000000000000004526037550580dd000000000000000530614740000000000000000000000000000000000000,
   0x85260796150581d0000000214981e58541607400000008064179600d505d0000000201905e580354174000000080352796019149d0000000200d49e580645274000000081452796059149d0000000215189e500087528000000080352796019149d0000000200d49e580645274000000081452796059149d0000000180d609d864527940021d8a0000000200d49e580645274000000080352796019149d0000000205149e58164527400000008546279614c189d0000000219149e5860352740000000625803760194de58062537400000008160379605180dd000000020980de58526037400000008260379609580dd000000020980de58256037400000008625379618514dd000000021580de58526037400000008065379601894dd000000020580de58146037400000008260379614980dd000000020980de58256037400000008260379609580dd000000021894de586145374000000080614796149851d0000000201851e580625474000000081654796058951d0000000209851e585261474000000082614796095851d0000000209851e5825614740000000862547960c1851d000000020c191e5830614740000000862547940021d920000000201851e585261474000000080614796018951d0000000205951e581625474000000082614796149851d0000000209851e582561474000000082614796095851d0000000218951e5830614740000000830647960c1851d0000000218951e5860354740000000,
   0x0⟩,
  ⟨7, [0x60, 0x48, 0x50, 0x22, 0x64, 0x19, 0x17], 0xd,
   0x16245074984d41d31645075184d41d00000000000000000000000000000026053174d50985d460531758914c5d000000018914c5d00000000d41909d453162754c5909d6135427400000004506137550984dd000000000000000531624740000000000000000000000000000000000000,
   0x184d601d5316807615181e50008750800000006135807584d601d864507940021d820000000219141e58613507400000008546079614c581d0000000219141e586135074000000080542796181509d0000000201509e585064274000000080542796181509d0000000201509e58054627400000008061379614184dd000000020184de58506137400000008061379618914dd000000020184de58064537400000008261379609184dd000000021814de58624537400000008061379614184dd000000020184de58506137400000008061379618914dd000000020184de58064537400000008261379609184dd000000021814de5862453740000000,
   0x0⟩,
  ⟨7, [0x60, 0x48, 0x50, 0x62, 0x64, 0x19, 0x1f], 0x19,
   0x589141d26135074d89141d461350740000000000000000000000000000009814c5d354261751814c5d542631758914c5d00000000d81509d453162754c5909d6135427400000004506137550984dd000000000000000531624740000000000000000000000000000000000000,
   0x184d601d5316807614d81e50008750800000006135807584d601d863507940021d820000000218d41e58613507400000008536079614c581d0000000218d41e58613507400000008061379614184dd000000020184de58506137400000008061379618914dd000000020184de5806453740000000860537940021d8e000000020184de58506137400000008061379614184dd000000020184de58624537400000008061379601914dd000000021814de586245374000000080624796141891d0000000201891e585062474000000080624796184d51d0000000201891e5806354740000000836247960c5891d000000020d891e5831624740000000860547940021d920000000201891e585062474000000080624796141891d0000000201891e586135474000000080624796018d51d000000020d891e5831624740000000836247960c5891d0000000218151e5861354740000000,
   0x0⟩,
  ⟨7, [0x60, 0x28, 0x30, 0x52, 0x4c, 0x47, 0x39], 0x76,
   0x1342507490c541d3642507518c541d5243607590c541d000000009590c5d346051750958c5d506431759490c5d00000000c55909d43605275418d09d6513427400000004605137590944dd0000000190944dd000000018c5491d000000018c5491d000000000000000000000000000000,
   0x204d09e58136427400000008156379605490dd000000020944de58256437400000008524379614190dd0000000205491e5815634740000000825647960944d1d00000002144d1e5831524740000000851347961418d1d0000000205491e5815634740000000825647960944d1d00000002144d1e5831524740000000851347961418d1d0000000204d95e581360574000000082465796091815d000000020d815e58346057400000008460579610d815d0000000211815e5843605740000000863157940021d960000000204d95e581360574000000082465796091815d000000020d815e58346057400000008460579610d815d0000000211815e584360574000000086315796190c55d0000000205419e5815246740000000825067960944d9d00000002144d9e583150674000000085136796109419d0000000210959e5842506740000000851367961490d9d00000002144d9e5852436740000000,
   0x0⟩,
  ⟨7, [0x48, 0x50, 0x60, 0x31, 0x6a, 0x5c, 0x37], 0x7e,
   0x165430749850c1d354160751894c1d561430758950c1d00000000980d05d3065417514c185d56034175894d05d00000000c19149d4603527550c189d6143527400000004526037550580dd000000000000000530614740000000000000000000000000000000000000,
   0x205149e58143527400000008160379605180dd000000020980de58256037400000008614379618950dd000000020580de58146037400000008260379609580dd000000021850de5862543740000000816547960580d1d0000000209851e5825614740000000860347960c1851d000000020c191e5830614740000000860347940021d920000000205951e581603474000000082614796095851d00000002180d1e5830614740000000830647960c1851d00000002180d1e586253474000000081625796051895d0000000209915e5826035740000000860357960c1895d000000020c195e583062574000000084625796105895d0000000211895e5841625740000000860357940021d960000000205895e5814625740000000826457960980d5d00000002180d5e5830625740000000830657960c1895d0000000211895e584162574000000084625796105895d00000002180d5e586143574000000081456796050c19d0000000209519e5825306740000000834167960d5059d000000020d059e583541674000000084306796114c19d0000000210c19e584530674000000085306796150c19d0000000214c19e5854306740000000,
   0x0⟩,
  ⟨7, [0x60, 0x28, 0x50, 0x62, 0x64, 0x1b, 0x1d], 0x19,
   0x1364507498c541d3624507518c541d00000000000000000000000000000026053174d89145d460531755098c5d62453174000000036054275144d89d513642758c5509d0000000118144dd624513740000000624513740000000513624740000000000000000000000000000000000000,
   0x18c5601d5426807614d81e5000875080000000631580758c5601d863507940021d820000000218d41e586315074000000085360796150981d0000000218d41e58631507400000008051379618144dd000000020144de58064537400000008051379618144dd000000020144de5806453740000000850637940021d4e000000020144de58605137400000008051379601914dd000000020144de58605137400000008051379601914dd000000021418de585426374000000080624796141891d0000000201891e58506247400000008062479618c551d0000000201891e580635474000000083624796141891d000000020d891e5836054740000000860547940021d920000000201891e585062474000000080624796141891d0000000201891e586315474000000080624796018d51d000000020d891e5850624740000000836247960d8151d0000000218151e5863154740000000,
   0x0⟩,
  ⟨7, [0x50, 0x60, 0x68, 0x64, 0x61, 0x1e, 0x1f], 0x1a,
   0x589501d26154074d85501d453260754c9901d63254074000000026045174d81145d46325174000000000000000000000000000000d81149d461532755018c9d6045327400000004615237550188dd604523740000000532604740000000000000000000000000000000000000,
   0x18c9605d5406817614985e5000875180000000632581758c9605d862517940021d860000000218945e586325174000000085261796150185d0000000218945e58632517400000008152379618548dd000000020548de58516237400000008152379618548dd000000020548de581625374000000081604796145811d0000000205811e58516047400000008160479618c951d0000000205811e5816254740000000836047960c9811d0000000218551e500087648000000081604796145811d0000000205811e58516047400000008160479618c951d0000000205811e5816254740000000836047960c9811d0000000218551e5863254740000000,
   0x0⟩,
  ⟨8, [0x84, 0x88, 0x21, 0x42, 0xe0, 0x94, 0x98, 0x73], 0x6a,
   0x5d1482125467084d914821467520859d1482176452084000000067452085d914821000000009518c613645718515d8c6157463185d518c6100000001d518c6100000000d91c0a1546702858c5c0a1000000000000000546702858c5c0a100000000000000052071385915c4e100000000000000052071385915c4e1000000000000000571364859c0952100000000000000064702585c4d916100000001c0951a1000000000000000,
   0x2551c229954670840000000954718a65518c6100000002591c629964571840000000954718a65518c6100000002591c629964571840000000907138a6551c4e100000001d1a44e1917638a645d18e10000000251c4e29000987480000000907138a6551c4e1000000011da44e1917638a645d18e10000000251c4e29945713840000000947138a6515c4e10000000241c4e299547138400000007469138645d8e29917463840000000947138a6515c4e10000000251c4e29945713840000000974638a65d518e10000000241c4e29954713840000000967138a6591c4e10000000245d8e29917463840000000947138a6515c4e10000000251c4e29945713840000000974638a65d518e10000000241d1629907645840000000917458a645c09610000000245d1629917025840000000970258a651c0961000000024d91629947025840000000970258a64c5d161000000024d91629931745840000000907468a641c4da10000000245d1a29917546840000000917468a645d51a1000000025c4da29947136840000000931768a651c4da1000000025c4da29931746840000000931768a64c5d1a10000000255d1a29957136840000000,
   0x0⟩,
  ⟨8, [0x82, 0x21, 0x18, 0xc4, 0xc4, 0xc2, 0xb8, 0x79], 0x3d,
   0x558dc2123651084dd94421476510858dd442173651084000000063751085cd94421000000008d9c0613247018508dc06156370184000000000000000000000000000000dd590a1475632855d18ca10000000000000000000000000000005764238595d08e17564238400000005764238595d08e17564238400000005763248595cc92175632484000000063701585d08d961000000000000000000000000000000,
   0x956708a6558dc2100000002559c229956370840000000956328a641d8ca10000000241cca29907632840000000976328a400261da00000002558ca29907632840000000907328a641d8ca1000000025d8ca29974632840000000967328a6591cca100000002558ca29907632840000000907328a641d8ca1000000025d8ca29974632840000000967328a6591cca1000000025d8ca29974632840000000956328a641d8ca10000000241cca29907632840000000976328a65d18ca10000000259cca29964732840000000976328a65d18ca10000000241d8e29956423840000000907638a641d08e1000000011da48e14769238519e48e1924638a6491d8e10000000251d8e29947563840000000907638a655908e10000000241d8e29907423840000000964238a65d908e1000000025908e29967423840000000974238a65d908e1000000024918e29924763840000000947638a651d58e10000000241d9229956324840000000907648a641cc9210000000258c9229976324840000000963248a659cc921000000025cc9229976324840000000923648a648dd921000000024dd9229937564840000000937648a64dd59210000000241d9629907365840000000907658a641cd961000000025c05629967015840000000923658a659c0561000000025c05629923765840000000923658a648dd961000000024dd9629937015840000000937658a64dc05610000000251d9629947015840000000,
   0x0⟩,
  ⟨7, [0x60, 0x28, 0x50, 0x62, 0x64, 0x5b, 0x3d], 0x1f,
   0x1364507498c541d3624507518c541d00076508000000000000000000000026053174d89145d460531755098c5d62453174000000036054275144d89d513642758c5509d0000000118144dd000765380000000624513740000000513624740000000000000000000000000000000000000,
   0x853607940021d42000000018c5601d863507940021d820000000214d81e58542607400000008635079618c541d00000002014c5e5806531740000000805317961814c5d00000002014c5e580653174000000080542796019509d0000000201509e586054274000000080542796019509d0000000205509e58135427400000008051379601944dd000000020144de58605137400000008051379601944dd000000020558de58150637400000008245379609144dd000000021418de50008753800000008051379601944dd000000020144de58605137400000008051379601944dd000000020558de58150637400000008245379609144dd000000021418de585426374000000080624796141891d0000000201891e580562474000000080624796015891d0000000204d51e581362474000000082654796098151d000000020d891e5850624740000000836247960d5891d0000000218151e500087648000000080624796141891d0000000201891e580562474000000080624796015891d0000000204d51e581362474000000082654796098151d000000020d891e5850624740000000836247960d5891d0000000218151e5863154740000000,
   0x0⟩,
  ⟨7, [0x60, 0x64, 0x62, 0x70, 0x68, 0x1f, 0x1f], 0x15,
   0x590d41d26435074d88541d46215074000000000000000000000000000000990d45d36052175181485d5436217590d485d00000000d81449d4605127550d849d6435127400000004621537548590dd621543740000000521634758854d1d000000000000000000000000000000,
   0x62158075485a01d851607940021d4200000001885601d6215807618541e500087608000000086150796188541d0000000214581e585216074000000086150796188541d0000000201449e586051274000000080512796141849d0000000201449e586051274000000080512796018549d00000002014d1e5860534740000000805347961418d1d00000002014d1e586053474000000080534796018551d00000002094d1e5821534740000000,
   0x0⟩,
  ⟨8, [0x6, 0x41, 0x81, 0x30, 0xc8, 0xc8, 0xb2, 0x74], 0xe,
   0x164720849d18421347610850d5842153461084000000000000000000000000000000d1c80614672018559c806164720185d4d186100000000d1c80614672018559c806164720185d4d186100000000d1840a1476102855d840a165347285d1840a1000000018409d2172016484000000061027485c805921000000018409d6172016584000000000000000000000000000000000000061027485c805921000000018409d2172016484000000061027585c805961000000000000000000000000000000,
   0x927618a649d18610000000249d8629927461840000000916728a64591ca100000002459ca29916472840000000916438a649d90e1000000024590e29916743840000000927438a649d90e1000000015d924e1916438a649d90e1000000024590e29916743840000000927438a649d90e1000000011d964e1946538a4002610e000000024590e29927643840000000916438a6459d0e10000000249d0e29927643840000000576493855d924e1956438a4002614e000000024590e29927643840000000916438a6459d0e10000000249d0e2992764384000000076594385d5924e1746593865d90e29000987680000000916438a649d90e1000000024590e29916743840000000927438a649d90e1000000019d650e16574938591d64e1976438a65d590e10000000259d0e29965743840000000916438a649d90e1000000024590e29916743840000000927438a649d90e100000001d9650e175649385d1964e1976438a65d590e10000000259d0e29965743840000000976438a65d590e1000000024590e29927643840000000916438a6459d0e10000000249d0e29927643840000000956438a655d90e1000000025194e29947653840000000956438a655d90e1000000025d90e29975643840000000967438a6595d0e1000000025d90e29975643840000000,
   0x0⟩,
  ⟨8, [0xc, 0x30, 0xc1, 0xc1, 0xc2, 0xc2, 0xbc, 0x7c], 0x3e,
   0x147620849d18c21374620851cd88215736208400000000000000000000000000000080d9061302641851c99461572641840000000000000000000000000000011d8c0a15763028591cc0a1746302840000000476302855d8c0a164730285d18c0a1000000011d880e15762038591c80e174620384000000062751485c9945210000000189d452172651484000000062741585c990561000000000000000000000000000000,
   0x976418a400261da000000025d90629972641840000000967418a6589d061000000025d90629972641840000000967418a6589d061000000025d90629972641840000000976418a65c990610000000259d0629962741840000000976418a65c990610000000258c0a29976302840000000963028a659cc0a1000000025cc0a29976302840000000914628a6451d8a1000000024dd8a29937462840000000963028a65d8c0a10000000258c0a29967302840000000973028a65d8c0a1000000024518a29914762840000000937628a64dd18a1000000025880e29976203840000000962038a659c80e1000000025c80e29976203840000000914638a6451d8e10000000249d8e29927463840000000927638a649d18e1000000015da45215769148559e4521915648a6455d9210000000249d9229926514840000000927648a64994521000000024dd9229936514840000000957648a655c9921000000025945229976514840000000965148a659d4521000000025d45229976514840000000915648a6455d9210000000249d9229926514840000000927648a64994521000000024dd9229936514840000000957648a655c9921000000025905629976415840000000964158a659d0561000000025d05629976415840000000914658a6451d9610000000249d9629926415840000000927658a64990561000000024dd9629936415840000000947658a651c99610000000251d9629947265840000000,
   0x0⟩,
  ⟨8, [0x82, 0x41, 0x50, 0xa0, 0xc4, 0xc8, 0x36, 0x39], 0x26,
   0x16537084994dc21374610851d5842157461085d09842100000001d09842100000000991c06137426185195c0615647018594dc061000000000000000375642851c058a157016285841d0a1701642840000000461073855841ce161075385c0594e1000000015c05921701624840000000701624840000000610735840000000000000000000000000000000000000,
   0x974618a65d09861000000025d18629974261840000000916428a65d590a1000000024590a29910742840000000974658a6441cd6100000002441d629910735840000000924658a6491cd61000000025d19629000987580000000974658a6441cd6100000002441d629910735840000000924658a6491cd61000000025d19629970165840000000,
   0x0⟩,
  ⟨8, [0x84, 0x88, 0x41, 0xc2, 0xe0, 0xd0, 0x3c, 0x3b], 0x2c,
   0x5cd882126317084dd18821473620855cd882171362084000000071362084000000026473184d881c61475631855d18c6162073185c098c6100000000d91c0a14637028558dc0a163170284000000000000001195c4e156471385881c4e100000000000000057026485881d52170265484000000062074585c099161000000000000000000000000000000,
   0x973628a65c4d8a1000000025cd8a29971362840000000974638a6481c4e100000002481ce29920713840000000974638a400261ce000000025d18e29920713840000000920738a6481c4e1000000025d18e29970263840000000926458a65cd9161000000024991629920745840000000936458a65cd9161000000024d91629931745840000000,
   0x0⟩,
  ⟨8, [0x42, 0x81, 0xc8, 0xc4, 0xe0, 0xd0, 0x3d, 0x3e], 0x2a,
   0x5cc982126371084d89c42146271085589c421632710840000000000000009cd8061372601851c9806157260185cc9806100000001cc9806100000000dc418a1475632855d18ca160173285c418ca1000000011d588e157462385805c8e171062384000000057106485805d52171065484000000060174585c419161000000000000000000000000000000,
   0x2589c629963271840000000962718a658c9c610000000245c8e29910623840000000917238a644188e10000000245d1629910645840000000917458a64419161000000024d91629932645840000000,
   0x0⟩
]
end D6O2Data
end Erdos556N7
end
section
namespace Erdos556N7
namespace D6O2Chk
open D6O2Data
def B30 : Nat := 1073741824
def B52 : Nat := 4503599627370496
def bit (x i : Nat) : Bool := (x / 2 ^ i) % 2 == 1
def popn : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => (if bit x n then 1 else 0) + popn n x
def hasCommon : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | n + 1, x, y => (bit x n && bit y n) || hasCommon n x y
def nodup4 (a b c d : Nat) : Bool :=
  a != b && a != c && a != d && b != c && b != d && c != d
def nodup7 (a b c d e f g : Nat) : Bool :=
  a != b && a != c && a != d && a != e && a != f && a != g &&
  b != c && b != d && b != e && b != f && b != g &&
  c != d && c != e && c != f && c != g &&
  d != e && d != f && d != g &&
  e != f && e != g &&
  f != g
def badW (E : Nat → Nat → Bool) (N w : Nat) : Bool :=
  let k := w % 4
  let r0 := w / 4
  let v0 := r0 % 16; let r1 := r0 / 16
  let v1 := r1 % 16; let r2 := r1 / 16
  let v2 := r2 % 16; let r3 := r2 / 16
  let v3 := r3 % 16
  if k == 1 then
    let r4 := r3 / 16
    let v4 := r4 % 16; let r5 := r4 / 16
    let v5 := r5 % 16; let v6 := (r5 / 16) % 16
    v0 < N && v1 < N && v2 < N && v3 < N && v4 < N && v5 < N && v6 < N &&
    nodup7 v0 v1 v2 v3 v4 v5 v6 &&
    E v0 v1 && E v1 v2 && E v2 v3 && E v3 v4 && E v4 v5 && E v5 v6 && E v6 v0
  else if k == 2 then
    v0 < N && v1 < N && v2 < N && v3 < N &&
    nodup4 v0 v1 v2 v3 &&
    E v0 v1 && E v0 v2 && E v0 v3 && E v1 v2 && E v1 v3 && E v2 v3
  else false
def adjCore (r : CoreRec) (a b : Nat) : Bool :=
  a < r.n && b < r.n && bit (r.rows.getD a 0) b
def ext1 (n : Nat) (A : Nat → Nat → Bool) (X a b : Nat) : Bool :=
  if a < n then (if b < n then A a b else if b == n then bit X a else false)
  else if a == n then (if b < n then bit X b else false) else false
def ext2 (n : Nat) (A : Nat → Nat → Bool) (X Y : Nat) (e12 : Bool) (a b : Nat) : Bool :=
  if a < n then
    if b < n then A a b else if b == n then bit X a else if b == n + 1 then bit Y a else false
  else if a == n then
    if b < n then bit X b else if b == n + 1 then e12 else false
  else if a == n + 1 then
    if b < n then bit Y b else if b == n then e12 else false
  else false
def ext3 (n : Nat) (A : Nat → Nat → Bool) (X Y Z : Nat) (a b : Nat) : Bool :=
  if a < n then
    if b < n then A a b else if b == n then bit X a else if b == n + 1 then bit Y a
    else if b == n + 2 then bit Z a else false
  else if a == n then
    if b < n then bit X b else if b == n + 2 then true else false
  else if a == n + 1 then
    if b < n then bit Y b else if b == n + 2 then true else false
  else if a == n + 2 then
    if b < n then bit Z b else if b == n || b == n + 1 then true else false
  else false
def trie (n : Nat) (A : Nat → Nat → Bool) :
    Nat → Nat → Nat → Nat → Bool × Nat × List Nat
  | 0, _, S, T => (true, T, [S])
  | fuel + 1, i, S, T =>
    match trie n A fuel (i + 1) S T with
    | (ok1, T1, L1) =>
      let w := T1 % B30
      let T2 := T1 / B30
      if w == 0 then
        match trie n A fuel (i + 1) (S + 2 ^ i) T2 with
        | (ok2, T3, L2) => (ok1 && ok2, T3, L1 ++ L2)
      else (ok1 && badW (ext1 n A (S + 2 ^ i)) (n + 1) w, T2, L1)
def unpackPerm : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, x => (x % 16) :: unpackPerm k (x / 16)
def childOK (cs : List CoreRec) (E : Nat → Nat → Bool) (N e : Nat) : Bool :=
  let c := e % 64
  let ps := unpackPerm N (e / 64)
  if hc : c < cs.length then
    let rc := cs[c]
    rc.n == N &&
    ps.all (fun v => v < N) &&
    ps.Nodup &&
    (List.range N).all (fun i => (List.range N).all (fun j =>
      adjCore rc i j == E (ps.getD i 0) (ps.getD j 0)))
  else false
def setBitAt (xs : List Nat) (i j : Nat) : List Nat :=
  xs.mapIdx (fun idx v => if idx == i then (if bit v j then v else v + 2 ^ j) else v)
def scanL2 (cs : List CoreRec) (n : Nat) (A : Nat → Nat → Bool) (t1 t2 : Nat) :
    List Nat → Nat → Nat → Bool × Nat × Nat
  | [], W, K => (true, W, K)
  | Sx :: rest, W, K =>
    let w2 := W % B30
    let W1 := W / B30
    if w2 != 0 then
      if badW (ext3 n A t1 t2 Sx) (n + 3) w2 then
        scanL2 cs n A t1 t2 rest W1 K
      else (false, W1, K)
    else
      if childOK cs (ext3 n A t1 t2 Sx) (n + 3) (K % B52) then
        scanL2 cs n A t1 t2 rest W1 (K / B52)
      else (false, W1, K)
def scanPair (cs : List CoreRec) (n : Nat) (A : Nat → Nat → Bool)
    (nonf : List Nat) (i j t1 t2 : Nat) (W K : Nat) (incomp : List Nat) :
    Bool × Nat × Nat × List Nat :=
  if i == j && popn n t1 == 1 then (true, W, K, incomp)
  else
    let w0 := W % B30
    let W1 := W / B30
    if w0 != 0 then
      if badW (ext2 n A t1 t2 false) (n + 2) w0 then
        (true, W1, K, setBitAt (setBitAt incomp i j) j i)
      else (false, W1, K, incomp)
    else
      let w1 := W1 % B30
      let W2 := W1 / B30
      let (ok1, K1) :=
        if w1 != 0 then (badW (ext2 n A t1 t2 true) (n + 2) w1, K)
        else (childOK cs (ext2 n A t1 t2 true) (n + 2) (K % B52), K / B52)
      if !ok1 then (false, W2, K1, incomp)
      else
        let w2e := W2 % B30
        let W3 := W2 / B30
        if w2e != 0 then
          (badW (ext3 n A t1 t2 0) (n + 3) w2e, W3, K1, incomp)
        else
          match scanL2 cs n A t1 t2 nonf W3 K1 with
          | (ok2, W4, K2) => (ok2, W4, K2, incomp)
def scanJ (cs : List CoreRec) (n : Nat) (A : Nat → Nat → Bool)
    (mf nonf : List Nat) (i t1 : Nat) :
    Nat → Nat → Nat → Nat → List Nat → Bool × Nat × Nat × List Nat
  | 0, _, W, K, inc => (true, W, K, inc)
  | fuel + 1, j, W, K, inc =>
    match scanPair cs n A nonf i j t1 (mf.getD j 0) W K inc with
    | (false, W1, K1, inc1) => (false, W1, K1, inc1)
    | (true, W1, K1, inc1) => scanJ cs n A mf nonf i t1 fuel (j + 1) W1 K1 inc1
def scanI (cs : List CoreRec) (n : Nat) (A : Nat → Nat → Bool)
    (mf nonf : List Nat) :
    Nat → Nat → Nat → Nat → List Nat → Bool × Nat × Nat × List Nat
  | 0, _, W, K, inc => (true, W, K, inc)
  | fuel + 1, i, W, K, inc =>
    match scanJ cs n A mf nonf i (mf.getD i 0) (mf.length - i) i W K inc with
    | (false, W1, K1, inc1) => (false, W1, K1, inc1)
    | (true, W1, K1, inc1) => scanI cs n A mf nonf fuel (i + 1) W1 K1 inc1
def bnbLeaf (n F : Nat) (dem : List Nat) (singleOK : List Bool) (cov : List Nat) :
    Nat → Nat → Bool × Nat
  | 0, cost => (true, cost)
  | p + 1, cost =>
    match bnbLeaf n F dem singleOK cov p cost with
    | (feas, tot) =>
      if bit F p then
        let r := dem.getD p 0 - cov.getD p 0
        if 0 < r then
          if singleOK.getD p false then (feas, tot + max 6 (4 + r))
          else (false, tot)
        else (feas, tot)
      else (feas, tot)
def isUseful (n F S : Nat) (dem cov : List Nat) : Bool :=
  (List.range n).any (fun p => bit F p && bit S p && decide (cov.getD p 0 < dem.getD p 0))
def addCov (S : Nat) (cov : List Nat) : List Nat :=
  cov.mapIdx (fun p c => if bit S p then c + 1 else c)
def bnbOK (n F : Nat) (dem : List Nat) (singleOK : List Bool) (multis : List (Nat × Nat))
    (incomp : List Nat) : Nat → Nat → Nat → List Nat → List Nat → Bool
  | fuel, pos, cost, cov, chosen =>
    if 26 - n ≤ cost then true
    else
      match bnbLeaf n F dem singleOK cov n cost with
      | (feas, tot) =>
        if feas && tot < 26 - n then false
        else match fuel with
          | 0 => false
          | fuel' + 1 =>
            (List.range (multis.length - pos)).all fun d =>
              let k := pos + d
              match multis[k]? with
              | none => true
              | some (ti, S) =>
                if isUseful n F S dem cov && chosen.all (fun c => !bit (incomp.getD ti 0) c) then
                  bnbOK n F dem singleOK multis incomp fuel' k
                    (cost + max 1 (7 - popn n S)) (addCov S cov) (ti :: chosen)
                else true
def checkCore (cs : List CoreRec) (r : CoreRec) : Bool :=
  let n := r.n
  let A := adjCore r
  let symOK := n ≤ 25 && n < 13 && r.rows.length == n &&
    (List.range n).all (fun i => !A i i && (List.range n).all (fun j => A i j == A j i))
  if !symOK then false
  else
    match trie n A n 0 0 r.T with
    | (false, _, _) => false
    | (true, _, types) =>
      let mf := types.filter (fun t => hasCommon n t r.F)
      let nonf := types.filter (fun t => !hasCommon n t r.F)
      match scanI cs n A mf nonf mf.length 0 r.W r.K (List.replicate mf.length 0) with
      | (false, _, _, _) => false
      | (true, _, _, incomp) =>
        let dem := (List.range n).map (fun p => 6 - popn n (r.rows.getD p 0))
        let singleOK := (List.range n).map (fun p => types.contains (2 ^ p))
        let multis := (mf.mapIdx (fun idx t => (idx, t))).filter (fun x => 2 ≤ popn n x.2)
        bnbOK n r.F dem singleOK multis incomp (26 - n) 0 0 (List.replicate n 0) []
theorem all_ok : D6O2Data.cores.all (checkCore D6O2Data.cores) = true := by decide +kernel
end D6O2Chk
end Erdos556N7
end
section
namespace Erdos556N7
namespace D6O2
open SimpleGraph D6HTri D6O2Data D6O2Chk
section SingleBall
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem ball_single_ge4 {S H C : Finset V} (hfree : ¬ cycleGraph 7 ⊑ G)
    (hnoK4 : ∀ K : Finset V, IsCliqueOn G S K → K.card = 4 → False)
    (hdeg : ∀ v ∈ S, 6 ≤ dS G S v) (hHS : H ⊆ S)
    {p : V} (hpH : p ∈ H) (hCsub : C ⊆ S \ H) (hCne : C.Nonempty)
    (hC1 : ∀ w ∈ C, dS G H w = 1 ∧ G.Adj w p) :
    max 6 (C.card + 4) ≤ (C.biUnion (fun w => ball G S H w)).card := by
  set B : Finset V := C.biUnion (fun w => ball G S H w)
  set R : Finset V := B \ C
  have hCB : C ⊆ B := fun w hw => Finset.mem_biUnion.mpr ⟨w, hw, Finset.mem_insert_self w _⟩
  have hBsub : B ⊆ S \ H := Finset.biUnion_subset.mpr (fun w hw => ball_sub (hCsub hw))
  have hBC_card : B.card = C.card + R.card := by
    have hu : C ∪ R = B := Finset.union_sdiff_of_subset hCB
    rw [← hu, Finset.card_union_of_disjoint Finset.disjoint_sdiff]
  have hB6 : 6 ≤ B.card := by
    obtain ⟨w0, hw0⟩ := hCne
    have h1 := ball_card hHS (hdeg w0 (Finset.sdiff_subset (hCsub hw0)))
    have h2 := (hC1 w0 hw0).1
    have h3 : ball G S H w0 ⊆ B := Finset.subset_biUnion_of_mem (fun w => ball G S H w) hw0
    have h4 := Finset.card_le_card h3
    omega
  suffices hR4 : 4 ≤ R.card by omega
  by_contra hRlt
  have hRle3 : R.card ≤ 3 := by omega
  have hpS : p ∈ S := hHS hpH
  have hdCR : ∀ w ∈ C, 5 ≤ dS G C w + dS G R w := by
    intro w hw
    have h1 := dS_split (G := G) hHS w
    have h2 := hdeg w (Finset.sdiff_subset (hCsub hw))
    have h3 := (hC1 w hw).1
    have hsub : (S \ H).filter (G.Adj w) ⊆ (C ∪ R).filter (G.Adj w) := by
      intro z hz
      obtain ⟨hzO, hwz⟩ := Finset.mem_filter.mp hz
      refine Finset.mem_filter.mpr ⟨?_, hwz⟩
      rw [Finset.union_sdiff_of_subset hCB]
      exact Finset.mem_biUnion.mpr ⟨w, hw, Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hzO, hwz⟩)⟩
    have h4 := Finset.card_le_card hsub
    have h5 : ((C ∪ R).filter (G.Adj w)).card = dS G C w + dS G R w := dS_union Finset.disjoint_sdiff w
    unfold dS at h1 h2 h3 h4; omega
  have hdC_lb : ∀ w ∈ C, 5 - R.card ≤ dS G C w := fun w hw => by
    have h1 := hdCR w hw
    have h2 : dS G R w ≤ R.card := dS_le_card R w
    omega
  have hdC2 : ∀ w ∈ C, 2 ≤ dS G C w := fun w hw => by have := hdC_lb w hw; omega
  have htfC : ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, G.Adj x y → G.Adj y z → ¬ G.Adj x z := by
    intro x hx y hy z hz hxy hyz hxz
    have hxp : x ≠ p := fun e => (Finset.mem_sdiff.mp (hCsub hx)).2 (e ▸ hpH)
    have hyp : y ≠ p := fun e => (Finset.mem_sdiff.mp (hCsub hy)).2 (e ▸ hpH)
    have hzp : z ≠ p := fun e => (Finset.mem_sdiff.mp (hCsub hz)).2 (e ▸ hpH)
    have hxy_ne : x ≠ y := G.ne_of_adj hxy
    have hyz_ne : y ≠ z := G.ne_of_adj hyz
    have hxz_ne : x ≠ z := G.ne_of_adj hxz
    refine hnoK4 {p, x, y, z} ⟨?_, ?_⟩ ?_
    · intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact hpS
      · exact Finset.sdiff_subset (hCsub hx)
      · exact Finset.sdiff_subset (hCsub hy)
      · exact Finset.sdiff_subset (hCsub hz)
    · intro u hu v hv huv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
      all_goals first
        | exact absurd rfl huv
        | exact (hC1 _ hx).2.symm | exact (hC1 _ hy).2.symm | exact (hC1 _ hz).2.symm
        | exact (hC1 _ hx).2 | exact (hC1 _ hy).2 | exact (hC1 _ hz).2
        | assumption | exact SimpleGraph.Adj.symm ‹_›
    · rw [Finset.card_insert_of_notMem (by simp [hxp.symm, hyp.symm, hzp.symm]),
          Finset.card_insert_of_notMem (by simp [hxy_ne, hxz_ne]),
          Finset.card_insert_of_notMem (by simp [hyz_ne]), Finset.card_singleton]
  let Plen : ℕ → Prop := fun k =>
    ∃ f : ℕ → V, (∀ i ≤ k, f i ∈ C) ∧ (∀ i ≤ k, ∀ j ≤ k, f i = f j → i = j) ∧
      (∀ i < k, G.Adj (f i) (f (i + 1)))
  have hP0 : Plen 0 := by
    obtain ⟨x0, hx0⟩ := hCne
    exact ⟨fun _ => x0, fun _ _ => hx0, fun i hi j hj _ => by omega, fun i hi => by omega⟩
  have hpC : p ∉ C := fun h => (Finset.mem_sdiff.mp (hCsub h)).2 hpH
  have hnoP5 : ¬ Plen 5 := by
    rintro ⟨f, hfC, hfinj, hfadj⟩
    have hnd : [p, f 0, f 1, f 2, f 3, f 4, f 5].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true, ← ne_eq]
      refine ⟨⟨fun e => hpC (e ▸ hfC 0 (by omega)), fun e => hpC (e ▸ hfC 1 (by omega)),
               fun e => hpC (e ▸ hfC 2 (by omega)), fun e => hpC (e ▸ hfC 3 (by omega)),
               fun e => hpC (e ▸ hfC 4 (by omega)), fun e => hpC (e ▸ hfC 5 (by omega))⟩,
              ⟨fun e => by have := hfinj 0 (by omega) 1 (by omega) e; omega,
               fun e => by have := hfinj 0 (by omega) 2 (by omega) e; omega,
               fun e => by have := hfinj 0 (by omega) 3 (by omega) e; omega,
               fun e => by have := hfinj 0 (by omega) 4 (by omega) e; omega,
               fun e => by have := hfinj 0 (by omega) 5 (by omega) e; omega⟩,
              ⟨fun e => by have := hfinj 1 (by omega) 2 (by omega) e; omega,
               fun e => by have := hfinj 1 (by omega) 3 (by omega) e; omega,
               fun e => by have := hfinj 1 (by omega) 4 (by omega) e; omega,
               fun e => by have := hfinj 1 (by omega) 5 (by omega) e; omega⟩,
              ⟨fun e => by have := hfinj 2 (by omega) 3 (by omega) e; omega,
               fun e => by have := hfinj 2 (by omega) 4 (by omega) e; omega,
               fun e => by have := hfinj 2 (by omega) 5 (by omega) e; omega⟩,
              ⟨fun e => by have := hfinj 3 (by omega) 4 (by omega) e; omega,
               fun e => by have := hfinj 3 (by omega) 5 (by omega) e; omega⟩,
              fun e => by have := hfinj 4 (by omega) 5 (by omega) e; omega⟩
    exact c7 hfree hnd (hC1 _ (hfC 0 (by omega))).2.symm (hfadj 0 (by omega))
      (hfadj 1 (by omega)) (hfadj 2 (by omega)) (hfadj 3 (by omega)) (hfadj 4 (by omega))
      (hC1 _ (hfC 5 (by omega))).2
  classical
  set k := Nat.findGreatest Plen 5
  have hPk : Plen k := Nat.findGreatest_spec (m := 0) (Nat.zero_le 5) hP0
  have hk5 : k ≤ 5 := Nat.findGreatest_le 5
  have hk4 : k ≤ 4 := by
    by_contra h
    have heq : k = 5 := by omega
    exact hnoP5 (heq ▸ hPk)
  have hnoPsucc : ¬ Plen (k + 1) := fun h => by
    have := Nat.le_findGreatest (by omega : k + 1 ≤ 5) h; omega
  obtain ⟨f, hfC, hfinj, hfadj⟩ := hPk
  have hnb0 : ∀ w ∈ C, G.Adj (f 0) w → ∃ i, 1 ≤ i ∧ i ≤ k ∧ w = f i := by
    intro w hw hfw
    by_contra hnot; push Not at hnot
    have hnotall : ∀ i ≤ k, w ≠ f i := fun i hi => by
      by_cases hi0 : i = 0
      · subst hi0; exact (G.ne_of_adj hfw).symm
      · exact hnot i (by omega) hi
    apply hnoPsucc
    refine ⟨fun i => if i = 0 then w else f (i - 1), ?_, ?_, ?_⟩
    · intro i hi; by_cases h0 : i = 0 <;> simp [h0, hw, hfC (i - 1) (by omega)]
    · intro i hi j hj e
      by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0 <;> simp only [hi0, hj0, if_true, if_false] at e
      · omega
      · exact absurd e (hnotall (j - 1) (by omega))
      · exact absurd e.symm (hnotall (i - 1) (by omega))
      · have := hfinj (i - 1) (by omega) (j - 1) (by omega) e; omega
    · intro i hi
      by_cases hi0 : i = 0
      · subst hi0; simpa using hfw.symm
      · simp only [hi0, if_false, show i + 1 ≠ 0 by omega, Nat.add_sub_cancel]
        have := hfadj (i - 1) (by omega); rwa [show i - 1 + 1 = i by omega] at this
  have hnbk : ∀ w ∈ C, G.Adj (f k) w → ∃ i, i < k ∧ w = f i := by
    intro w hw hfw
    by_contra hnot; push Not at hnot
    have hnotall : ∀ i ≤ k, w ≠ f i := fun i hi => by
      by_cases hik : i = k
      · subst hik; exact (G.ne_of_adj hfw).symm
      · exact hnot i (by omega)
    apply hnoPsucc
    refine ⟨fun i => if i ≤ k then f i else w, ?_, ?_, ?_⟩
    · intro i hi; by_cases hle : i ≤ k <;> simp [hle, hw, hfC i]
    · intro i hi j hj e
      by_cases hik : i ≤ k <;> by_cases hjk : j ≤ k <;> simp only [hik, hjk, if_true, if_false] at e
      · exact hfinj i hik j hjk e
      · exact absurd e.symm (hnotall i hik)
      · exact absurd e (hnotall j hjk)
      · omega
    · intro i hi
      by_cases hik : i + 1 ≤ k
      · simp only [show i ≤ k by omega, hik, if_true]; exact hfadj i (by omega)
      · have hik' : i = k := by omega
        subst hik'
        simp [hfw]
  have hk3 : 3 ≤ k := by
    have hsub : C.filter (G.Adj (f 0)) ⊆ ((Finset.Icc 1 k).erase 2).image f := by
      intro w hw
      obtain ⟨hwC, hfw⟩ := Finset.mem_filter.mp hw
      obtain ⟨i, hi1, hik, rfl⟩ := hnb0 w hwC hfw
      have hi2 : i ≠ 2 := by
        intro e; subst e
        exact htfC (f 0) (hfC 0 (by omega)) (f 1) (hfC 1 (by omega)) (f 2) (hfC 2 (by omega))
          (hfadj 0 (by omega)) (hfadj 1 (by omega)) hfw
      exact Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨hi2, Finset.mem_Icc.mpr ⟨hi1, hik⟩⟩, rfl⟩
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_image_le (f := f) (s := (Finset.Icc 1 k).erase 2)
    have h4 := hdC2 (f 0) (hfC 0 (by omega))
    unfold dS at h4
    by_cases h2k : 2 ≤ k
    · have h2m : 2 ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨by omega, h2k⟩
      rw [Finset.card_erase_of_mem h2m, Nat.card_Icc] at h2
      omega
    · have hle : ((Finset.Icc 1 k).erase 2).card ≤ (Finset.Icc 1 k).card := Finset.card_erase_le
      rw [Nat.card_Icc] at hle
      omega
  have hR3 : R.card = 3 := by
    by_contra hne3
    have hR2 : R.card ≤ 2 := by omega
    have h30 : 3 ≤ dS G C (f 0) := by have := hdC_lb (f 0) (hfC 0 (by omega)); omega
    have hsub : C.filter (G.Adj (f 0)) ⊆ {f 1, f 3, f 4} := by
      intro w hw; obtain ⟨hwC, hfw⟩ := Finset.mem_filter.mp hw
      obtain ⟨i, hi1, hik, rfl⟩ := hnb0 w hwC hfw
      have hi2 : i ≠ 2 := fun e => by
        subst e
        exact htfC (f 0) (hfC 0 (by omega)) (f 1) (hfC 1 (by omega)) (f 2) (hfC 2 (by omega))
          (hfadj 0 (by omega)) (hfadj 1 (by omega)) hfw
      have : i = 1 ∨ i = 3 ∨ i = 4 := by omega
      rcases this with rfl | rfl | rfl <;> simp
    have hcard : ({f 1, f 3, f 4} : Finset V).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
    have heq : C.filter (G.Adj (f 0)) = {f 1, f 3, f 4} := by
      apply Finset.eq_of_subset_of_card_le hsub
      unfold dS at h30; omega
    have hk4eq : k = 4 := by
      by_contra hlt
      have hk3eq : k = 3 := by omega
      have hsub2 : C.filter (G.Adj (f 0)) ⊆ {f 1, f 3} := by
        intro w hw; obtain ⟨hwC, hfw⟩ := Finset.mem_filter.mp hw
        obtain ⟨i, hi1, hik, rfl⟩ := hnb0 w hwC hfw
        have hi2 : i ≠ 2 := fun e => by
          subst e
          exact htfC (f 0) (hfC 0 (by omega)) (f 1) (hfC 1 (by omega)) (f 2) (hfC 2 (by omega))
            (hfadj 0 (by omega)) (hfadj 1 (by omega)) hfw
        have : i = 1 ∨ i = 3 := by omega
        rcases this with rfl | rfl <;> simp
      have := (Finset.card_le_card hsub2).trans Finset.card_le_two
      unfold dS at h30; omega
    have h03 : G.Adj (f 0) (f 3) := (Finset.mem_filter.mp (heq ▸ (by simp : f 3 ∈ ({f 1, f 3, f 4} : Finset V)))).2
    have h04 : G.Adj (f 0) (f 4) := (Finset.mem_filter.mp (heq ▸ (by simp : f 4 ∈ ({f 1, f 3, f 4} : Finset V)))).2
    exact htfC (f 0) (hfC 0 (by omega)) (f 3) (hfC 3 (by omega)) (f 4) (hfC 4 (by omega))
      h03 (hfadj 3 (by omega)) h04
  obtain ⟨r1, hr1R, hR2⟩ : ∃ r1 ∈ R, (R.erase r1).card = 2 := by
    obtain ⟨r1, hr1⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
    exact ⟨r1, hr1, by rw [Finset.card_erase_of_mem hr1, hR3]⟩
  obtain ⟨r2, hr2e⟩ := Finset.card_pos.mp (by omega : 0 < (R.erase r1).card)
  have hr12 : r1 ≠ r2 := (Finset.mem_erase.mp hr2e).1.symm
  have hr2R : r2 ∈ R := (Finset.mem_erase.mp hr2e).2
  have hr1nC : r1 ∉ C := (Finset.mem_sdiff.mp hr1R).2
  have hr2nC : r2 ∉ C := (Finset.mem_sdiff.mp hr2R).2
  have hr1np : r1 ≠ p := fun e => (Finset.mem_sdiff.mp (hBsub (Finset.mem_sdiff.mp hr1R).1)).2 (e ▸ hpH)
  have hr2np : r2 ≠ p := fun e => (Finset.mem_sdiff.mp (hBsub (Finset.mem_sdiff.mp hr2R).1)).2 (e ▸ hpH)
  have hadjR : ∀ v ∈ C, dS G C v ≤ 2 → G.Adj v r1 ∧ G.Adj v r2 := by
    intro v hv hdv
    have h1 := hdCR v hv
    have heq : R.filter (G.Adj v) = R := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by unfold dS at h1 hdv; omega)
    exact ⟨(Finset.mem_filter.mp (heq ▸ hr1R)).2, (Finset.mem_filter.mp (heq ▸ hr2R)).2⟩
  have mk_c7 : ∀ (a0 a1 a2 a3 a4 a5 : V),
      a0 ∈ C → a5 ∈ C → [p, a0, a1, a2, a3, a4, a5].Nodup →
      G.Adj a0 a1 → G.Adj a1 a2 → G.Adj a2 a3 → G.Adj a3 a4 → G.Adj a4 a5 → False := by
    intro a0 a1 a2 a3 a4 a5 ha0 ha5 hnd e1 e2 e3 e4 e5
    exact c7 hfree hnd (hC1 a0 ha0).2.symm e1 e2 e3 e4 e5 (hC1 a5 ha5).2
  have no_ext_cyc : ∀ (i : ℕ), i ≤ k → G.Adj (f 0) (f k) →
      ∀ w ∈ C, G.Adj (f i) w → ∃ j ≤ k, w = f j := by
    intro i hi hcyc w hw hfw
    by_contra hnot; push Not at hnot
    apply hnoPsucc
    let g : ℕ → ℕ := fun t => if t ≤ i then i - t else k + 1 + i - t
    have hg_le : ∀ t ≤ k, g t ≤ k := by intro t ht; simp only [g]; split_ifs <;> omega
    have hg_inj : ∀ t1 ≤ k, ∀ t2 ≤ k, g t1 = g t2 → t1 = t2 := by
      intro t1 ht1 t2 ht2 e; simp only [g] at e; split_ifs at e <;> omega
    refine ⟨fun t => if t = 0 then w else f (g (t - 1)), ?_, ?_, ?_⟩
    · intro t ht; by_cases ht0 : t = 0
      · simp [ht0, hw]
      · simp [ht0, hfC (g (t - 1)) (hg_le (t - 1) (by omega))]
    · intro t1 ht1 t2 ht2 e
      by_cases h1 : t1 = 0 <;> by_cases h2 : t2 = 0 <;> simp only [h1, h2, if_true, if_false] at e
      · omega
      · exact absurd e (hnot (g (t2 - 1)) (hg_le (t2 - 1) (by omega)))
      · exact absurd e.symm (hnot (g (t1 - 1)) (hg_le (t1 - 1) (by omega)))
      · have := hg_inj (t1 - 1) (by omega) (t2 - 1) (by omega)
          (hfinj _ (hg_le _ (by omega)) _ (hg_le _ (by omega)) e)
        omega
    · intro t ht
      by_cases ht0 : t = 0
      · subst ht0; simp [g, hfw.symm]
      · simp only [ht0, if_false, show t + 1 ≠ 0 by omega, Nat.add_sub_cancel]
        by_cases hti : t ≤ i
        · have h1 : g (t - 1) = i - (t - 1) := by simp [g, show t - 1 ≤ i by omega]
          have h2 : g t = i - t := by simp [g, hti]
          rw [h1, h2]
          have := (hfadj (i - t) (by omega)).symm
          rwa [show i - t + 1 = i - (t - 1) by omega] at this
        · by_cases hti1 : t - 1 = i
          · have h1 : g (t - 1) = 0 := by simp [g, hti1]
            have h2 : g t = k := by simp [g, hti]; omega
            rw [h1, h2]; exact hcyc
          · have h1 : g (t - 1) = k + 1 + i - (t - 1) := by simp [g, show ¬ (t - 1 ≤ i) by omega]
            have h2 : g t = k + 1 + i - t := by simp [g, hti]
            rw [h1, h2]
            have := (hfadj (k + 1 + i - t) (by omega)).symm
            rwa [show k + 1 + i - t + 1 = k + 1 + i - (t - 1) by omega] at this
  rcases Nat.eq_or_lt_of_le hk3 with hk3eq | hk4'
  · have h03 : G.Adj (f 0) (f 3) := by
      by_contra hn03
      have hsub : C.filter (G.Adj (f 0)) ⊆ {f 1} := by
        intro w hw; obtain ⟨hwC, hfw⟩ := Finset.mem_filter.mp hw
        obtain ⟨i, hi1, hik, rfl⟩ := hnb0 w hwC hfw
        have hi2 : i ≠ 2 := fun e => by
          subst e; exact htfC (f 0) (hfC 0 (by omega)) (f 1) (hfC 1 (by omega)) (f 2) (hfC 2 (by omega))
            (hfadj 0 (by omega)) (hfadj 1 (by omega)) hfw
        have hi3 : i ≠ 3 := fun e => by subst e; exact hn03 hfw
        have : i = 1 := by omega
        simp [this]
      have hle := Finset.card_le_card hsub
      have h2 := hdC2 (f 0) (hfC 0 (by omega))
      unfold dS at h2; simp at hle; omega
    have hcyc : G.Adj (f 0) (f k) := hk3eq ▸ h03
    have hd_f0 : dS G C (f 0) ≤ 2 := by
      have hsub : C.filter (G.Adj (f 0)) ⊆ {f 1, f 3} := by
        intro w hw; obtain ⟨hwC, hfw⟩ := Finset.mem_filter.mp hw
        obtain ⟨j, hjk, rfl⟩ := no_ext_cyc 0 (by omega) hcyc w hwC hfw
        have hj0 : j ≠ 0 := fun e => G.loopless.irrefl _ (e ▸ hfw)
        have hj2 : j ≠ 2 := fun e => by
          subst e; exact htfC (f 0) (hfC 0 (by omega)) (f 1) (hfC 1 (by omega)) (f 2) (hfC 2 (by omega))
            (hfadj 0 (by omega)) (hfadj 1 (by omega)) hfw
        have : j = 1 ∨ j = 3 := by omega
        rcases this with rfl | rfl <;> simp
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    have hd_f1 : dS G C (f 1) ≤ 2 := by
      have hsub : C.filter (G.Adj (f 1)) ⊆ {f 0, f 2} := by
        intro w hw; obtain ⟨hwC, hfw⟩ := Finset.mem_filter.mp hw
        obtain ⟨j, hjk, rfl⟩ := no_ext_cyc 1 (by omega) hcyc w hwC hfw
        have hj1 : j ≠ 1 := fun e => G.loopless.irrefl _ (e ▸ hfw)
        have hj3 : j ≠ 3 := fun e => by
          subst e; exact htfC (f 1) (hfC 1 (by omega)) (f 2) (hfC 2 (by omega)) (f 3) (hfC 3 (by omega))
            (hfadj 1 (by omega)) (hfadj 2 (by omega)) hfw
        have : j = 0 ∨ j = 2 := by omega
        rcases this with rfl | rfl <;> simp
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    have hd_f2 : dS G C (f 2) ≤ 2 := by
      have hsub : C.filter (G.Adj (f 2)) ⊆ {f 1, f 3} := by
        intro w hw; obtain ⟨hwC, hfw⟩ := Finset.mem_filter.mp hw
        obtain ⟨j, hjk, rfl⟩ := no_ext_cyc 2 (by omega) hcyc w hwC hfw
        have hj2 : j ≠ 2 := fun e => G.loopless.irrefl _ (e ▸ hfw)
        have hj0 : j ≠ 0 := fun e => by
          subst e; exact htfC (f 0) (hfC 0 (by omega)) (f 1) (hfC 1 (by omega)) (f 2) (hfC 2 (by omega))
            (hfadj 0 (by omega)) (hfadj 1 (by omega)) hfw.symm
        have : j = 1 ∨ j = 3 := by omega
        rcases this with rfl | rfl <;> simp
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    have hr_f0 := hadjR (f 0) (hfC 0 (by omega)) hd_f0
    have hr_f1 := hadjR (f 1) (hfC 1 (by omega)) hd_f1
    have hr_f2 := hadjR (f 2) (hfC 2 (by omega)) hd_f2
    have hnd7 : [p, f 0, r1, f 1, r2, f 2, f 3].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true, ← ne_eq]
      refine ⟨⟨fun e => hpC (e ▸ hfC 0 (by omega)), hr1np.symm, fun e => hpC (e ▸ hfC 1 (by omega)),
               hr2np.symm, fun e => hpC (e ▸ hfC 2 (by omega)), fun e => hpC (e ▸ hfC 3 (by omega))⟩,
              ⟨fun e => hr1nC (e ▸ hfC 0 (by omega)),
               fun e => by have := hfinj 0 (by omega) 1 (by omega) e; omega,
               fun e => hr2nC (e ▸ hfC 0 (by omega)),
               fun e => by have := hfinj 0 (by omega) 2 (by omega) e; omega,
               fun e => by have := hfinj 0 (by omega) 3 (by omega) e; omega⟩,
              ⟨fun e => hr1nC (e.symm ▸ hfC 1 (by omega)), hr12,
               fun e => hr1nC (e.symm ▸ hfC 2 (by omega)), fun e => hr1nC (e.symm ▸ hfC 3 (by omega))⟩,
              ⟨fun e => hr2nC (e ▸ hfC 1 (by omega)),
               fun e => by have := hfinj 1 (by omega) 2 (by omega) e; omega,
               fun e => by have := hfinj 1 (by omega) 3 (by omega) e; omega⟩,
              ⟨fun e => hr2nC (e.symm ▸ hfC 2 (by omega)), fun e => hr2nC (e.symm ▸ hfC 3 (by omega))⟩,
              fun e => by have := hfinj 2 (by omega) 3 (by omega) e; omega⟩
    exact mk_c7 (f 0) r1 (f 1) r2 (f 2) (f 3) (hfC 0 (by omega)) (hfC 3 (by omega)) hnd7
      hr_f0.1 hr_f1.1.symm hr_f1.2 hr_f2.2.symm (hfadj 2 (by omega))
  · have hk4eq : k = 4 := by omega
    by_cases h04 : G.Adj (f 0) (f 4)
    · have hcyc : G.Adj (f 0) (f k) := hk4eq.symm ▸ h04
      have hd_f0 : dS G C (f 0) ≤ 2 := by
        have hsub : C.filter (G.Adj (f 0)) ⊆ {f 1, f 4} := by
          intro w hw; obtain ⟨hwC, hfw⟩ := Finset.mem_filter.mp hw
          obtain ⟨j, hjk, rfl⟩ := no_ext_cyc 0 (by omega) hcyc w hwC hfw
          have hj0 : j ≠ 0 := fun e => G.loopless.irrefl _ (e ▸ hfw)
          have hj2 : j ≠ 2 := fun e => by
            subst e; exact htfC (f 0) (hfC 0 (by omega)) (f 1) (hfC 1 (by omega)) (f 2) (hfC 2 (by omega))
              (hfadj 0 (by omega)) (hfadj 1 (by omega)) hfw
          have hj3 : j ≠ 3 := fun e => by
            subst e; exact htfC (f 0) (hfC 0 (by omega)) (f 3) (hfC 3 (by omega)) (f 4) (hfC 4 (by omega))
              hfw (hfadj 3 (by omega)) h04
          have : j = 1 ∨ j = 4 := by omega
          rcases this with rfl | rfl <;> simp
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
      have hd_f1 : dS G C (f 1) ≤ 2 := by
        have hsub : C.filter (G.Adj (f 1)) ⊆ {f 0, f 2} := by
          intro w hw; obtain ⟨hwC, hfw⟩ := Finset.mem_filter.mp hw
          obtain ⟨j, hjk, rfl⟩ := no_ext_cyc 1 (by omega) hcyc w hwC hfw
          have hj1 : j ≠ 1 := fun e => G.loopless.irrefl _ (e ▸ hfw)
          have hj3 : j ≠ 3 := fun e => by
            subst e; exact htfC (f 1) (hfC 1 (by omega)) (f 2) (hfC 2 (by omega)) (f 3) (hfC 3 (by omega))
              (hfadj 1 (by omega)) (hfadj 2 (by omega)) hfw
          have hj4 : j ≠ 4 := fun e => by
            subst e; exact htfC (f 0) (hfC 0 (by omega)) (f 1) (hfC 1 (by omega)) (f 4) (hfC 4 (by omega))
              (hfadj 0 (by omega)) hfw h04
          have : j = 0 ∨ j = 2 := by omega
          rcases this with rfl | rfl <;> simp
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
      have hr_f0 := hadjR (f 0) (hfC 0 (by omega)) hd_f0
      have hr_f1 := hadjR (f 1) (hfC 1 (by omega)) hd_f1
      have hnd7 : [p, f 0, r1, f 1, f 2, f 3, f 4].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true, ← ne_eq]
        refine ⟨⟨fun e => hpC (e ▸ hfC 0 (by omega)), hr1np.symm, fun e => hpC (e ▸ hfC 1 (by omega)),
                 fun e => hpC (e ▸ hfC 2 (by omega)), fun e => hpC (e ▸ hfC 3 (by omega)),
                 fun e => hpC (e ▸ hfC 4 (by omega))⟩,
                ⟨fun e => hr1nC (e ▸ hfC 0 (by omega)),
                 fun e => by have := hfinj 0 (by omega) 1 (by omega) e; omega,
                 fun e => by have := hfinj 0 (by omega) 2 (by omega) e; omega,
                 fun e => by have := hfinj 0 (by omega) 3 (by omega) e; omega,
                 fun e => by have := hfinj 0 (by omega) 4 (by omega) e; omega⟩,
                ⟨fun e => hr1nC (e.symm ▸ hfC 1 (by omega)), fun e => hr1nC (e.symm ▸ hfC 2 (by omega)),
                 fun e => hr1nC (e.symm ▸ hfC 3 (by omega)), fun e => hr1nC (e.symm ▸ hfC 4 (by omega))⟩,
                ⟨fun e => by have := hfinj 1 (by omega) 2 (by omega) e; omega,
                 fun e => by have := hfinj 1 (by omega) 3 (by omega) e; omega,
                 fun e => by have := hfinj 1 (by omega) 4 (by omega) e; omega⟩,
                ⟨fun e => by have := hfinj 2 (by omega) 3 (by omega) e; omega,
                 fun e => by have := hfinj 2 (by omega) 4 (by omega) e; omega⟩,
                fun e => by have := hfinj 3 (by omega) 4 (by omega) e; omega⟩
      exact mk_c7 (f 0) r1 (f 1) (f 2) (f 3) (f 4) (hfC 0 (by omega)) (hfC 4 (by omega)) hnd7
        hr_f0.1 hr_f1.1.symm (hfadj 1 (by omega)) (hfadj 2 (by omega)) (hfadj 3 (by omega))
    · have h03 : G.Adj (f 0) (f 3) := by
        by_contra hn03
        have hsub : C.filter (G.Adj (f 0)) ⊆ {f 1} := by
          intro w hw; obtain ⟨hwC, hfw⟩ := Finset.mem_filter.mp hw
          obtain ⟨i, hi1, hik, rfl⟩ := hnb0 w hwC hfw
          have hi2 : i ≠ 2 := fun e => by
            subst e; exact htfC (f 0) (hfC 0 (by omega)) (f 1) (hfC 1 (by omega)) (f 2) (hfC 2 (by omega))
              (hfadj 0 (by omega)) (hfadj 1 (by omega)) hfw
          have hi3 : i ≠ 3 := fun e => by subst e; exact hn03 hfw
          have hi4 : i ≠ 4 := fun e => by subst e; exact h04 hfw
          have : i = 1 := by omega
          simp [this]
        have hle := Finset.card_le_card hsub
        have h2 := hdC2 (f 0) (hfC 0 (by omega))
        unfold dS at h2; simp at hle; omega
      have h41 : G.Adj (f 4) (f 1) := by
        by_contra hn41
        have hsub : C.filter (G.Adj (f 4)) ⊆ {f 3} := by
          intro w hw; obtain ⟨hwC, hfw⟩ := Finset.mem_filter.mp hw
          obtain ⟨i, hik, rfl⟩ := hnbk w hwC (hk4eq.symm ▸ hfw)
          have hi0 : i ≠ 0 := fun e => by subst e; exact h04 hfw.symm
          have hi1 : i ≠ 1 := fun e => by subst e; exact hn41 hfw
          have hi2 : i ≠ 2 := fun e => by
            subst e; exact htfC (f 2) (hfC 2 (by omega)) (f 3) (hfC 3 (by omega)) (f 4) (hfC 4 (by omega))
              (hfadj 2 (by omega)) (hfadj 3 (by omega)) hfw.symm
          have : i = 3 := by omega
          simp [this]
        have hle := Finset.card_le_card hsub
        have h2 := hdC2 (f 4) (hfC 4 (by omega))
        unfold dS at h2; simp at hle; omega
      have hnb_k23 : ∀ v ∈ ({f 0, f 2, f 4} : Finset V), dS G C v ≤ 2 := by
        intro v hv
        have hvC : v ∈ C := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl <;> exact hfC _ (by omega)
        have hsub : C.filter (G.Adj v) ⊆ {f 1, f 3} := by
          intro w hw; obtain ⟨hwC, hvw⟩ := Finset.mem_filter.mp hw
          have hmem : ∃ j ≤ 4, w = f j := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl | rfl
            · obtain ⟨j, _, hjk, rfl⟩ := hnb0 w hwC hvw; exact ⟨j, by omega, rfl⟩
            · by_contra hnot; push Not at hnot
              apply hnoP5
              let seq : ℕ → V := fun i => match i with
                | 0 => w | 1 => f 2 | 2 => f 1 | 3 => f 0 | 4 => f 3 | _ => f 4
              refine ⟨seq, ?_, ?_, ?_⟩
              · intro i hi; match i with
                | 0 => exact hwC | 1 => exact hfC 2 (by omega) | 2 => exact hfC 1 (by omega)
                | 3 => exact hfC 0 (by omega) | 4 => exact hfC 3 (by omega) | 5 => exact hfC 4 (by omega)
                | i + 6 => omega
              · intro i hi j hj e
                have hnf : ∀ t ≤ 4, w ≠ f t := fun t ht => hnot t ht
                have hi5 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
                have hj5 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
                rcases hi5 with rfl | rfl | rfl | rfl | rfl | rfl <;>
                rcases hj5 with rfl | rfl | rfl | rfl | rfl | rfl
                all_goals first
                  | rfl
                  | exact absurd e (hnf _ (by omega))
                  | exact absurd e.symm (hnf _ (by omega))
                  | (have := hfinj _ (by omega) _ (by omega) e; omega)
              · intro i hi; match i with
                | 0 => exact hvw.symm | 1 => exact (hfadj 1 (by omega)).symm
                | 2 => exact (hfadj 0 (by omega)).symm | 3 => exact h03
                | 4 => exact hfadj 3 (by omega) | i + 5 => omega
            · obtain ⟨j, hjk, rfl⟩ := hnbk w hwC (hk4eq.symm ▸ hvw); exact ⟨j, by omega, rfl⟩
          obtain ⟨j, hj4, rfl⟩ := hmem
          have hnot024 : j ≠ 0 ∧ j ≠ 2 ∧ j ≠ 4 := by
            have hv1 : G.Adj v (f 1) := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hv
              rcases hv with rfl | rfl | rfl
              · exact hfadj 0 (by omega)
              · exact (hfadj 1 (by omega)).symm
              · exact h41
            refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
            · subst e; exact htfC v hvC (f 1) (hfC 1 (by omega)) (f 0) (hfC 0 (by omega))
                hv1 (hfadj 0 (by omega)).symm hvw
            · subst e; exact htfC v hvC (f 1) (hfC 1 (by omega)) (f 2) (hfC 2 (by omega))
                hv1 (hfadj 1 (by omega)) hvw
            · subst e; exact htfC v hvC (f 1) (hfC 1 (by omega)) (f 4) (hfC 4 (by omega))
                hv1 h41.symm hvw
          have : j = 1 ∨ j = 3 := by omega
          rcases this with rfl | rfl <;> simp
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
      have hr_f0 := hadjR (f 0) (hfC 0 (by omega)) (hnb_k23 (f 0) (by simp))
      have hr_f2 := hadjR (f 2) (hfC 2 (by omega)) (hnb_k23 (f 2) (by simp))
      have hr_f4 := hadjR (f 4) (hfC 4 (by omega)) (hnb_k23 (f 4) (by simp))
      have hnd7 : [p, f 0, r1, f 2, r2, f 4, f 3].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true, ← ne_eq]
        refine ⟨⟨fun e => hpC (e ▸ hfC 0 (by omega)), hr1np.symm, fun e => hpC (e ▸ hfC 2 (by omega)),
                 hr2np.symm, fun e => hpC (e ▸ hfC 4 (by omega)), fun e => hpC (e ▸ hfC 3 (by omega))⟩,
                ⟨fun e => hr1nC (e ▸ hfC 0 (by omega)),
                 fun e => by have := hfinj 0 (by omega) 2 (by omega) e; omega,
                 fun e => hr2nC (e ▸ hfC 0 (by omega)),
                 fun e => by have := hfinj 0 (by omega) 4 (by omega) e; omega,
                 fun e => by have := hfinj 0 (by omega) 3 (by omega) e; omega⟩,
                ⟨fun e => hr1nC (e.symm ▸ hfC 2 (by omega)), hr12,
                 fun e => hr1nC (e.symm ▸ hfC 4 (by omega)), fun e => hr1nC (e.symm ▸ hfC 3 (by omega))⟩,
                ⟨fun e => hr2nC (e ▸ hfC 2 (by omega)),
                 fun e => by have := hfinj 2 (by omega) 4 (by omega) e; omega,
                 fun e => by have := hfinj 2 (by omega) 3 (by omega) e; omega⟩,
                ⟨fun e => hr2nC (e.symm ▸ hfC 4 (by omega)), fun e => hr2nC (e.symm ▸ hfC 3 (by omega))⟩,
                fun e => by have := hfinj 4 (by omega) 3 (by omega) e; omega⟩
      exact mk_c7 (f 0) r1 (f 2) r2 (f 4) (f 3) (hfC 0 (by omega)) (hfC 3 (by omega)) hnd7
        hr_f0.1 hr_f2.1.symm hr_f2.2 hr_f4.2.symm (hfadj 3 (by omega)).symm
end SingleBall
theorem bit_eq_testBit (x i : Nat) : bit x i = x.testBit i := by
  unfold bit
  rw [Nat.testBit_eq_decide_div_mod_eq]
  by_cases h : x / 2 ^ i % 2 = 1 <;> simp [h]
theorem bit_zero (p : Nat) : bit 0 p = false := by
  simp [bit_eq_testBit]
theorem bit_pow (i p : Nat) : bit (2 ^ i) p = decide (i = p) := by
  simp [bit_eq_testBit, Nat.testBit_two_pow]
theorem bit_add_pow_self {v j p : Nat} (hv : bit v j = false) :
    bit (v + 2 ^ j) p = (bit v p || decide (p = j)) := by
  unfold bit at hv ⊢
  simp only [beq_eq_false_iff_ne, ne_eq] at hv
  have hv0 : v / 2 ^ j % 2 = 0 := by omega
  rcases Nat.lt_trichotomy p j with hlt | rfl | hgt
  · have hd : 2 ^ j = 2 ^ p * 2 ^ (j - p) := by rw [← Nat.pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
    have hdiv : (v + 2 ^ j) / 2 ^ p = v / 2 ^ p + 2 ^ (j - p) := by
      rw [hd, Nat.add_mul_div_left _ _ (Nat.two_pow_pos p)]
    have heven : 2 ^ (j - p) % 2 = 0 := by
      obtain ⟨k, hk⟩ : ∃ k, j - p = k + 1 := ⟨j - p - 1, by omega⟩
      rw [hk, Nat.pow_succ]; omega
    have hne : p ≠ j := Nat.ne_of_lt hlt
    have hmod : (v / 2 ^ p + 2 ^ (j - p)) % 2 = v / 2 ^ p % 2 := by omega
    simp [hdiv, hne, hmod]
  · have hdiv : (v + 2 ^ p) / 2 ^ p = v / 2 ^ p + 1 := Nat.add_div_right v (Nat.two_pow_pos p)
    have hmod : (v / 2 ^ p + 1) % 2 = 1 := by omega
    simp [hdiv, hmod]
  · have hstep : (v + 2 ^ j) / 2 ^ (j + 1) = v / 2 ^ (j + 1) := by
      rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
          Nat.add_div_right v (Nat.two_pow_pos j)]
      omega
    have hd : 2 ^ p = 2 ^ (j + 1) * 2 ^ (p - (j + 1)) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
    have hne : p ≠ j := Nat.ne_of_gt hgt
    rw [hd, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hstep]
    simp [hne]
def maskR (B : Nat → Bool) : Nat → Nat → Nat
  | _, 0 => 0
  | i, f + 1 => (if B i then 2 ^ i else 0) + maskR B (i + 1) f
theorem maskR_div_pow (B : Nat → Bool) (f : Nat) : ∀ i, 2 ^ i ∣ maskR B i f := by
  induction f with
  | zero => intro i; simp [maskR]
  | succ f ih =>
    intro i
    simp only [maskR]
    apply Nat.dvd_add
    · split_ifs <;> simp
    · exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ i)) (ih (i + 1))
theorem bit_maskR (B : Nat → Bool) (f : Nat) : ∀ i p,
    bit (maskR B i f) p = true ↔ (i ≤ p ∧ p < i + f ∧ B p = true) := by
  induction f with
  | zero => intro i p; simp [maskR, bit_zero]; omega
  | succ f ih =>
    intro i p
    simp only [maskR]
    have hbit_add : ∀ c : Bool, bit ((if c then 2 ^ i else 0) + maskR B (i + 1) f) p =
        ((c && decide (p = i)) || bit (maskR B (i + 1) f) p) := by
      intro c
      cases c
      · simp
      · simp only [if_true, Bool.true_and]
        have hlt : bit (maskR B (i + 1) f) i = false := by
          cases h' : bit (maskR B (i + 1) f) i
          · rfl
          · have := (ih (i + 1) i).mp h'; omega
        rw [Nat.add_comm, bit_add_pow_self hlt, Bool.or_comm]
    rw [hbit_add, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro (⟨hB, rfl⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨le_rfl, by omega, hB⟩
      · exact ⟨by omega, by omega, h3⟩
    · rintro ⟨h1, h2, h3⟩
      by_cases hpi : p = i
      · subst hpi; left; exact ⟨h3, rfl⟩
      · right; exact ⟨by omega, by omega, h3⟩
theorem bit_add_maskR (B : Nat → Bool) {S i f : Nat} (hS : S < 2 ^ i) (p : Nat) :
    bit (S + maskR B i f) p = (bit S p || bit (maskR B i f) p) := by
  obtain ⟨q, hq⟩ := maskR_div_pow B f i
  rw [hq]
  by_cases hpi : p < i
  · have hbm : bit (2 ^ i * q) p = false := by
      rw [← hq]
      cases h' : bit (maskR B i f) p
      · rfl
      · have := (bit_maskR B f i p).mp h'; omega
    rw [hbm, Bool.or_false]
    unfold bit
    have hd : 2 ^ i * q = 2 ^ p * (2 ^ (i - p) * q) := by
      rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le (le_of_lt hpi)]
    rw [hd, Nat.add_mul_div_left _ _ (Nat.two_pow_pos p)]
    have heven : (2 ^ (i - p) * q) % 2 = 0 := by
      obtain ⟨k, hk⟩ : ∃ k, i - p = k + 1 := ⟨i - p - 1, by omega⟩
      rw [hk, Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]; omega
    have hmod : (S / 2 ^ p + 2 ^ (i - p) * q) % 2 = S / 2 ^ p % 2 := by omega
    rw [hmod]
  · have hge : i ≤ p := by omega
    have hbs : bit S p = false := by
      rw [bit_eq_testBit]
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hS (Nat.pow_le_pow_right (by norm_num) hge))
    rw [hbs, Bool.false_or]
    unfold bit
    have hd : 2 ^ p = 2 ^ i * 2 ^ (p - i) := by rw [← Nat.pow_add, Nat.add_sub_of_le hge]
    rw [hd, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos i), Nat.div_eq_of_lt hS, zero_add,
        Nat.mul_div_right _ (Nat.two_pow_pos i)]
theorem popn_eq_card (n x : Nat) :
    popn n x = ((Finset.range n).filter (fun i => bit x i = true)).card := by
  induction n with
  | zero => simp [popn]
  | succ n ih =>
    rw [popn, ih, Finset.range_add_one, Finset.filter_insert]
    by_cases h : bit x n = true
    · rw [if_pos h, if_pos h, Finset.card_insert_of_notMem (by simp), Nat.add_comm]
    · have hf : bit x n = false := by cases h' : bit x n <;> simp_all
      rw [if_neg h, hf]; simp
theorem hasCommon_iff (n x y : Nat) :
    hasCommon n x y = true ↔ ∃ p < n, bit x p = true ∧ bit y p = true := by
  induction n with
  | zero => simp [hasCommon]
  | succ n ih =>
    simp only [hasCommon, Bool.or_eq_true, Bool.and_eq_true, ih]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨p, hp, h1, h2⟩)
      · exact ⟨n, Nat.lt_succ_self n, h1, h2⟩
      · exact ⟨p, Nat.lt_succ_of_lt hp, h1, h2⟩
    · rintro ⟨p, hp, h1, h2⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hlt | rfl
      · right; exact ⟨p, hlt, h1, h2⟩
      · left; exact ⟨h1, h2⟩
theorem bit_setBitAt (xs : List Nat) (i j a b : Nat) :
    bit ((setBitAt xs i j).getD a 0) b = true ↔
      bit (xs.getD a 0) b = true ∨ (a = i ∧ b = j ∧ a < xs.length) := by
  unfold setBitAt
  have hlen : (xs.mapIdx (fun idx v => if idx == i then (if bit v j then v else v + 2 ^ j) else v)).length = xs.length :=
    List.length_mapIdx
  by_cases ha : a < xs.length
  · rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact ha), List.getD_eq_getElem _ _ ha, List.getElem_mapIdx]
    by_cases hai : a = i
    · subst hai; simp only [beq_self_eq_true, ite_true]
      by_cases hbj : bit xs[a] j = true
      · rw [if_pos hbj]
        constructor
        · intro h; exact Or.inl h
        · rintro (h | ⟨-, rfl, -⟩); exact h; exact hbj
      · have hbf : bit xs[a] j = false := by cases h' : bit xs[a] j <;> simp_all
        rw [if_neg hbj, bit_add_pow_self hbf, Bool.or_eq_true, decide_eq_true_eq]
        constructor
        · rintro (h | rfl); exact Or.inl h; simp [ha]
        · rintro (h | ⟨-, rfl, -⟩); exact Or.inl h; exact Or.inr rfl
    · have hne : (a == i) = false := beq_false_of_ne hai
      rw [hne]; simp [hai]
  · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
    simp [ha]
theorem length_setBitAt (xs : List Nat) (i j : Nat) : (setBitAt xs i j).length = xs.length :=
  List.length_mapIdx
theorem length_unpackPerm (N x : Nat) : (unpackPerm N x).length = N := by
  induction N generalizing x with
  | zero => rfl
  | succ k ih => simp [unpackPerm, ih]
section Soundness
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
omit [Fintype V] [DecidableRel G.Adj] in
theorem badW_sound (hfree : ¬ cycleGraph 7 ⊑ G)
    {S : Finset V} (hnoK4 : ∀ K : Finset V, IsCliqueOn G S K → K.card = 4 → False)
    {E : Nat → Nat → Bool} {N w : Nat} (hb : badW E N w = true)
    (φ : Nat → V) (hS : ∀ i < N, φ i ∈ S)
    (hinj : ∀ i < N, ∀ j < N, φ i = φ j → i = j)
    (hE : ∀ i < N, ∀ j < N, E i j = true → G.Adj (φ i) (φ j)) : False := by
  unfold badW at hb
  dsimp only at hb
  by_cases hk1 : (w % 4 == 1) = true
  · rw [if_pos hk1] at hb
    simp only [Bool.and_eq_true, decide_eq_true_eq, nodup7, bne_iff_ne, ne_eq] at hb
    rcases hb with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, hnd⟩,
      e01⟩, e12⟩, e23⟩, e34⟩, e45⟩, e56⟩, e60⟩
    rcases hnd with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨n01, n02⟩, n03⟩, n04⟩, n05⟩, n06⟩,
      n12⟩, n13⟩, n14⟩, n15⟩, n16⟩, n23⟩, n24⟩, n25⟩, n26⟩, n34⟩, n35⟩, n36⟩, n45⟩, n46⟩, n56⟩
    have inj : ∀ a b, a < N → b < N → a ≠ b → φ a ≠ φ b :=
      fun a b ha hb' hab e => hab (hinj a ha b hb' e)
    have hndL : [φ ((w / 4) % 16), φ ((w / 4 / 16) % 16), φ ((w / 4 / 16 / 16) % 16),
        φ ((w / 4 / 16 / 16 / 16) % 16), φ ((w / 4 / 16 / 16 / 16 / 16) % 16),
        φ ((w / 4 / 16 / 16 / 16 / 16 / 16) % 16),
        φ ((w / 4 / 16 / 16 / 16 / 16 / 16 / 16) % 16)].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true, ← ne_eq]
      exact ⟨⟨inj _ _ h0 h1 n01, inj _ _ h0 h2 n02, inj _ _ h0 h3 n03, inj _ _ h0 h4 n04,
              inj _ _ h0 h5 n05, inj _ _ h0 h6 n06⟩,
             ⟨inj _ _ h1 h2 n12, inj _ _ h1 h3 n13, inj _ _ h1 h4 n14, inj _ _ h1 h5 n15,
              inj _ _ h1 h6 n16⟩,
             ⟨inj _ _ h2 h3 n23, inj _ _ h2 h4 n24, inj _ _ h2 h5 n25, inj _ _ h2 h6 n26⟩,
             ⟨inj _ _ h3 h4 n34, inj _ _ h3 h5 n35, inj _ _ h3 h6 n36⟩,
             ⟨inj _ _ h4 h5 n45, inj _ _ h4 h6 n46⟩,
             inj _ _ h5 h6 n56⟩
    exact c7 hfree hndL (hE _ h0 _ h1 e01) (hE _ h1 _ h2 e12) (hE _ h2 _ h3 e23)
      (hE _ h3 _ h4 e34) (hE _ h4 _ h5 e45) (hE _ h5 _ h6 e56) (hE _ h6 _ h0 e60)
  · rw [if_neg hk1] at hb
    by_cases hk2 : (w % 4 == 2) = true
    · rw [if_pos hk2] at hb
      simp only [Bool.and_eq_true, decide_eq_true_eq, nodup4, bne_iff_ne, ne_eq] at hb
      rcases hb with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, hnd⟩, e01⟩, e02⟩, e03⟩, e12⟩, e13⟩, e23⟩
      rcases hnd with ⟨⟨⟨⟨⟨n01, n02⟩, n03⟩, n12⟩, n13⟩, n23⟩
      set v0 := (w / 4) % 16; set v1 := (w / 4 / 16) % 16
      set v2 := (w / 4 / 16 / 16) % 16; set v3 := (w / 4 / 16 / 16 / 16) % 16
      have inj : ∀ a b, a < N → b < N → a ≠ b → φ a ≠ φ b :=
        fun a b ha hb' hab e => hab (hinj a ha b hb' e)
      have a01 := hE v0 h0 v1 h1 e01; have a02 := hE v0 h0 v2 h2 e02; have a03 := hE v0 h0 v3 h3 e03
      have a12 := hE v1 h1 v2 h2 e12; have a13 := hE v1 h1 v3 h3 e13; have a23 := hE v2 h2 v3 h3 e23
      refine hnoK4 {φ v0, φ v1, φ v2, φ v3} ⟨?_, ?_⟩ ?_
      · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact hS v0 h0
        · exact hS v1 h1
        · exact hS v2 h2
        · exact hS v3 h3
      · intro x hx y hy hxy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
        all_goals first | exact absurd rfl hxy | assumption | exact SimpleGraph.Adj.symm ‹_›
      · rw [Finset.card_insert_of_notMem (by simp [inj _ _ h0 h1 n01, inj _ _ h0 h2 n02, inj _ _ h0 h3 n03]),
            Finset.card_insert_of_notMem (by simp [inj _ _ h1 h2 n12, inj _ _ h1 h3 n13]),
            Finset.card_insert_of_notMem (by simp [inj _ _ h2 h3 n23]), Finset.card_singleton]
    · rw [if_neg hk2] at hb; simp at hb
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem trie_sound (n : Nat) (A : Nat → Nat → Bool) (B : Nat → Bool) :
    ∀ fuel i S T, S < 2 ^ i → (trie n A fuel i S T).1 = true →
      (S + maskR B i fuel) ∈ (trie n A fuel i S T).2.2 ∨
      ∃ X t, badW (ext1 n A X) (n + 1) t = true ∧
        ∀ p, bit X p = true → bit (S + maskR B i fuel) p = true := by
  intro fuel
  induction fuel with
  | zero => intro i S T _ _; left; simp [trie, maskR]
  | succ f ih =>
    intro i S T hS hok
    simp only [trie] at hok ⊢
    rcases h1 : trie n A f (i + 1) S T with ⟨ok1, T1, L1⟩
    rw [h1] at hok
    dsimp only at hok ⊢
    have hS1 : S < 2 ^ (i + 1) := lt_of_lt_of_le hS (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ i))
    have hS2 : S + 2 ^ i < 2 ^ (i + 1) := by rw [Nat.pow_succ]; omega
    have hstep : S + maskR B i (f + 1) = (if B i then S + 2 ^ i else S) + maskR B (i + 1) f := by
      simp only [maskR]; by_cases hB : B i <;> simp [hB, Nat.add_assoc]
    rw [hstep]
    by_cases hw : (T1 % B30 == 0) = true
    · rw [if_pos hw] at hok ⊢
      rcases h2 : trie n A f (i + 1) (S + 2 ^ i) (T1 / B30) with ⟨ok2, T3, L2⟩
      rw [h2] at hok
      simp only [Bool.and_eq_true] at hok ⊢
      by_cases hB : B i = true
      · rw [if_pos hB]
        rcases ih (i + 1) (S + 2 ^ i) (T1 / B30) hS2 (by rw [h2]; exact hok.2) with h | h
        · left; rw [h2] at h; exact List.mem_append_right _ h
        · right; exact h
      · rw [if_neg hB]
        rcases ih (i + 1) S T hS1 (by rw [h1]; exact hok.1) with h | h
        · left; rw [h1] at h; exact List.mem_append_left _ h
        · right; exact h
    · rw [if_neg hw] at hok ⊢
      simp only [Bool.and_eq_true] at hok ⊢
      by_cases hB : B i = true
      · rw [if_pos hB]
        right
        refine ⟨S + 2 ^ i, T1 % B30, hok.2, fun p hp => ?_⟩
        rw [bit_add_maskR B hS2, hp]; simp
      · rw [if_neg hB]
        rcases ih (i + 1) S T hS1 (by rw [h1]; exact hok.1) with h | h
        · left; rw [h1] at h; exact h
        · right; exact h
def Emb (G : SimpleGraph V) (S : Finset V) (r : CoreRec) (φ : Nat → V) : Prop :=
  (∀ i < r.n, φ i ∈ S) ∧
  (∀ i < r.n, ∀ j < r.n, φ i = φ j → i = j) ∧
  (∀ i < r.n, ∀ j < r.n, G.Adj (φ i) (φ j) ↔ adjCore r i j = true)
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem childOK_sound {cs : List CoreRec} {E : Nat → Nat → Bool} {N e : Nat}
    (hc : childOK cs E N e = true) {S : Finset V} {φ : Nat → V}
    (hS : ∀ i < N, φ i ∈ S) (hinj : ∀ i < N, ∀ j < N, φ i = φ j → i = j)
    (hE : ∀ i < N, ∀ j < N, G.Adj (φ i) (φ j) ↔ E i j = true) :
    ∃ r ∈ cs, r.n = N ∧ ∃ ψ, Emb G S r ψ := by
  unfold childOK at hc
  dsimp only at hc
  by_cases hclt : e % 64 < cs.length
  · rw [dif_pos hclt] at hc
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
      List.mem_range] at hc
    rcases hc with ⟨⟨⟨hn, hall⟩, hnd⟩, hadj⟩
    set ps := unpackPerm N (e / 64)
    have hplen : ps.length = N := length_unpackPerm N (e / 64)
    have hplt : ∀ i < N, ps.getD i 0 < N := fun i hi => by
      have hm : ps[i]'(by omega) ∈ ps := List.getElem_mem (by omega)
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact hall _ hm
    refine ⟨cs[e % 64], List.getElem_mem hclt, hn, fun i => φ (ps.getD i 0), ?_, ?_, ?_⟩
    · intro i hi; rw [hn] at hi; exact hS _ (hplt i hi)
    · intro i hi j hj hij
      rw [hn] at hi hj
      have hp_eq : ps.getD i 0 = ps.getD j 0 := hinj _ (hplt i hi) _ (hplt j hj) hij
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hp_eq
      exact (List.Nodup.getElem_inj_iff hnd).mp hp_eq
    · intro i hi j hj
      rw [hn] at hi hj
      rw [hE _ (hplt i hi) _ (hplt j hj), hadj i hi j hj]
  · rw [dif_neg hclt] at hc; simp at hc
def IncSound (n : Nat) (A : Nat → Nat → Bool) (mf inc : List Nat) : Prop :=
  inc.length = mf.length ∧
  ∀ a < mf.length, ∀ b < mf.length, bit (inc.getD a 0) b = true →
    ∃ w0, badW (ext2 n A (mf.getD (min a b) 0) (mf.getD (max a b) 0) false) (n + 2) w0 = true
def PairCovered (cs : List CoreRec) (n : Nat) (A : Nat → Nat → Bool)
    (mf nonf inc : List Nat) (i j : Nat) : Prop :=
  let t1 := mf.getD i 0
  let t2 := mf.getD j 0
  (i = j ∧ popn n t1 = 1) ∨
  bit (inc.getD i 0) j = true ∨
  (((∃ w1, badW (ext2 n A t1 t2 true) (n + 2) w1 = true) ∨
    (∃ ke, childOK cs (ext2 n A t1 t2 true) (n + 2) ke = true)) ∧
   ((∃ w2e, badW (ext3 n A t1 t2 0) (n + 3) w2e = true) ∨
    (∀ Sx ∈ nonf, (∃ w2, badW (ext3 n A t1 t2 Sx) (n + 3) w2 = true) ∨
      (∃ ke, childOK cs (ext3 n A t1 t2 Sx) (n + 3) ke = true))))
theorem scanL2_sound (cs : List CoreRec) (n : Nat) (A : Nat → Nat → Bool) (t1 t2 : Nat) :
    ∀ L W K, (scanL2 cs n A t1 t2 L W K).1 = true →
      ∀ Sx ∈ L, (∃ w2, badW (ext3 n A t1 t2 Sx) (n + 3) w2 = true) ∨
        (∃ ke, childOK cs (ext3 n A t1 t2 Sx) (n + 3) ke = true) := by
  intro L
  induction L with
  | nil => intro _ _ _ _ h; simp at h
  | cons Sx rest ih =>
    intro W K hok x hx
    simp only [scanL2] at hok
    by_cases hw : (W % B30 != 0) = true
    · rw [if_pos hw] at hok
      by_cases hb : badW (ext3 n A t1 t2 Sx) (n + 3) (W % B30) = true
      · rw [if_pos hb] at hok
        rcases List.mem_cons.mp hx with rfl | hrest
        · exact Or.inl ⟨W % B30, hb⟩
        · exact ih (W / B30) K hok x hrest
      · rw [if_neg hb] at hok; simp at hok
    · rw [if_neg hw] at hok
      by_cases hc : childOK cs (ext3 n A t1 t2 Sx) (n + 3) (K % B52) = true
      · rw [if_pos hc] at hok
        rcases List.mem_cons.mp hx with rfl | hrest
        · exact Or.inr ⟨K % B52, hc⟩
        · exact ih (W / B30) (K / B52) hok x hrest
      · rw [if_neg hc] at hok; simp at hok
theorem scanPair_sound (cs : List CoreRec) (n : Nat) (A : Nat → Nat → Bool)
    (mf nonf : List Nat) {i j : Nat} (hi : i < mf.length) (hj : j < mf.length) (hij : i ≤ j)
    (W K : Nat) (inc : List Nat) (hinc : IncSound n A mf inc)
    (hok : (scanPair cs n A nonf i j (mf.getD i 0) (mf.getD j 0) W K inc).1 = true) :
    let inc' := (scanPair cs n A nonf i j (mf.getD i 0) (mf.getD j 0) W K inc).2.2.2
    IncSound n A mf inc' ∧
    (∀ a b, bit (inc.getD a 0) b = true → bit (inc'.getD a 0) b = true) ∧
    PairCovered cs n A mf nonf inc' i j := by
  unfold scanPair at hok ⊢
  dsimp only at hok ⊢
  by_cases hsame : (i == j && popn n (mf.getD i 0) == 1) = true
  · rw [if_pos hsame] at hok ⊢
    simp only [Bool.and_eq_true, beq_iff_eq] at hsame
    exact ⟨hinc, fun _ _ h => h, Or.inl hsame⟩
  · rw [if_neg hsame] at hok ⊢
    by_cases hw0 : (W % B30 != 0) = true
    · rw [if_pos hw0] at hok ⊢
      by_cases hb0 : badW (ext2 n A (mf.getD i 0) (mf.getD j 0) false) (n + 2) (W % B30) = true
      · rw [if_pos hb0] at hok ⊢
        refine ⟨⟨by rw [length_setBitAt, length_setBitAt, hinc.1], ?_⟩, ?_, ?_⟩
        · intro a ha b hb hbit
          rw [bit_setBitAt, bit_setBitAt] at hbit
          rcases hbit with (hprev | ⟨rfl, rfl, -⟩) | ⟨rfl, rfl, -⟩
          · exact hinc.2 a ha b hb hprev
          · rw [Nat.min_eq_left hij, Nat.max_eq_right hij]; exact ⟨W % B30, hb0⟩
          · rw [Nat.min_eq_right hij, Nat.max_eq_left hij]; exact ⟨W % B30, hb0⟩
        · intro a b h; rw [bit_setBitAt, bit_setBitAt]; exact Or.inl (Or.inl h)
        · right; left; rw [bit_setBitAt, bit_setBitAt]
          exact Or.inl (Or.inr ⟨rfl, rfl, by rw [hinc.1]; exact hi⟩)
      · rw [if_neg hb0] at hok; simp at hok
    · rw [if_neg hw0] at hok ⊢
      set t1 := mf.getD i 0; set t2 := mf.getD j 0
      by_cases hw1 : (W / B30 % B30 != 0) = true
      · rw [if_pos hw1] at hok ⊢; dsimp only at hok ⊢
        by_cases hb1 : badW (ext2 n A t1 t2 true) (n + 2) (W / B30 % B30) = true
        · rw [hb1] at hok ⊢; simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hok ⊢
          by_cases hw2e : (W / B30 / B30 % B30 != 0) = true
          · rw [if_pos hw2e] at hok ⊢
            exact ⟨hinc, fun _ _ h => h, Or.inr (Or.inr ⟨Or.inl ⟨_, hb1⟩, Or.inl ⟨_, hok⟩⟩)⟩
          · rw [if_neg hw2e] at hok ⊢
            rcases hl2 : scanL2 cs n A t1 t2 nonf (W / B30 / B30 / B30) K with ⟨ok2, W4, K2⟩
            dsimp only at hok ⊢
            exact ⟨hinc, fun _ _ h => h, Or.inr (Or.inr ⟨Or.inl ⟨_, hb1⟩,
              Or.inr (scanL2_sound cs n A t1 t2 nonf _ _ hok)⟩)⟩
        · have hbf : badW (ext2 n A t1 t2 true) (n + 2) (W / B30 % B30) = false := by
            cases h' : badW (ext2 n A t1 t2 true) (n + 2) (W / B30 % B30) <;> simp_all
          rw [hbf] at hok; simp at hok
      · rw [if_neg hw1] at hok ⊢; dsimp only at hok ⊢
        by_cases hc1 : childOK cs (ext2 n A t1 t2 true) (n + 2) (K % B52) = true
        · rw [hc1] at hok ⊢; simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hok ⊢
          by_cases hw2e : (W / B30 / B30 % B30 != 0) = true
          · rw [if_pos hw2e] at hok ⊢
            exact ⟨hinc, fun _ _ h => h, Or.inr (Or.inr ⟨Or.inr ⟨_, hc1⟩, Or.inl ⟨_, hok⟩⟩)⟩
          · rw [if_neg hw2e] at hok ⊢
            rcases hl2 : scanL2 cs n A t1 t2 nonf (W / B30 / B30 / B30) (K / B52) with ⟨ok2, W4, K2⟩
            dsimp only at hok ⊢
            exact ⟨hinc, fun _ _ h => h, Or.inr (Or.inr ⟨Or.inr ⟨_, hc1⟩,
              Or.inr (scanL2_sound cs n A t1 t2 nonf _ _ hok)⟩)⟩
        · have hcf : childOK cs (ext2 n A t1 t2 true) (n + 2) (K % B52) = false := by
            cases h' : childOK cs (ext2 n A t1 t2 true) (n + 2) (K % B52) <;> simp_all
          rw [hcf] at hok; simp at hok
theorem pairCovered_mono {cs : List CoreRec} {n : Nat} {A : Nat → Nat → Bool}
    {mf nonf inc inc' : List Nat} {i j : Nat}
    (hmono : ∀ a b, bit (inc.getD a 0) b = true → bit (inc'.getD a 0) b = true)
    (hp : PairCovered cs n A mf nonf inc i j) : PairCovered cs n A mf nonf inc' i j := by
  rcases hp with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (hmono i j h))
  · exact Or.inr (Or.inr h)
theorem scanJ_sound (cs : List CoreRec) (n : Nat) (A : Nat → Nat → Bool) (mf nonf : List Nat)
    (i : Nat) (hi : i < mf.length) :
    ∀ fuel j W K inc, i ≤ j → j + fuel ≤ mf.length → IncSound n A mf inc →
      (scanJ cs n A mf nonf i (mf.getD i 0) fuel j W K inc).1 = true →
      let inc' := (scanJ cs n A mf nonf i (mf.getD i 0) fuel j W K inc).2.2.2
      IncSound n A mf inc' ∧
      (∀ a b, bit (inc.getD a 0) b = true → bit (inc'.getD a 0) b = true) ∧
      (∀ j', j ≤ j' → j' < j + fuel → PairCovered cs n A mf nonf inc' i j') := by
  intro fuel
  induction fuel with
  | zero =>
    intro j W K inc _ _ hinc _
    exact ⟨hinc, fun _ _ h => h, fun j' h1 h2 => by omega⟩
  | succ f ih =>
    intro j W K inc hij hlen hinc hok
    rcases hr1 : scanPair cs n A nonf i j (mf.getD i 0) (mf.getD j 0) W K inc with ⟨ok1, W1, K1, inc1⟩
    simp only [scanJ, hr1] at hok ⊢
    cases ok1
    · simp at hok
    · dsimp only at hok ⊢
      have hp1 := scanPair_sound cs n A mf nonf hi (by omega) hij W K inc hinc (by rw [hr1])
      rw [hr1] at hp1; dsimp only at hp1
      have hr2 := ih (j + 1) W1 K1 inc1 (by omega) (by omega) hp1.1 hok
      refine ⟨hr2.1, fun a b h => hr2.2.1 a b (hp1.2.1 a b h), fun j' hj1 hj2 => ?_⟩
      by_cases hjeq : j' = j
      · subst hjeq; exact pairCovered_mono hr2.2.1 hp1.2.2
      · exact hr2.2.2 j' (by omega) (by omega)
theorem scanI_sound (cs : List CoreRec) (n : Nat) (A : Nat → Nat → Bool) (mf nonf : List Nat) :
    ∀ fuel i W K inc, i + fuel = mf.length → IncSound n A mf inc →
      (scanI cs n A mf nonf fuel i W K inc).1 = true →
      let inc' := (scanI cs n A mf nonf fuel i W K inc).2.2.2
      IncSound n A mf inc' ∧
      (∀ a b, bit (inc.getD a 0) b = true → bit (inc'.getD a 0) b = true) ∧
      (∀ i' j', i ≤ i' → i' ≤ j' → j' < mf.length → PairCovered cs n A mf nonf inc' i' j') := by
  intro fuel
  induction fuel with
  | zero =>
    intro i W K inc hlen hinc _
    exact ⟨hinc, fun _ _ h => h, fun i' j' h1 h2 h3 => by omega⟩
  | succ f ih =>
    intro i W K inc hlen hinc hok
    rcases hr1 : scanJ cs n A mf nonf i (mf.getD i 0) (mf.length - i) i W K inc with ⟨ok1, W1, K1, inc1⟩
    simp only [scanI, hr1] at hok ⊢
    cases ok1
    · simp at hok
    · dsimp only at hok ⊢
      have hj := scanJ_sound cs n A mf nonf i (by omega) (mf.length - i) i W K inc le_rfl (by omega) hinc (by rw [hr1])
      rw [hr1] at hj; dsimp only at hj
      have hr2 := ih (i + 1) W1 K1 inc1 (by omega) hj.1 hok
      refine ⟨hr2.1, fun a b h => hr2.2.1 a b (hj.2.1 a b h), fun i' j' h1 h2 h3 => ?_⟩
      by_cases hieq : i' = i
      · subst hieq; exact pairCovered_mono hr2.2.1 (hj.2.2 j' h2 (by omega))
      · exact hr2.2.2 i' j' (by omega) h2 h3
theorem bnbLeaf_spec (n F : Nat) (dem : List Nat) (singleOK : List Bool) (cov : List Nat)
    (csize bsize : Nat → Nat) :
    ∀ k cost,
      (∀ p < k, bit F p = true → cov.getD p 0 < dem.getD p 0 →
        dem.getD p 0 - cov.getD p 0 ≤ csize p ∧ singleOK.getD p false = true ∧
        max 6 (4 + csize p) ≤ bsize p) →
      (bnbLeaf n F dem singleOK cov k cost).1 = true ∧
      (bnbLeaf n F dem singleOK cov k cost).2 ≤
        cost + ∑ p ∈ (Finset.range k).filter (fun p => bit F p = true ∧ 0 < csize p), bsize p := by
  intro k
  induction k with
  | zero => intro cost _; simp [bnbLeaf]
  | succ k ih =>
    intro cost hspec
    have hprev := ih cost (fun p hp => hspec p (Nat.lt_succ_of_lt hp))
    simp only [bnbLeaf]
    rcases hbl : bnbLeaf n F dem singleOK cov k cost with ⟨feas, tot⟩
    rw [hbl] at hprev; dsimp only at hprev ⊢
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases hFk : bit F k = true
    · rw [if_pos hFk]
      by_cases hr : 0 < dem.getD k 0 - cov.getD k 0
      · rw [if_pos hr]
        have hlt : cov.getD k 0 < dem.getD k 0 := by omega
        obtain ⟨hcs, hsok, hbs⟩ := hspec k (Nat.lt_succ_self k) hFk hlt
        rw [if_pos hsok, if_pos ⟨hFk, by omega⟩, Finset.sum_insert (by simp)]
        refine ⟨hprev.1, ?_⟩
        have hmax : max 6 (4 + (dem.getD k 0 - cov.getD k 0)) ≤ max 6 (4 + csize k) := by omega
        omega
      · rw [if_neg hr]
        refine ⟨hprev.1, ?_⟩
        by_cases hcpos : bit F k = true ∧ 0 < csize k
        · rw [if_pos hcpos, Finset.sum_insert (by simp)]; omega
        · rw [if_neg hcpos]; exact hprev.2
    · rw [if_neg hFk, if_neg (fun h => hFk h.1)]
      exact hprev
theorem getD_addCov (S : Nat) (cov : List Nat) (p : Nat) (hp : p < cov.length) :
    (addCov S cov).getD p 0 = cov.getD p 0 + if bit S p then 1 else 0 := by
  unfold addCov
  rw [List.getD_eq_getElem _ _ (by rw [List.length_mapIdx]; exact hp),
      List.getD_eq_getElem _ _ hp, List.getElem_mapIdx]
  cases bit S p <;> simp
theorem length_addCov (S : Nat) (cov : List Nat) : (addCov S cov).length = cov.length :=
  List.length_mapIdx
omit [Fintype V] [DecidableRel G.Adj] in
theorem bnb_sound {n F : Nat} {dem : List Nat} {singleOK : List Bool}
    {multis : List (Nat × Nat)} {incomp : List Nat}
    (typ : V → Nat) (idxOf : V → Nat) (csize bsize : Nat → Nat)
    (hidx : ∀ w (hw : idxOf w < multis.length), (multis[idxOf w]).2 = typ w)
    (hsok : ∀ p < n, bit F p = true → 0 < csize p → singleOK.getD p false = true ∧ max 6 (4 + csize p) ≤ bsize p) :
    ∀ fuel pos cost cov chosen (U : Finset V),
      cov.length = n →
      bnbOK n F dem singleOK multis incomp fuel pos cost cov chosen = true →
      26 - n ≤ cost + fuel →
      (∀ w ∈ U, idxOf w < multis.length) →
      (∀ w ∈ U, isUseful n F (typ w) dem cov = true → pos ≤ idxOf w) →
      (∀ w ∈ U, ∀ c ∈ chosen, bit (incomp.getD (multis.getD (idxOf w) (0, 0)).1 0) c = false) →
      (∀ w1 ∈ U, ∀ w2 ∈ U, w1 ≠ w2 →
        bit (incomp.getD (multis.getD (idxOf w1) (0, 0)).1 0) (multis.getD (idxOf w2) (0, 0)).1 = false) →
      (∀ p < n, bit F p = true →
        dem.getD p 0 ≤ cov.getD p 0 + (U.filter (fun w => bit (typ w) p = true)).card + csize p) →
      26 - n ≤ cost + ∑ w ∈ U, max 1 (7 - popn n (typ w)) +
        ∑ p ∈ (Finset.range n).filter (fun p => bit F p = true ∧ 0 < csize p), bsize p := by
  intro fuel
  induction fuel with
  | zero =>
    intro pos cost cov chosen U hcov hok hcf _ _ _ _ _
    omega
  | succ f ih =>
    intro pos cost cov chosen U hcov hok hcf hUidx hUpos hUch hUmut hUcov
    by_cases hdone : 26 - n ≤ cost
    · omega
    · simp only [bnbOK, hdone, ite_false] at hok
      rcases hlf : bnbLeaf n F dem singleOK cov n cost with ⟨feas, tot⟩
      rw [hlf] at hok
      dsimp only at hok
      by_cases hleaf_fail : (feas && decide (tot < 26 - n)) = true
      · rw [if_pos hleaf_fail] at hok; simp at hok
      · rw [if_neg hleaf_fail] at hok
        set Us := U.filter (fun w => isUseful n F (typ w) dem cov = true)
        rcases Finset.eq_empty_or_nonempty Us with hUe | hUne
        · have hspec : ∀ p < n, bit F p = true → cov.getD p 0 < dem.getD p 0 →
              dem.getD p 0 - cov.getD p 0 ≤ csize p ∧ singleOK.getD p false = true ∧
              max 6 (4 + csize p) ≤ bsize p := by
            intro p hp hFp hlt
            have hcnt0 : (U.filter (fun w => bit (typ w) p = true)).card = 0 := by
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro w hw hbp
              have hu : isUseful n F (typ w) dem cov = true := by
                unfold isUseful; rw [List.any_eq_true]
                refine ⟨p, List.mem_range.mpr hp, ?_⟩
                simp only [hFp, hbp, Bool.and_self, Bool.true_and, decide_eq_true_eq]
                exact hlt
              have hmem : w ∈ Us := Finset.mem_filter.mpr ⟨hw, hu⟩
              rw [hUe] at hmem; simp at hmem
            have hcovp := hUcov p hp hFp
            rw [hcnt0, add_zero] at hcovp
            have hcs : 0 < csize p := by omega
            exact ⟨by omega, (hsok p hp hFp hcs).1, (hsok p hp hFp hcs).2⟩
          have hbl := bnbLeaf_spec n F dem singleOK cov csize bsize n cost hspec
          rw [hlf] at hbl; dsimp only at hbl
          simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, not_lt] at hleaf_fail
          have htot_ge := hleaf_fail hbl.1
          omega
        · obtain ⟨w0, hw0Us, hw0min⟩ := Us.exists_min_image idxOf hUne
          obtain ⟨hw0U, hw0use⟩ := Finset.mem_filter.mp hw0Us
          have hklt : idxOf w0 < multis.length := hUidx w0 hw0U
          have hkge : pos ≤ idxOf w0 := hUpos w0 hw0U hw0use
          set k := idxOf w0
          have hdlt : k - pos < multis.length - pos := by omega
          rw [List.all_eq_true] at hok
          have hbranch := hok (k - pos) (List.mem_range.mpr hdlt)
          have hk_eq : pos + (k - pos) = k := by omega
          rw [hk_eq, List.getElem?_eq_getElem hklt] at hbranch
          dsimp only at hbranch
          set ti0 := multis[k].1
          have hS0 : multis[k].2 = typ w0 := hidx w0 hklt
          have hch0 : chosen.all (fun c => !bit (incomp.getD ti0 0) c) = true := by
            rw [List.all_eq_true]
            intro c hc
            have := hUch w0 hw0U c hc
            rw [List.getD_eq_getElem _ _ hklt] at this
            simp only [ti0, this, Bool.not_false]
          rw [hS0, hw0use, hch0] at hbranch
          simp only [Bool.and_self, ite_true] at hbranch
          have hcost_ge : 26 - n ≤ cost + max 1 (7 - popn n (typ w0)) + f := by omega
          have hcov' : (addCov (typ w0) cov).length = n := by rw [length_addCov, hcov]
          have hrec := ih k (cost + max 1 (7 - popn n (typ w0))) (addCov (typ w0) cov) (ti0 :: chosen)
            (U.erase w0) hcov' hbranch hcost_ge
            (fun w hw => hUidx w (Finset.mem_of_mem_erase hw))
            (fun w hw hu' => by
              have hwU := Finset.mem_of_mem_erase hw
              have hu : isUseful n F (typ w) dem cov = true := by
                unfold isUseful at hu' ⊢
                rw [List.any_eq_true] at hu' ⊢
                obtain ⟨p, hp, hcond⟩ := hu'
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                have hpg := getD_addCov (typ w0) cov p (by rw [hcov]; exact List.mem_range.mp hp)
                exact ⟨p, hp, by simp only [hcond.1.1, hcond.1.2, Bool.and_self, Bool.true_and, decide_eq_true_eq]; omega⟩
              exact hw0min w (Finset.mem_filter.mpr ⟨hwU, hu⟩))
            (fun w hw c hc => by
              have hwU := Finset.mem_of_mem_erase hw
              have hwne := (Finset.mem_erase.mp hw).1
              rcases List.mem_cons.mp hc with rfl | hcm
              · have := hUmut w hwU w0 hw0U hwne
                rw [List.getD_eq_getElem _ _ hklt] at this; exact this
              · exact hUch w hwU c hcm)
            (fun w1 hw1 w2 hw2 hne =>
              hUmut w1 (Finset.mem_of_mem_erase hw1) w2 (Finset.mem_of_mem_erase hw2) hne)
            (fun p hp hFp => by
              have hprev := hUcov p hp hFp
              rw [getD_addCov (typ w0) cov p (by rw [hcov]; exact hp)]
              have hfilt : (U.filter (fun w => bit (typ w) p = true)).card =
                  ((U.erase w0).filter (fun w => bit (typ w) p = true)).card +
                    if bit (typ w0) p = true then 1 else 0 := by
                have heq : (U.erase w0).filter (fun w => bit (typ w) p = true) =
                    (U.filter (fun w => bit (typ w) p = true)).erase w0 := by
                  ext x; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
                rw [heq]
                by_cases hbp : bit (typ w0) p = true
                · rw [if_pos hbp, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hw0U, hbp⟩)]
                  have hpos : 0 < (U.filter (fun w => bit (typ w) p = true)).card :=
                    Finset.card_pos.mpr ⟨w0, Finset.mem_filter.mpr ⟨hw0U, hbp⟩⟩
                  omega
                · have hnm : w0 ∉ U.filter (fun w => bit (typ w) p = true) :=
                    fun h => hbp (Finset.mem_filter.mp h).2
                  rw [if_neg hbp, Finset.erase_eq_of_notMem hnm, add_zero]
              by_cases hbp : bit (typ w0) p = true
              · simp only [hbp, ite_true] at hfilt ⊢; omega
              · simp only [hbp] at hfilt ⊢; omega)
          have hsum_eq : ∑ w ∈ U, max 1 (7 - popn n (typ w)) =
              max 1 (7 - popn n (typ w0)) + ∑ w ∈ U.erase w0, max 1 (7 - popn n (typ w)) :=
            (Finset.add_sum_erase U _ hw0U).symm
          omega
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem ext2_inj {n : Nat} {φ : Nat → V} {w1 w2 : V}
    (hφinj : ∀ i < n, ∀ j < n, φ i = φ j → i = j)
    (hw1H : ∀ i < n, φ i ≠ w1) (hw2H : ∀ i < n, φ i ≠ w2) (hne : w1 ≠ w2) :
    let ψ : Nat → V := fun a => if a < n then φ a else if a = n then w1 else w2
    ∀ a < n + 2, ∀ b < n + 2, ψ a = ψ b → a = b := by
  intro ψ a ha b hb e
  have hlt : ∀ i < n, ψ i = φ i := fun i hi => if_pos hi
  have hn0 : ψ n = w1 := by simp [ψ]
  have hn1 : ψ (n + 1) = w2 := by simp [ψ]
  have hca : a < n ∨ a = n ∨ a = n + 1 := by omega
  have hcb : b < n ∨ b = n ∨ b = n + 1 := by omega
  rcases hca with ha1 | rfl | rfl <;> rcases hcb with hb1 | rfl | rfl
  · rw [hlt _ ha1, hlt _ hb1] at e; exact hφinj a ha1 b hb1 e
  · rw [hlt _ ha1, hn0] at e; exact absurd e (hw1H a ha1)
  · rw [hlt _ ha1, hn1] at e; exact absurd e (hw2H a ha1)
  · rw [hn0, hlt _ hb1] at e; exact absurd e.symm (hw1H b hb1)
  · rfl
  · rw [hn0, hn1] at e; exact absurd e hne
  · rw [hn1, hlt _ hb1] at e; exact absurd e.symm (hw2H b hb1)
  · rw [hn1, hn0] at e; exact absurd e.symm hne
  · rfl
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem ext2_adj {n : Nat} {A : Nat → Nat → Bool} {φ : Nat → V} {w1 w2 : V} {t1 t2 : Nat}
    (e12 : Bool)
    (hφadj : ∀ i < n, ∀ j < n, G.Adj (φ i) (φ j) ↔ A i j = true)
    (ht1 : ∀ i < n, G.Adj w1 (φ i) ↔ bit t1 i = true)
    (ht2 : ∀ i < n, G.Adj w2 (φ i) ↔ bit t2 i = true) :
    let ψ : Nat → V := fun a => if a < n then φ a else if a = n then w1 else w2
    (∀ a < n + 2, ∀ b < n + 2, (e12 = true → G.Adj w1 w2) → ext2 n A t1 t2 e12 a b = true → G.Adj (ψ a) (ψ b)) ∧
    ((G.Adj w1 w2 ↔ e12 = true) → ∀ a < n + 2, ∀ b < n + 2, G.Adj (ψ a) (ψ b) ↔ ext2 n A t1 t2 e12 a b = true) := by
  intro ψ
  have hlt : ∀ i < n, ψ i = φ i := fun i hi => if_pos hi
  have hn0 : ψ n = w1 := by simp [ψ]
  have hn1 : ψ (n + 1) = w2 := by simp [ψ]
  have h1lt : ¬ n + 1 < n := by omega
  have h10 : (n + 1 == n) = false := beq_false_of_ne (by omega)
  have h01 : (n == n + 1) = false := beq_false_of_ne (by omega)
  have hiff : ∀ (h12 : G.Adj w1 w2 ↔ e12 = true) a (ha : a < n + 2) b (hb : b < n + 2),
      G.Adj (ψ a) (ψ b) ↔ ext2 n A t1 t2 e12 a b = true := by
    intro h12 a ha b hb
    have hca : a < n ∨ a = n ∨ a = n + 1 := by omega
    have hcb : b < n ∨ b = n ∨ b = n + 1 := by omega
    rcases hca with ha1 | ha0 | ha2 <;> rcases hcb with hb1 | hb0 | hb2
    · rw [hlt _ ha1, hlt _ hb1]; simp only [ext2, ha1, hb1, ite_true]; exact hφadj a ha1 b hb1
    · rw [hb0, hlt _ ha1, hn0]; simp only [ext2, ha1, lt_irrefl, beq_self_eq_true, ite_true, ite_false]
      rw [SimpleGraph.adj_comm]; exact ht1 a ha1
    · rw [hb2, hlt _ ha1, hn1]; simp only [ext2, ha1, h1lt, h10, beq_self_eq_true, ite_true, ite_false,
        Bool.false_eq_true]; rw [SimpleGraph.adj_comm]; exact ht2 a ha1
    · rw [ha0, hn0, hlt _ hb1]; simp only [ext2, hb1, lt_irrefl, beq_self_eq_true, ite_true, ite_false]
      exact ht1 b hb1
    · rw [ha0, hb0, hn0]; simp only [ext2, lt_irrefl, beq_self_eq_true, h01, Bool.false_eq_true,
        ite_true, ite_false, G.loopless.irrefl]
    · rw [ha0, hb2, hn0, hn1]; simp only [ext2, lt_irrefl, h1lt, beq_self_eq_true, ite_true, ite_false]; exact h12
    · rw [ha2, hn1, hlt _ hb1]; simp only [ext2, hb1, h1lt, h10, beq_self_eq_true, ite_true, ite_false,
        Bool.false_eq_true]; exact ht2 b hb1
    · rw [ha2, hb0, hn1, hn0]; simp only [ext2, lt_irrefl, h1lt, h10, beq_self_eq_true, Bool.false_eq_true,
        ite_true, ite_false]; rw [SimpleGraph.adj_comm]; exact h12
    · rw [ha2, hb2, hn1]; simp only [ext2, h1lt, h10, beq_self_eq_true, Bool.false_eq_true, ite_true, ite_false, G.loopless.irrefl]
  refine ⟨?_, hiff⟩
  intro a ha b hb h12 hE
  cases e12
  · have hca : a < n ∨ a = n ∨ a = n + 1 := by omega
    have hcb : b < n ∨ b = n ∨ b = n + 1 := by omega
    rcases hca with ha1 | ha0 | ha2 <;> rcases hcb with hb1 | hb0 | hb2
    · rw [hlt _ ha1, hlt _ hb1]; simp only [ext2, ha1, hb1, ite_true] at hE; exact (hφadj a ha1 b hb1).mpr hE
    · rw [hb0] at hE ⊢; rw [hlt _ ha1, hn0]
      simp only [ext2, ha1, lt_irrefl, beq_self_eq_true, ite_true, ite_false] at hE
      exact ((ht1 a ha1).mpr hE).symm
    · rw [hb2] at hE ⊢; rw [hlt _ ha1, hn1]
      simp only [ext2, ha1, h1lt, h10, beq_self_eq_true, Bool.false_eq_true, ite_true, ite_false] at hE
      exact ((ht2 a ha1).mpr hE).symm
    · rw [ha0] at hE ⊢; rw [hn0, hlt _ hb1]
      simp only [ext2, hb1, lt_irrefl, beq_self_eq_true, ite_true, ite_false] at hE
      exact (ht1 b hb1).mpr hE
    · rw [ha0, hb0] at hE; simp only [ext2, lt_irrefl, beq_self_eq_true, h01, Bool.false_eq_true,
        ite_true, ite_false] at hE
    · rw [ha0, hb2] at hE; simp only [ext2, lt_irrefl, h1lt, beq_self_eq_true, Bool.false_eq_true,
        ite_true, ite_false] at hE
    · rw [ha2] at hE ⊢; rw [hn1, hlt _ hb1]
      simp only [ext2, hb1, h1lt, h10, beq_self_eq_true, Bool.false_eq_true, ite_true, ite_false] at hE
      exact (ht2 b hb1).mpr hE
    · rw [ha2, hb0] at hE; simp only [ext2, lt_irrefl, h1lt, h10, beq_self_eq_true, Bool.false_eq_true,
        ite_true, ite_false] at hE
    · rw [ha2, hb2] at hE; simp only [ext2, h1lt, h10, beq_self_eq_true, Bool.false_eq_true, ite_true, ite_false] at hE
  · exact (hiff (iff_of_true (h12 rfl) rfl) a ha b hb).mpr hE
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem ext3_inj {n : Nat} {φ : Nat → V} {w1 w2 x : V}
    (hφinj : ∀ i < n, ∀ j < n, φ i = φ j → i = j)
    (hw1H : ∀ i < n, φ i ≠ w1) (hw2H : ∀ i < n, φ i ≠ w2) (hxH : ∀ i < n, φ i ≠ x)
    (h12 : w1 ≠ w2) (hx1 : x ≠ w1) (hx2 : x ≠ w2) :
    let ψ : Nat → V := fun a => if a < n then φ a else if a = n then w1 else if a = n + 1 then w2 else x
    ∀ a < n + 3, ∀ b < n + 3, ψ a = ψ b → a = b := by
  intro ψ a ha b hb e
  have hlt : ∀ i < n, ψ i = φ i := fun i hi => if_pos hi
  have hn0 : ψ n = w1 := by simp [ψ]
  have hn1 : ψ (n + 1) = w2 := by simp [ψ]
  have hn2 : ψ (n + 2) = x := by simp [ψ]
  have hca : a < n ∨ a = n ∨ a = n + 1 ∨ a = n + 2 := by omega
  have hcb : b < n ∨ b = n ∨ b = n + 1 ∨ b = n + 2 := by omega
  rcases hca with ha1 | ha0 | ha2 | ha3 <;> rcases hcb with hb1 | hb0 | hb2 | hb3
  · rw [hlt _ ha1, hlt _ hb1] at e; exact hφinj a ha1 b hb1 e
  · rw [hlt _ ha1, hb0, hn0] at e; exact absurd e (hw1H a ha1)
  · rw [hlt _ ha1, hb2, hn1] at e; exact absurd e (hw2H a ha1)
  · rw [hlt _ ha1, hb3, hn2] at e; exact absurd e (hxH a ha1)
  · rw [ha0, hn0, hlt _ hb1] at e; exact absurd e.symm (hw1H b hb1)
  · omega
  · rw [ha0, hb2, hn0, hn1] at e; exact absurd e h12
  · rw [ha0, hb3, hn0, hn2] at e; exact absurd e.symm hx1
  · rw [ha2, hn1, hlt _ hb1] at e; exact absurd e.symm (hw2H b hb1)
  · rw [ha2, hb0, hn1, hn0] at e; exact absurd e.symm h12
  · omega
  · rw [ha2, hb3, hn1, hn2] at e; exact absurd e.symm hx2
  · rw [ha3, hn2, hlt _ hb1] at e; exact absurd e.symm (hxH b hb1)
  · rw [ha3, hb0, hn2, hn0] at e; exact absurd e hx1
  · rw [ha3, hb2, hn2, hn1] at e; exact absurd e hx2
  · omega
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem ext3_adj {n : Nat} {A : Nat → Nat → Bool} {φ : Nat → V} {w1 w2 x : V} {t1 t2 Z : Nat}
    (hφadj : ∀ i < n, ∀ j < n, G.Adj (φ i) (φ j) ↔ A i j = true)
    (ht1 : ∀ i < n, G.Adj w1 (φ i) ↔ bit t1 i = true)
    (ht2 : ∀ i < n, G.Adj w2 (φ i) ↔ bit t2 i = true)
    (h1x : G.Adj w1 x) (h2x : G.Adj w2 x) :
    let ψ : Nat → V := fun a => if a < n then φ a else if a = n then w1 else if a = n + 1 then w2 else x
    ((∀ i < n, bit Z i = true → G.Adj x (φ i)) →
      ∀ a < n + 3, ∀ b < n + 3, ext3 n A t1 t2 Z a b = true → G.Adj (ψ a) (ψ b)) ∧
    ((¬ G.Adj w1 w2) → (∀ i < n, G.Adj x (φ i) ↔ bit Z i = true) →
      ∀ a < n + 3, ∀ b < n + 3, G.Adj (ψ a) (ψ b) ↔ ext3 n A t1 t2 Z a b = true) := by
  intro ψ
  have hlt : ∀ i < n, ψ i = φ i := fun i hi => if_pos hi
  have hn0 : ψ n = w1 := by simp [ψ]
  have hn1 : ψ (n + 1) = w2 := by simp [ψ]
  have hn2 : ψ (n + 2) = x := by simp [ψ]
  have h1lt : ¬ n + 1 < n := by omega
  have h2lt : ¬ n + 2 < n := by omega
  have h10 : (n + 1 == n) = false := beq_false_of_ne (by omega)
  have h20 : (n + 2 == n) = false := beq_false_of_ne (by omega)
  have h21 : (n + 2 == n + 1) = false := beq_false_of_ne (by omega)
  have h02 : (n == n + 2) = false := beq_false_of_ne (by omega)
  have h12b : (n + 1 == n + 2) = false := beq_false_of_ne (by omega)
  constructor
  · intro hZ a ha b hb hE
    have hca : a < n ∨ a = n ∨ a = n + 1 ∨ a = n + 2 := by omega
    have hcb : b < n ∨ b = n ∨ b = n + 1 ∨ b = n + 2 := by omega
    rcases hca with ha1 | ha0 | ha2 | ha3 <;> rcases hcb with hb1 | hb0 | hb2 | hb3
    · rw [hlt _ ha1, hlt _ hb1]; simp only [ext3, ha1, hb1, ite_true] at hE; exact (hφadj a ha1 b hb1).mpr hE
    · rw [hb0] at hE ⊢; rw [hlt _ ha1, hn0]
      simp only [ext3, ha1, lt_irrefl, beq_self_eq_true, ite_true, ite_false] at hE
      exact ((ht1 a ha1).mpr hE).symm
    · rw [hb2] at hE ⊢; rw [hlt _ ha1, hn1]
      simp only [ext3, ha1, h1lt, h10, beq_self_eq_true, Bool.false_eq_true, ite_true, ite_false] at hE
      exact ((ht2 a ha1).mpr hE).symm
    · rw [hb3] at hE ⊢; rw [hlt _ ha1, hn2]
      simp only [ext3, ha1, h2lt, h20, h21, beq_self_eq_true, Bool.false_eq_true, ite_true, ite_false] at hE
      exact (hZ a ha1 hE).symm
    · rw [ha0] at hE ⊢; rw [hn0, hlt _ hb1]
      simp only [ext3, hb1, lt_irrefl, beq_self_eq_true, ite_true, ite_false] at hE
      exact (ht1 b hb1).mpr hE
    · rw [ha0, hb0] at hE
      simp only [ext3, lt_irrefl, beq_self_eq_true, h02, Bool.false_eq_true, ite_true, ite_false] at hE
    · rw [ha0, hb2] at hE
      simp only [ext3, lt_irrefl, h1lt, beq_self_eq_true, h12b, Bool.false_eq_true, ite_true, ite_false] at hE
    · rw [ha0, hb3, hn0, hn2]; exact h1x
    · rw [ha2] at hE ⊢; rw [hn1, hlt _ hb1]
      simp only [ext3, hb1, h1lt, h10, beq_self_eq_true, Bool.false_eq_true, ite_true, ite_false] at hE
      exact (ht2 b hb1).mpr hE
    · rw [ha2, hb0] at hE
      simp only [ext3, lt_irrefl, h1lt, h10, beq_self_eq_true, h02, Bool.false_eq_true, ite_true, ite_false] at hE
    · rw [ha2, hb2] at hE
      simp only [ext3, h1lt, h10, beq_self_eq_true, h12b, Bool.false_eq_true, ite_true, ite_false] at hE
    · rw [ha2, hb3, hn1, hn2]; exact h2x
    · rw [ha3] at hE ⊢; rw [hn2, hlt _ hb1]
      simp only [ext3, hb1, h2lt, h20, h21, beq_self_eq_true, Bool.false_eq_true, ite_true, ite_false] at hE
      exact hZ b hb1 hE
    · rw [ha3, hb0, hn2, hn0]; exact h1x.symm
    · rw [ha3, hb2, hn2, hn1]; exact h2x.symm
    · rw [ha3, hb3] at hE
      simp only [ext3, h2lt, h20, h21, beq_self_eq_true, Bool.or_self, Bool.false_eq_true, ite_true, ite_false] at hE
  · intro hn12 hZ a ha b hb
    have hca : a < n ∨ a = n ∨ a = n + 1 ∨ a = n + 2 := by omega
    have hcb : b < n ∨ b = n ∨ b = n + 1 ∨ b = n + 2 := by omega
    rcases hca with ha1 | ha0 | ha2 | ha3 <;> rcases hcb with hb1 | hb0 | hb2 | hb3
    · rw [hlt _ ha1, hlt _ hb1]; simp only [ext3, ha1, hb1, ite_true]; exact hφadj a ha1 b hb1
    · rw [hb0, hlt _ ha1, hn0]; simp only [ext3, ha1, lt_irrefl, beq_self_eq_true, ite_true, ite_false]
      rw [SimpleGraph.adj_comm]; exact ht1 a ha1
    · rw [hb2, hlt _ ha1, hn1]; simp only [ext3, ha1, h1lt, h10, beq_self_eq_true, Bool.false_eq_true,
        ite_true, ite_false]; rw [SimpleGraph.adj_comm]; exact ht2 a ha1
    · rw [hb3, hlt _ ha1, hn2]; simp only [ext3, ha1, h2lt, h20, h21, beq_self_eq_true, Bool.false_eq_true,
        ite_true, ite_false]; rw [SimpleGraph.adj_comm]; exact hZ a ha1
    · rw [ha0, hn0, hlt _ hb1]; simp only [ext3, hb1, lt_irrefl, beq_self_eq_true, ite_true, ite_false]
      exact ht1 b hb1
    · rw [ha0, hb0, hn0]; simp only [ext3, lt_irrefl, beq_self_eq_true, h02, Bool.false_eq_true,
        ite_true, ite_false, G.loopless.irrefl]
    · rw [ha0, hb2, hn0, hn1]; simp only [ext3, lt_irrefl, h1lt, beq_self_eq_true, h12b, Bool.false_eq_true,
        ite_true, ite_false]; exact iff_of_false hn12 id
    · rw [ha0, hb3, hn0, hn2]; simp only [ext3, lt_irrefl, h2lt, beq_self_eq_true, ite_true, ite_false]
      exact iff_of_true h1x trivial
    · rw [ha2, hn1, hlt _ hb1]; simp only [ext3, hb1, h1lt, h10, beq_self_eq_true, Bool.false_eq_true,
        ite_true, ite_false]; exact ht2 b hb1
    · rw [ha2, hb0, hn1, hn0]; simp only [ext3, lt_irrefl, h1lt, h10, beq_self_eq_true, h02, Bool.false_eq_true,
        ite_true, ite_false]; exact iff_of_false (fun h => hn12 h.symm) id
    · rw [ha2, hb2, hn1]; simp only [ext3, h1lt, h10, beq_self_eq_true, h12b, Bool.false_eq_true,
        ite_true, ite_false, G.loopless.irrefl]
    · rw [ha2, hb3, hn1, hn2]; simp only [ext3, h1lt, h2lt, h10, beq_self_eq_true, Bool.false_eq_true,
        ite_true, ite_false]; exact iff_of_true h2x trivial
    · rw [ha3, hn2, hlt _ hb1]; simp only [ext3, hb1, h2lt, h20, h21, beq_self_eq_true, Bool.false_eq_true,
        ite_true, ite_false]; exact hZ b hb1
    · rw [ha3, hb0, hn2, hn0]; simp only [ext3, lt_irrefl, h2lt, h20, h21, beq_self_eq_true, Bool.true_or,
        Bool.false_eq_true, ite_true, ite_false]; exact iff_of_true h1x.symm trivial
    · rw [ha3, hb2, hn2, hn1]; simp only [ext3, h1lt, h2lt, h20, h21, h10, beq_self_eq_true, Bool.or_true,
        Bool.false_eq_true, ite_true, ite_false]; exact iff_of_true h2x.symm trivial
    · rw [ha3, hb3, hn2]; simp only [ext3, h2lt, h20, h21, beq_self_eq_true, Bool.or_self, Bool.false_eq_true,
        ite_true, ite_false, G.loopless.irrefl]
theorem core_false {S : Finset V} (hfree : ¬ cycleGraph 7 ⊑ G)
    (hnoK4 : ∀ K : Finset V, IsCliqueOn G S K → K.card = 4 → False)
    (hdeg : ∀ v ∈ S, 6 ≤ dS G S v) (hn : S.card ≤ 25)
    {cs : List CoreRec} (hall : cs.all (checkCore cs) = true) :
    ∀ d, ∀ r ∈ cs, r.n + d = 25 → ∀ φ, Emb G S r φ → False := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro r hr hnd φ hEmb
  obtain ⟨hφS, hφinj, hφadj⟩ := hEmb
  have hchk : checkCore cs r = true := (List.all_eq_true.mp hall) r hr
  unfold checkCore at hchk
  dsimp only at hchk
  set n := r.n
  set A := adjCore r
  have hsym_true : (n ≤ 25 && n < 13 && r.rows.length == n &&
      (List.range n).all (fun i => !A i i && (List.range n).all (fun j => A i j == A j i))) = true := by
    by_contra h
    have hf : (!(decide (n ≤ 25) && decide (n < 13) && (r.rows.length == n) &&
      (List.range n).all (fun i => !A i i && (List.range n).all (fun j => A i j == A j i)))) = true := by
      cases hs : (decide (n ≤ 25) && decide (n < 13) && (r.rows.length == n) &&
        (List.range n).all (fun i => !A i i && (List.range n).all (fun j => A i j == A j i))) <;> simp_all
    rw [if_pos hf] at hchk; simp at hchk
  rw [if_neg (by simp [hsym_true])] at hchk
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      List.all_eq_true, List.mem_range] at hsym_true
    rcases hsym_true with ⟨⟨⟨hn25, hn13⟩, hrows_len⟩, hsym_adj⟩
    rcases htr : trie n A n 0 0 r.T with ⟨tok, Trem, types⟩
    rw [htr] at hchk
    cases tok
    · simp at hchk
    · dsimp only at hchk
      set mf := types.filter (fun t => hasCommon n t r.F)
      set nonf := types.filter (fun t => !hasCommon n t r.F)
      rcases hsc : scanI cs n A mf nonf mf.length 0 r.W r.K (List.replicate mf.length 0) with
        ⟨sok, Wrem, Krem, incomp⟩
      rw [hsc] at hchk
      cases sok
      · simp at hchk
      · dsimp only at hchk
        set H : Finset V := (Finset.range n).image φ
        have hHS : H ⊆ S := by
          intro v hv; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
          exact hφS i (Finset.mem_range.mp hi)
        have hHcard : H.card = n := by
          rw [Finset.card_image_of_injOn (fun i hi j hj e =>
            hφinj i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) e), Finset.card_range]
        let typ : V → Nat := fun w => maskR (fun i => decide (G.Adj w (φ i))) 0 n
        have hbit_typ : ∀ w p, p < n → (bit (typ w) p = true ↔ G.Adj w (φ p)) := by
          intro w p hp
          simp only [typ, bit_maskR, Nat.zero_le, true_and, zero_add, hp, decide_eq_true_eq]
        have hdH_eq : ∀ w, dS G H w = popn n (typ w) := by
          intro w
          rw [popn_eq_card]
          unfold dS
          have hsub : H.filter (G.Adj w) = ((Finset.range n).filter (fun i => bit (typ w) i = true)).image φ := by
            ext v
            simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range, H]
            constructor
            · rintro ⟨⟨i, hi, rfl⟩, hwi⟩
              exact ⟨i, ⟨hi, (hbit_typ w i hi).mpr hwi⟩, rfl⟩
            · rintro ⟨i, ⟨hi, hbi⟩, rfl⟩
              exact ⟨⟨i, hi, rfl⟩, (hbit_typ w i hi).mp hbi⟩
          rw [hsub, Finset.card_image_of_injOn]
          intro i hi j hj e
          exact hφinj i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
            j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) e
        have htyp_mem : ∀ w ∈ S \ H, typ w ∈ types := by
          intro w hw
          have hwS := (Finset.mem_sdiff.mp hw).1
          have hwH := (Finset.mem_sdiff.mp hw).2
          have hts := trie_sound n A (fun i => decide (G.Adj w (φ i))) n 0 0 r.T (by norm_num) (by rw [htr])
          rw [htr, zero_add] at hts; dsimp only at hts
          rcases hts with hmem | ⟨X, t, hbad, hXsub⟩
          · exact hmem
          · exfalso
            refine badW_sound hfree hnoK4 hbad (fun i => if i < n then φ i else w) ?_ ?_ ?_
            · intro i hi; split_ifs with hlt; exact hφS i hlt; exact hwS
            · intro i hi j hj e
              by_cases hi' : i < n <;> by_cases hj' : j < n <;> simp only [hi', hj', ite_true, ite_false] at e
              · exact hφinj i hi' j hj' e
              · exact absurd (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi', e⟩) hwH
              · exact absurd (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj', e.symm⟩) hwH
              · omega
            · intro i hi j hj hE
              unfold ext1 at hE
              by_cases hi' : i < n
              · by_cases hj' : j < n
                · simp only [hi', hj', ite_true] at hE ⊢; exact (hφadj i hi' j hj').mpr hE
                · have hjn : j = n := by omega
                  rw [hjn] at hE ⊢
                  simp only [hi', lt_irrefl, beq_self_eq_true, ite_true, ite_false] at hE ⊢
                  exact ((hbit_typ w i hi').mp (hXsub i hE)).symm
              · have hin : i = n := by omega
                by_cases hj' : j < n
                · rw [hin] at hE ⊢
                  simp only [hj', lt_irrefl, beq_self_eq_true, ite_true, ite_false] at hE ⊢
                  exact (hbit_typ w j hj').mp (hXsub j hE)
                · rw [hin] at hE
                  have hjn : j = n := by omega
                  rw [hjn] at hE
                  simp only [lt_irrefl, ite_false] at hE; simp at hE
        have hinc0 : IncSound n A mf (List.replicate mf.length 0) := by
          refine ⟨List.length_replicate, fun a ha b _ hb => ?_⟩
          rw [List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact ha), List.getElem_replicate, bit_zero] at hb
          simp at hb
        have hscan := scanI_sound cs n A mf nonf mf.length 0 r.W r.K (List.replicate mf.length 0)
          (zero_add _) hinc0 (by rw [hsc])
        rw [hsc] at hscan; dsimp only at hscan
        obtain ⟨hIncS, -, hPairCov⟩ := hscan
        have hnotH : ∀ w, w ∉ H → ∀ a < n, φ a ≠ w := fun w hwH a ha e =>
          hwH (Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr ha, e⟩)
        have hext2_bad : ∀ {w1 w2 : V} {i j : Nat} (e12 : Bool),
            w1 ∈ S \ H → w2 ∈ S \ H → w1 ≠ w2 →
            typ w1 = mf.getD i 0 → typ w2 = mf.getD j 0 →
            (e12 = true → G.Adj w1 w2) →
            ∀ w0, badW (ext2 n A (mf.getD i 0) (mf.getD j 0) e12) (n + 2) w0 = true → False := by
          intro w1 w2 i j e12 hw1 hw2 hne ht1 ht2 he12 w0 hbad
          have hw1S := (Finset.mem_sdiff.mp hw1).1; have hw1H := (Finset.mem_sdiff.mp hw1).2
          have hw2S := (Finset.mem_sdiff.mp hw2).1; have hw2H := (Finset.mem_sdiff.mp hw2).2
          let ψ : Nat → V := fun a => if a < n then φ a else if a = n then w1 else w2
          have hE := (ext2_adj (w1 := w1) (w2 := w2) (t1 := mf.getD i 0) (t2 := mf.getD j 0) e12 hφadj
            (fun a ha => by rw [← ht1]; exact (hbit_typ w1 a ha).symm)
            (fun a ha => by rw [← ht2]; exact (hbit_typ w2 a ha).symm)).1
          exact badW_sound hfree hnoK4 hbad ψ
            (fun a ha => by simp only [ψ]; by_cases h : a < n; simp [h, hφS a h]; simp [h]; split_ifs <;> assumption)
            (ext2_inj hφinj (hnotH w1 hw1H) (hnotH w2 hw2H) hne)
            (fun a ha b hb h => hE a ha b hb he12 h)
        have hext2_child : ∀ {w1 w2 : V} {i j : Nat},
            w1 ∈ S \ H → w2 ∈ S \ H → w1 ≠ w2 → G.Adj w1 w2 →
            typ w1 = mf.getD i 0 → typ w2 = mf.getD j 0 →
            ∀ ke, childOK cs (ext2 n A (mf.getD i 0) (mf.getD j 0) true) (n + 2) ke = true → False := by
          intro w1 w2 i j hw1 hw2 hne hadj ht1 ht2 ke hch
          have hw1S := (Finset.mem_sdiff.mp hw1).1; have hw1H := (Finset.mem_sdiff.mp hw1).2
          have hw2S := (Finset.mem_sdiff.mp hw2).1; have hw2H := (Finset.mem_sdiff.mp hw2).2
          let ψ : Nat → V := fun a => if a < n then φ a else if a = n then w1 else w2
          have hE := (ext2_adj (w1 := w1) (w2 := w2) (t1 := mf.getD i 0) (t2 := mf.getD j 0) true hφadj
            (fun a ha => by rw [← ht1]; exact (hbit_typ w1 a ha).symm)
            (fun a ha => by rw [← ht2]; exact (hbit_typ w2 a ha).symm)).2 (iff_of_true hadj rfl)
          obtain ⟨rc, hrc_mem, hrc_n, ψc, hEmbc⟩ := childOK_sound (G := G) (S := S) (φ := ψ) hch
            (fun a ha => by simp only [ψ]; by_cases h : a < n; simp [h, hφS a h]; simp [h]; split_ifs <;> assumption)
            (ext2_inj hφinj (hnotH w1 hw1H) (hnotH w2 hw2H) hne) hE
          have hcard_le : n + 2 ≤ 25 := by
            have hsub : H ∪ {w1, w2} ⊆ S := Finset.union_subset hHS (by
              intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
              rcases hv with rfl | rfl <;> assumption)
            have hdisj : Disjoint H {w1, w2} := Finset.disjoint_right.mpr (fun v hv => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hv
              rcases hv with rfl | rfl <;> assumption)
            have h1 := Finset.card_le_card hsub
            rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hne, hHcard] at h1
            omega
          exact ih (25 - (n + 2)) (by omega) rc hrc_mem (by omega) ψc hEmbc
        have hext3_bad : ∀ {w1 w2 x : V} {i j Z : Nat},
            w1 ∈ S \ H → w2 ∈ S \ H → x ∈ S \ H → w1 ≠ w2 → x ≠ w1 → x ≠ w2 →
            G.Adj w1 x → G.Adj w2 x →
            typ w1 = mf.getD i 0 → typ w2 = mf.getD j 0 →
            (∀ p < n, bit Z p = true → bit (typ x) p = true) →
            ∀ w0, badW (ext3 n A (mf.getD i 0) (mf.getD j 0) Z) (n + 3) w0 = true → False := by
          intro w1 w2 x i j Z hw1 hw2 hx h12 hx1 hx2 h1x h2x ht1 ht2 hZ w0 hbad
          have hw1S := (Finset.mem_sdiff.mp hw1).1; have hw1H := (Finset.mem_sdiff.mp hw1).2
          have hw2S := (Finset.mem_sdiff.mp hw2).1; have hw2H := (Finset.mem_sdiff.mp hw2).2
          have hxS := (Finset.mem_sdiff.mp hx).1; have hxH := (Finset.mem_sdiff.mp hx).2
          let ψ : Nat → V := fun a => if a < n then φ a else if a = n then w1 else if a = n + 1 then w2 else x
          have hE := (ext3_adj (w1 := w1) (w2 := w2) (x := x) (t1 := mf.getD i 0) (t2 := mf.getD j 0) (Z := Z) hφadj
            (fun a ha => by rw [← ht1]; exact (hbit_typ w1 a ha).symm)
            (fun a ha => by rw [← ht2]; exact (hbit_typ w2 a ha).symm) h1x h2x).1
            (fun a ha hb => (hbit_typ x a ha).mp (hZ a ha hb))
          exact badW_sound hfree hnoK4 hbad ψ
            (fun a ha => by simp only [ψ]; by_cases h : a < n; simp [h, hφS a h]; simp [h]; split_ifs <;> assumption)
            (ext3_inj hφinj (hnotH w1 hw1H) (hnotH w2 hw2H) (hnotH x hxH) h12 hx1 hx2) hE
        have hext3_child : ∀ {w1 w2 x : V} {i j : Nat},
            w1 ∈ S \ H → w2 ∈ S \ H → x ∈ S \ H → w1 ≠ w2 → x ≠ w1 → x ≠ w2 →
            ¬ G.Adj w1 w2 → G.Adj w1 x → G.Adj w2 x →
            typ w1 = mf.getD i 0 → typ w2 = mf.getD j 0 →
            ∀ ke, childOK cs (ext3 n A (mf.getD i 0) (mf.getD j 0) (typ x)) (n + 3) ke = true → False := by
          intro w1 w2 x i j hw1 hw2 hx h12 hx1 hx2 hn12 h1x h2x ht1 ht2 ke hch
          have hw1S := (Finset.mem_sdiff.mp hw1).1; have hw1H := (Finset.mem_sdiff.mp hw1).2
          have hw2S := (Finset.mem_sdiff.mp hw2).1; have hw2H := (Finset.mem_sdiff.mp hw2).2
          have hxS := (Finset.mem_sdiff.mp hx).1; have hxH := (Finset.mem_sdiff.mp hx).2
          let ψ : Nat → V := fun a => if a < n then φ a else if a = n then w1 else if a = n + 1 then w2 else x
          have hE := (ext3_adj (w1 := w1) (w2 := w2) (x := x) (t1 := mf.getD i 0) (t2 := mf.getD j 0) (Z := typ x) hφadj
            (fun a ha => by rw [← ht1]; exact (hbit_typ w1 a ha).symm)
            (fun a ha => by rw [← ht2]; exact (hbit_typ w2 a ha).symm) h1x h2x).2
            hn12 (fun a ha => (hbit_typ x a ha).symm)
          obtain ⟨rc, hrc_mem, hrc_n, ψc, hEmbc⟩ := childOK_sound (G := G) (S := S) (φ := ψ) hch
            (fun a ha => by simp only [ψ]; by_cases h : a < n; simp [h, hφS a h]; simp [h]; split_ifs <;> assumption)
            (ext3_inj hφinj (hnotH w1 hw1H) (hnotH w2 hw2H) (hnotH x hxH) h12 hx1 hx2) hE
          have hcard_le : n + 3 ≤ 25 := by
            have hsub : H ∪ {w1, w2, x} ⊆ S := Finset.union_subset hHS (by
              intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
              rcases hv with rfl | rfl | rfl <;> assumption)
            have hdisj : Disjoint H {w1, w2, x} := Finset.disjoint_right.mpr (fun v hv => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hv
              rcases hv with rfl | rfl | rfl <;> assumption)
            have h3 : ({w1, w2, x} : Finset V).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [h12, hx1.symm]),
                  Finset.card_insert_of_notMem (by simp [hx2.symm]), Finset.card_singleton]
            have h1 := Finset.card_le_card hsub
            rw [Finset.card_union_of_disjoint hdisj, h3, hHcard] at h1
            omega
          exact ih (25 - (n + 3)) (by omega) rc hrc_mem (by omega) ψc hEmbc
        have hcomp_noL1 : ∀ {w1 w2 : V} {i j : Nat},
            w1 ∈ S \ H → w2 ∈ S \ H → w1 ≠ w2 →
            i < mf.length → j < mf.length → typ w1 = mf.getD i 0 → typ w2 = mf.getD j 0 →
            ¬ (i = j ∧ popn n (mf.getD i 0) = 1) →
            bit (incomp.getD i 0) j = false ∧ ¬ G.Adj w1 w2 := by
          intro w1 w2 i j hw1 hw2 hne hi hj ht1 ht2 hns
          have hcompat : bit (incomp.getD i 0) j = false := by
            by_contra h
            have ht : bit (incomp.getD i 0) j = true := by
              cases h' : bit (incomp.getD i 0) j
              · exact absurd h' h
              · rfl
            obtain ⟨w0, hbad⟩ := hIncS.2 i hi j hj ht
            rcases Nat.le_total i j with hij | hji
            · rw [Nat.min_eq_left hij, Nat.max_eq_right hij] at hbad
              exact hext2_bad false hw1 hw2 hne ht1 ht2 (by simp) w0 hbad
            · rw [Nat.min_eq_right hji, Nat.max_eq_left hji] at hbad
              exact hext2_bad false hw2 hw1 hne.symm ht2 ht1 (by simp) w0 hbad
          refine ⟨hcompat, fun hadj => ?_⟩
          rcases Nat.le_total i j with hij | hji
          · rcases hPairCov i j (Nat.zero_le _) hij hj with h1 | h2 | ⟨hL1, _⟩
            · exact hns h1
            · rw [hcompat] at h2; simp at h2
            · rcases hL1 with ⟨w1', hbad⟩ | ⟨ke, hch⟩
              · exact hext2_bad true hw1 hw2 hne ht1 ht2 (fun _ => hadj) w1' hbad
              · exact hext2_child hw1 hw2 hne hadj ht1 ht2 ke hch
          · rcases hPairCov j i (Nat.zero_le _) hji hi with h1 | h2 | ⟨hL1, _⟩
            · exact hns ⟨h1.1.symm, by rw [← h1.1]; exact h1.2⟩
            · obtain ⟨w0, hbad⟩ := hIncS.2 j hj i hi h2
              rw [Nat.min_eq_left hji, Nat.max_eq_right hji] at hbad
              exact hext2_bad false hw2 hw1 hne.symm ht2 ht1 (by simp) w0 hbad
            · rcases hL1 with ⟨w1', hbad⟩ | ⟨ke, hch⟩
              · exact hext2_bad true hw2 hw1 hne.symm ht2 ht1 (fun _ => hadj.symm) w1' hbad
              · exact hext2_child hw2 hw1 hne.symm hadj.symm ht2 ht1 ke hch
        have hdisj_F : ∀ {w1 w2 : V} {i j : Nat},
            w1 ∈ S \ H → w2 ∈ S \ H → w1 ≠ w2 →
            i < mf.length → j < mf.length → typ w1 = mf.getD i 0 → typ w2 = mf.getD j 0 →
            ¬ (i = j ∧ popn n (mf.getD i 0) = 1) →
            Disjoint (ball G S H w1) (ball G S H w2) := by
          intro w1 w2 i j hw1 hw2 hne hi hj ht1 ht2 hns
          have ⟨hcomp, hn12⟩ := hcomp_noL1 hw1 hw2 hne hi hj ht1 ht2 hns
          refine disjoint_ball hne hn12 ?_
          intro x hx ⟨h1x, hx2⟩
          have hx1 : x ≠ w1 := (G.ne_of_adj h1x).symm
          have hx2_ne : x ≠ w2 := G.ne_of_adj hx2
          by_cases hxF : hasCommon n (typ x) r.F = true
          · have hxmf : typ x ∈ mf := List.mem_filter.mpr ⟨htyp_mem x hx, hxF⟩
            obtain ⟨ix, hix_lt, hix_eq⟩ := List.getElem_of_mem hxmf
            have htx : typ x = mf.getD ix 0 := by rw [List.getD_eq_getElem _ _ hix_lt]; exact hix_eq.symm
            by_cases hsame1 : ix = i ∧ popn n (mf.getD ix 0) = 1
            ·
              have hns2 : ¬ (ix = j ∧ popn n (mf.getD ix 0) = 1) := by
                rintro ⟨rfl, hp⟩; exact hns ⟨hsame1.1.symm, by rw [← hsame1.1]; exact hp⟩
              exact (hcomp_noL1 hx hw2 hx2_ne hix_lt hj htx ht2 hns2).2 hx2
            · exact (hcomp_noL1 hx hw1 hx1 hix_lt hi htx ht1 hsame1).2 h1x.symm
          · have hxnonf : typ x ∈ nonf := List.mem_filter.mpr ⟨htyp_mem x hx, by simp [hxF]⟩
            rcases Nat.le_total i j with hij | hji
            · rcases hPairCov i j (Nat.zero_le _) hij hj with h1 | h2 | ⟨_, hL2⟩
              · exact hns h1
              · rw [hcomp] at h2; simp at h2
              · rcases hL2 with ⟨w2e, hbad⟩ | hL2all
                · exact hext3_bad hw1 hw2 hx hne hx1 hx2_ne h1x hx2.symm ht1 ht2 (fun p _ h => by simp [bit_zero] at h) w2e hbad
                · rcases hL2all (typ x) hxnonf with ⟨w2', hbad⟩ | ⟨ke, hch⟩
                  · exact hext3_bad hw1 hw2 hx hne hx1 hx2_ne h1x hx2.symm ht1 ht2 (fun _ _ h => h) w2' hbad
                  · exact hext3_child hw1 hw2 hx hne hx1 hx2_ne hn12 h1x hx2.symm ht1 ht2 ke hch
            · rcases hPairCov j i (Nat.zero_le _) hji hi with h1 | h2 | ⟨_, hL2⟩
              · exact hns ⟨h1.1.symm, by rw [← h1.1]; exact h1.2⟩
              · obtain ⟨w0, hbad⟩ := hIncS.2 j hj i hi h2
                rw [Nat.min_eq_left hji, Nat.max_eq_right hji] at hbad
                exact hext2_bad false hw2 hw1 hne.symm ht2 ht1 (by simp) w0 hbad
              · rcases hL2 with ⟨w2e, hbad⟩ | hL2all
                · exact hext3_bad hw2 hw1 hx hne.symm hx2_ne hx1 hx2.symm h1x ht2 ht1 (fun p _ h => by simp [bit_zero] at h) w2e hbad
                · rcases hL2all (typ x) hxnonf with ⟨w2', hbad⟩ | ⟨ke, hch⟩
                  · exact hext3_bad hw2 hw1 hx hne.symm hx2_ne hx1 hx2.symm h1x ht2 ht1 (fun _ _ h => h) w2' hbad
                  · exact hext3_child hw2 hw1 hx hne.symm hx2_ne hx1 (fun h => hn12 h.symm) hx2.symm h1x ht2 ht1 ke hch
        set M : Finset V := (S \ H).filter (fun w => 2 ≤ popn n (typ w) ∧ hasCommon n (typ w) r.F = true)
        let Cp : Nat → Finset V := fun p => (S \ H).filter (fun w => typ w = 2 ^ p)
        let Bp : Nat → Finset V := fun p => (Cp p).biUnion (fun w => ball G S H w)
        set Fne : Finset Nat := (Finset.range n).filter (fun p => bit r.F p = true ∧ 0 < (Cp p).card)
        have hmem_mf_M : ∀ w ∈ M, typ w ∈ mf := fun w hw =>
          List.mem_filter.mpr ⟨htyp_mem w (Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2.2⟩
        have hpop_pow : ∀ p < n, popn n (2 ^ p) = 1 := by
          intro p hp
          rw [popn_eq_card]
          have heq : (Finset.range n).filter (fun i => bit (2 ^ p) i = true) = {p} := by
            ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, bit_pow, decide_eq_true_eq]
            exact ⟨fun h => h.2.symm, fun h => ⟨h ▸ hp, h.symm⟩⟩
          rw [heq, Finset.card_singleton]
        have hmem_mf_C : ∀ p < n, bit r.F p = true → ∀ w ∈ Cp p, typ w ∈ mf := by
          intro p hp hFp w hw
          obtain ⟨hwO, htw⟩ := Finset.mem_filter.mp hw
          refine List.mem_filter.mpr ⟨htyp_mem w hwO, (hasCommon_iff n _ _).mpr ⟨p, hp, ?_, hFp⟩⟩
          rw [htw, bit_pow]; simp
        have hdisj_MM : ∀ w1 ∈ M, ∀ w2 ∈ M, w1 ≠ w2 → Disjoint (ball G S H w1) (ball G S H w2) := by
          intro w1 hw1 w2 hw2 hne
          obtain ⟨i, hi, hei⟩ := List.getElem_of_mem (hmem_mf_M w1 hw1)
          obtain ⟨j, hj, hej⟩ := List.getElem_of_mem (hmem_mf_M w2 hw2)
          have ht1 : typ w1 = mf.getD i 0 := by rw [List.getD_eq_getElem _ _ hi]; exact hei.symm
          have ht2 : typ w2 = mf.getD j 0 := by rw [List.getD_eq_getElem _ _ hj]; exact hej.symm
          have h2 : 2 ≤ popn n (typ w1) := (Finset.mem_filter.mp hw1).2.1
          exact hdisj_F (Finset.mem_filter.mp hw1).1 (Finset.mem_filter.mp hw2).1 hne hi hj ht1 ht2
            (fun h => by rw [← ht1] at h; omega)
        have hdisj_MC : ∀ w ∈ M, ∀ p ∈ Fne, Disjoint (ball G S H w) (Bp p) := by
          intro w hw p hp
          obtain ⟨hpr, hFp, _⟩ := Finset.mem_filter.mp hp
          have hpn := Finset.mem_range.mp hpr
          rw [Finset.disjoint_biUnion_right]
          intro v hv
          obtain ⟨i, hi, hei⟩ := List.getElem_of_mem (hmem_mf_M w hw)
          obtain ⟨j, hj, hej⟩ := List.getElem_of_mem (hmem_mf_C p hpn hFp v hv)
          have ht1 : typ w = mf.getD i 0 := by rw [List.getD_eq_getElem _ _ hi]; exact hei.symm
          have ht2 : typ v = mf.getD j 0 := by rw [List.getD_eq_getElem _ _ hj]; exact hej.symm
          have h2 : 2 ≤ popn n (typ w) := (Finset.mem_filter.mp hw).2.1
          have h1 : popn n (typ v) = 1 := by rw [(Finset.mem_filter.mp hv).2]; exact hpop_pow p hpn
          have hne : w ≠ v := fun e => by rw [e] at h2; omega
          exact hdisj_F (Finset.mem_filter.mp hw).1 (Finset.mem_filter.mp hv).1 hne hi hj ht1 ht2
            (fun h => by rw [← ht1] at h; omega)
        have hdisj_CC : ∀ p ∈ Fne, ∀ q ∈ Fne, p ≠ q → Disjoint (Bp p) (Bp q) := by
          intro p hp q hq hpq
          obtain ⟨hpr, hFp, _⟩ := Finset.mem_filter.mp hp
          obtain ⟨hqr, hFq, _⟩ := Finset.mem_filter.mp hq
          have hpn := Finset.mem_range.mp hpr; have hqn := Finset.mem_range.mp hqr
          rw [Finset.disjoint_biUnion_left]
          intro u hu
          rw [Finset.disjoint_biUnion_right]
          intro v hv
          obtain ⟨i, hi, hei⟩ := List.getElem_of_mem (hmem_mf_C p hpn hFp u hu)
          obtain ⟨j, hj, hej⟩ := List.getElem_of_mem (hmem_mf_C q hqn hFq v hv)
          have ht1 : typ u = mf.getD i 0 := by rw [List.getD_eq_getElem _ _ hi]; exact hei.symm
          have ht2 : typ v = mf.getD j 0 := by rw [List.getD_eq_getElem _ _ hj]; exact hej.symm
          have htu : typ u = 2 ^ p := (Finset.mem_filter.mp hu).2
          have htv : typ v = 2 ^ q := (Finset.mem_filter.mp hv).2
          have htu_ne : typ u ≠ typ v := by
            rw [htu, htv]; intro e; exact hpq (Nat.pow_right_injective (by norm_num) e)
          have hne : u ≠ v := fun e => htu_ne (congrArg typ e)
          have hij : i ≠ j := fun e => htu_ne (by rw [ht1, ht2, e])
          exact hdisj_F (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hv).1 hne hi hj ht1 ht2 (fun h => hij h.1)
        have htot_card : n + ∑ w ∈ M, (ball G S H w).card + ∑ p ∈ Fne, (Bp p).card ≤ S.card := by
          set BM := M.biUnion (fun w => ball G S H w)
          set BF := Fne.biUnion Bp
          have hBMsub : BM ⊆ S \ H := Finset.biUnion_subset.mpr (fun w hw => ball_sub (Finset.mem_filter.mp hw).1)
          have hBFsub : BF ⊆ S \ H := Finset.biUnion_subset.mpr (fun p _ =>
            Finset.biUnion_subset.mpr (fun w hw => ball_sub (Finset.mem_filter.mp hw).1))
          have hMBF : Disjoint BM BF := Finset.disjoint_left.mpr (fun z hzM hzF => by
            obtain ⟨w, hw, hzw⟩ := Finset.mem_biUnion.mp hzM
            obtain ⟨p, hp, hzp⟩ := Finset.mem_biUnion.mp hzF
            exact Finset.disjoint_left.mp (hdisj_MC w hw p hp) hzw hzp)
          have hHBF : Disjoint H (BM ∪ BF) := Finset.disjoint_sdiff.mono_right (Finset.union_subset hBMsub hBFsub)
          have hsub : H ∪ (BM ∪ BF) ⊆ S := Finset.union_subset hHS ((Finset.union_subset hBMsub hBFsub).trans Finset.sdiff_subset)
          have h1 := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint hHBF, Finset.card_union_of_disjoint hMBF,
              Finset.card_biUnion hdisj_MM, Finset.card_biUnion hdisj_CC, hHcard] at h1
          omega
        have hBM_lb : ∑ w ∈ M, max 1 (7 - popn n (typ w)) ≤ ∑ w ∈ M, (ball G S H w).card := by
          refine Finset.sum_le_sum (fun w hw => ?_)
          have hwO := (Finset.mem_filter.mp hw).1
          have h1 := ball_card hHS (hdeg w (Finset.sdiff_subset hwO))
          have h2 : 1 ≤ (ball G S H w).card := Finset.card_pos.mpr ⟨w, Finset.mem_insert_self _ _⟩
          rw [hdH_eq w] at h1; omega
        have hsingle_spec : ∀ p < n, bit r.F p = true → 0 < (Cp p).card →
            ((List.range n).map (fun q => types.contains (2 ^ q))).getD p false = true ∧
            max 6 (4 + (Cp p).card) ≤ (Bp p).card := by
          intro p hp _ hpos
          obtain ⟨w0, hw0⟩ := Finset.card_pos.mp hpos
          have hw0O := (Finset.mem_filter.mp hw0).1
          have hw0t : typ w0 = 2 ^ p := (Finset.mem_filter.mp hw0).2
          have hmem : 2 ^ p ∈ types := hw0t ▸ htyp_mem w0 hw0O
          refine ⟨?_, ?_⟩
          · rw [List.getD_eq_getElem _ _ (by simp [hp]), List.getElem_map, List.getElem_range]
            exact List.contains_iff_mem.mpr hmem
          · have hC1 : ∀ w ∈ Cp p, dS G H w = 1 ∧ G.Adj w (φ p) := by
              intro w hw
              have htw : typ w = 2 ^ p := (Finset.mem_filter.mp hw).2
              refine ⟨by rw [hdH_eq w, htw, hpop_pow p hp], (hbit_typ w p hp).mp (by rw [htw, bit_pow]; simp)⟩
            rw [Nat.add_comm 4 _]
            exact ball_single_ge4 hfree hnoK4 hdeg hHS
              (Finset.mem_image.mpr ⟨p, Finset.mem_range.mpr hp, rfl⟩)
              (Finset.filter_subset _ _) (Finset.card_pos.mp hpos) hC1
        set dem := (List.range n).map (fun p => 6 - popn n (r.rows.getD p 0))
        set singleOK := (List.range n).map (fun p => types.contains (2 ^ p))
        set multis := (mf.mapIdx (fun idx t => (idx, t))).filter (fun x => 2 ≤ popn n x.2)
        have hM_in_multis : ∀ w ∈ M, ∃ k, k < multis.length ∧ (multis.getD k (0, 0)).2 = typ w ∧
            (multis.getD k (0, 0)).1 < mf.length ∧ mf.getD (multis.getD k (0, 0)).1 0 = typ w := by
          intro w hw
          obtain ⟨i, hi, hei⟩ := List.getElem_of_mem (hmem_mf_M w hw)
          have h2 : 2 ≤ popn n (typ w) := (Finset.mem_filter.mp hw).2.1
          have hpair_mem : (i, mf[i]) ∈ multis := by
            refine List.mem_filter.mpr ⟨?_, by simp [hei, h2]⟩
            rw [List.mem_iff_getElem]
            exact ⟨i, by rw [List.length_mapIdx]; exact hi, by rw [List.getElem_mapIdx]⟩
          obtain ⟨k, hk, hek⟩ := List.getElem_of_mem hpair_mem
          refine ⟨k, hk, ?_, ?_, ?_⟩
          · rw [List.getD_eq_getElem _ _ hk, hek]; exact hei
          · rw [List.getD_eq_getElem _ _ hk, hek]; exact hi
          · rw [List.getD_eq_getElem _ _ hk, hek, List.getD_eq_getElem _ _ hi]; exact hei
        classical
        let idxOf : V → Nat := fun w => if hw : w ∈ M then (hM_in_multis w hw).choose else 0
        have hidx_spec : ∀ w ∈ M, idxOf w < multis.length ∧
            (multis.getD (idxOf w) (0, 0)).2 = typ w ∧
            (multis.getD (idxOf w) (0, 0)).1 < mf.length ∧
            mf.getD (multis.getD (idxOf w) (0, 0)).1 0 = typ w := by
          intro w hw
          simp only [idxOf, dif_pos hw]
          exact (hM_in_multis w hw).choose_spec
        have hcov0 : ∀ p < n, bit r.F p = true →
            dem.getD p 0 ≤ (List.replicate n 0).getD p 0 +
              (M.filter (fun w => bit (typ w) p = true)).card + (Cp p).card := by
          intro p hp hFp
          rw [List.getD_eq_getElem (List.replicate n 0) 0 (by simp [hp]), List.getElem_replicate, zero_add]
          rw [List.getD_eq_getElem _ _ (by simp [dem, hp]), List.getElem_map, List.getElem_range]
          have hdH_p : dS G H (φ p) = popn n (r.rows.getD p 0) := by
            rw [popn_eq_card]
            unfold dS
            have heq : H.filter (G.Adj (φ p)) = ((Finset.range n).filter (fun j => bit (r.rows.getD p 0) j = true)).image φ := by
              ext v; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range, H]
              constructor
              · rintro ⟨⟨j, hj, rfl⟩, hpj⟩
                have ha := (hφadj p hp j hj).mp hpj
                dsimp only [A, adjCore] at ha
                simp only [Bool.and_eq_true] at ha
                exact ⟨j, ⟨hj, ha.2⟩, rfl⟩
              · rintro ⟨j, ⟨hj, hbj⟩, rfl⟩
                refine ⟨⟨j, hj, rfl⟩, (hφadj p hp j hj).mpr ?_⟩
                dsimp only [A, adjCore]
                simp only [Bool.and_eq_true, decide_eq_true_eq]
                exact ⟨⟨hp, hj⟩, hbj⟩
            rw [heq, Finset.card_image_of_injOn]
            intro a ha b hb e
            exact hφinj a (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
              b (Finset.mem_range.mp (Finset.mem_filter.mp hb).1) e
          have hsplit := dS_split (G := G) hHS (φ p)
          have hdegp := hdeg (φ p) (hφS p hp)
          have hsub : (S \ H).filter (G.Adj (φ p)) ⊆
              M.filter (fun w => bit (typ w) p = true) ∪ Cp p := by
            intro w hw
            obtain ⟨hwO, hpw⟩ := Finset.mem_filter.mp hw
            have hbp : bit (typ w) p = true := (hbit_typ w p hp).mpr hpw.symm
            have h1 : 1 ≤ popn n (typ w) := by
              rw [popn_eq_card]; exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp, hbp⟩⟩
            by_cases h2 : 2 ≤ popn n (typ w)
            · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hwO, h2, ?_⟩, hbp⟩)
              exact (hasCommon_iff n _ _).mpr ⟨p, hp, hbp, hFp⟩
            · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwO, ?_⟩)
              have hpop1 : popn n (typ w) = 1 := by omega
              rw [popn_eq_card] at hpop1
              have hsing : (Finset.range n).filter (fun i => bit (typ w) i = true) = {p} := by
                apply Finset.eq_of_subset_of_card_le
                · intro i hi; rw [Finset.mem_singleton]; by_contra hip
                  have hpair : ({p, i} : Finset Nat) ⊆ (Finset.range n).filter (fun q => bit (typ w) q = true) := by
                    intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
                    rcases hq with rfl | rfl
                    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp, hbp⟩
                    · exact hi
                  have := Finset.card_le_card hpair
                  rw [Finset.card_pair (Ne.symm hip)] at this; omega
                · rw [Finset.card_singleton, hpop1]
              apply Nat.eq_of_testBit_eq
              intro q
              rw [← bit_eq_testBit, ← bit_eq_testBit, bit_pow]
              by_cases hqn : q < n
              · by_cases hqp : p = q
                · subst hqp; simp [hbp]
                · simp only [hqp, decide_false]
                  cases hbq : bit (typ w) q
                  · rfl
                  · have hqm : q ∈ ({p} : Finset Nat) := hsing ▸ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hqn, hbq⟩
                    exact absurd (Finset.mem_singleton.mp hqm).symm hqp
              · have hqp : p ≠ q := by omega
                simp only [hqp, decide_false]
                cases hbq : bit (typ w) q
                · rfl
                · have := (bit_maskR (fun i => decide (G.Adj w (φ i))) n 0 q).mp hbq; omega
          have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          unfold dS at hsplit hdegp hdH_p; omega
        let typM : V → Nat := fun w => if hw : w ∈ M then typ w else (multis.getD 0 (0, 0)).2
        have htypM : ∀ w ∈ M, typM w = typ w := fun w hw => dif_pos hw
        have hbnb := bnb_sound (n := n) (F := r.F) (dem := dem) (singleOK := singleOK)
          (multis := multis) (incomp := incomp) typM idxOf (fun p => (Cp p).card) (fun p => (Bp p).card)
          (fun w hw => by
            by_cases hm : w ∈ M
            · rw [htypM w hm, ← List.getD_eq_getElem _ _ hw]; exact (hidx_spec w hm).2.1
            · simp only [idxOf, dif_neg hm] at hw ⊢
              simp only [typM, dif_neg hm, List.getD_eq_getElem _ _ hw])
          hsingle_spec (26 - n) 0 0 (List.replicate n 0) [] M List.length_replicate hchk
          (by omega) (fun w hw => (hidx_spec w hw).1) (fun _ _ _ => Nat.zero_le _)
          (fun _ _ _ h => by simp at h)
          (fun w1 hw1 w2 hw2 hne => by
            have hs1 := hidx_spec w1 hw1; have hs2 := hidx_spec w2 hw2
            have h2 : 2 ≤ popn n (typ w1) := (Finset.mem_filter.mp hw1).2.1
            exact (hcomp_noL1 (Finset.mem_filter.mp hw1).1 (Finset.mem_filter.mp hw2).1 hne
              hs1.2.2.1 hs2.2.2.1 hs1.2.2.2.symm hs2.2.2.2.symm
              (fun h => by rw [hs1.2.2.2] at h; omega)).1)
          (fun p hp hFp => by
            have hfeq : M.filter (fun w => bit (typM w) p = true) = M.filter (fun w => bit (typ w) p = true) := by
              ext w; simp only [Finset.mem_filter]
              exact ⟨fun ⟨hw, h⟩ => ⟨hw, htypM w hw ▸ h⟩, fun ⟨hw, h⟩ => ⟨hw, (htypM w hw).symm ▸ h⟩⟩
            rw [hfeq]; exact hcov0 p hp hFp)
        have hsumM : ∑ w ∈ M, max 1 (7 - popn n (typM w)) = ∑ w ∈ M, max 1 (7 - popn n (typ w)) :=
          Finset.sum_congr rfl (fun w hw => by rw [htypM w hw])
        have hFne_eq : (Finset.range n).filter (fun p => bit r.F p = true ∧ 0 < (Cp p).card) = Fne := rfl
        rw [hsumM, hFne_eq, zero_add] at hbnb
        omega
theorem no_tri_of_no_K4 {S : Finset V} (hfree : ¬ cycleGraph 7 ⊑ G)
    (hnoK4 : ∀ K : Finset V, IsCliqueOn G S K → K.card = 4 → False)
    (hdeg : ∀ v ∈ S, 6 ≤ dS G S v) (hn : S.card ≤ 25)
    {a b c : V} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) : False := by
  have h0_mem : D6O2Data.cores[0]'(by decide) ∈ D6O2Data.cores := List.getElem_mem (by decide)
  have h0_n : (D6O2Data.cores[0]'(by decide)).n = 3 := by decide
  have nab : a ≠ b := G.ne_of_adj hab
  have nbc : b ≠ c := G.ne_of_adj hbc
  have nac : a ≠ c := G.ne_of_adj hac
  let φ : Nat → V := fun i => if i = 0 then a else if i = 1 then b else c
  refine core_false hfree hnoK4 hdeg hn D6O2Chk.all_ok 22 (D6O2Data.cores[0]'(by decide)) h0_mem
    (by rw [h0_n]) φ ⟨?_, ?_, ?_⟩
  · intro i hi; rw [h0_n] at hi
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl <;> simp [φ, ha, hb, hc]
  · intro i hi j hj e; rw [h0_n] at hi hj
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hi' with rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl <;>
      simp [φ, nab, nab.symm, nbc, nbc.symm, nac, nac.symm] at e ⊢
  · intro i hi j hj; rw [h0_n] at hi hj
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hi' with rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl
    · simp [φ]; decide
    · exact iff_of_true hab (by decide)
    · exact iff_of_true hac (by decide)
    · exact iff_of_true hab.symm (by decide)
    · simp [φ]; decide
    · exact iff_of_true hbc (by decide)
    · exact iff_of_true hac.symm (by decide)
    · exact iff_of_true hbc.symm (by decide)
    · simp [φ]; decide
end Soundness
end D6O2
end Erdos556N7
end
section
namespace Erdos556N7
namespace D6
open SimpleGraph Erdos556N7.D6H Erdos556N7.D6HTri Erdos556N7.D6O1 Erdos556N7.D6O2
theorem d6_stmt : F7.D6Stmt := by
  classical
  intro G S hfree hdeg
  have hn : S.card ≤ 25 := by
    simpa [Fintype.card_fin] using Finset.card_le_univ S
  have hnoK4 : ∀ K : Finset (Fin 25), IsCliqueOn G S K → K.card = 4 → False :=
    fun K hK h4 => no_K4 hfree hdeg hn hK h4
  have htf : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, G.Adj a b → G.Adj b c → ¬ G.Adj a c :=
    fun a ha b hb c hc hab hbc hac => no_tri_of_no_K4 hfree hnoK4 hdeg hn ha hb hc hab hbc hac
  exact d6_tf hfree hdeg hn htf
end D6
end Erdos556N7
end
theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H2_R1_H2_R1.H1 := Erdos556N7.D6.d6_stmt
