import OMAReductions.R_Erdos556_erdos_556_R1_H2_R1_H2_R1
import Mathlib

-- Step Erdos556.erdos_556.R1.H2.R1.H2.R1.H4: hypothesis H4 of reduction Erdos556.erdos_556.R1.H2.R1.H2.R1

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
namespace G4
open SimpleGraph F7
section Generic
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem mem_drop_idx {L : List V} (hnd : L.Nodup) (x : V) (n : ℕ) :
    x ∈ L.drop n ↔ x ∈ L ∧ n ≤ L.idxOf x := by
  induction L generalizing n with
  | nil => simp
  | cons a L ih =>
    rcases n with _ | n
    · simp
    · rw [List.drop_succ_cons, ih (List.nodup_cons.mp hnd).2]
      by_cases hx : x = a
      · subst hx
        simp only [List.idxOf_cons_self, List.mem_cons, true_or, true_and]
        constructor
        · rintro ⟨h, -⟩; exact absurd h (List.nodup_cons.mp hnd).1
        · intro h; omega
      · rw [List.idxOf_cons_ne L (Ne.symm hx)]
        simp [hx]
def fw (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (L : List V) (w : V) : ℕ :=
  ((T ∪ (L.drop (L.idxOf w + 1)).toFinset).filter (G.Adj w)).card
theorem chain_sum (T : Finset V) : ∀ L : List V, L.Nodup → (∀ w ∈ L, w ∉ T) →
    E2 G (T ∪ L.toFinset) = E2 G T + 2 * ∑ w ∈ L.toFinset, fw G T L w := by
  intro L
  induction L with
  | nil => intro _ _; simp
  | cons a L ih =>
    intro hnd hT
    have haL : a ∉ L := (List.nodup_cons.mp hnd).1
    have hX : a ∈ T ∪ (a :: L).toFinset := by simp
    have hE := E2_erase (G := G) hX
    have hrem : (T ∪ (a :: L).toFinset).erase a = T ∪ L.toFinset := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_union, List.mem_toFinset, List.mem_cons]
      constructor
      · rintro ⟨hxa, h | h | h⟩
        · exact Or.inl h
        · exact absurd h hxa
        · exact Or.inr h
      · rintro (h | h)
        · exact ⟨fun e => hT a (by simp) (e ▸ h), Or.inl h⟩
        · exact ⟨fun e => haL (e ▸ h), Or.inr (Or.inr h)⟩
    have hfa : dS G (T ∪ (a :: L).toFinset) a = fw G T (a :: L) a := by
      rw [← dS_erase_self, hrem]
      unfold dS fw
      simp
    have hfw : ∀ w ∈ L.toFinset, fw G T (a :: L) w = fw G T L w := by
      intro w hw
      have hwa : w ≠ a := fun e => haL (e ▸ List.mem_toFinset.mp hw)
      unfold fw
      rw [List.idxOf_cons_ne L (Ne.symm hwa)]
      rfl
    rw [hE, hrem, ih (List.nodup_cons.mp hnd).2 (fun w hw => hT w (by simp [hw])), hfa,
      List.toFinset_cons, Finset.sum_insert (by simpa using haL), Finset.sum_congr rfl hfw]
    ring
theorem ordered_pairs (Q : Finset V) (pos : V → ℕ) (hpos : ∀ x ∈ Q, ∀ y ∈ Q, pos x = pos y → x = y) :
    2 * ∑ w ∈ Q, (Q.filter (fun y => G.Adj w y ∧ pos w < pos y)).card = E2 G Q := by
  have h1 : ∀ w ∈ Q, dS G Q w = (Q.filter (fun y => G.Adj w y ∧ pos w < pos y)).card +
      (Q.filter (fun y => G.Adj w y ∧ pos y < pos w)).card := by
    intro w hw
    unfold dS
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext y
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hy, ha⟩
        have hne : pos w ≠ pos y := fun e => G.ne_of_adj ha (hpos w hw y hy e)
        rcases Nat.lt_or_gt_of_ne hne with h | h
        · exact Or.inl ⟨hy, ha, h⟩
        · exact Or.inr ⟨hy, ha, h⟩
      · rintro (⟨hy, ha, _⟩ | ⟨hy, ha, _⟩) <;> exact ⟨hy, ha⟩
    · rw [Finset.disjoint_filter]
      intro y _ h1 h2; omega
  have h2 : ∑ w ∈ Q, (Q.filter (fun y => G.Adj w y ∧ pos y < pos w)).card =
      ∑ w ∈ Q, (Q.filter (fun y => G.Adj w y ∧ pos w < pos y)).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun w _ => Finset.sum_congr rfl (fun y _ => ?_))
    by_cases h : G.Adj y w
    · simp [h, h.symm]
    · have h' : ¬ G.Adj w y := fun e => h e.symm
      simp [h, h']
  unfold E2
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, h2]
  ring
theorem E2_union_indep (B X : Finset V) (hd : Disjoint B X) (hB : ∀ u ∈ B, ∀ u' ∈ B, ¬ G.Adj u u') :
    E2 G (B ∪ X) = E2 G X + 2 * ∑ x ∈ X, dS G B x := by
  have h0 : ∑ u ∈ B, dS G B u = 0 := Finset.sum_eq_zero (fun u hu => by
    unfold dS; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact fun w hw => hB u hu w hw)
  unfold E2
  rw [Finset.sum_union hd]
  simp only [dS_union hd]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h0, CaseA.sum_cross B X]
  ring
theorem E2_lt_of_nonadj (X : Finset V) {x y : V} (hx : x ∈ X) (hy : y ∈ X) (hxy : x ≠ y)
    (hn : ¬ G.Adj x y) : E2 G X + 2 ≤ X.card * (X.card - 1) := by
  have hle : ∀ v ∈ X, dS G X v ≤ X.card - 1 := fun v hv => by
    rw [← dS_erase_self, ← Finset.card_erase_of_mem hv]; exact dS_le_card _ _
  have hlx : dS G X x + 1 ≤ X.card - 1 := by
    rw [← dS_erase_self, ← Finset.card_erase_of_mem hx]
    have : (X.erase x).filter (G.Adj x) ⊆ ((X.erase x).erase y) := by
      intro v hv
      rw [Finset.mem_filter] at hv
      exact Finset.mem_erase.mpr ⟨fun e => hn (e ▸ hv.2), hv.1⟩
    have h2 := Finset.card_le_card this
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hxy, hy⟩)] at h2
    have : 1 ≤ (X.erase x).card := Finset.card_pos.mpr ⟨y, Finset.mem_erase.mpr ⟨Ne.symm hxy, hy⟩⟩
    unfold dS; omega
  have hly : dS G X y + 1 ≤ X.card - 1 := by
    rw [← dS_erase_self, ← Finset.card_erase_of_mem hy]
    have : (X.erase y).filter (G.Adj y) ⊆ ((X.erase y).erase x) := by
      intro v hv
      rw [Finset.mem_filter] at hv
      exact Finset.mem_erase.mpr ⟨fun e => hn (e ▸ hv.2.symm), hv.1⟩
    have h2 := Finset.card_le_card this
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy, hx⟩)] at h2
    have : 1 ≤ (X.erase y).card := Finset.card_pos.mpr ⟨x, Finset.mem_erase.mpr ⟨hxy, hx⟩⟩
    unfold dS; omega
  unfold E2
  rw [← Finset.add_sum_erase X _ hx, ← Finset.add_sum_erase (X.erase x) _
    (Finset.mem_erase.mpr ⟨Ne.symm hxy, hy⟩)]
  have h3 : ∑ v ∈ (X.erase x).erase y, dS G X v ≤ ((X.erase x).erase y).card * (X.card - 1) := by
    calc _ ≤ ∑ v ∈ (X.erase x).erase y, (X.card - 1) :=
          Finset.sum_le_sum (fun v hv => hle v (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv)))
      _ = _ := by rw [Finset.sum_const, smul_eq_mul]
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hxy, hy⟩),
    Finset.card_erase_of_mem hx] at h3
  have h4 : 2 ≤ X.card := by
    have := Finset.card_le_card (show ({x, y} : Finset V) ⊆ X by
      intro v hv; simp at hv; rcases hv with rfl | rfl <;> assumption)
    rw [Finset.card_pair hxy] at this; exact this
  obtain ⟨n, hn⟩ : ∃ n, X.card = n + 2 := ⟨X.card - 2, by omega⟩
  rw [hn] at h3 hlx hly ⊢
  have e1 : n + 2 - 1 - 1 = n := by omega
  have e2 : n + 2 - 1 = n + 1 := by omega
  rw [e1] at h3
  rw [e2] at hlx hly h3 ⊢
  nlinarith
end Generic
section Core
open Classical
variable (c : Fin 3 → SimpleGraph (Fin 25)) (i : Fin 3) (P Q : Finset (Fin 25))
theorem nd7 {a0 a1 a2 a3 a4 a5 a6 : Fin 25} (h : [a0, a1, a2, a3, a4, a5, a6].Nodup) :
    [a0, a1, a2, a3, a4, a5, a6].Nodup := h
theorem ne_PQ (hPQ : Disjoint P Q) {x y : Fin 25} (hx : x ∈ P) (hy : y ∈ Q) : x ≠ y := fun e =>
  Finset.disjoint_left.mp hPQ hx (e ▸ hy)
theorem pick {s : Finset (Fin 25)} (h : 0 < s.card) : ∃ x, x ∈ s := Finset.card_pos.mp h
variable (hPQ : Disjoint P Q) (iP : ∀ u ∈ P, ∀ u' ∈ P, ¬ (c i).Adj u u')
  (iQ : ∀ v ∈ Q, ∀ v' ∈ Q, ¬ (c i).Adj v v')
  (hBA : ∀ v ∈ Q, 5 ≤ dS (c i) P v) (hP6 : P.card = 6)
  (comA : ∀ u ∈ P, ∀ u' ∈ P, u ≠ u' → 8 ≤ (Q.filter (fun y => (c i).Adj u y ∧ (c i).Adj u' y)).card)
  (hfree : ¬ cycleGraph 7 ⊑ c i)
include hPQ iP iQ hBA hP6 comA hfree
theorem L1 {w u v : Fin 25} (hw : w ∉ P ∪ Q) (hu : u ∈ P) (hv : v ∈ Q) (hwu : (c i).Adj w u)
    (hwv : (c i).Adj w v) : False := by
  have ne : ∀ {x y : Fin 25}, x ∈ P → y ∈ Q → x ≠ y := fun hx hy => ne_PQ P Q hPQ hx hy
  obtain ⟨u2, hu2⟩ := pick (s := (P.filter ((c i).Adj v)).erase u) (by
    have := Finset.pred_card_le_card_erase (s := P.filter ((c i).Adj v)) (a := u)
    have := hBA v hv; unfold dS at this; omega)
  have hu2u := Finset.ne_of_mem_erase hu2
  obtain ⟨hu2P, hvu2⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase hu2)
  obtain ⟨u1, hu1⟩ := pick (s := (P.erase u).erase u2) (by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hu2u, hu2P⟩), Finset.card_erase_of_mem hu,
      hP6]; norm_num)
  have hu1u2 := Finset.ne_of_mem_erase hu1
  have hu1u := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hu1)
  have hu1P := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu1)
  obtain ⟨v1, hv1⟩ := pick (s := (Q.filter (fun y => (c i).Adj u y ∧ (c i).Adj u1 y)).erase v) (by
    have := Finset.pred_card_le_card_erase
      (s := Q.filter (fun y => (c i).Adj u y ∧ (c i).Adj u1 y)) (a := v)
    have := comA u hu u1 hu1P (Ne.symm hu1u); omega)
  have hv1v := Finset.ne_of_mem_erase hv1
  obtain ⟨hv1Q, huv1, hu1v1⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase hv1)
  obtain ⟨v2, hv2⟩ := pick (s := ((Q.filter (fun y => (c i).Adj u1 y ∧ (c i).Adj u2 y)).erase v).erase
    v1) (by
    have h1 := Finset.pred_card_le_card_erase
      (s := (Q.filter (fun y => (c i).Adj u1 y ∧ (c i).Adj u2 y)).erase v) (a := v1)
    have h2 := Finset.pred_card_le_card_erase
      (s := Q.filter (fun y => (c i).Adj u1 y ∧ (c i).Adj u2 y)) (a := v)
    have := comA u1 hu1P u2 hu2P hu1u2; omega)
  have hv2v1 := Finset.ne_of_mem_erase hv2
  have hv2v := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hv2)
  obtain ⟨hv2Q, hu1v2, hu2v2⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase
    (Finset.mem_of_mem_erase hv2))
  have hwP : ∀ x ∈ P, w ≠ x := fun x hx e => hw (Finset.mem_union_left _ (e ▸ hx))
  have hwQ : ∀ x ∈ Q, w ≠ x := fun x hx e => hw (Finset.mem_union_right _ (e ▸ hx))
  have hnd : [w, u, v1, u1, v2, u2, v].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true]
    refine ⟨⟨hwP u hu, hwQ v1 hv1Q, hwP u1 hu1P, hwQ v2 hv2Q, hwP u2 hu2P, hwQ v hv⟩,
      ⟨ne hu hv1Q, Ne.symm hu1u, ne hu hv2Q, Ne.symm hu2u, ne hu hv⟩,
      ⟨(ne hu1P hv1Q).symm, Ne.symm hv2v1, (ne hu2P hv1Q).symm, hv1v⟩,
      ⟨ne hu1P hv2Q, hu1u2, ne hu1P hv⟩, ⟨(ne hu2P hv2Q).symm, hv2v⟩, ne hu2P hv, not_false⟩
  exact c7 hfree hnd hwu huv1 hu1v1.symm hu1v2 hu2v2.symm hvu2.symm hwv.symm
theorem L2 {w w' v v' : Fin 25} (hw : w ∉ P ∪ Q) (hw' : w' ∉ P ∪ Q) (hww : (c i).Adj w w')
    (hv : v ∈ Q) (hv' : v' ∈ Q) (hvv : v ≠ v') (h1 : (c i).Adj w v) (h2 : (c i).Adj w' v') :
    False := by
  have ne : ∀ {x y : Fin 25}, x ∈ P → y ∈ Q → x ≠ y := fun hx hy => ne_PQ P Q hPQ hx hy
  obtain ⟨u1, hu1⟩ := pick (s := P.filter ((c i).Adj v)) (by have := hBA v hv; unfold dS at this; omega)
  obtain ⟨hu1P, hvu1⟩ := Finset.mem_filter.mp hu1
  obtain ⟨u2, hu2⟩ := pick (s := (P.filter ((c i).Adj v')).erase u1) (by
    have := Finset.pred_card_le_card_erase (s := P.filter ((c i).Adj v')) (a := u1)
    have := hBA v' hv'; unfold dS at this; omega)
  have hu2u1 := Finset.ne_of_mem_erase hu2
  obtain ⟨hu2P, hvu2⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase hu2)
  obtain ⟨v1, hv1⟩ := pick (s := ((Q.filter (fun y => (c i).Adj u1 y ∧ (c i).Adj u2 y)).erase v).erase
    v') (by
    have h1 := Finset.pred_card_le_card_erase
      (s := (Q.filter (fun y => (c i).Adj u1 y ∧ (c i).Adj u2 y)).erase v) (a := v')
    have h2 := Finset.pred_card_le_card_erase
      (s := Q.filter (fun y => (c i).Adj u1 y ∧ (c i).Adj u2 y)) (a := v)
    have := comA u1 hu1P u2 hu2P (Ne.symm hu2u1); omega)
  have hv1v' := Finset.ne_of_mem_erase hv1
  have hv1v := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hv1)
  obtain ⟨hv1Q, hu1v1, hu2v1⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase
    (Finset.mem_of_mem_erase hv1))
  have hwP : ∀ x ∈ P ∪ Q, w ≠ x := fun x hx e => hw (e ▸ hx)
  have hw'P : ∀ x ∈ P ∪ Q, w' ≠ x := fun x hx e => hw' (e ▸ hx)
  have m1 := Finset.mem_union_left Q hu1P
  have m2 := Finset.mem_union_left Q hu2P
  have m3 := Finset.mem_union_right P hv
  have m4 := Finset.mem_union_right P hv'
  have m5 := Finset.mem_union_right P hv1Q
  have hnd : [w, v, u1, v1, u2, v', w'].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true]
    refine ⟨⟨hwP v m3, hwP u1 m1, hwP v1 m5, hwP u2 m2, hwP v' m4, (c i).ne_of_adj hww⟩,
      ⟨(ne hu1P hv).symm, Ne.symm hv1v, (ne hu2P hv).symm, hvv, fun e => hw'P v m3 e.symm⟩,
      ⟨ne hu1P hv1Q, Ne.symm hu2u1, ne hu1P hv', fun e => hw'P u1 m1 e.symm⟩,
      ⟨(ne hu2P hv1Q).symm, hv1v', fun e => hw'P v1 m5 e.symm⟩,
      ⟨ne hu2P hv', fun e => hw'P u2 m2 e.symm⟩, fun e => hw'P v' m4 e.symm, not_false⟩
  exact c7 hfree hnd h1 hvu1 hu1v1 hu2v1.symm hvu2.symm h2.symm hww.symm
end Core
section Main
open Classical
theorem fsplit (s : Finset (Fin 25)) (p : Fin 25 → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun a => ¬ p a)).card = s.card :=
  Finset.card_filter_add_card_filter_not p
set_option maxHeartbeats 2000000 in
theorem g4_hi (c : Fin 3 → SimpleGraph (Fin 25))
    (hc : (⊤ : SimpleGraph (Fin 25)).IsEdgeColouring c) (hno : ∀ i, ¬ cycleGraph 7 ⊑ c i)
    (i : Fin 3) (P Q : Finset (Fin 25)) (L : List (Fin 25)) (cfg : CoreCfg c i P Q L)
    (hP6 : P.card = 6) (hb : 10 ≤ Q.card) : False := by
  obtain ⟨hPQ, -, hQ12, iP, iQ, hd5, hcount, h100, hnd, hmem, hfwd⟩ := cfg
  have hfree := hno i
  have ne : ∀ {x y : Fin 25}, x ∈ P → y ∈ Q → x ≠ y := fun hx hy => ne_PQ P Q hPQ hx hy
  have hBA : ∀ v ∈ Q, 5 ≤ dS (c i) P v := by
    intro v hv
    have h := hd5 v (Finset.mem_union_right P hv)
    change 5 ≤ dS (c i) (P ∪ Q) v at h
    rw [dS_union hPQ] at h
    have : dS (c i) Q v = 0 := by
      unfold dS; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact fun w hw => iQ v hv w hw
    omega
  have hcross : ((P ×ˢ Q).filter (fun p => (c i).Adj p.1 p.2)).card = ∑ u ∈ P, dS (c i) Q u := by
    rw [Finset.card_filter, Finset.sum_product]
    exact Finset.sum_congr rfl (fun u _ => by rw [dS_eq_sum])
  have hmiss : ∑ u ∈ P, (Q.card - dS (c i) Q u) + 8 ≤ Q.card := by
    have h1 : ∑ u ∈ P, (Q.card - dS (c i) Q u) + ∑ u ∈ P, dS (c i) Q u = 6 * Q.card := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun u _ =>
        Nat.sub_add_cancel (dS_le_card (G := c i) Q u)), Finset.sum_const, hP6, smul_eq_mul]
    rw [hP6] at hcount
    have : (6 - 5) * (Q.card - 5) = Q.card - 5 := by simp
    omega
  have comA : ∀ u ∈ P, ∀ u' ∈ P, u ≠ u' →
      8 ≤ (Q.filter (fun y => (c i).Adj u y ∧ (c i).Adj u' y)).card := by
    intro u hu u' hu' huu
    have hsub : Q ⊆ Q.filter (fun y => (c i).Adj u y ∧ (c i).Adj u' y) ∪
        (Q.filter (fun y => ¬ (c i).Adj u y) ∪ Q.filter (fun y => ¬ (c i).Adj u' y)) := by
      intro y hy
      simp only [Finset.mem_union, Finset.mem_filter]
      by_cases h1 : (c i).Adj u y <;> by_cases h2 : (c i).Adj u' y <;> simp_all
    have h1 := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    have e1 := fsplit Q ((c i).Adj u)
    have e2 := fsplit Q ((c i).Adj u')
    change dS (c i) Q u + _ = _ at e1
    change dS (c i) Q u' + _ = _ at e2
    have h2 : (Q.card - dS (c i) Q u) + (Q.card - dS (c i) Q u') ≤
        ∑ x ∈ P, (Q.card - dS (c i) Q x) := by
      rw [← Finset.add_sum_erase P _ hu, ← Finset.add_sum_erase (P.erase u) _
        (Finset.mem_erase.mpr ⟨Ne.symm huu, hu'⟩)]
      omega
    omega
  have L1' := fun {w u v : Fin 25} => L1 c i P Q hPQ iP iQ hBA hP6 comA hfree (w := w) (u := u) (v := v)
  have L2' := fun {w w' v v' : Fin 25} =>
    L2 c i P Q hPQ iP iQ hBA hP6 comA hfree (w := w) (w' := w') (v := v) (v' := v')
  have memO : ∀ w, w ∈ L.toFinset ↔ w ∉ P ∪ Q := fun w => by rw [List.mem_toFinset]; exact hmem w
  have hOeq : L.toFinset = Finset.univ \ (P ∪ Q) := by ext w; rw [memO]; simp
  have hOcard : L.toFinset.card + Q.card = 19 := by
    rw [hOeq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_union_of_disjoint hPQ, hP6]
    omega
  have kpos : ∀ w, 1 ≤ dS (c i) Q w → ∃ v ∈ Q, (c i).Adj w v := fun w h => by
    obtain ⟨v, hv⟩ := pick (s := Q.filter ((c i).Adj w)) (by unfold dS at h; omega)
    exact ⟨v, (Finset.mem_filter.mp hv).1, (Finset.mem_filter.mp hv).2⟩
  have kone : ∀ w, dS (c i) Q w = 1 → ∃ v ∈ Q, (c i).Adj w v ∧ ∀ y ∈ Q, (c i).Adj w y → y = v :=
    fun w h => by
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h
    have hv' : v ∈ Q.filter ((c i).Adj w) := by rw [hv]; simp
    refine ⟨v, (Finset.mem_filter.mp hv').1, (Finset.mem_filter.mp hv').2, fun y hy hwy => ?_⟩
    have : y ∈ Q.filter ((c i).Adj w) := Finset.mem_filter.mpr ⟨hy, hwy⟩
    rw [hv] at this; simpa using this
  have h0 : ∀ w ∈ L.toFinset, 1 ≤ dS (c i) Q w → ∀ u ∈ P, ¬ (c i).Adj w u := by
    intro w hw hk u hu hwu
    obtain ⟨v, hv, hwv⟩ := kpos w hk
    exact L1' ((memO w).mp hw) hu hv hwu hwv
  have noQ2 : ∀ w ∈ L.toFinset, ∀ w' ∈ L.toFinset, 2 ≤ dS (c i) Q w → 1 ≤ dS (c i) Q w' →
      ¬ (c i).Adj w w' := by
    intro w hw w' hw' hk hk' h
    obtain ⟨v', hv', hwv'⟩ := kpos w' hk'
    obtain ⟨v, hv⟩ := pick (s := (Q.filter ((c i).Adj w)).erase v') (by
      have := Finset.pred_card_le_card_erase (s := Q.filter ((c i).Adj w)) (a := v')
      unfold dS at hk; omega)
    obtain ⟨hvQ, hwv⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase hv)
    exact L2' ((memO w).mp hw) ((memO w').mp hw') h hvQ hv' (Finset.ne_of_mem_erase hv) hwv hwv'
  have T13B : ∀ X ⊆ L.toFinset, X.card + Q.card = 13 →
      7 ≤ E2 (c i) X + 2 * ∑ x ∈ X, dS (c i) Q x := by
    intro X hX hXc
    by_contra hlt
    have hd : Disjoint Q X := Finset.disjoint_left.mpr (fun v hv hvX =>
      (memO v).mp (hX hvX) (Finset.mem_union_right P hv))
    refine t13c c hc hno i (Q ∪ X) (by rw [Finset.card_union_of_disjoint hd]; omega) ?_
    rw [E2_union_indep Q X hd iQ]; omega
  have T13A : ∀ X ⊆ L.toFinset, X.card = 7 → 7 ≤ E2 (c i) X + 2 * ∑ x ∈ X, dS (c i) P x := by
    intro X hX hXc
    by_contra hlt
    have hd : Disjoint P X := Finset.disjoint_left.mpr (fun v hv hvX =>
      (memO v).mp (hX hvX) (Finset.mem_union_left Q hv))
    refine t13c c hc hno i (P ∪ X) (by rw [Finset.card_union_of_disjoint hd]; omega) ?_
    rw [E2_union_indep P X hd iP]; omega
  have hQ2 : (L.toFinset.filter (fun w => 2 ≤ dS (c i) Q w)).card ≤ 6 := by
    by_contra h6
    refine a12 c hc hno i (P ∪ L.toFinset.filter (fun w => 2 ≤ dS (c i) Q w)) ?_ ?_
    · rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr (fun v hv hvX =>
        (memO v).mp (Finset.mem_filter.mp hvX).1 (Finset.mem_union_left Q hv)))]
      omega
    · intro u hu v hv huv
      rw [Finset.mem_union, Finset.mem_filter] at hu hv
      rcases hu with hu | ⟨hu, hku⟩ <;> rcases hv with hv | ⟨hv, hkv⟩
      · exact iP u hu v hv huv
      · exact h0 v hv (by omega) u hu huv.symm
      · exact h0 u hu (by omega) v hv huv
      · exact noQ2 u hu v hv hku (by omega) huv
  have hsplitR := fsplit L.toFinset (fun w => 2 ≤ dS (c i) Q w)
  rcases Nat.lt_or_ge Q.card 11 with hb10 | hb11
  · have hQ10 : Q.card = 10 := by omega
    obtain ⟨Z, hZ⟩ : ∃ Z, Z = L.toFinset.filter (fun w => dS (c i) Q w = 0) := ⟨_, rfl⟩
    obtain ⟨Q1, hQ1⟩ : ∃ Q1, Q1 = L.toFinset.filter (fun w => dS (c i) Q w = 1) := ⟨_, rfl⟩
    obtain ⟨Q2, hQ2d⟩ : ∃ Q2, Q2 = L.toFinset.filter (fun w => 2 ≤ dS (c i) Q w) := ⟨_, rfl⟩
    rw [← hQ2d] at hQ2 hsplitR
    have mZ : ∀ w, w ∈ Z ↔ w ∈ L.toFinset ∧ dS (c i) Q w = 0 := fun w => by rw [hZ, Finset.mem_filter]
    have m1 : ∀ w, w ∈ Q1 ↔ w ∈ L.toFinset ∧ dS (c i) Q w = 1 := fun w => by
      rw [hQ1, Finset.mem_filter]
    have m2 : ∀ w, w ∈ Q2 ↔ w ∈ L.toFinset ∧ 2 ≤ dS (c i) Q w := fun w => by
      rw [hQ2d, Finset.mem_filter]
    have hR : L.toFinset.filter (fun w => ¬ 2 ≤ dS (c i) Q w) = Z ∪ Q1 := by
      ext w; rw [Finset.mem_filter, Finset.mem_union, mZ, m1]
      by_cases hw : w ∈ L.toFinset
      · simp only [hw, true_and]; omega
      · simp [hw]
    have hZ1 : Disjoint Z Q1 := Finset.disjoint_left.mpr (fun w h1 h2 => by
      have := (mZ w).mp h1; have := (m1 w).mp h2; omega)
    rw [hR, Finset.card_union_of_disjoint hZ1] at hsplitR
    have dO : ∀ x ∈ L.toFinset, ∀ y ∈ P ∪ Q, x ≠ y := fun x hx y hy e => (memO x).mp hx (e ▸ hy)
    have class1 : ∀ q ∈ Q1, ∀ q' ∈ Q1, (c i).Adj q q' → ∀ v ∈ Q, (c i).Adj q v → (c i).Adj q' v := by
      intro q hq q' hq' hqq v hv hqv
      obtain ⟨v', hv', hqv', huniq⟩ := kone q' ((m1 q').mp hq').2
      by_cases e : v = v'
      · exact e ▸ hqv'
      · exact (L2' ((memO q).mp ((m1 q).mp hq).1) ((memO q').mp ((m1 q').mp hq').1) hqq hv hv' e
          hqv hqv').elim
    have indep0 : ∀ X : Finset (Fin 25), (∀ x ∈ X, ∀ y ∈ X, ¬ (c i).Adj x y) → E2 (c i) X = 0 := by
      intro X hX
      unfold E2
      exact Finset.sum_eq_zero (fun x hx => by
        unfold dS; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact fun y hy => hX x hx y hy)
    have hZ2 : Z.card ≤ 2 := by
      by_contra h
      obtain ⟨X, hX, hXc⟩ := Finset.exists_subset_card_eq (s := Z) (n := 3) (by omega)
      have h7 := T13B X (fun x hx => ((mZ x).mp (hX hx)).1) (by omega)
      have hk : ∑ x ∈ X, dS (c i) Q x = 0 := Finset.sum_eq_zero (fun x hx => ((mZ x).mp (hX hx)).2)
      have := E2_le (G := c i) X
      rw [hXc] at this
      omega
    have hQ23 : Q2.card ≤ 3 := by
      by_contra h
      obtain ⟨R, hRQ, hRc⟩ := Finset.exists_subset_card_eq (s := Q1) (n := 7 - Q2.card) (by omega)
      have hd : Disjoint Q2 R := Finset.disjoint_left.mpr (fun w h1 h2 => by
        have := (m2 w).mp h1; have := (m1 w).mp (hRQ h2); omega)
      have hSO : Q2 ∪ R ⊆ L.toFinset := Finset.union_subset (fun w h => ((m2 w).mp h).1)
        (fun w h => ((m1 w).mp (hRQ h)).1)
      have h7 := T13A (Q2 ∪ R) hSO (by rw [Finset.card_union_of_disjoint hd]; omega)
      have hh : ∑ x ∈ Q2 ∪ R, dS (c i) P x = 0 := Finset.sum_eq_zero (fun x hx => by
        have hk : 1 ≤ dS (c i) Q x := by
          rcases Finset.mem_union.mp hx with hx | hx
          · have := (m2 x).mp hx; omega
          · have := (m1 x).mp (hRQ hx); omega
        unfold dS; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        exact fun u hu => h0 x (hSO hx) hk u hu)
      rw [E2_union_indep Q2 R hd (fun u hu u' hu' => noQ2 u ((m2 u).mp hu).1 u' ((m2 u').mp hu').1
        ((m2 u).mp hu).2 (by have := ((m2 u').mp hu').2; omega))] at h7
      have h0R : ∑ x ∈ R, dS (c i) Q2 x = 0 := Finset.sum_eq_zero (fun x hx => by
        unfold dS; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro w hw hxw
        exact noQ2 w ((m2 w).mp hw).1 x ((m1 x).mp (hRQ hx)).1 ((m2 w).mp hw).2
          (by have := ((m1 x).mp (hRQ hx)).2; omega) hxw.symm)
      have hE := E2_le (G := c i) R
      rw [hh, h0R] at h7
      have hR3 : R.card ≤ 3 := by omega
      have : R.card * (R.card - 1) ≤ 6 := by interval_cases h : R.card <;> norm_num
      omega
    rcases Nat.lt_or_ge Z.card 2 with hZlt | hZge
    ·
      have o1 : ∀ x ∈ Q1, x ∈ L.toFinset := fun x hx => ((m1 x).mp hx).1
      have mQ : ∀ {x}, x ∈ Q → x ∈ P ∪ Q := fun hx => Finset.mem_union_right P hx
      have hTL : (P ∪ Q) ∪ L.toFinset = Finset.univ := by
        ext w; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
        by_cases hw : w ∈ P ∪ Q
        · exact Or.inl (Finset.mem_union.mp hw)
        · exact Or.inr ((memO w).mpr hw)
      have hcs := chain_sum (G := c i) (P ∪ Q) L hnd (fun w hw => (hmem w).mp hw)
      rw [hTL] at hcs
      have hU := E2_univ (G := c i)
      have hEPQ := E2_cross (G := c i) P Q hPQ iP iQ
      have hcl : ((P ×ˢ Q).filter (fun p => (c i).Adj p.1 p.2)).card ≤ P.card * Q.card := by
        rw [← Finset.card_product]; exact Finset.card_filter_le _ _
      rw [hP6, hQ10] at hcl
      have hfw5 : ∀ w ∈ L.toFinset, fw (c i) (P ∪ Q) L w ≤ 5 := by
        intro w hw
        have hlt : L.idxOf w < L.length := List.idxOf_lt_length_iff.mpr (List.mem_toFinset.mp hw)
        have := hfwd (L.idxOf w) hlt
        rw [List.getElem_idxOf hlt] at this
        exact this
      have hfwQ1 : ∀ w ∈ Q1, fw (c i) (P ∪ Q) L w ≤ 1 +
          (Q1.filter (fun y => (c i).Adj w y ∧ L.idxOf w < L.idxOf y)).card + dS (c i) Z w := by
        intro w hw
        obtain ⟨hwO, hk1⟩ := (m1 w).mp hw
        obtain ⟨v, hv, hwv, hu⟩ := kone w hk1
        have hsub : ((P ∪ Q) ∪ (L.drop (L.idxOf w + 1)).toFinset).filter ((c i).Adj w) ⊆
            ({v} ∪ Q1.filter (fun y => (c i).Adj w y ∧ L.idxOf w < L.idxOf y)) ∪
              Z.filter ((c i).Adj w) := by
          intro x hx
          obtain ⟨hx1, hwx⟩ := Finset.mem_filter.mp hx
          rcases Finset.mem_union.mp hx1 with hx2 | hx2
          · rcases Finset.mem_union.mp hx2 with hxP | hxQ
            · exact absurd hwx (h0 w hwO (by omega) x hxP)
            · rw [hu x hxQ hwx]; simp
          · obtain ⟨hxL, hidx⟩ := (mem_drop_idx hnd x _).mp (List.mem_toFinset.mp hx2)
            have hxO : x ∈ L.toFinset := List.mem_toFinset.mpr hxL
            rcases Nat.lt_or_ge (dS (c i) Q x) 2 with hkx | hkx
            · rcases Nat.lt_or_ge (dS (c i) Q x) 1 with hkx0 | hkx0
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(mZ x).mpr ⟨hxO, by omega⟩, hwx⟩)
              · exact Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_filter.mpr ⟨(m1 x).mpr ⟨hxO, by omega⟩, hwx, by omega⟩))
            · exact absurd hwx.symm (noQ2 x hxO w hwO hkx (by omega))
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_union_le ({v} ∪ Q1.filter (fun y => (c i).Adj w y ∧
          L.idxOf w < L.idxOf y)) (Z.filter ((c i).Adj w))
        have h3 := Finset.card_union_le ({v} : Finset (Fin 25))
          (Q1.filter (fun y => (c i).Adj w y ∧ L.idxOf w < L.idxOf y))
        rw [Finset.card_singleton] at h3
        unfold fw dS
        omega
      have hpairs := ordered_pairs (G := c i) Q1 (L.idxOf) (fun x hx y _ e =>
        (List.idxOf_inj (List.mem_toFinset.mp (o1 x hx))).mp e)
      have hEG : E2 (c i) Q1 ≤ 5 * (Q1.card - 1) := by
        by_contra hgt
        obtain ⟨m, hm, f, -, hfS, hfinj, hfadj, -⟩ :=
          EG.long_cycle_on (G := c i) Q1 6 (by norm_num) (by omega)
        obtain ⟨v, hv, hf0v, -⟩ := kone (f 0) ((m1 _).mp (hfS 0 (by omega))).2
        have hall : ∀ j, j < 6 → (c i).Adj (f j) v := by
          intro j
          induction j with
          | zero => intro _; exact hf0v
          | succ j ih =>
            intro hj
            exact class1 (f j) (hfS j (by omega)) (f (j + 1)) (hfS (j + 1) (by omega))
              (hfadj j (by omega)) v hv (ih (by omega))
        have hvf : ∀ j < m, v ≠ f j := fun j hj e => dO (f j) (o1 _ (hfS j hj)) v (mQ hv) e.symm
        have hff : ∀ a < 6, ∀ b < 6, a ≠ b → f a ≠ f b := fun a ha b hb hab e =>
          hab (hfinj a (by omega) b (by omega) e)
        have hnd7 : [v, f 0, f 1, f 2, f 3, f 4, f 5].Nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, and_true]
          refine ⟨⟨hvf 0 (by omega), hvf 1 (by omega), hvf 2 (by omega), hvf 3 (by omega),
            hvf 4 (by omega), hvf 5 (by omega)⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
            ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, not_false⟩ <;> exact hff _ (by omega) _ (by omega) (by omega)
        exact c7 hfree hnd7 (hall 0 (by omega)).symm (hfadj 0 (by omega)) (hfadj 1 (by omega))
          (hfadj 2 (by omega)) (hfadj 3 (by omega)) (hfadj 4 (by omega)) (hall 5 (by omega))
      have hZs : ∑ w ∈ Q1, dS (c i) Z w ≤ Q1.card * Z.card := by
        calc _ ≤ ∑ w ∈ Q1, Z.card := Finset.sum_le_sum (fun w _ => dS_le_card _ _)
          _ = _ := by rw [Finset.sum_const, smul_eq_mul]
      have hQ1O : Q1 ⊆ L.toFinset := fun x hx => o1 x hx
      have hsplit := Finset.sum_sdiff hQ1O (f := fw (c i) (P ∪ Q) L)
      have hrest : ∑ w ∈ L.toFinset \ Q1, fw (c i) (P ∪ Q) L w ≤ 5 * (L.toFinset.card - Q1.card) := by
        calc _ ≤ ∑ w ∈ L.toFinset \ Q1, 5 :=
              Finset.sum_le_sum (fun w hw => hfw5 w (Finset.mem_sdiff.mp hw).1)
          _ = _ := by rw [Finset.sum_const, smul_eq_mul, Finset.card_sdiff_of_subset hQ1O, mul_comm]
      have hQ1s : ∑ w ∈ Q1, fw (c i) (P ∪ Q) L w ≤ Q1.card +
          ∑ w ∈ Q1, (Q1.filter (fun y => (c i).Adj w y ∧ L.idxOf w < L.idxOf y)).card +
          ∑ w ∈ Q1, dS (c i) Z w := by
        calc _ ≤ ∑ w ∈ Q1, (1 + (Q1.filter (fun y => (c i).Adj w y ∧ L.idxOf w < L.idxOf y)).card +
              dS (c i) Z w) := Finset.sum_le_sum hfwQ1
          _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib]; simp
      have hQsub : Q1.card ≤ L.toFinset.card := Finset.card_le_card hQ1O
      rcases Nat.lt_or_ge Z.card 1 with hz0 | hz1
      · have : Z.card = 0 := by omega
        rw [this, Nat.mul_zero] at hZs
        omega
      · have hZ1' : Z.card = 1 := by omega
        rw [hZ1', Nat.mul_one] at hZs
        have hq5 : Q1.card = 5 := by omega
        have hE20 : 20 ≤ E2 (c i) Q1 := by omega
        have hZ5 : 5 ≤ ∑ w ∈ Q1, dS (c i) Z w := by omega
        obtain ⟨z, hZeq⟩ := Finset.card_eq_one.mp hZ1'
        have hzZ : z ∈ Z := by rw [hZeq]; simp
        have hzall : ∀ w ∈ Q1, (c i).Adj w z := by
          intro w hw
          by_contra hn
          have h0w : dS (c i) Z w = 0 := by
            unfold dS; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff, hZeq]
            intro y hy; rw [Finset.mem_singleton] at hy; rw [hy]; exact hn
          have := Finset.add_sum_erase Q1 (fun w => dS (c i) Z w) hw
          have hle : ∑ x ∈ Q1.erase w, dS (c i) Z x ≤ (Q1.erase w).card := by
            calc _ ≤ ∑ x ∈ Q1.erase w, 1 := Finset.sum_le_sum (fun x _ => by
                  have := dS_le_card (G := c i) Z x; omega)
              _ = _ := by simp
          rw [Finset.card_erase_of_mem hw] at hle
          omega
        have hcomp : ∀ x ∈ Q1, ∀ y ∈ Q1, x ≠ y → (c i).Adj x y := by
          intro x hx y hy hxy
          by_contra hn
          have := E2_lt_of_nonadj (G := c i) Q1 hx hy hxy hn
          rw [hq5] at this
          omega
        obtain ⟨c1, hc1⟩ := pick (s := Q1) (by omega)
        obtain ⟨c2, hc2⟩ := pick (s := Q1.erase c1) (by rw [Finset.card_erase_of_mem hc1]; omega)
        obtain ⟨c3, c4, c5, h3, h4, h5, h34, h35, h45⟩ := Finset.two_lt_card_iff.mp
          (show 2 < ((Q1.erase c1).erase c2).card by
            rw [Finset.card_erase_of_mem hc2, Finset.card_erase_of_mem hc1]; omega)
        have q2 := Finset.mem_of_mem_erase hc2
        have n21 := Finset.ne_of_mem_erase hc2
        have q3' := Finset.mem_of_mem_erase h3
        have q4' := Finset.mem_of_mem_erase h4
        have q5' := Finset.mem_of_mem_erase h5
        have n32 := Finset.ne_of_mem_erase h3
        have n42 := Finset.ne_of_mem_erase h4
        have n52 := Finset.ne_of_mem_erase h5
        have q3 := Finset.mem_of_mem_erase q3'
        have q4 := Finset.mem_of_mem_erase q4'
        have q5 := Finset.mem_of_mem_erase q5'
        have n31 := Finset.ne_of_mem_erase q3'
        have n41 := Finset.ne_of_mem_erase q4'
        have n51 := Finset.ne_of_mem_erase q5'
        obtain ⟨v, hv, h5v, -⟩ := kone c5 ((m1 c5).mp q5).2
        have h4v := class1 c5 q5 c4 q4 (hcomp c5 q5 c4 q4 (Ne.symm h45)) v hv h5v
        have nzq : ∀ y ∈ Q1, z ≠ y := fun y hy e => Finset.disjoint_left.mp hZ1 hzZ (e ▸ hy)
        have nvq : ∀ y ∈ Q1, y ≠ v := fun y hy => dO y (o1 y hy) v (mQ hv)
        have hzv : z ≠ v := dO z ((mZ z).mp hzZ).1 v (mQ hv)
        have hnd7 : [z, c1, c2, c3, c4, v, c5].Nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, and_true]
          exact ⟨⟨nzq c1 hc1, nzq c2 q2, nzq c3 q3, nzq c4 q4, hzv, nzq c5 q5⟩,
            ⟨Ne.symm n21, Ne.symm n31, Ne.symm n41, nvq c1 hc1, Ne.symm n51⟩,
            ⟨Ne.symm n32, Ne.symm n42, nvq c2 q2, Ne.symm n52⟩, ⟨h34, nvq c3 q3, h35⟩,
            ⟨nvq c4 q4, h45⟩, fun e => nvq c5 q5 e.symm, not_false⟩
        exact c7 hfree hnd7 (hzall c1 hc1).symm (hcomp c1 hc1 c2 q2 (Ne.symm n21))
          (hcomp c2 q2 c3 q3 (Ne.symm n32)) (hcomp c3 q3 c4 q4 h34) h4v h5v.symm (hzall c5 q5)
    ·
      have hZ2' : Z.card = 2 := by omega
      obtain ⟨z, z', hzz, hZeq⟩ := Finset.card_eq_two.mp hZ2'
      have hzZ : z ∈ Z := by rw [hZeq]; simp
      have hz'Z : z' ∈ Z := by rw [hZeq]; simp
      have nZ1 : ∀ x ∈ Z, ∀ y ∈ Q1, x ≠ y := fun x hx y hy e => Finset.disjoint_left.mp hZ1 hx (e ▸ hy)
      have oZ : ∀ x ∈ Z, x ∈ L.toFinset := fun x hx => ((mZ x).mp hx).1
      have o1 : ∀ x ∈ Q1, x ∈ L.toFinset := fun x hx => ((m1 x).mp hx).1
      have mP : ∀ {x}, x ∈ P → x ∈ P ∪ Q := fun hx => Finset.mem_union_left Q hx
      have mQ : ∀ {x}, x ∈ Q → x ∈ P ∪ Q := fun hx => Finset.mem_union_right P hx
      have tri : ∀ q ∈ Q1, (c i).Adj z q ∧ (c i).Adj z' q ∧ (c i).Adj z z' := by
        intro q hq
        have hqz := (nZ1 z hzZ q hq)
        have hqz' := (nZ1 z' hz'Z q hq)
        have hXO : ({z, z', q} : Finset (Fin 25)) ⊆ L.toFinset := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact oZ _ hzZ
          · exact oZ _ hz'Z
          · exact o1 _ hq
        have hXc : ({z, z', q} : Finset (Fin 25)).card = 3 :=
          Finset.card_eq_three.mpr ⟨z, z', q, hzz, hqz, hqz', rfl⟩
        have hk : ∑ x ∈ ({z, z', q} : Finset (Fin 25)), dS (c i) Q x = 1 := by
          rw [Finset.sum_insert (by simp [hzz, hqz]), Finset.sum_pair hqz', ((mZ z).mp hzZ).2,
            ((mZ z').mp hz'Z).2, ((m1 q).mp hq).2]
          rfl
        have h7 := T13B _ hXO (by omega)
        refine ⟨?_, ?_, ?_⟩ <;> by_contra hn
        · have := E2_lt_of_nonadj (G := c i) {z, z', q} (by simp) (by simp) hqz hn
          rw [hXc] at this
          omega
        · have := E2_lt_of_nonadj (G := c i) {z, z', q} (by simp) (by simp) hqz' hn
          rw [hXc] at this
          omega
        · have := E2_lt_of_nonadj (G := c i) {z, z', q} (by simp) (by simp) hzz hn
          rw [hXc] at this
          omega
      have comB : ∀ v1 ∈ Q, ∀ v2 ∈ Q, ∃ u ∈ P, (c i).Adj v1 u ∧ (c i).Adj v2 u := by
        intro v1 hv1 v2 hv2
        have h := Finset.card_union_add_card_inter (P.filter ((c i).Adj v1)) (P.filter ((c i).Adj v2))
        have hu : (P.filter ((c i).Adj v1) ∪ P.filter ((c i).Adj v2)).card ≤ 6 :=
          hP6 ▸ Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
            (Finset.filter_subset _ _))
        have a1 := hBA v1 hv1
        have a2 := hBA v2 hv2
        unfold dS at a1 a2
        obtain ⟨u, hu⟩ := pick (s := P.filter ((c i).Adj v1) ∩ P.filter ((c i).Adj v2)) (by omega)
        rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter] at hu
        exact ⟨u, hu.1.1, hu.1.2, hu.2.2⟩
      have cls : ∀ q1 ∈ Q1, ∀ q2 ∈ Q1, ∀ v1 ∈ Q, ∀ v2 ∈ Q, (c i).Adj q1 v1 → (c i).Adj q2 v2 →
          v1 = v2 := by
        intro q1 hq1 q2 hq2 v1 hv1 v2 hv2 h1 h2
        by_contra hne
        by_cases hq : q1 = q2
        · subst hq
          obtain ⟨v, -, -, hu⟩ := kone q1 ((m1 q1).mp hq1).2
          exact hne ((hu v1 hv1 h1).trans (hu v2 hv2 h2).symm)
        · obtain ⟨u, huP, hu1, hu2⟩ := comB v1 hv1 v2 hv2
          have hnd : [z, q1, v1, u, v2, q2, z'].Nodup := by
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
              List.nodup_nil, and_true]
            refine ⟨⟨nZ1 z hzZ q1 hq1, dO z (oZ z hzZ) v1 (mQ hv1), dO z (oZ z hzZ) u (mP huP),
              dO z (oZ z hzZ) v2 (mQ hv2), nZ1 z hzZ q2 hq2, hzz⟩,
              ⟨dO q1 (o1 q1 hq1) v1 (mQ hv1), dO q1 (o1 q1 hq1) u (mP huP),
                dO q1 (o1 q1 hq1) v2 (mQ hv2), hq, fun e => nZ1 z' hz'Z q1 hq1 e.symm⟩,
              ⟨(ne huP hv1).symm, hne, fun e => dO q2 (o1 q2 hq2) v1 (mQ hv1) e.symm,
                fun e => dO z' (oZ z' hz'Z) v1 (mQ hv1) e.symm⟩,
              ⟨ne huP hv2, fun e => dO q2 (o1 q2 hq2) u (mP huP) e.symm,
                fun e => dO z' (oZ z' hz'Z) u (mP huP) e.symm⟩,
              ⟨fun e => dO q2 (o1 q2 hq2) v2 (mQ hv2) e.symm,
                fun e => dO z' (oZ z' hz'Z) v2 (mQ hv2) e.symm⟩,
              fun e => nZ1 z' hz'Z q2 hq2 e.symm, not_false⟩
          exact c7 hfree hnd (tri q1 hq1).1 h1 hu1 hu2.symm h2.symm (tri q2 hq2).2.1.symm
            (tri q1 hq1).2.2.symm
      have C7c : ∀ a ∈ Q1, ∀ b ∈ Q1, ∀ c' ∈ Q1, ∀ d ∈ Q1, a ≠ b → a ≠ c' → a ≠ d → b ≠ c' →
          b ≠ d → c' ≠ d → (c i).Adj a b → False := by
        intro a ha b hb c' hc' d hd hab hac had hbc hbd hcd e
        obtain ⟨v, hv, hbv⟩ := kpos b (by have := ((m1 b).mp hb).2; omega)
        obtain ⟨v', hv', hcv'⟩ := kpos c' (by have := ((m1 c').mp hc').2; omega)
        have hcv : (c i).Adj c' v := cls c' hc' b hb v' hv' v hv hcv' hbv ▸ hcv'
        have hnd : [z, a, b, v, c', z', d].Nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, and_true]
          refine ⟨⟨nZ1 z hzZ a ha, nZ1 z hzZ b hb, dO z (oZ z hzZ) v (mQ hv), nZ1 z hzZ c' hc', hzz,
              nZ1 z hzZ d hd⟩,
            ⟨hab, dO a (o1 a ha) v (mQ hv), hac, fun e => nZ1 z' hz'Z a ha e.symm, had⟩,
            ⟨dO b (o1 b hb) v (mQ hv), hbc, fun e => nZ1 z' hz'Z b hb e.symm, hbd⟩,
            ⟨fun e => dO c' (o1 c' hc') v (mQ hv) e.symm, fun e => dO z' (oZ z' hz'Z) v (mQ hv) e.symm,
              fun e => dO d (o1 d hd) v (mQ hv) e.symm⟩,
            ⟨fun e => nZ1 z' hz'Z c' hc' e.symm, hcd⟩, nZ1 z' hz'Z d hd, not_false⟩
        exact c7 hfree hnd (tri a ha).1 e hbv hcv.symm (tri c' hc').2.1.symm.symm.symm
          (tri d hd).2.1 (tri d hd).1.symm
      obtain ⟨a1, ha1⟩ := pick (s := Q1) (by omega)
      obtain ⟨a2, a3, a4, h2, h3, h4, h23, h24, h34⟩ := Finset.two_lt_card_iff.mp
        (show 2 < (Q1.erase a1).card by rw [Finset.card_erase_of_mem ha1]; omega)
      have q2 := Finset.mem_of_mem_erase h2
      have q3 := Finset.mem_of_mem_erase h3
      have q4 := Finset.mem_of_mem_erase h4
      have n2 := Finset.ne_of_mem_erase h2
      have n3 := Finset.ne_of_mem_erase h3
      have n4 := Finset.ne_of_mem_erase h4
      by_cases e23 : (c i).Adj a2 a3
      · exact C7c a2 q2 a3 q3 a4 q4 a1 ha1 h23 h24 n2 h34 n3 n4 e23
      by_cases e24 : (c i).Adj a2 a4
      · exact C7c a2 q2 a4 q4 a3 q3 a1 ha1 h24 h23 n2 (Ne.symm h34) n4 n3 e24
      by_cases e34 : (c i).Adj a3 a4
      · exact C7c a3 q3 a4 q4 a2 q2 a1 ha1 h34 (Ne.symm h23) n3 (Ne.symm h24) n4 n2 e34
      have hXO : ({a2, a3, a4} : Finset (Fin 25)) ⊆ L.toFinset := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> exact o1 _ (by assumption)
      have hXc : ({a2, a3, a4} : Finset (Fin 25)).card = 3 :=
        Finset.card_eq_three.mpr ⟨a2, a3, a4, h23, h24, h34, rfl⟩
      have hk : ∑ x ∈ ({a2, a3, a4} : Finset (Fin 25)), dS (c i) Q x = 3 := by
        rw [Finset.sum_insert (by simp [h23, h24]), Finset.sum_pair h34, ((m1 a2).mp q2).2,
          ((m1 a3).mp q3).2, ((m1 a4).mp q4).2]
        rfl
      have h7 := T13B _ hXO (by omega)
      have h0' := indep0 {a2, a3, a4} (by
        intro x hx y hy hxy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> first | exact (c i).loopless.irrefl _ hxy | exact e23 hxy | exact e24 hxy | exact e34 hxy | exact e23 hxy.symm | exact e24 hxy.symm | exact e34 hxy.symm)
      omega
  ·
    obtain ⟨X, hX, hXc⟩ := Finset.exists_subset_card_eq (s := L.toFinset.filter
      (fun w => ¬ 2 ≤ dS (c i) Q w)) (n := 13 - Q.card) (by omega)
    have h7 := T13B X (hX.trans (Finset.filter_subset _ _)) (by omega)
    have hE := E2_le (G := c i) X
    have hk : ∑ x ∈ X, dS (c i) Q x ≤ X.card := by
      calc _ ≤ ∑ x ∈ X, 1 := Finset.sum_le_sum (fun x hx => by
            have := (Finset.mem_filter.mp (hX hx)).2; omega)
        _ = X.card := by simp
    have hX2 : X.card ≤ 2 := by omega
    have : X.card * (X.card - 1) ≤ 2 := by interval_cases h : X.card <;> norm_num
    omega
def G4LowStmt : Prop :=
  ∀ c : Fin 3 → SimpleGraph (Fin 25), (⊤ : SimpleGraph (Fin 25)).IsEdgeColouring c →
    (∀ i, ¬ cycleGraph 7 ⊑ c i) → ∀ i P Q L, CoreCfg c i P Q L → P.card = 6 → Q.card ≤ 9 → False
theorem g4_of_low (h : G4LowStmt) : G4Stmt := by
  intro c hc hno i P Q L cfg hP6
  rcases Nat.lt_or_ge Q.card 10 with hb | hb
  · exact h c hc hno i P Q L cfg hP6 (by omega)
  · exact g4_hi c hc hno i P Q L cfg hP6 hb
end Main
end G4
end Erdos556N7
end
section
namespace Erdos556N7
namespace G4b
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
structure Rob (G : SimpleGraph V) (X Y : Finset V) : Prop where
  disj : Disjoint X Y
  iX : ∀ u ∈ X, ∀ u' ∈ X, ¬ G.Adj u u'
  iY : ∀ v ∈ Y, ∀ v' ∈ Y, ¬ G.Adj v v'
  m5 : ∀ w, w ∉ X ∪ Y → ∀ s ∈ X, ∀ t ∈ Y, G.Adj w s → G.Adj w t → False
  m4X : ∀ w w', w ∉ X ∪ Y → w' ∉ X ∪ Y → G.Adj w w' → ∀ s ∈ X, ∀ s' ∈ X, s ≠ s' →
    G.Adj w s → G.Adj w' s' → False
  m4Y : ∀ w w', w ∉ X ∪ Y → w' ∉ X ∪ Y → G.Adj w w' → ∀ s ∈ Y, ∀ s' ∈ Y, s ≠ s' →
    G.Adj w s → G.Adj w' s' → False
  m3 : ∀ w x w', w ∉ X ∪ Y → x ∉ X ∪ Y → w' ∉ X ∪ Y → w ≠ x → x ≠ w' → w ≠ w' →
    G.Adj w x → G.Adj x w' → ∀ s ∈ X, ∀ t ∈ Y, G.Adj w s → G.Adj w' t → False
theorem Rob.swap {X Y : Finset V} (R : Rob G X Y) : Rob G Y X where
  disj := R.disj.symm
  iX := R.iY
  iY := R.iX
  m5 := fun w hw s hs t ht h1 h2 => R.m5 w (by rwa [Finset.union_comm]) t ht s hs h2 h1
  m4X := fun w w' hw hw' ha => R.m4Y w w' (by rwa [Finset.union_comm]) (by rwa [Finset.union_comm]) ha
  m4Y := fun w w' hw hw' ha => R.m4X w w' (by rwa [Finset.union_comm]) (by rwa [Finset.union_comm]) ha
  m3 := fun w x w' hw hx hw' h1 h2 h3 a1 a2 s hs t ht b1 b2 =>
    R.m3 w' x w (by rwa [Finset.union_comm]) (by rwa [Finset.union_comm])
      (by rwa [Finset.union_comm]) (Ne.symm h2) (Ne.symm h1) (Ne.symm h3) a2.symm a1.symm t ht s hs b2 b1
section Tools
theorem E2_zero_of_indep {S : Finset V} (h : ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) : E2 G S = 0 := by
  unfold E2
  refine Finset.sum_eq_zero (fun v hv => ?_)
  unfold dS
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun w hw => h v hv w hw
theorem dS_insert_self {S : Finset V} (w : V) : dS G (insert w S) w = dS G S w := by
  unfold dS
  rw [Finset.filter_insert, if_neg (SimpleGraph.irrefl G)]
theorem E2_insert {S : Finset V} {w : V} (hw : w ∉ S) :
    E2 G (insert w S) = E2 G S + 2 * dS G S w := by
  rw [E2_erase (Finset.mem_insert_self w S), Finset.erase_insert hw, dS_insert_self]
theorem dS_insert_other {S : Finset V} {v w : V} :
    dS G (insert w S) v ≤ dS G S v + 1 := by
  unfold dS
  rw [Finset.filter_insert]
  split_ifs
  · exact Finset.card_insert_le _ _
  · exact Nat.le_succ _
theorem dS_insert_ne {S : Finset V} {v w : V} (hw : w ∉ S) :
    dS G (insert w S) v = dS G S v + (if G.Adj v w then 1 else 0) := by
  unfold dS
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (fun hm => hw (Finset.mem_filter.mp hm).1)]
  · rfl
theorem dS_pair {a c d : V} (hcd : c ≠ d) :
    dS G {c, d} a = (if G.Adj a c then 1 else 0) + (if G.Adj a d then 1 else 0) := by
  rw [show ({c, d} : Finset V) = insert c {d} from rfl, dS_insert_ne (by simpa using hcd)]
  have : dS G {d} a = if G.Adj a d then 1 else 0 := by
    unfold dS; rw [Finset.filter_singleton]; split_ifs <;> simp
  rw [this, add_comm]
theorem E2_union_sep {A B : Finset V} (hd : Disjoint A B) (hs : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) :
    E2 G (A ∪ B) = E2 G A + E2 G B := by
  have hA : ∀ v ∈ A, dS G (A ∪ B) v = dS G A v := fun v hv => by
    rw [dS_union hd]
    have : dS G B v = 0 := by
      unfold dS; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact fun b hb => hs v hv b hb
    omega
  have hB : ∀ v ∈ B, dS G (A ∪ B) v = dS G B v := fun v hv => by
    rw [dS_union hd]
    have : dS G A v = 0 := by
      unfold dS; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun a ha h => hs a ha v hv h.symm
    omega
  unfold E2
  rw [Finset.sum_union hd, Finset.sum_congr rfl hA, Finset.sum_congr rfl hB]
theorem opairs (Q : Finset V) (pos : V → ℕ) (hpos : ∀ x ∈ Q, ∀ y ∈ Q, pos x = pos y → x = y) :
    2 * ∑ w ∈ Q, (Q.filter (fun y => G.Adj w y ∧ pos w < pos y)).card = E2 G Q := by
  have h1 : ∀ w ∈ Q, dS G Q w = (Q.filter (fun y => G.Adj w y ∧ pos w < pos y)).card +
      (Q.filter (fun y => G.Adj w y ∧ pos y < pos w)).card := by
    intro w hw
    unfold dS
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext y
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hy, ha⟩
        have hne : pos w ≠ pos y := fun e => G.ne_of_adj ha (hpos w hw y hy e)
        rcases Nat.lt_or_gt_of_ne hne with h | h
        · exact Or.inl ⟨hy, ha, h⟩
        · exact Or.inr ⟨hy, ha, h⟩
      · rintro (⟨hy, ha, _⟩ | ⟨hy, ha, _⟩) <;> exact ⟨hy, ha⟩
    · rw [Finset.disjoint_filter]
      intro y _ h1 h2; omega
  have h2 : ∑ w ∈ Q, (Q.filter (fun y => G.Adj w y ∧ pos y < pos w)).card =
      ∑ w ∈ Q, (Q.filter (fun y => G.Adj w y ∧ pos w < pos y)).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun w _ => Finset.sum_congr rfl (fun y _ => ?_))
    by_cases h : G.Adj y w
    · simp [h, h.symm]
    · have h' : ¬ G.Adj w y := fun e => h e.symm
      simp [h, h']
  unfold E2
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, h2]
  ring
theorem posit (pos : V → ℕ) (f : V → ℕ) (a m : ℕ) : ∀ R : Finset V,
    (∀ x ∈ R, ∀ y ∈ R, pos x = pos y → x = y) →
    (∀ w ∈ R, f w ≤ a + (R.filter (fun y => G.Adj w y ∧ pos w < pos y)).card) →
    m ≤ R.card → 2 * ((5 - a) * m) ≤ 2 * ∑ w ∈ R, (5 - f w) + m * (m - 1) := by
  intro R
  induction h : R.card generalizing R with
  | zero =>
    intro _ _ hm
    have : m = 0 := by omega
    subst this; simp
  | succ n ih =>
    intro hinj hf hm
    by_cases hmn : m = n + 1
    · subst hmn
      have hE := opairs (G := G) R pos hinj
      have hle := E2_le (G := G) R
      rw [h] at hle
      have hs : ∑ w ∈ R, f w ≤ a * (n + 1) +
          ∑ w ∈ R, (R.filter (fun y => G.Adj w y ∧ pos w < pos y)).card := by
        calc ∑ w ∈ R, f w ≤ ∑ w ∈ R, (a + (R.filter (fun y => G.Adj w y ∧ pos w < pos y)).card) :=
              Finset.sum_le_sum hf
          _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, h, mul_comm]
      have h5 : 5 * (n + 1) ≤ ∑ w ∈ R, (5 - f w) + ∑ w ∈ R, f w := by
        rw [← Finset.sum_add_distrib]
        calc 5 * (n + 1) = ∑ w ∈ R, 5 := by rw [Finset.sum_const, smul_eq_mul, h, mul_comm]
          _ ≤ _ := Finset.sum_le_sum (fun w _ => by omega)
      by_cases ha : 5 ≤ a
      · have : 5 - a = 0 := by omega
        rw [this]; simp
      · have h6 : (5 - a) * (n + 1) + a * (n + 1) = 5 * (n + 1) := by
          rw [← add_mul]; congr 1; omega
        nlinarith
    · have hR : R.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨u, hu, hmin⟩ := Finset.exists_min_image R pos hR
      have hc : (R.erase u).card = n := by rw [Finset.card_erase_of_mem hu]; omega
      have key : ∀ w ∈ R.erase u, (R.erase u).filter (fun y => G.Adj w y ∧ pos w < pos y) =
          R.filter (fun y => G.Adj w y ∧ pos w < pos y) := by
        intro w hw
        ext y
        simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, hy⟩, h2⟩; exact ⟨hy, h2⟩
        · rintro ⟨hy, ha, hlt⟩
          refine ⟨⟨fun e => ?_, hy⟩, ha, hlt⟩
          subst e
          have := hmin w (Finset.mem_of_mem_erase hw); omega
      have ih' := ih (R.erase u) hc
        (fun x hx y hy => hinj x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
        (fun w hw => by rw [key w hw]; exact hf w (Finset.mem_of_mem_erase hw)) (by omega)
      have : ∑ w ∈ R.erase u, (5 - f w) ≤ ∑ w ∈ R, (5 - f w) :=
        Finset.sum_le_sum_of_subset (Finset.erase_subset u R)
      omega
end Tools
section Y11
variable {X Y : Finset V} (R : Rob G X Y)
  (hT : ∀ S : Finset V, S.card = 13 → E2 G S ≤ 6 → False)
include R hT
theorem no_indep13 {S : Finset V} (h : ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) (hc : 13 ≤ S.card) : False := by
  obtain ⟨T, hTS, hT13⟩ := Finset.exists_subset_card_eq hc
  exact hT T hT13 (by rw [E2_zero_of_indep (fun u hu v hv => h u (hTS hu) v (hTS hv))]; omega)
theorem twoN {w : V} (hw : 2 ≤ dS G Y w) (t : V) : ∃ t' ∈ Y, t' ≠ t ∧ G.Adj w t' := by
  have h1 := Finset.pred_card_le_card_erase (s := Y.filter (G.Adj w)) (a := t)
  unfold dS at hw
  obtain ⟨t', ht'⟩ := Finset.card_pos.mp (show 0 < ((Y.filter (G.Adj w)).erase t).card by omega)
  obtain ⟨hne, hm⟩ := Finset.mem_erase.mp ht'
  exact ⟨t', (Finset.mem_filter.mp hm).1, hne, (Finset.mem_filter.mp hm).2⟩
theorem indep_X_W2 : ∀ u ∈ X ∪ (Finset.univ \ (X ∪ Y)).filter (fun w => 2 ≤ dS G Y w),
    ∀ v ∈ X ∪ (Finset.univ \ (X ∪ Y)).filter (fun w => 2 ≤ dS G Y w), ¬ G.Adj u v := by
  have key : ∀ w ∈ (Finset.univ \ (X ∪ Y)).filter (fun w => 2 ≤ dS G Y w),
      w ∉ X ∪ Y ∧ 2 ≤ dS G Y w := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and] at hw
    exact hw
  intro u hu v hv huv
  rcases Finset.mem_union.mp hu with hu | hu <;> rcases Finset.mem_union.mp hv with hv | hv
  · exact R.iX u hu v hv huv
  · obtain ⟨hvo, hv2⟩ := key v hv
    obtain ⟨t, ht, -, hvt⟩ := twoN R hT hv2 v
    exact R.m5 v hvo u hu t ht huv.symm hvt
  · obtain ⟨huo, hu2⟩ := key u hu
    obtain ⟨t, ht, -, hut⟩ := twoN R hT hu2 u
    exact R.m5 u huo v hv t ht huv hut
  · obtain ⟨huo, hu2⟩ := key u hu
    obtain ⟨hvo, hv2⟩ := key v hv
    obtain ⟨t, ht, -, hut⟩ := twoN R hT hu2 u
    obtain ⟨t', ht', hne, hvt'⟩ := twoN R hT hv2 t
    exact R.m4Y u v huo hvo huv t ht t' ht' (Ne.symm hne) hut hvt'
theorem pair_bound (hy : Y.card = 11) {w w' : V} (hw : w ∉ X ∪ Y) (hw' : w' ∉ X ∪ Y) (hne : w ≠ w')
    (h1 : dS G Y w ≤ 1) (h2 : dS G Y w' ≤ 1) : False := by
  have hwY : w ∉ Y := fun h => hw (Finset.mem_union_right _ h)
  have hw'Y : w' ∉ Y := fun h => hw' (Finset.mem_union_right _ h)
  have hwi : w ∉ insert w' Y := by
    rw [Finset.mem_insert]; rintro (h | h); exact hne h; exact hwY h
  refine hT (insert w (insert w' Y)) ?_ ?_
  · rw [Finset.card_insert_of_notMem hwi, Finset.card_insert_of_notMem hw'Y, hy]
  · rw [E2_insert hwi, E2_insert hw'Y, E2_zero_of_indep R.iY]
    have := dS_insert_other (G := G) (S := Y) (v := w) (w := w')
    omega
theorem y_ge11 (hcard : Fintype.card V = 25) (hy : 11 ≤ Y.card) : False := by
  set W := Finset.univ \ (X ∪ Y) with hW
  set W2 := W.filter (fun w => 2 ≤ dS G Y w) with hW2
  have hXY : (X ∪ Y).card = X.card + Y.card := Finset.card_union_of_disjoint R.disj
  have hWc : W.card = 25 - X.card - Y.card := by
    rw [hW, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard, hXY]; omega
  have hle : 25 ≥ X.card + Y.card := by
    have := Finset.card_le_univ (X ∪ Y); rw [hcard, hXY] at this; exact this
  have hsmall : (W.filter (fun w => ¬ 2 ≤ dS G Y w)).card ≤ 1 := by
    by_contra hc
    push Not at hc
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hc
    simp only [Finset.mem_filter, hW, Finset.mem_sdiff, Finset.mem_univ, true_and] at ha hb
    by_cases h11 : Y.card = 11
    · exact pair_bound R hT h11 ha.1 hb.1 hab (by omega) (by omega)
    · have hY12 : 12 ≤ Y.card := by omega
      have haY : a ∉ Y := fun h => ha.1 (Finset.mem_union_right _ h)
      obtain ⟨T, hTY, hTc⟩ := Finset.exists_subset_card_eq hY12
      have haT : a ∉ T := fun h => haY (hTY h)
      refine hT (insert a T) (by rw [Finset.card_insert_of_notMem haT, hTc]) ?_
      rw [E2_insert haT, E2_zero_of_indep (fun u hu v hv => R.iY u (hTY hu) v (hTY hv))]
      have := dS_mono (G := G) hTY a
      omega
  have hsplit := Finset.card_filter_add_card_filter_not (s := W) (fun w => 2 ≤ dS G Y w)
  have hdisj : Disjoint X W2 := by
    rw [Finset.disjoint_left]
    intro u hu hu2
    simp only [hW2, hW, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and] at hu2
    exact hu2.1 (Finset.mem_union_left _ hu)
  refine no_indep13 R hT (indep_X_W2 R hT) ?_
  rw [Finset.card_union_of_disjoint hdisj]
  have hY13 : Y.card ≤ 12 := by
    by_contra h
    exact no_indep13 R hT R.iY (by omega)
  have : W2.card = W.card - (W.filter (fun w => ¬ 2 ≤ dS G Y w)).card := by rw [hW2]; omega
  by_cases h11 : Y.card = 11
  · omega
  · have h0 : (W.filter (fun w => ¬ 2 ≤ dS G Y w)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro a ha hlt
      simp only [hW, Finset.mem_sdiff, Finset.mem_univ, true_and] at ha
      have haY : a ∉ Y := fun h => ha (Finset.mem_union_right _ h)
      refine hT (insert a Y) (by rw [Finset.card_insert_of_notMem haY]; omega) ?_
      rw [E2_insert haY, E2_zero_of_indep R.iY]
      omega
    omega
theorem trip (hy : Y.card = 10) {a b c : V} (ha : a ∉ X ∪ Y) (hb : b ∉ X ∪ Y) (hc : c ∉ X ∪ Y)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : dS G Y a + dS G Y b + dS G Y c + (if G.Adj a b then 1 else 0) +
      (if G.Adj a c then 1 else 0) + (if G.Adj b c then 1 else 0) ≤ 3) : False := by
  have haY : a ∉ Y := fun h => ha (Finset.mem_union_right _ h)
  have hbY : b ∉ Y := fun h => hb (Finset.mem_union_right _ h)
  have hcY : c ∉ Y := fun h => hc (Finset.mem_union_right _ h)
  have hb' : b ∉ insert c Y := by rw [Finset.mem_insert]; rintro (e | e); exact hbc e; exact hbY e
  have ha' : a ∉ insert b (insert c Y) := by
    rw [Finset.mem_insert, Finset.mem_insert]
    rintro (e | e | e); exact hab e; exact hac e; exact haY e
  refine hT (insert a (insert b (insert c Y))) ?_ ?_
  · rw [Finset.card_insert_of_notMem ha', Finset.card_insert_of_notMem hb',
      Finset.card_insert_of_notMem hcY, hy]
  · rw [E2_insert ha', E2_insert hb', E2_insert hcY, E2_zero_of_indep R.iY,
      dS_insert_ne hb', dS_insert_ne hcY, dS_insert_ne hcY]
    omega
end Y11
section Y10
variable {X Y : Finset V} (R : Rob G X Y)
  (hT : ∀ S : Finset V, S.card = 13 → E2 G S ≤ 6 → False)
  (hfree : ¬ cycleGraph 7 ⊑ G) (hcard : Fintype.card V = 25)
  (pos : V → ℕ) (hinj : ∀ x, x ∉ X ∪ Y → ∀ y, y ∉ X ∪ Y → pos x = pos y → x = y)
  (fw : V → ℕ)
  (hfw : ∀ w, w ∉ X ∪ Y → fw w ≤ dS G (X ∪ Y) w +
    ((Finset.univ \ (X ∪ Y)).filter (fun y => G.Adj w y ∧ pos w < pos y)).card)
  (hD : ∑ w ∈ Finset.univ \ (X ∪ Y), (5 - fw w) ≤ 5)
theorem att1 {w : V} (h : dS G Y w = 1) : ∃ t ∈ Y, G.Adj w t ∧ ∀ t' ∈ Y, G.Adj w t' → t' = t := by
  unfold dS at h
  obtain ⟨t, ht⟩ := Finset.card_eq_one.mp h
  have htm : t ∈ Y.filter (G.Adj w) := by rw [ht]; exact Finset.mem_singleton_self t
  refine ⟨t, (Finset.mem_filter.mp htm).1, (Finset.mem_filter.mp htm).2, fun t' ht' ha => ?_⟩
  have : t' ∈ Y.filter (G.Adj w) := Finset.mem_filter.mpr ⟨ht', ha⟩
  rw [ht] at this; exact Finset.mem_singleton.mp this
include R in
theorem noX {w : V} (hw : w ∉ X ∪ Y) (h : 1 ≤ dS G Y w) : dS G X w = 0 := by
  unfold dS at h ⊢
  obtain ⟨t, ht⟩ := Finset.card_pos.mp (show 0 < (Y.filter (G.Adj w)).card by omega)
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro s hs hws
  exact R.m5 w hw s hs t (Finset.mem_filter.mp ht).1 hws (Finset.mem_filter.mp ht).2
set_option maxHeartbeats 4000000 in
include R hT hfree hcard hinj hfw hD in
theorem y_eq10 (hy : Y.card = 10) : False := by
  set W := Finset.univ \ (X ∪ Y) with hW
  have memW : ∀ w, w ∈ W ↔ w ∉ X ∪ Y := fun w => by simp [hW]
  set Z := W.filter (fun w => dS G Y w = 0) with hZ
  set R1 := W.filter (fun w => dS G Y w = 1) with hR1
  set R2 := W.filter (fun w => 2 ≤ dS G Y w) with hR2
  have mZ : ∀ w, w ∈ Z ↔ w ∉ X ∪ Y ∧ dS G Y w = 0 := fun w => by simp [hZ, memW]
  have m1 : ∀ w, w ∈ R1 ↔ w ∉ X ∪ Y ∧ dS G Y w = 1 := fun w => by simp [hR1, memW]
  have m2 : ∀ w, w ∈ R2 ↔ w ∉ X ∪ Y ∧ 2 ≤ dS G Y w := fun w => by simp [hR2, memW]
  have hXY : (X ∪ Y).card = X.card + Y.card := Finset.card_union_of_disjoint R.disj
  have hX12 : X.card ≤ 12 := by
    by_contra h; exact no_indep13 R hT R.iX (by omega)
  have hWc : W.card = 15 - X.card := by
    rw [hW, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard, hXY, hy]
    omega
  have hpart : Z.card + R1.card + R2.card = W.card := by
    have e1 := Finset.card_filter_add_card_filter_not (s := W) (fun w => dS G Y w = 0)
    have e2 := Finset.card_filter_add_card_filter_not (s := W.filter (fun w => ¬ dS G Y w = 0))
      (fun w => dS G Y w = 1)
    have f1 : (W.filter (fun w => ¬ dS G Y w = 0)).filter (fun w => dS G Y w = 1) = R1 := by
      ext w; simp only [Finset.mem_filter, hR1]; constructor
      · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by omega⟩, h3⟩
    have f2 : (W.filter (fun w => ¬ dS G Y w = 0)).filter (fun w => ¬ dS G Y w = 1) = R2 := by
      ext w; simp only [Finset.mem_filter, hR2]; constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, by omega⟩
      · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by omega⟩, by omega⟩
    rw [f1, f2] at e2
    rw [hZ]; omega
  have hZ2 : Z.card ≤ 2 := by
    by_contra h
    obtain ⟨T, hTZ, hTc⟩ := Finset.exists_subset_card_eq (show 3 ≤ Z.card by omega)
    obtain ⟨a, b, c, hab, hac, hbc, hT3⟩ := Finset.card_eq_three.mp hTc
    have ha := (mZ a).mp (hTZ (by rw [hT3]; simp))
    have hb := (mZ b).mp (hTZ (by rw [hT3]; simp))
    have hc := (mZ c).mp (hTZ (by rw [hT3]; simp))
    refine trip R hT hy ha.1 hb.1 hc.1 hab hac hbc ?_
    rw [ha.2, hb.2, hc.2]; split_ifs <;> omega
  have sepX : ∀ s ∈ X, ∀ w ∈ R1 ∪ R2, ¬ G.Adj s w := by
    intro s hs w hw hsw
    have hw' : w ∉ X ∪ Y ∧ 1 ≤ dS G Y w := by
      rcases Finset.mem_union.mp hw with h | h
      · exact ⟨((m1 w).mp h).1, by rw [((m1 w).mp h).2]⟩
      · exact ⟨((m2 w).mp h).1, by have := ((m2 w).mp h).2; omega⟩
    have h0 := noX R hw'.1 hw'.2
    unfold dS at h0
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
    exact h0 hs hsw.symm
  have sep12 : ∀ a ∈ R1, ∀ b ∈ R2, ¬ G.Adj a b := by
    intro a ha b hb hab
    obtain ⟨haW, ha1⟩ := (m1 a).mp ha
    obtain ⟨hbW, hb2⟩ := (m2 b).mp hb
    obtain ⟨t, ht, hat, -⟩ := att1 ha1
    obtain ⟨t', ht', hne, hbt'⟩ := twoN R hT hb2 t
    exact R.m4Y a b haW hbW hab t ht t' ht' (Ne.symm hne) hat hbt'
  have sep22 : ∀ a ∈ R2, ∀ b ∈ R2, ¬ G.Adj a b := by
    intro a ha b hb hab
    obtain ⟨haW, ha2⟩ := (m2 a).mp ha
    obtain ⟨hbW, hb2⟩ := (m2 b).mp hb
    obtain ⟨t, ht, -, hat⟩ := twoN R hT ha2 a
    obtain ⟨t', ht', hne, hbt'⟩ := twoN R hT hb2 t
    exact R.m4Y a b haW hbW hab t ht t' ht' (Ne.symm hne) hat hbt'
  have d12 : Disjoint R1 R2 := by
    rw [Finset.disjoint_left]; intro w h1 h2
    have := ((m1 w).mp h1).2; have := ((m2 w).mp h2).2; omega
  have dX : ∀ T ⊆ R1 ∪ R2, Disjoint X T := by
    intro T hT'; rw [Finset.disjoint_left]; intro w hwX hwT
    rcases Finset.mem_union.mp (hT' hwT) with h | h
    · exact ((m1 w).mp h).1 (Finset.mem_union_left _ hwX)
    · exact ((m2 w).mp h).1 (Finset.mem_union_left _ hwX)
  have xS : ∀ T1 ⊆ R1, ∀ T2 ⊆ R2, X.card + T1.card + T2.card = 13 → 7 ≤ E2 G T1 := by
    intro T1 h1 T2 h2 hc
    by_contra hlt
    have hd12 : Disjoint T1 T2 := Finset.disjoint_of_subset_left h1 (Finset.disjoint_of_subset_right h2 d12)
    have hsub : T1 ∪ T2 ⊆ R1 ∪ R2 := Finset.union_subset_union h1 h2
    refine hT (X ∪ (T1 ∪ T2)) ?_ ?_
    · rw [Finset.card_union_of_disjoint (dX _ hsub), Finset.card_union_of_disjoint hd12]; omega
    · rw [E2_union_sep (dX _ hsub) (fun s hs w hw => sepX s hs w (hsub hw)),
        E2_union_sep hd12 (fun a ha b hb => sep12 a (h1 ha) b (h2 hb)),
        E2_zero_of_indep R.iX, E2_zero_of_indep (fun a ha b hb => sep22 a (h2 ha) b (h2 hb))]
      omega
  have hR2 : R2.card + X.card ≤ 10 := by
    by_contra h
    by_cases hk : 13 - X.card ≤ R2.card
    · obtain ⟨T2, h2, hc2⟩ := Finset.exists_subset_card_eq hk
      have := xS ∅ (Finset.empty_subset _) T2 h2 (by simp; omega)
      simp [E2] at this
    · obtain ⟨T1, h1, hc1⟩ := Finset.exists_subset_card_eq (show 13 - X.card - R2.card ≤ R1.card by omega)
      have := xS T1 h1 R2 (Finset.Subset.refl _) (by omega)
      have := E2_le (G := G) T1
      rw [hc1] at this
      have : 13 - X.card - R2.card ≤ 2 := by omega
      interval_cases (13 - X.card - R2.card) <;> omega
  have fwR1 : ∀ w ∈ R1, fw w ≤ (1 + Z.card) + (R1.filter (fun y => G.Adj w y ∧ pos w < pos y)).card := by
    intro w hw
    obtain ⟨hwW, hw1⟩ := (m1 w).mp hw
    have h1 := hfw w hwW
    rw [dS_union R.disj, noX R hwW (by omega), hw1] at h1
    have hsub : W.filter (fun y => G.Adj w y ∧ pos w < pos y) ⊆
        R1.filter (fun y => G.Adj w y ∧ pos w < pos y) ∪ Z := by
      intro y hy
      rw [Finset.mem_filter] at hy
      rw [Finset.mem_union, Finset.mem_filter]
      have hyW := (memW y).mp hy.1
      by_cases h0 : dS G Y y = 0
      · exact Or.inr ((mZ y).mpr ⟨hyW, h0⟩)
      · by_cases h1' : dS G Y y = 1
        · exact Or.inl ⟨(m1 y).mpr ⟨hyW, h1'⟩, hy.2⟩
        · exact absurd hy.2.1 (sep12 w hw y ((m2 y).mpr ⟨hyW, by omega⟩))
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    omega
  have hsumR1 : ∑ w ∈ R1, (5 - fw w) ≤ 5 :=
    le_trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ W)) hD
  have injR1 : ∀ x ∈ R1, ∀ y ∈ R1, pos x = pos y → x = y := fun x hx y hy =>
    hinj x ((m1 x).mp hx).1 y ((m1 y).mp hy).1
  have hZeq : Z.card = 2 := by
    by_contra hne
    have hZ1 : Z.card ≤ 1 := by omega
    have hp := posit pos fw (1 + Z.card) (4 - Z.card) R1 injR1 fwR1 (by omega)
    interval_cases hz : Z.card <;> simp at hp <;> omega
  obtain ⟨z, z', hzz, hZz⟩ := Finset.card_eq_two.mp hZeq
  have hz := (mZ z).mp (by rw [hZz]; simp)
  have hz' := (mZ z').mp (by rw [hZz]; simp)
  have hR1c : 3 ≤ R1.card := by omega
  have hR12 : X.card + R1.card + R2.card = 13 := by omega
  have tri : ∀ q ∈ R1, G.Adj z z' ∧ G.Adj z q ∧ G.Adj z' q := by
    intro q hq
    obtain ⟨hqW, hq1⟩ := (m1 q).mp hq
    have hzq : z ≠ q := fun e => by rw [e] at hz; omega
    have hz'q : z' ≠ q := fun e => by rw [e] at hz'; omega
    by_contra hn
    refine trip R hT hy hz.1 hz'.1 hqW hzz hzq hz'q ?_
    rw [hz.2, hz'.2, hq1]
    have key : (if G.Adj z z' then 1 else 0) + (if G.Adj z q then 1 else 0) +
        (if G.Adj z' q then 1 else 0) ≤ 2 := by
      by_cases a1 : G.Adj z z' <;> by_cases a2 : G.Adj z q <;> by_cases a3 : G.Adj z' q <;>
        simp only [a1, a2, a3, if_true, if_false] <;> first | omega | exact absurd ⟨a1, a2, a3⟩ hn
    omega
  have noind : ∀ a ∈ R1, ∀ b ∈ R1, ∀ c ∈ R1, a ≠ b → a ≠ c → b ≠ c →
      G.Adj a b ∨ G.Adj a c ∨ G.Adj b c := by
    intro a ha b hb c hc hab hac hbc
    by_contra hn
    push Not at hn
    refine trip R hT hy ((m1 a).mp ha).1 ((m1 b).mp hb).1 ((m1 c).mp hc).1 hab hac hbc ?_
    rw [((m1 a).mp ha).2, ((m1 b).mp hb).2, ((m1 c).mp hc).2, if_neg hn.1, if_neg hn.2.1, if_neg hn.2.2]
  have hE8 : 8 ≤ E2 G R1 := by
    have h7 := xS R1 (Finset.Subset.refl _) R2 (Finset.Subset.refl _) hR12
    obtain ⟨k, hk⟩ := Ram.E2_even G R1
    omega
  have same : ∀ a ∈ R1, ∀ b ∈ R1, G.Adj a b → ∀ t ∈ Y, G.Adj a t → G.Adj b t := by
    intro a ha b hb hab t ht hat
    obtain ⟨t', ht', hbt', -⟩ := att1 ((m1 b).mp hb).2
    by_cases e : t = t'
    · rw [e]; exact hbt'
    · exact (R.m4Y a b ((m1 a).mp ha).1 ((m1 b).mp hb).1 hab t ht t' ht' e hat hbt').elim
  have neZ : ∀ q ∈ R1, q ≠ z ∧ q ≠ z' := fun q hq => by
    have := ((m1 q).mp hq).2
    exact ⟨fun e => by rw [e] at this; omega, fun e => by rw [e] at this; omega⟩
  have neY : ∀ w, w ∉ X ∪ Y → ∀ t ∈ Y, w ≠ t := fun w hw t ht e =>
    hw (Finset.mem_union_right _ (e ▸ ht))
  have closeA : ∀ p1 ∈ R1, ∀ p2 ∈ R1, ∀ p3 ∈ R1, ∀ p4 ∈ R1, [p1, p2, p3, p4].Nodup →
      G.Adj p1 p2 → G.Adj p3 p4 → ∀ t ∈ Y, G.Adj p2 t → G.Adj p3 t → False := by
    intro p1 h1 p2 h2 p3 h3 p4 h4 hnd a12 a34 t ht h2t h3t
    have n1 := neZ p1 h1; have n2 := neZ p2 h2; have n3 := neZ p3 h3; have n4 := neZ p4 h4
    have y1 := neY p1 ((m1 p1).mp h1).1 t ht; have y2 := neY p2 ((m1 p2).mp h2).1 t ht
    have y3 := neY p3 ((m1 p3).mp h3).1 t ht; have y4 := neY p4 ((m1 p4).mp h4).1 t ht
    have yz := neY z hz.1 t ht; have yz' := neY z' hz'.1 t ht
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true] at hnd
    have hnd7 : [z, p1, p2, t, p3, p4, z'].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true, not_false_eq_true]
      exact ⟨⟨n1.1.symm, n2.1.symm, yz, n3.1.symm, n4.1.symm, hzz⟩,
        ⟨hnd.1.1, y1, hnd.1.2.1, hnd.1.2.2, n1.2⟩, ⟨y2, hnd.2.1.1, hnd.2.1.2, n2.2⟩,
        ⟨y3.symm, y4.symm, yz'.symm⟩, ⟨hnd.2.2, n3.2⟩, n4.2⟩
    exact c7 hfree hnd7 (tri p1 h1).2.1 a12 h2t h3t.symm a34 (tri p4 h4).2.2.symm (tri p1 h1).1.symm
  have closeB : ∀ p1 ∈ R1, ∀ p2 ∈ R1, ∀ p3 ∈ R1, ∀ p4 ∈ R1, ∀ p5 ∈ R1, [p1, p2, p3, p4, p5].Nodup →
      G.Adj p1 p2 → G.Adj p2 p3 → G.Adj p4 p5 → False := by
    intro p1 h1 p2 h2 p3 h3 p4 h4 p5 h5 hnd a12 a23 a45
    have n1 := neZ p1 h1; have n2 := neZ p2 h2; have n3 := neZ p3 h3; have n4 := neZ p4 h4
    have n5 := neZ p5 h5
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true] at hnd
    have hnd7 : [z, p1, p2, p3, z', p4, p5].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true, not_false_eq_true]
      exact ⟨⟨n1.1.symm, n2.1.symm, n3.1.symm, hzz, n4.1.symm, n5.1.symm⟩,
        ⟨hnd.1.1, hnd.1.2.1, n1.2, hnd.1.2.2.1, hnd.1.2.2.2⟩,
        ⟨hnd.2.1.1, n2.2, hnd.2.1.2.1, hnd.2.1.2.2⟩, ⟨n3.2, hnd.2.2.1.1, hnd.2.2.1.2⟩,
        ⟨n4.2.symm, n5.2.symm⟩, hnd.2.2.2⟩
    exact c7 hfree hnd7 (tri p1 h1).2.1 a12 a23 (tri p3 h3).2.2.symm (tri p4 h4).2.2 a45
      (tri p5 h5).2.1.symm
  have hdis : ∃ p1 ∈ R1, ∃ p2 ∈ R1, ∃ p3 ∈ R1, ∃ p4 ∈ R1, [p1, p2, p3, p4].Nodup ∧
      G.Adj p1 p2 ∧ G.Adj p3 p4 := by
    obtain ⟨a, ha, hpa⟩ : ∃ a ∈ R1, 0 < dS G R1 a := by
      by_contra h
      push Not at h
      have : E2 G R1 = 0 := Finset.sum_eq_zero (fun v hv => by have := h v hv; omega)
      omega
    obtain ⟨b, hb⟩ := Finset.card_pos.mp hpa
    obtain ⟨hbR, hab⟩ := Finset.mem_filter.mp hb
    have hne : a ≠ b := G.ne_of_adj hab
    set R' := (R1.erase a).erase b with hR'
    have mR' : ∀ x, x ∈ R' ↔ x ∈ R1 ∧ x ≠ a ∧ x ≠ b := fun x => by
      simp [hR']; tauto
    by_cases hin : ∃ c ∈ R', ∃ d ∈ R', G.Adj c d
    · obtain ⟨c, hc, d, hd, hcd⟩ := hin
      obtain ⟨hc1, hca, hcb⟩ := (mR' c).mp hc
      obtain ⟨hd1, hda, hdb⟩ := (mR' d).mp hd
      refine ⟨a, ha, b, hbR, c, hc1, d, hd1, ?_, hab, hcd⟩
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true, not_false_eq_true]
      exact ⟨⟨hne, Ne.symm hca, Ne.symm hda⟩, ⟨Ne.symm hcb, Ne.symm hdb⟩, G.ne_of_adj hcd⟩
    · push Not at hin
      have hRc : R1 = insert a (insert b R') := by
        rw [hR', Finset.insert_erase (Finset.mem_erase.mpr ⟨Ne.symm hne, hbR⟩), Finset.insert_erase ha]
      have hbR' : b ∉ R' := fun h => ((mR' b).mp h).2.2 rfl
      have haR' : a ∉ insert b R' := by
        rw [Finset.mem_insert]; rintro (e | e); exact hne e; exact ((mR' a).mp e).2.1 rfl
      have hE := hE8
      rw [hRc, E2_insert haR', E2_insert hbR', E2_zero_of_indep (fun u hu v hv => hin u hu v hv),
        dS_insert_ne hbR', if_pos hab] at hE
      have hc' : R'.card ≤ 2 := by
        by_contra h3
        obtain ⟨T, hTR, hTc⟩ := Finset.exists_subset_card_eq (show 3 ≤ R'.card by omega)
        obtain ⟨x, y, w, hxy, hxw, hyw, hT3⟩ := Finset.card_eq_three.mp hTc
        have hx := (mR' x).mp (hTR (by rw [hT3]; simp))
        have hy' := (mR' y).mp (hTR (by rw [hT3]; simp))
        have hw := (mR' w).mp (hTR (by rw [hT3]; simp))
        rcases noind x hx.1 y hy'.1 w hw.1 hxy hxw hyw with h | h | h
        · exact hin x (hTR (by rw [hT3]; simp)) y (hTR (by rw [hT3]; simp)) h
        · exact hin x (hTR (by rw [hT3]; simp)) w (hTR (by rw [hT3]; simp)) h
        · exact hin y (hTR (by rw [hT3]; simp)) w (hTR (by rw [hT3]; simp)) h
      have da := dS_le_card (G := G) R' a
      have db := dS_le_card (G := G) R' b
      have hc2 : R'.card = 2 := by omega
      obtain ⟨c, d, hcd, hR'2⟩ := Finset.card_eq_two.mp hc2
      have hc := (mR' c).mp (by rw [hR'2]; simp)
      have hd := (mR' d).mp (by rw [hR'2]; simp)
      have eA : dS G R' a = (if G.Adj a c then 1 else 0) + (if G.Adj a d then 1 else 0) := by
        rw [hR'2]; exact dS_pair hcd
      have eB : dS G R' b = (if G.Adj b c then 1 else 0) + (if G.Adj b d then 1 else 0) := by
        rw [hR'2]; exact dS_pair hcd
      rw [eA, eB] at hE
      have nd : ∀ p q : V, p ≠ q → p ≠ c → p ≠ d → q ≠ c → q ≠ d → [p, c, q, d].Nodup ∧ [p, d, q, c].Nodup :=
        fun p q hpq hpc hpd hqc hqd => by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, and_true, not_false_eq_true]
          exact ⟨⟨⟨hpc, hpq, hpd⟩, ⟨fun e => hqc e.symm, hcd⟩, hqd⟩,
            ⟨⟨hpd, hpq, hpc⟩, ⟨fun e => hqd e.symm, Ne.symm hcd⟩, hqc⟩⟩
      have nds := nd a b hne (Ne.symm hc.2.1) (Ne.symm hd.2.1) (Ne.symm hc.2.2) (Ne.symm hd.2.2)
      by_cases e1 : G.Adj a c ∧ G.Adj b d
      · exact ⟨a, ha, c, hc.1, b, hbR, d, hd.1, nds.1, e1.1, e1.2⟩
      · by_cases e2 : G.Adj a d ∧ G.Adj b c
        · exact ⟨a, ha, d, hd.1, b, hbR, c, hc.1, nds.2, e2.1, e2.2⟩
        · exfalso
          rw [not_and_or] at e1 e2
          rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;> simp only [e1, e2, if_false] at hE <;>
            split_ifs at hE <;> omega
  obtain ⟨p1, h1, p2, h2, p3, h3, p4, h4, hnd, a12, a34⟩ := hdis
  obtain ⟨t1, ht1, hp2t1, -⟩ := att1 ((m1 p2).mp h2).2
  obtain ⟨t3, ht3, hp3t3, hu3⟩ := att1 ((m1 p3).mp h3).2
  by_cases et : G.Adj p3 t1
  · exact closeA p1 h1 p2 h2 p3 h3 p4 h4 hnd a12 a34 t1 ht1 hp2t1 et
  ·
    have cross : ∀ x ∈ R1, ∀ y ∈ R1, G.Adj x t1 → G.Adj y t3 → ¬ G.Adj x y := by
      intro x hx y hy hxt hyt hxy
      exact et (by have := same x hx y hy hxy t1 ht1 hxt
                   have e := (att1 ((m1 y).mp hy).2)
                   obtain ⟨s, hs, hys, hu⟩ := e
                   have e1 := hu t1 ht1 this; have e2 := hu t3 ht3 hyt
                   rw [hu3 t1 ht1 (by rw [e1, ← e2]; exact hp3t3)]; exact hp3t3)
    have hp1t1 : G.Adj p1 t1 := same p2 h2 p1 h1 a12.symm t1 ht1 hp2t1
    have hp4t3 : G.Adj p4 t3 := same p3 h3 p4 h4 a34 t3 ht3 hp3t3
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true] at hnd
    by_cases h5 : ∃ x ∈ R1, x ≠ p1 ∧ x ≠ p2 ∧ x ≠ p3 ∧ x ≠ p4
    · obtain ⟨x, hx, hx1, hx2, hx3, hx4⟩ := h5
      rcases noind p1 h1 p3 h3 x hx hnd.1.2.1 (Ne.symm hx1) (Ne.symm hx3) with h | h | h
      · exact cross p1 h1 p3 h3 hp1t1 hp3t3 h
      · refine closeB x hx p1 h1 p2 h2 p3 h3 p4 h4 ?_ h.symm a12 a34
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, and_true, not_false_eq_true]
        exact ⟨⟨hx1, hx2, hx3, hx4⟩, hnd.1, hnd.2.1, hnd.2.2⟩
      · refine closeB x hx p3 h3 p4 h4 p1 h1 p2 h2 ?_ h.symm a34 a12
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, and_true, not_false_eq_true]
        exact ⟨⟨hx3, hx4, hx1, hx2⟩, ⟨hnd.2.2, fun e => hnd.1.2.1 e.symm, fun e => hnd.2.1.1 e.symm⟩,
          ⟨fun e => hnd.1.2.2 e.symm, fun e => hnd.2.1.2 e.symm⟩, hnd.1.1⟩
    · push Not at h5
      have hsub : R1 ⊆ {p1, p2, p3, p4} := by
        intro x hx
        by_cases e1 : x = p1; · simp [e1]
        by_cases e2 : x = p2; · simp [e2]
        by_cases e3 : x = p3; · simp [e3]
        simp [h5 x hx e1 e2 e3]
      have d1 : ∀ v ∈ R1, dS G R1 v ≤ 1 := by
        intro v hv
        have hv' := hsub hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
        unfold dS
        rw [Finset.card_le_one]
        intro x hx y hy
        rw [Finset.mem_filter] at hx hy
        have hxs := hsub hx.1; have hys := hsub hy.1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxs hys
        rcases hv' with rfl | rfl | rfl | rfl <;> rcases hxs with rfl | rfl | rfl | rfl <;>
          rcases hys with rfl | rfl | rfl | rfl <;> first
          | rfl
          | exact absurd hx.2 (G.loopless.irrefl _)
          | exact absurd hy.2 (G.loopless.irrefl _)
          | exact absurd hx.2 (cross _ h1 _ h3 hp1t1 hp3t3)
          | exact absurd hx.2 (cross _ h1 _ h4 hp1t1 hp4t3)
          | exact absurd hx.2 (cross _ h2 _ h3 hp2t1 hp3t3)
          | exact absurd hx.2 (cross _ h2 _ h4 hp2t1 hp4t3)
          | exact absurd hx.2.symm (cross _ h1 _ h3 hp1t1 hp3t3)
          | exact absurd hx.2.symm (cross _ h1 _ h4 hp1t1 hp4t3)
          | exact absurd hx.2.symm (cross _ h2 _ h3 hp2t1 hp3t3)
          | exact absurd hx.2.symm (cross _ h2 _ h4 hp2t1 hp4t3)
          | exact absurd hy.2 (cross _ h1 _ h3 hp1t1 hp3t3)
          | exact absurd hy.2 (cross _ h1 _ h4 hp1t1 hp4t3)
          | exact absurd hy.2 (cross _ h2 _ h3 hp2t1 hp3t3)
          | exact absurd hy.2 (cross _ h2 _ h4 hp2t1 hp4t3)
          | exact absurd hy.2.symm (cross _ h1 _ h3 hp1t1 hp3t3)
          | exact absurd hy.2.symm (cross _ h1 _ h4 hp1t1 hp4t3)
          | exact absurd hy.2.symm (cross _ h2 _ h3 hp2t1 hp3t3)
          | exact absurd hy.2.symm (cross _ h2 _ h4 hp2t1 hp4t3)
      have hc4 : R1.card ≤ 4 := (Finset.card_le_card hsub).trans (Finset.card_le_four)
      have : E2 G R1 ≤ R1.card := by
        unfold E2
        calc ∑ v ∈ R1, dS G R1 v ≤ ∑ v ∈ R1, 1 := Finset.sum_le_sum d1
          _ = R1.card := by simp
      omega
include R hT hfree hcard hinj hfw hD in
theorem y_le9 : Y.card ≤ 9 := by
  by_contra h
  by_cases h10 : Y.card = 10
  · exact y_eq10 R hT hfree hcard pos hinj fw hfw hD h10
  · exact y_ge11 R hT hcard (by omega)
end Y10
section Paths
def Path3 (G : SimpleGraph V) (K : Finset V) (a b : V) : Prop :=
  ∃ x1 x2, x1 ∈ K ∧ x2 ∈ K ∧ [a, x1, x2, b].Nodup ∧ G.Adj a x1 ∧ G.Adj x1 x2 ∧ G.Adj x2 b
def Path4 (G : SimpleGraph V) (K : Finset V) (a b : V) : Prop :=
  ∃ x1 x2 x3, x1 ∈ K ∧ x2 ∈ K ∧ x3 ∈ K ∧ [a, x1, x2, x3, b].Nodup ∧
    G.Adj a x1 ∧ G.Adj x1 x2 ∧ G.Adj x2 x3 ∧ G.Adj x3 b
def Path5 (G : SimpleGraph V) (K : Finset V) (a b : V) : Prop :=
  ∃ x1 x2 x3 x4, x1 ∈ K ∧ x2 ∈ K ∧ x3 ∈ K ∧ x4 ∈ K ∧ [a, x1, x2, x3, x4, b].Nodup ∧
    G.Adj a x1 ∧ G.Adj x1 x2 ∧ G.Adj x2 x3 ∧ G.Adj x3 x4 ∧ G.Adj x4 b
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem Path3.symm {K : Finset V} {a b : V} (h : Path3 G K a b) : Path3 G K b a := by
  obtain ⟨x1, x2, h1, h2, hnd, e1, e2, e3⟩ := h
  exact ⟨x2, x1, h2, h1, List.nodup_reverse.mpr hnd, e3.symm, e2.symm, e1.symm⟩
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem Path4.symm {K : Finset V} {a b : V} (h : Path4 G K a b) : Path4 G K b a := by
  obtain ⟨x1, x2, x3, h1, h2, h3, hnd, e1, e2, e3, e4⟩ := h
  exact ⟨x3, x2, x1, h3, h2, h1, List.nodup_reverse.mpr hnd, e4.symm, e3.symm, e2.symm, e1.symm⟩
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem Path3.mono {K K' : Finset V} (hsub : K ⊆ K') {a b : V} (h : Path3 G K a b) :
    Path3 G K' a b := by
  obtain ⟨x1, x2, h1, h2, rest⟩ := h
  exact ⟨x1, x2, hsub h1, hsub h2, rest⟩
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem Path4.mono {K K' : Finset V} (hsub : K ⊆ K') {a b : V} (h : Path4 G K a b) :
    Path4 G K' a b := by
  obtain ⟨x1, x2, x3, h1, h2, h3, rest⟩ := h
  exact ⟨x1, x2, x3, hsub h1, hsub h2, hsub h3, rest⟩
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem Path5.mono {K K' : Finset V} (hsub : K ⊆ K') {a b : V} (h : Path5 G K a b) :
    Path5 G K' a b := by
  obtain ⟨x1, x2, x3, x4, h1, h2, h3, h4, rest⟩ := h
  exact ⟨x1, x2, x3, x4, hsub h1, hsub h2, hsub h3, hsub h4, rest⟩
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem no_c7_path5 (hfree : ¬ cycleGraph 7 ⊑ G) {K : Finset V} {w s t : V}
    (hw : w ∉ K) (hs : s ∈ K) (ht : t ∈ K) (hws : G.Adj w s) (hwt : G.Adj w t)
    (hp : Path5 G K s t) : False := by
  obtain ⟨x1, x2, x3, x4, h1, h2, h3, h4, hnd, e1, e2, e3, e4, e5⟩ := hp
  have hnd' : [w, s, x1, x2, x3, x4, t].Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_, hnd⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨fun e => hw (e ▸ hs), fun e => hw (e ▸ h1), fun e => hw (e ▸ h2),
      fun e => hw (e ▸ h3), fun e => hw (e ▸ h4), fun e => hw (e ▸ ht)⟩
  exact c7 hfree hnd' hws e1 e2 e3 e4 e5 hwt.symm
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem no_c7_path4 (hfree : ¬ cycleGraph 7 ⊑ G) {K : Finset V} {w w' s s' : V}
    (hw : w ∉ K) (hw' : w' ∉ K) (hww : G.Adj w w') (hs : s ∈ K) (hs' : s' ∈ K)
    (hws : G.Adj w s) (hw's' : G.Adj w' s') (hp : Path4 G K s s') : False := by
  obtain ⟨x1, x2, x3, h1, h2, h3, hnd, e1, e2, e3, e4⟩ := hp
  have hnd1 : [w, s, x1, x2, x3, s'].Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_, hnd⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨fun e => hw (e ▸ hs), fun e => hw (e ▸ h1), fun e => hw (e ▸ h2),
      fun e => hw (e ▸ h3), fun e => hw (e ▸ hs')⟩
  have hnd2 : [w', w, s, x1, x2, x3, s'].Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_, hnd1⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨(G.ne_of_adj hww).symm, fun e => hw' (e ▸ hs), fun e => hw' (e ▸ h1),
      fun e => hw' (e ▸ h2), fun e => hw' (e ▸ h3), fun e => hw' (e ▸ hs')⟩
  exact c7 hfree hnd2 hww.symm hws e1 e2 e3 e4 hw's'.symm
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem no_c7_path3 (hfree : ¬ cycleGraph 7 ⊑ G) {K : Finset V} {w x w' s t : V}
    (hw : w ∉ K) (hx : x ∉ K) (hw' : w' ∉ K) (h12 : w ≠ x) (h23 : x ≠ w') (h13 : w ≠ w')
    (hwx : G.Adj w x) (hxw' : G.Adj x w') (hs : s ∈ K) (ht : t ∈ K)
    (hws : G.Adj w s) (hw't : G.Adj w' t) (hp : Path3 G K s t) : False := by
  obtain ⟨x1, x2, h1, h2, hnd, e1, e2, e3⟩ := hp
  have hnd1 : [w, s, x1, x2, t].Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_, hnd⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨fun e => hw (e ▸ hs), fun e => hw (e ▸ h1), fun e => hw (e ▸ h2), fun e => hw (e ▸ ht)⟩
  have hnd2 : [x, w, s, x1, x2, t].Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_, hnd1⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨h12.symm, fun e => hx (e ▸ hs), fun e => hx (e ▸ h1), fun e => hx (e ▸ h2),
      fun e => hx (e ▸ ht)⟩
  have hnd3 : [w', x, w, s, x1, x2, t].Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_, hnd2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨h23.symm, h13.symm, fun e => hw' (e ▸ hs), fun e => hw' (e ▸ h1),
      fun e => hw' (e ▸ h2), fun e => hw' (e ▸ ht)⟩
  exact c7 hfree hnd3 hxw'.symm hwx.symm hws e1 e2 e3 hw't.symm
omit [Fintype V] [DecidableRel G.Adj] in
theorem rob_of_paths {X Y : Finset V} (hd : Disjoint X Y)
    (iX : ∀ u ∈ X, ∀ u' ∈ X, ¬ G.Adj u u') (iY : ∀ v ∈ Y, ∀ v' ∈ Y, ¬ G.Adj v v')
    (hfree : ¬ cycleGraph 7 ⊑ G)
    (h3 : ∀ a ∈ X, ∀ b ∈ Y, Path3 G (X ∪ Y) a b)
    (h4X : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → Path4 G (X ∪ Y) a b)
    (h4Y : ∀ a ∈ Y, ∀ b ∈ Y, a ≠ b → Path4 G (X ∪ Y) a b)
    (h5 : ∀ a ∈ X, ∀ b ∈ Y, Path5 G (X ∪ Y) a b) : Rob G X Y where
  disj := hd
  iX := iX
  iY := iY
  m5 := fun w hw s hs t ht hws hwt =>
    no_c7_path5 hfree hw (Finset.mem_union_left Y hs) (Finset.mem_union_right X ht)
      hws hwt (h5 s hs t ht)
  m4X := fun w w' hw hw' hww s hs s' hs' hne hws hw's' =>
    no_c7_path4 hfree hw hw' hww (Finset.mem_union_left Y hs) (Finset.mem_union_left Y hs')
      hws hw's' (h4X s hs s' hs' hne)
  m4Y := fun w w' hw hw' hww s hs s' hs' hne hws hw's' =>
    no_c7_path4 hfree hw hw' hww (Finset.mem_union_right X hs) (Finset.mem_union_right X hs')
      hws hw's' (h4Y s hs s' hs' hne)
  m3 := fun w x w' hw hx hw' h12 h23 h13 hwx hxw' s hs t ht hws hw't =>
    no_c7_path3 hfree hw hx hw' h12 h23 h13 hwx hxw'
      (Finset.mem_union_left Y hs) (Finset.mem_union_right X ht) hws hw't (h3 s hs t ht)
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem pick' {s : Finset V} (h : 0 < s.card) : ∃ x, x ∈ s := Finset.card_pos.mp h
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem fsplit' (s : Finset V) (p : V → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun a => ¬ p a)).card = s.card :=
  Finset.card_filter_add_card_filter_not p
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem nePQ {P Q : Finset V} (hPQ : Disjoint P Q) {x y : V} (hx : x ∈ P) (hy : y ∈ Q) :
    x ≠ y :=
  fun e => Finset.disjoint_left.mp hPQ hx (e ▸ hy)
end Paths
section CorePaths
omit [Fintype V] in
theorem comB {P Q : Finset V} (hBA : ∀ v ∈ Q, 5 ≤ dS G P v) (hP6 : P.card = 6) :
    ∀ v ∈ Q, ∀ v' ∈ Q, 4 ≤ (P.filter (fun u => G.Adj u v ∧ G.Adj u v')).card := by
  intro v hv v' hv'
  have hsub : P ⊆ P.filter (fun u => G.Adj u v ∧ G.Adj u v') ∪
      (P.filter (fun u => ¬ G.Adj u v) ∪ P.filter (fun u => ¬ G.Adj u v')) := by
    intro u hu
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases h1 : G.Adj u v <;> by_cases h2 : G.Adj u v' <;> simp_all
  have h1 := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  have e1 := fsplit' P (fun u => G.Adj u v)
  have e2 := fsplit' P (fun u => G.Adj u v')
  have s1 : (P.filter (fun u => G.Adj u v)).card = dS G P v := by
    unfold dS; congr 1; ext u; simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1, h.2.symm⟩, fun h => ⟨h.1, h.2.symm⟩⟩
  have s2 : (P.filter (fun u => G.Adj u v')).card = dS G P v' := by
    unfold dS; congr 1; ext u; simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1, h.2.symm⟩, fun h => ⟨h.1, h.2.symm⟩⟩
  have := hBA v hv
  have := hBA v' hv'
  omega
omit [Fintype V] in
theorem pathF3 {P Q : Finset V} (hPQ : Disjoint P Q) (hBA : ∀ v ∈ Q, 5 ≤ dS G P v)
    (comA : ∀ u ∈ P, ∀ u' ∈ P, u ≠ u' → 8 ≤ (Q.filter (fun y => G.Adj u y ∧ G.Adj u' y)).card)
    {u v : V} (hu : u ∈ P) (hv : v ∈ Q) : Path3 G (P ∪ Q) u v := by
  obtain ⟨u1, hu1⟩ := pick' (s := (P.filter (G.Adj v)).erase u) (by
    have := Finset.pred_card_le_card_erase (s := P.filter (G.Adj v)) (a := u)
    have := hBA v hv; unfold dS at this; omega)
  have hu1u := Finset.ne_of_mem_erase hu1
  obtain ⟨hu1P, hvu1⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase hu1)
  obtain ⟨v1, hv1⟩ := pick' (s := (Q.filter (fun y => G.Adj u y ∧ G.Adj u1 y)).erase v) (by
    have := Finset.pred_card_le_card_erase (s := Q.filter (fun y => G.Adj u y ∧ G.Adj u1 y)) (a := v)
    have := comA u hu u1 hu1P hu1u.symm; omega)
  have hv1v := Finset.ne_of_mem_erase hv1
  obtain ⟨hv1Q, huv1, hu1v1⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase hv1)
  refine ⟨v1, u1, Finset.mem_union_right P hv1Q, Finset.mem_union_left Q hu1P, ?_, huv1, hu1v1.symm, hvu1.symm⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
  exact ⟨⟨nePQ hPQ hu hv1Q, hu1u.symm, nePQ hPQ hu hv⟩,
    ⟨(nePQ hPQ hu1P hv1Q).symm, hv1v⟩, nePQ hPQ hu1P hv, not_false⟩
omit [Fintype V] in
theorem pathF4P {P Q : Finset V} (hPQ : Disjoint P Q) (hP6 : P.card = 6)
    (comA : ∀ u ∈ P, ∀ u' ∈ P, u ≠ u' → 8 ≤ (Q.filter (fun y => G.Adj u y ∧ G.Adj u' y)).card)
    {u u' : V} (hu : u ∈ P) (hu' : u' ∈ P) (hne : u ≠ u') : Path4 G (P ∪ Q) u u' := by
  obtain ⟨u1, hu1⟩ := pick' (s := (P.erase u).erase u') (by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hu'⟩),
      Finset.card_erase_of_mem hu, hP6]; omega)
  have hu1u' := Finset.ne_of_mem_erase hu1
  have hu1u := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hu1)
  have hu1P := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu1)
  obtain ⟨v1, hv1⟩ := pick' (s := Q.filter (fun y => G.Adj u y ∧ G.Adj u1 y)) (by
    have := comA u hu u1 hu1P hu1u.symm; omega)
  obtain ⟨hv1Q, huv1, hu1v1⟩ := Finset.mem_filter.mp hv1
  obtain ⟨v2, hv2⟩ := pick' (s := (Q.filter (fun y => G.Adj u1 y ∧ G.Adj u' y)).erase v1) (by
    have := Finset.pred_card_le_card_erase (s := Q.filter (fun y => G.Adj u1 y ∧ G.Adj u' y)) (a := v1)
    have := comA u1 hu1P u' hu' hu1u'; omega)
  have hv2v1 := Finset.ne_of_mem_erase hv2
  obtain ⟨hv2Q, hu1v2, hu'v2⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase hv2)
  refine ⟨v1, u1, v2, Finset.mem_union_right P hv1Q, Finset.mem_union_left Q hu1P,
    Finset.mem_union_right P hv2Q, ?_, huv1, hu1v1.symm, hu1v2, hu'v2.symm⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
  exact ⟨⟨nePQ hPQ hu hv1Q, hu1u.symm, nePQ hPQ hu hv2Q, hne⟩,
    ⟨(nePQ hPQ hu1P hv1Q).symm, hv2v1.symm, (nePQ hPQ hu' hv1Q).symm⟩,
    ⟨nePQ hPQ hu1P hv2Q, hu1u'⟩, (nePQ hPQ hu' hv2Q).symm, not_false⟩
omit [Fintype V] in
theorem pathF4Q {P Q : Finset V} (hPQ : Disjoint P Q) (hBA : ∀ v ∈ Q, 5 ≤ dS G P v)
    (comA : ∀ u ∈ P, ∀ u' ∈ P, u ≠ u' → 8 ≤ (Q.filter (fun y => G.Adj u y ∧ G.Adj u' y)).card)
    {v v' : V} (hv : v ∈ Q) (hv' : v' ∈ Q) (hne : v ≠ v') : Path4 G (P ∪ Q) v v' := by
  obtain ⟨u1, hu1⟩ := pick' (s := P.filter (G.Adj v)) (by
    have := hBA v hv; unfold dS at this; omega)
  obtain ⟨hu1P, hvu1⟩ := Finset.mem_filter.mp hu1
  obtain ⟨u2, hu2⟩ := pick' (s := (P.filter (G.Adj v')).erase u1) (by
    have := Finset.pred_card_le_card_erase (s := P.filter (G.Adj v')) (a := u1)
    have := hBA v' hv'; unfold dS at this; omega)
  have hu2u1 := Finset.ne_of_mem_erase hu2
  obtain ⟨hu2P, hv'u2⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase hu2)
  obtain ⟨v1, hv1⟩ := pick' (s := ((Q.filter (fun y => G.Adj u1 y ∧ G.Adj u2 y)).erase v).erase v') (by
    have h1 := Finset.pred_card_le_card_erase
      (s := (Q.filter (fun y => G.Adj u1 y ∧ G.Adj u2 y)).erase v) (a := v')
    have h2 := Finset.pred_card_le_card_erase
      (s := Q.filter (fun y => G.Adj u1 y ∧ G.Adj u2 y)) (a := v)
    have := comA u1 hu1P u2 hu2P hu2u1.symm; omega)
  have hv1v' := Finset.ne_of_mem_erase hv1
  have hv1v := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hv1)
  obtain ⟨hv1Q, hu1v1, hu2v1⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv1))
  refine ⟨u1, v1, u2, Finset.mem_union_left Q hu1P, Finset.mem_union_right P hv1Q,
    Finset.mem_union_left Q hu2P, ?_, hvu1, hu1v1, hu2v1.symm, hv'u2.symm⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
  exact ⟨⟨(nePQ hPQ hu1P hv).symm, hv1v.symm, (nePQ hPQ hu2P hv).symm, hne⟩,
    ⟨nePQ hPQ hu1P hv1Q, hu2u1.symm, nePQ hPQ hu1P hv'⟩,
    ⟨(nePQ hPQ hu2P hv1Q).symm, hv1v'⟩, nePQ hPQ hu2P hv', not_false⟩
omit [Fintype V] in
theorem pathF5 {P Q : Finset V} (hPQ : Disjoint P Q) (hBA : ∀ v ∈ Q, 5 ≤ dS G P v) (hP6 : P.card = 6)
    (comA : ∀ u ∈ P, ∀ u' ∈ P, u ≠ u' → 8 ≤ (Q.filter (fun y => G.Adj u y ∧ G.Adj u' y)).card)
    {u v : V} (hu : u ∈ P) (hv : v ∈ Q) : Path5 G (P ∪ Q) u v := by
  obtain ⟨u2, hu2⟩ := pick' (s := (P.filter (G.Adj v)).erase u) (by
    have := Finset.pred_card_le_card_erase (s := P.filter (G.Adj v)) (a := u)
    have := hBA v hv; unfold dS at this; omega)
  have hu2u := Finset.ne_of_mem_erase hu2
  obtain ⟨hu2P, hvu2⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase hu2)
  obtain ⟨u1, hu1⟩ := pick' (s := (P.erase u).erase u2) (by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hu2u, hu2P⟩),
      Finset.card_erase_of_mem hu, hP6]; omega)
  have hu1u2 := Finset.ne_of_mem_erase hu1
  have hu1u := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hu1)
  have hu1P := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu1)
  obtain ⟨v1, hv1⟩ := pick' (s := (Q.filter (fun y => G.Adj u y ∧ G.Adj u1 y)).erase v) (by
    have := Finset.pred_card_le_card_erase (s := Q.filter (fun y => G.Adj u y ∧ G.Adj u1 y)) (a := v)
    have := comA u hu u1 hu1P hu1u.symm; omega)
  have hv1v := Finset.ne_of_mem_erase hv1
  obtain ⟨hv1Q, huv1, hu1v1⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase hv1)
  obtain ⟨v2, hv2⟩ := pick' (s := ((Q.filter (fun y => G.Adj u1 y ∧ G.Adj u2 y)).erase v).erase v1) (by
    have h1 := Finset.pred_card_le_card_erase
      (s := (Q.filter (fun y => G.Adj u1 y ∧ G.Adj u2 y)).erase v) (a := v1)
    have h2 := Finset.pred_card_le_card_erase
      (s := Q.filter (fun y => G.Adj u1 y ∧ G.Adj u2 y)) (a := v)
    have := comA u1 hu1P u2 hu2P hu1u2; omega)
  have hv2v1 := Finset.ne_of_mem_erase hv2
  have hv2v := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hv2)
  obtain ⟨hv2Q, hu1v2, hu2v2⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv2))
  refine ⟨v1, u1, v2, u2, Finset.mem_union_right P hv1Q, Finset.mem_union_left Q hu1P,
    Finset.mem_union_right P hv2Q, Finset.mem_union_left Q hu2P, ?_, huv1, hu1v1.symm, hu1v2,
    hu2v2.symm, hvu2.symm⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
  exact ⟨⟨nePQ hPQ hu hv1Q, hu1u.symm, nePQ hPQ hu hv2Q, hu2u.symm, nePQ hPQ hu hv⟩,
    ⟨(nePQ hPQ hu1P hv1Q).symm, hv2v1.symm, (nePQ hPQ hu2P hv1Q).symm, hv1v⟩,
    ⟨nePQ hPQ hu1P hv2Q, hu1u2, nePQ hPQ hu1P hv⟩,
    ⟨(nePQ hPQ hu2P hv2Q).symm, hv2v⟩, nePQ hPQ hu2P hv, not_false⟩
end CorePaths
section K1AndAbsorb
private theorem no_both_PQ {P Q : Finset V} (hPQ : Disjoint P Q)
    (hBA : ∀ v ∈ Q, 5 ≤ dS G P v) (hP6 : P.card = 6)
    (comA : ∀ u ∈ P, ∀ u' ∈ P, u ≠ u' → 8 ≤ (Q.filter (fun y => G.Adj u y ∧ G.Adj u' y)).card)
    (hfree : ¬ cycleGraph 7 ⊑ G) {w u v : V} (hw : w ∉ P ∪ Q) (hu : u ∈ P) (hv : v ∈ Q)
    (hwu : G.Adj w u) (hwv : G.Adj w v) : False :=
  no_c7_path5 hfree hw (Finset.mem_union_left Q hu) (Finset.mem_union_right P hv) hwu hwv
    (pathF5 hPQ hBA hP6 comA hu hv)
private theorem comPQ_ex {P Q : Finset V} (hBA : ∀ v ∈ Q, 5 ≤ dS G P v) (hP6 : P.card = 6)
    {v p : V} (hv : v ∈ Q) (hp : 2 ≤ dS G P p) :
    ∃ u ∈ P, G.Adj v u ∧ G.Adj p u := by
  have h1 := hBA v hv
  have hsub : P.filter (G.Adj p) ⊆ P.filter (fun u => G.Adj v u ∧ G.Adj p u) ∪
      P.filter (fun u => ¬ G.Adj v u) := by
    intro u hu
    simp only [Finset.mem_union, Finset.mem_filter] at hu ⊢
    by_cases h : G.Adj v u <;> simp_all
  have h2 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have e1 := fsplit' P (G.Adj v)
  change dS G P v + _ = _ at e1
  unfold dS at hp h1 e1
  obtain ⟨u, hu⟩ := pick' (s := P.filter (fun u => G.Adj v u ∧ G.Adj p u)) (by omega)
  exact ⟨u, (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2.1, (Finset.mem_filter.mp hu).2.2⟩
theorem k1_paths {P Q : Finset V} (hPQ : Disjoint P Q)
    (iP : ∀ u ∈ P, ∀ u' ∈ P, ¬ G.Adj u u') (iQ : ∀ v ∈ Q, ∀ v' ∈ Q, ¬ G.Adj v v')
    (hBA : ∀ v ∈ Q, 5 ≤ dS G P v) (hP6 : P.card = 6)
    (comA : ∀ u ∈ P, ∀ u' ∈ P, u ≠ u' → 8 ≤ (Q.filter (fun y => G.Adj u y ∧ G.Adj u' y)).card)
    (hfree : ¬ cycleGraph 7 ⊑ G) :
    let O := Finset.univ \ (P ∪ Q)
    let Q2 := O.filter (fun w => 2 ≤ dS G Q w)
    let P2 := O.filter (fun w => 2 ≤ dS G P w)
    let X1 := P ∪ Q2
    let Y1 := Q ∪ P2
    Disjoint X1 Y1 ∧
    (∀ u ∈ X1, ∀ u' ∈ X1, ¬ G.Adj u u') ∧
    (∀ v ∈ Y1, ∀ v' ∈ Y1, ¬ G.Adj v v') ∧
    (∀ x ∈ X1, ∀ y ∈ Y1, Path3 G (P ∪ Q) x y) ∧
    (∀ x ∈ X1, ∀ x' ∈ X1, x ≠ x' → Path4 G (P ∪ Q) x x') ∧
    (∀ y ∈ Y1, ∀ y' ∈ Y1, y ≠ y' → Path4 G (P ∪ Q) y y') ∧
    (∀ x ∈ X1, ∀ y ∈ Y1, Path5 G (P ∪ Q) x y) := by
  intro O Q2 P2 X1 Y1
  have mQ2 : ∀ q ∈ Q2, q ∉ P ∪ Q ∧ 2 ≤ dS G Q q := fun q hq => by
    simp only [Q2, O, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and] at hq; exact hq
  have mP2 : ∀ p ∈ P2, p ∉ P ∪ Q ∧ 2 ≤ dS G P p := fun p hp => by
    simp only [P2, O, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and] at hp; exact hp
  have hdQ2P2 : Disjoint Q2 P2 := Finset.disjoint_left.mpr (fun w hq hp => by
    obtain ⟨hwo, h2q⟩ := mQ2 w hq
    obtain ⟨-, h2p⟩ := mP2 w hp
    obtain ⟨v, hv⟩ := pick' (s := Q.filter (G.Adj w)) (by unfold dS at h2q; omega)
    obtain ⟨u, hu⟩ := pick' (s := P.filter (G.Adj w)) (by unfold dS at h2p; omega)
    exact no_both_PQ hPQ hBA hP6 comA hfree hwo
      (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hv).1
      (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2)
  have hdXY : Disjoint X1 Y1 := by
    rw [Finset.disjoint_left]
    intro w hx hy
    rcases Finset.mem_union.mp hx with h | h <;> rcases Finset.mem_union.mp hy with h' | h'
    · exact Finset.disjoint_left.mp hPQ h h'
    · exact (mP2 w h').1 (Finset.mem_union_left Q h)
    · exact (mQ2 w h).1 (Finset.mem_union_right P h')
    · exact Finset.disjoint_left.mp hdQ2P2 h h'
  have hiX1 : ∀ u ∈ X1, ∀ u' ∈ X1, ¬ G.Adj u u' := by
    intro a ha b hb hab
    rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
    · exact iP a ha b hb hab
    · obtain ⟨hbo, hb2⟩ := mQ2 b hb
      obtain ⟨v, hv⟩ := pick' (s := Q.filter (G.Adj b)) (by unfold dS at hb2; omega)
      exact no_both_PQ hPQ hBA hP6 comA hfree hbo ha (Finset.mem_filter.mp hv).1
        hab.symm (Finset.mem_filter.mp hv).2
    · obtain ⟨hao, ha2⟩ := mQ2 a ha
      obtain ⟨v, hv⟩ := pick' (s := Q.filter (G.Adj a)) (by unfold dS at ha2; omega)
      exact no_both_PQ hPQ hBA hP6 comA hfree hao hb (Finset.mem_filter.mp hv).1
        hab (Finset.mem_filter.mp hv).2
    · obtain ⟨hao, ha2⟩ := mQ2 a ha
      obtain ⟨hbo, hb2⟩ := mQ2 b hb
      obtain ⟨v, hv⟩ := pick' (s := Q.filter (G.Adj a)) (by unfold dS at ha2; omega)
      obtain ⟨hvQ, hav⟩ := Finset.mem_filter.mp hv
      obtain ⟨v', hv'⟩ := pick' (s := (Q.filter (G.Adj b)).erase v) (by
        have := Finset.pred_card_le_card_erase (s := Q.filter (G.Adj b)) (a := v)
        unfold dS at hb2; omega)
      obtain ⟨hv'Q, hbv'⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase hv')
      exact no_c7_path4 hfree hao hbo hab (Finset.mem_union_right P hvQ)
        (Finset.mem_union_right P hv'Q) hav hbv'
        (pathF4Q hPQ hBA comA hvQ hv'Q (Finset.ne_of_mem_erase hv').symm)
  have hiY1 : ∀ v ∈ Y1, ∀ v' ∈ Y1, ¬ G.Adj v v' := by
    intro a ha b hb hab
    rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
    · exact iQ a ha b hb hab
    · obtain ⟨hbo, hb2⟩ := mP2 b hb
      obtain ⟨u, hu⟩ := pick' (s := P.filter (G.Adj b)) (by unfold dS at hb2; omega)
      exact no_both_PQ hPQ hBA hP6 comA hfree hbo (Finset.mem_filter.mp hu).1 ha
        (Finset.mem_filter.mp hu).2 hab.symm
    · obtain ⟨hao, ha2⟩ := mP2 a ha
      obtain ⟨u, hu⟩ := pick' (s := P.filter (G.Adj a)) (by unfold dS at ha2; omega)
      exact no_both_PQ hPQ hBA hP6 comA hfree hao (Finset.mem_filter.mp hu).1 hb
        (Finset.mem_filter.mp hu).2 hab
    · obtain ⟨hao, ha2⟩ := mP2 a ha
      obtain ⟨hbo, hb2⟩ := mP2 b hb
      obtain ⟨u, hu⟩ := pick' (s := P.filter (G.Adj a)) (by unfold dS at ha2; omega)
      obtain ⟨huP, hau⟩ := Finset.mem_filter.mp hu
      obtain ⟨u', hu'⟩ := pick' (s := (P.filter (G.Adj b)).erase u) (by
        have := Finset.pred_card_le_card_erase (s := P.filter (G.Adj b)) (a := u)
        unfold dS at hb2; omega)
      obtain ⟨hu'P, hbu'⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase hu')
      exact no_c7_path4 hfree hao hbo hab (Finset.mem_union_left Q huP)
        (Finset.mem_union_left Q hu'P) hau hbu'
        (pathF4P hPQ hP6 comA huP hu'P (Finset.ne_of_mem_erase hu').symm)
  have hK3 : ∀ x ∈ X1, ∀ y ∈ Y1, Path3 G (P ∪ Q) x y := by
    intro x hx y hy
    rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
    · exact pathF3 hPQ hBA comA hx hy
    · obtain ⟨hyo, hy2⟩ := mP2 y hy
      obtain ⟨u', hu'⟩ := pick' (s := (P.filter (G.Adj y)).erase x) (by
        have := Finset.pred_card_le_card_erase (s := P.filter (G.Adj y)) (a := x)
        unfold dS at hy2; omega)
      have hu'x := Finset.ne_of_mem_erase hu'
      obtain ⟨hu'P, hyu'⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase hu')
      obtain ⟨v, hv⟩ := pick' (s := Q.filter (fun z => G.Adj x z ∧ G.Adj u' z)) (by
        have := comA x hx u' hu'P hu'x.symm; omega)
      obtain ⟨hvQ, hxv, hu'v⟩ := Finset.mem_filter.mp hv
      refine ⟨v, u', Finset.mem_union_right P hvQ, Finset.mem_union_left Q hu'P, ?_, hxv, hu'v.symm, hyu'.symm⟩
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
      exact ⟨⟨nePQ hPQ hx hvQ, hu'x.symm, fun e => hyo (Finset.mem_union_left Q (e ▸ hx))⟩,
        ⟨(nePQ hPQ hu'P hvQ).symm, fun e => hyo (Finset.mem_union_right P (e ▸ hvQ))⟩,
        fun e => hyo (Finset.mem_union_left Q (e ▸ hu'P)), not_false⟩
    · obtain ⟨hxo, hx2⟩ := mQ2 x hx
      obtain ⟨v', hv'⟩ := pick' (s := (Q.filter (G.Adj x)).erase y) (by
        have := Finset.pred_card_le_card_erase (s := Q.filter (G.Adj x)) (a := y)
        unfold dS at hx2; omega)
      have hv'y := Finset.ne_of_mem_erase hv'
      obtain ⟨hv'Q, hxv'⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase hv')
      obtain ⟨u, hu⟩ := pick' (s := P.filter (fun z => G.Adj z v' ∧ G.Adj z y)) (by
        have := comB hBA hP6 v' hv'Q y hy; omega)
      obtain ⟨huP, huv', huy⟩ := Finset.mem_filter.mp hu
      refine ⟨v', u, Finset.mem_union_right P hv'Q, Finset.mem_union_left Q huP, ?_, hxv', huv'.symm, huy⟩
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
      exact ⟨⟨fun e => hxo (Finset.mem_union_right P (e ▸ hv'Q)),
          fun e => hxo (Finset.mem_union_left Q (e ▸ huP)),
          fun e => hxo (Finset.mem_union_right P (e ▸ hy))⟩,
        ⟨(nePQ hPQ huP hv'Q).symm, hv'y⟩, nePQ hPQ huP hy, not_false⟩
    · obtain ⟨hxo, hx2⟩ := mQ2 x hx
      obtain ⟨hyo, hy2⟩ := mP2 y hy
      have hxy : x ≠ y := fun e => Finset.disjoint_left.mp hdQ2P2 hx (e ▸ hy)
      obtain ⟨v, hv⟩ := pick' (s := Q.filter (G.Adj x)) (by unfold dS at hx2; omega)
      obtain ⟨hvQ, hxv⟩ := Finset.mem_filter.mp hv
      obtain ⟨u, huP, hvu, hyu⟩ := comPQ_ex hBA hP6 hvQ hy2
      refine ⟨v, u, Finset.mem_union_right P hvQ, Finset.mem_union_left Q huP, ?_, hxv, hvu, hyu.symm⟩
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
      exact ⟨⟨fun e => hxo (Finset.mem_union_right P (e ▸ hvQ)),
          fun e => hxo (Finset.mem_union_left Q (e ▸ huP)), hxy⟩,
        ⟨(nePQ hPQ huP hvQ).symm, fun e => hyo (Finset.mem_union_right P (e ▸ hvQ))⟩,
        fun e => hyo (Finset.mem_union_left Q (e ▸ huP)), not_false⟩
  have hK4X_uq : ∀ u ∈ P, ∀ q ∈ Q2, Path4 G (P ∪ Q) u q := by
    intro u hu q hq
    obtain ⟨hqo, hq2⟩ := mQ2 q hq
    obtain ⟨v, hv⟩ := pick' (s := Q.filter (G.Adj q)) (by unfold dS at hq2; omega)
    obtain ⟨hvQ, hqv⟩ := Finset.mem_filter.mp hv
    obtain ⟨x1, x2, hx1, hx2, hnd, e1, e2, e3⟩ := pathF3 hPQ hBA comA hu hvQ
    refine ⟨x1, x2, v, hx1, hx2, Finset.mem_union_right P hvQ, ?_, e1, e2, e3, hqv.symm⟩
    have : [q, v, x2, x1, u].Nodup := by
      rw [List.nodup_cons]
      refine ⟨?_, List.nodup_reverse.mpr hnd⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun e => hqo (Finset.mem_union_right P (e ▸ hvQ)), fun e => hqo (e ▸ hx2),
        fun e => hqo (e ▸ hx1), fun e => hqo (Finset.mem_union_left Q (e ▸ hu))⟩
    exact List.nodup_reverse.mpr this
  have hK4X : ∀ x ∈ X1, ∀ x' ∈ X1, x ≠ x' → Path4 G (P ∪ Q) x x' := by
    intro x hx x' hx' hne
    rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hx' with hx' | hx'
    · exact pathF4P hPQ hP6 comA hx hx' hne
    · exact hK4X_uq x hx x' hx'
    · exact (hK4X_uq x' hx' x hx).symm
    · obtain ⟨hxo, hx2⟩ := mQ2 x hx
      obtain ⟨hx'o, hx'2⟩ := mQ2 x' hx'
      obtain ⟨v, hv⟩ := pick' (s := Q.filter (G.Adj x)) (by unfold dS at hx2; omega)
      obtain ⟨hvQ, hxv⟩ := Finset.mem_filter.mp hv
      obtain ⟨v', hv'⟩ := pick' (s := (Q.filter (G.Adj x')).erase v) (by
        have := Finset.pred_card_le_card_erase (s := Q.filter (G.Adj x')) (a := v)
        unfold dS at hx'2; omega)
      have hv'v := Finset.ne_of_mem_erase hv'
      obtain ⟨hv'Q, hx'v'⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase hv')
      obtain ⟨u, hu⟩ := pick' (s := P.filter (fun z => G.Adj z v ∧ G.Adj z v')) (by
        have := comB hBA hP6 v hvQ v' hv'Q; omega)
      obtain ⟨huP, huv, huv'⟩ := Finset.mem_filter.mp hu
      refine ⟨v, u, v', Finset.mem_union_right P hvQ, Finset.mem_union_left Q huP,
        Finset.mem_union_right P hv'Q, ?_, hxv, huv.symm, huv', hx'v'.symm⟩
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
      exact ⟨⟨fun e => hxo (Finset.mem_union_right P (e ▸ hvQ)),
          fun e => hxo (Finset.mem_union_left Q (e ▸ huP)),
          fun e => hxo (Finset.mem_union_right P (e ▸ hv'Q)), hne⟩,
        ⟨(nePQ hPQ huP hvQ).symm, hv'v.symm, fun e => hx'o (Finset.mem_union_right P (e ▸ hvQ))⟩,
        ⟨nePQ hPQ huP hv'Q, fun e => hx'o (Finset.mem_union_left Q (e ▸ huP))⟩,
        fun e => hx'o (Finset.mem_union_right P (e ▸ hv'Q)), not_false⟩
  have hK4Y_vp : ∀ v ∈ Q, ∀ p ∈ P2, Path4 G (P ∪ Q) v p := by
    intro v hv p hp
    obtain ⟨hpo, hp2⟩ := mP2 p hp
    obtain ⟨u, hu⟩ := pick' (s := P.filter (G.Adj p)) (by unfold dS at hp2; omega)
    obtain ⟨huP, hpu⟩ := Finset.mem_filter.mp hu
    obtain ⟨x1, x2, hx1, hx2, hnd, e1, e2, e3⟩ := (pathF3 hPQ hBA comA huP hv).symm
    refine ⟨x1, x2, u, hx1, hx2, Finset.mem_union_left Q huP, ?_, e1, e2, e3, hpu.symm⟩
    have : [p, u, x2, x1, v].Nodup := by
      rw [List.nodup_cons]
      refine ⟨?_, List.nodup_reverse.mpr hnd⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun e => hpo (Finset.mem_union_left Q (e ▸ huP)), fun e => hpo (e ▸ hx2),
        fun e => hpo (e ▸ hx1), fun e => hpo (Finset.mem_union_right P (e ▸ hv))⟩
    exact List.nodup_reverse.mpr this
  have hK4Y : ∀ y ∈ Y1, ∀ y' ∈ Y1, y ≠ y' → Path4 G (P ∪ Q) y y' := by
    intro y hy y' hy' hne
    rcases Finset.mem_union.mp hy with hy | hy <;> rcases Finset.mem_union.mp hy' with hy' | hy'
    · exact pathF4Q hPQ hBA comA hy hy' hne
    · exact hK4Y_vp y hy y' hy'
    · exact (hK4Y_vp y' hy' y hy).symm
    · obtain ⟨hyo, hy2⟩ := mP2 y hy
      obtain ⟨hy'o, hy'2⟩ := mP2 y' hy'
      obtain ⟨u, hu⟩ := pick' (s := P.filter (G.Adj y)) (by unfold dS at hy2; omega)
      obtain ⟨huP, hyu⟩ := Finset.mem_filter.mp hu
      obtain ⟨u', hu'⟩ := pick' (s := (P.filter (G.Adj y')).erase u) (by
        have := Finset.pred_card_le_card_erase (s := P.filter (G.Adj y')) (a := u)
        unfold dS at hy'2; omega)
      have hu'u := Finset.ne_of_mem_erase hu'
      obtain ⟨hu'P, hy'u'⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase hu')
      obtain ⟨v, hv⟩ := pick' (s := Q.filter (fun z => G.Adj u z ∧ G.Adj u' z)) (by
        have := comA u huP u' hu'P hu'u.symm; omega)
      obtain ⟨hvQ, huv, hu'v⟩ := Finset.mem_filter.mp hv
      refine ⟨u, v, u', Finset.mem_union_left Q huP, Finset.mem_union_right P hvQ,
        Finset.mem_union_left Q hu'P, ?_, hyu, huv, hu'v.symm, hy'u'.symm⟩
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
      exact ⟨⟨fun e => hyo (Finset.mem_union_left Q (e ▸ huP)),
          fun e => hyo (Finset.mem_union_right P (e ▸ hvQ)),
          fun e => hyo (Finset.mem_union_left Q (e ▸ hu'P)), hne⟩,
        ⟨nePQ hPQ huP hvQ, hu'u.symm, fun e => hy'o (Finset.mem_union_left Q (e ▸ huP))⟩,
        ⟨(nePQ hPQ hu'P hvQ).symm, fun e => hy'o (Finset.mem_union_right P (e ▸ hvQ))⟩,
        fun e => hy'o (Finset.mem_union_left Q (e ▸ hu'P)), not_false⟩
  have hK5 : ∀ x ∈ X1, ∀ y ∈ Y1, Path5 G (P ∪ Q) x y := by
    intro x hx y hy
    rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
    · exact pathF5 hPQ hBA hP6 comA hx hy
    · obtain ⟨hyo, hy2⟩ := mP2 y hy
      obtain ⟨u', hu'⟩ := pick' (s := (P.filter (G.Adj y)).erase x) (by
        have := Finset.pred_card_le_card_erase (s := P.filter (G.Adj y)) (a := x)
        unfold dS at hy2; omega)
      have hu'x := Finset.ne_of_mem_erase hu'
      obtain ⟨hu'P, hyu'⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase hu')
      obtain ⟨x1, x2, x3, hx1, hx2, hx3, hnd, e1, e2, e3, e4⟩ := pathF4P hPQ hP6 comA hx hu'P hu'x.symm
      refine ⟨x1, x2, x3, u', hx1, hx2, hx3, Finset.mem_union_left Q hu'P, ?_, e1, e2, e3, e4, hyu'.symm⟩
      have : [y, u', x3, x2, x1, x].Nodup := by
        rw [List.nodup_cons]
        refine ⟨?_, List.nodup_reverse.mpr hnd⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨fun e => hyo (Finset.mem_union_left Q (e ▸ hu'P)), fun e => hyo (e ▸ hx3),
          fun e => hyo (e ▸ hx2), fun e => hyo (e ▸ hx1), fun e => hyo (Finset.mem_union_left Q (e ▸ hx))⟩
      exact List.nodup_reverse.mpr this
    · obtain ⟨hxo, hx2⟩ := mQ2 x hx
      obtain ⟨v', hv'⟩ := pick' (s := (Q.filter (G.Adj x)).erase y) (by
        have := Finset.pred_card_le_card_erase (s := Q.filter (G.Adj x)) (a := y)
        unfold dS at hx2; omega)
      have hv'y := Finset.ne_of_mem_erase hv'
      obtain ⟨hv'Q, hxv'⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase hv')
      obtain ⟨x1, x2, x3, hx1, hx2, hx3, hnd, e1, e2, e3, e4⟩ := pathF4Q hPQ hBA comA hv'Q hy hv'y
      refine ⟨v', x1, x2, x3, Finset.mem_union_right P hv'Q, hx1, hx2, hx3, ?_, hxv', e1, e2, e3, e4⟩
      rw [List.nodup_cons]
      refine ⟨?_, hnd⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun e => hxo (Finset.mem_union_right P (e ▸ hv'Q)), fun e => hxo (e ▸ hx1),
        fun e => hxo (e ▸ hx2), fun e => hxo (e ▸ hx3), fun e => hxo (Finset.mem_union_right P (e ▸ hy))⟩
    · obtain ⟨hxo, hx2⟩ := mQ2 x hx
      obtain ⟨hyo, hy2⟩ := mP2 y hy
      have hxy : x ≠ y := fun e => Finset.disjoint_left.mp hdQ2P2 hx (e ▸ hy)
      obtain ⟨v, hv⟩ := pick' (s := Q.filter (G.Adj x)) (by unfold dS at hx2; omega)
      obtain ⟨hvQ, hxv⟩ := Finset.mem_filter.mp hv
      obtain ⟨u, hu⟩ := pick' (s := P.filter (G.Adj y)) (by unfold dS at hy2; omega)
      obtain ⟨huP, hyu⟩ := Finset.mem_filter.mp hu
      obtain ⟨x1, x2, hx1, hx2, hnd, e1, e2, e3⟩ := (pathF3 hPQ hBA comA huP hvQ).symm
      refine ⟨v, x1, x2, u, Finset.mem_union_right P hvQ, hx1, hx2, Finset.mem_union_left Q huP, ?_,
        hxv, e1, e2, e3, hyu.symm⟩
      have hnd1 : [y, u, x2, x1, v].Nodup := by
        rw [List.nodup_cons]
        refine ⟨?_, List.nodup_reverse.mpr hnd⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨fun e => hyo (Finset.mem_union_left Q (e ▸ huP)), fun e => hyo (e ▸ hx2),
          fun e => hyo (e ▸ hx1), fun e => hyo (Finset.mem_union_right P (e ▸ hvQ))⟩
      have hnd2 : [x, v, x1, x2, u, y].Nodup := by
        rw [List.nodup_cons]
        refine ⟨?_, List.nodup_reverse.mpr hnd1⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨fun e => hxo (Finset.mem_union_right P (e ▸ hvQ)), fun e => hxo (e ▸ hx1),
          fun e => hxo (e ▸ hx2), fun e => hxo (Finset.mem_union_left Q (e ▸ huP)), hxy⟩
      exact hnd2
  exact ⟨hdXY, hiX1, hiY1, hK3, hK4X, hK4Y, hK5⟩
omit [Fintype V] in
theorem rob_absorb {P Q Q2 P2 Lstar : Finset V}
    (hQ8 : 8 ≤ Q.card) (hmiss1 : ∀ u ∈ P, Q.card - dS G Q u ≤ 1)
    (comA : ∀ u ∈ P, ∀ u' ∈ P, u ≠ u' → 8 ≤ (Q.filter (fun y => G.Adj u y ∧ G.Adj u' y)).card)
    (hQ2 : ∀ q ∈ Q2, 2 ≤ dS G Q q)
    (hdPQ2 : Disjoint P Q2)
    (hfree : ¬ cycleGraph 7 ⊑ G)
    (hdX1Y1 : Disjoint (P ∪ Q2) (Q ∪ P2))
    (hiX1 : ∀ u ∈ P ∪ Q2, ∀ u' ∈ P ∪ Q2, ¬ G.Adj u u')
    (hiY1 : ∀ v ∈ Q ∪ P2, ∀ v' ∈ Q ∪ P2, ¬ G.Adj v v')
    (hK3 : ∀ x ∈ P ∪ Q2, ∀ y ∈ Q ∪ P2, Path3 G (P ∪ Q) x y)
    (hK4X : ∀ x ∈ P ∪ Q2, ∀ x' ∈ P ∪ Q2, x ≠ x' → Path4 G (P ∪ Q) x x')
    (hK4Y : ∀ y ∈ Q ∪ P2, ∀ y' ∈ Q ∪ P2, y ≠ y' → Path4 G (P ∪ Q) y y')
    (hK5 : ∀ x ∈ P ∪ Q2, ∀ y ∈ Q ∪ P2, Path5 G (P ∪ Q) x y)
    (R1 : Rob G (P ∪ Q2) (Q ∪ P2))
    (hL_wit : ∀ ℓ ∈ Lstar, ℓ ∉ (P ∪ Q2) ∪ (Q ∪ P2) ∧ (∃ u ∈ P, G.Adj ℓ u) ∧ (∃ q ∈ Q2, G.Adj ℓ q)) :
    Rob G (P ∪ Q2) ((Q ∪ P2) ∪ Lstar) := by
  set X1 := P ∪ Q2
  set Y1 := Q ∪ P2
  have hPQ_sub_K1 : P ∪ Q ⊆ X1 ∪ Y1 := by
    intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ h)
  have comUQ : ∀ u ∈ P, ∀ x ∈ X1, ∃ β ∈ Q, G.Adj u β ∧ G.Adj x β := by
    intro u hu x hx
    rcases Finset.mem_union.mp hx with hxP | hxQ2
    · by_cases hux : u = x
      · subst hux
        obtain ⟨β, hβ⟩ := pick' (s := Q.filter (G.Adj u)) (by
          have := hmiss1 u hu; unfold dS at this; omega)
        exact ⟨β, (Finset.mem_filter.mp hβ).1, (Finset.mem_filter.mp hβ).2, (Finset.mem_filter.mp hβ).2⟩
      · obtain ⟨β, hβ⟩ := pick' (s := Q.filter (fun y => G.Adj u y ∧ G.Adj x y)) (by
          have := comA u hu x hxP hux; omega)
        exact ⟨β, (Finset.mem_filter.mp hβ).1, (Finset.mem_filter.mp hβ).2.1, (Finset.mem_filter.mp hβ).2.2⟩
    · have hq2 : 2 ≤ dS G Q x := hQ2 x hxQ2
      have hsub : Q.filter (G.Adj x) ⊆ Q.filter (fun β => G.Adj u β ∧ G.Adj x β) ∪
          Q.filter (fun β => ¬ G.Adj u β) := by
        intro β hβ
        simp only [Finset.mem_union, Finset.mem_filter] at hβ ⊢
        by_cases h : G.Adj u β <;> simp_all
      have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have e1 := fsplit' Q (G.Adj u)
      change dS G Q u + _ = _ at e1
      have hm := hmiss1 u hu
      unfold dS at hq2 hm e1
      obtain ⟨β, hβ⟩ := pick' (s := Q.filter (fun β => G.Adj u β ∧ G.Adj x β)) (by omega)
      exact ⟨β, (Finset.mem_filter.mp hβ).1, (Finset.mem_filter.mp hβ).2.1, (Finset.mem_filter.mp hβ).2.2⟩
  have hd_X1_YL : Disjoint X1 (Y1 ∪ Lstar) := by
    rw [Finset.disjoint_union_right]
    refine ⟨hdX1Y1, Finset.disjoint_left.mpr (fun w hwX hwL =>
      (hL_wit w hwL).1 (Finset.mem_union_left Y1 hwX))⟩
  have hiYL : ∀ v ∈ Y1 ∪ Lstar, ∀ v' ∈ Y1 ∪ Lstar, ¬ G.Adj v v' := by
    intro a ha b hb hab
    rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
    · exact hiY1 a ha b hb hab
    · obtain ⟨hbo, ⟨u, huP, hbu⟩, -⟩ := hL_wit b hb
      exact R1.m5 b hbo u (Finset.mem_union_left Q2 huP) a ha hbu hab.symm
    · obtain ⟨hao, ⟨u, huP, hau⟩, -⟩ := hL_wit a ha
      exact R1.m5 a hao u (Finset.mem_union_left Q2 huP) b hb hau hab
    · obtain ⟨hao, ⟨u, huP, hau⟩, -⟩ := hL_wit a ha
      obtain ⟨hbo, ⟨u', hu'P, hbu'⟩, ⟨q', hq'Q2, hbq'⟩⟩ := hL_wit b hb
      by_cases huu' : u = u'
      · have hne : u ≠ q' := fun e => Finset.disjoint_left.mp hdPQ2 huP (e ▸ hq'Q2)
        exact R1.m4X a b hao hbo hab u (Finset.mem_union_left Q2 huP)
          q' (Finset.mem_union_right P hq'Q2) hne hau hbq'
      · exact R1.m4X a b hao hbo hab u (Finset.mem_union_left Q2 huP)
          u' (Finset.mem_union_left Q2 hu'P) huu' hau hbu'
  have hK1_sub_KL : X1 ∪ Y1 ⊆ X1 ∪ (Y1 ∪ Lstar) :=
    Finset.union_subset_union_right Finset.subset_union_left
  have hPQ_sub_KL : P ∪ Q ⊆ X1 ∪ (Y1 ∪ Lstar) := hPQ_sub_K1.trans hK1_sub_KL
  refine rob_of_paths hd_X1_YL hiX1 hiYL hfree ?_ ?_ ?_ ?_
  · intro x hx y hy
    rcases Finset.mem_union.mp hy with hy | hℓ
    · exact (hK3 x hx y hy).mono hPQ_sub_KL
    · obtain ⟨hℓo, ⟨u, huP, hℓu⟩, ⟨q, hqQ2, hℓq⟩⟩ := hL_wit y hℓ
      have huX : u ∈ X1 := Finset.mem_union_left Q2 huP
      have hqX : q ∈ X1 := Finset.mem_union_right P hqQ2
      by_cases hxu : x = u
      · subst hxu
        obtain ⟨β, hβQ, huβ, hqβ⟩ := comUQ x huP q hqX
        have hβY : β ∈ Y1 := Finset.mem_union_left P2 hβQ
        refine ⟨β, q, hK1_sub_KL (Finset.mem_union_right X1 hβY),
          hK1_sub_KL (Finset.mem_union_left Y1 hqX), ?_, huβ, hqβ.symm, hℓq.symm⟩
        have hxq : x ≠ q := fun e => Finset.disjoint_left.mp hdPQ2 huP (e ▸ hqQ2)
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
        exact ⟨⟨fun e => Finset.disjoint_left.mp hdX1Y1 huX (e ▸ hβY), hxq,
            fun e => hℓo (Finset.mem_union_left Y1 (e ▸ huX))⟩,
          ⟨fun e => Finset.disjoint_left.mp hdX1Y1 hqX (e ▸ hβY),
            fun e => hℓo (Finset.mem_union_right X1 (e ▸ hβY))⟩,
          fun e => hℓo (Finset.mem_union_left Y1 (e ▸ hqX)), not_false⟩
      · obtain ⟨β, hβQ, huβ, hxβ⟩ := comUQ u huP x hx
        have hβY : β ∈ Y1 := Finset.mem_union_left P2 hβQ
        refine ⟨β, u, hK1_sub_KL (Finset.mem_union_right X1 hβY),
          hK1_sub_KL (Finset.mem_union_left Y1 huX), ?_, hxβ, huβ.symm, hℓu.symm⟩
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
        exact ⟨⟨fun e => Finset.disjoint_left.mp hdX1Y1 hx (e ▸ hβY), hxu,
            fun e => hℓo (Finset.mem_union_left Y1 (e ▸ hx))⟩,
          ⟨fun e => Finset.disjoint_left.mp hdX1Y1 huX (e ▸ hβY),
            fun e => hℓo (Finset.mem_union_right X1 (e ▸ hβY))⟩,
          fun e => hℓo (Finset.mem_union_left Y1 (e ▸ huX)), not_false⟩
  · intro x hx x' hx' hne
    exact (hK4X x hx x' hx' hne).mono hPQ_sub_KL
  · have h4_yℓ : ∀ y ∈ Y1, ∀ ℓ ∈ Lstar, Path4 G (X1 ∪ (Y1 ∪ Lstar)) y ℓ := by
      intro y hy ℓ hℓ
      obtain ⟨hℓo, ⟨u, huP, hℓu⟩, -⟩ := hL_wit ℓ hℓ
      have huX : u ∈ X1 := Finset.mem_union_left Q2 huP
      obtain ⟨x1, x2, hx1, hx2, hnd, e1, e2, e3⟩ := (hK3 u huX y hy).symm
      refine ⟨x1, x2, u, hPQ_sub_KL hx1, hPQ_sub_KL hx2, hK1_sub_KL (Finset.mem_union_left Y1 huX),
        ?_, e1, e2, e3, hℓu.symm⟩
      have : [ℓ, u, x2, x1, y].Nodup := by
        rw [List.nodup_cons]
        refine ⟨?_, List.nodup_reverse.mpr hnd⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨fun e => hℓo (Finset.mem_union_left Y1 (e ▸ huX)), fun e => hℓo (hPQ_sub_K1 (e ▸ hx2)),
          fun e => hℓo (hPQ_sub_K1 (e ▸ hx1)), fun e => hℓo (Finset.mem_union_right X1 (e ▸ hy))⟩
      exact List.nodup_reverse.mpr this
    intro a ha b hb hne
    rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
    · exact (hK4Y a ha b hb hne).mono hPQ_sub_KL
    · exact h4_yℓ a ha b hb
    · exact (h4_yℓ b hb a ha).symm
    · obtain ⟨hao, ⟨u, huP, hau⟩, -⟩ := hL_wit a ha
      obtain ⟨hbo, ⟨u', hu'P, hbu'⟩, ⟨q', hq'Q2, hbq'⟩⟩ := hL_wit b hb
      have huX : u ∈ X1 := Finset.mem_union_left Q2 huP
      have hp' : ∃ p' ∈ X1, p' ≠ u ∧ G.Adj b p' := by
        by_cases h : u' = u
        · exact ⟨q', Finset.mem_union_right P hq'Q2,
            fun e => Finset.disjoint_left.mp hdPQ2 huP (e ▸ hq'Q2), hbq'⟩
        · exact ⟨u', Finset.mem_union_left Q2 hu'P, h, hbu'⟩
      obtain ⟨p', hp'X, hp'u, hbp'⟩ := hp'
      obtain ⟨β, hβQ, huβ, hp'β⟩ := comUQ u huP p' hp'X
      have hβY : β ∈ Y1 := Finset.mem_union_left P2 hβQ
      refine ⟨u, β, p', hK1_sub_KL (Finset.mem_union_left Y1 huX),
        hK1_sub_KL (Finset.mem_union_right X1 hβY),
        hK1_sub_KL (Finset.mem_union_left Y1 hp'X), ?_, hau, huβ, hp'β.symm, hbp'.symm⟩
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
      exact ⟨⟨fun e => hao (Finset.mem_union_left Y1 (e ▸ huX)),
          fun e => hao (Finset.mem_union_right X1 (e ▸ hβY)),
          fun e => hao (Finset.mem_union_left Y1 (e ▸ hp'X)), hne⟩,
        ⟨fun e => Finset.disjoint_left.mp hdX1Y1 huX (e ▸ hβY), hp'u.symm,
          fun e => hbo (Finset.mem_union_left Y1 (e ▸ huX))⟩,
        ⟨fun e => Finset.disjoint_left.mp hdX1Y1 hp'X (e ▸ hβY),
          fun e => hbo (Finset.mem_union_right X1 (e ▸ hβY))⟩,
        fun e => hbo (Finset.mem_union_left Y1 (e ▸ hp'X)), not_false⟩
  · intro x hx y hy
    rcases Finset.mem_union.mp hy with hy | hℓ
    · exact (hK5 x hx y hy).mono hPQ_sub_KL
    · obtain ⟨hℓo, ⟨u, huP, hℓu⟩, ⟨q, hqQ2, hℓq⟩⟩ := hL_wit y hℓ
      have hp : ∃ p ∈ X1, p ≠ x ∧ G.Adj y p := by
        by_cases h : u = x
        · exact ⟨q, Finset.mem_union_right P hqQ2,
            fun e => Finset.disjoint_left.mp hdPQ2 huP (h ▸ e ▸ hqQ2), hℓq⟩
        · exact ⟨u, Finset.mem_union_left Q2 huP, h, hℓu⟩
      obtain ⟨p, hpX, hpx, hyp⟩ := hp
      obtain ⟨x1, x2, x3, hx1, hx2, hx3, hnd, e1, e2, e3, e4⟩ := hK4X x hx p hpX hpx.symm
      refine ⟨x1, x2, x3, p, hPQ_sub_KL hx1, hPQ_sub_KL hx2, hPQ_sub_KL hx3,
        hK1_sub_KL (Finset.mem_union_left Y1 hpX), ?_, e1, e2, e3, e4, hyp.symm⟩
      have : [y, p, x3, x2, x1, x].Nodup := by
        rw [List.nodup_cons]
        refine ⟨?_, List.nodup_reverse.mpr hnd⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨fun e => hℓo (Finset.mem_union_left Y1 (e ▸ hpX)),
          fun e => hℓo (hPQ_sub_K1 (e ▸ hx3)), fun e => hℓo (hPQ_sub_K1 (e ▸ hx2)),
          fun e => hℓo (hPQ_sub_K1 (e ▸ hx1)), fun e => hℓo (Finset.mem_union_left Y1 (e ▸ hx))⟩
      exact List.nodup_reverse.mpr this
omit [Fintype V] in
theorem pos_contra {X1 Y1 W Lstar : Finset V} {f : V → ℕ} {b p2 : ℕ}
    (hb8 : 8 ≤ b) (hb9 : b ≤ 9) (hPL : b + p2 + Lstar.card ≤ 9)
    {w1 w2 w3 : V} (hw1W : w1 ∈ W) (hw2W : w2 ∈ W) (hw3W : w3 ∈ W)
    (h21 : w2 ≠ w1) (h31 : w3 ≠ w1) (h32 : w3 ≠ w2)
    (hatt_split : ∀ w ∈ W, dS G (X1 ∪ Y1) w = dS G X1 w + dS G Y1 w ∧
      (dS G X1 w = 0 ∨ dS G Y1 w = 0))
    (ha_le : ∀ w ∈ W, dS G X1 w ≤ 4 ∧ (w ∉ Lstar → dS G X1 w ≤ 3))
    (hc_le : ∀ w ∈ W, dS G Y1 w ≤ 1 + p2)
    (no_adj_X : ∀ u ∈ W, ∀ v ∈ W, 2 ≤ dS G X1 u → 1 ≤ dS G X1 v → ¬ G.Adj u v)
    (hfw1 : f w1 ≤ dS G (X1 ∪ Y1) w1)
    (hfw2 : f w2 ≤ dS G (X1 ∪ Y1) w2 + if G.Adj w2 w1 then 1 else 0)
    (hfw3 : f w3 ≤ dS G (X1 ∪ Y1) w3 + (if G.Adj w3 w1 then 1 else 0) +
      (if G.Adj w3 w2 then 1 else 0))
    (hD3 : (5 - f w1) + (5 - f w2) + (5 - f w3) + 5 ≤ b) : False := by
  obtain ⟨hs1, hsp1⟩ := hatt_split w1 hw1W
  obtain ⟨hs2, hsp2⟩ := hatt_split w2 hw2W
  obtain ⟨hs3, hsp3⟩ := hatt_split w3 hw3W
  obtain ⟨ha1_4, ha1_3⟩ := ha_le w1 hw1W
  obtain ⟨ha2_4, ha2_3⟩ := ha_le w2 hw2W
  obtain ⟨ha3_4, ha3_3⟩ := ha_le w3 hw3W
  have hc1 := hc_le w1 hw1W
  have hc2 := hc_le w2 hw2W
  have hc3 := hc_le w3 hw3W
  by_cases h9 : b = 9
  · have hP2_0 : p2 = 0 := by omega
    have hL_0 : Lstar.card = 0 := by omega
    have hnL : ∀ w, w ∉ Lstar := fun w hw => by
      have := Finset.card_pos.mpr ⟨w, hw⟩; omega
    have ha1 := ha1_3 (hnL w1)
    have ha2 := ha2_3 (hnL w2)
    have ha3 := ha3_3 (hnL w3)
    by_cases h1 : dS G X1 w1 ≤ 1
    · rcases hsp1 with h | h <;> rcases hsp2 with h' | h' <;> split_ifs at hfw2 <;> omega
    · have h1ge : 2 ≤ dS G X1 w1 := by omega
      by_cases h2 : 1 ≤ dS G X1 w2
      · have hna21 : ¬ G.Adj w2 w1 := fun e => no_adj_X w1 hw1W w2 hw2W h1ge h2 e.symm
        simp only [hna21, if_false] at hfw2
        have h2ge : 2 ≤ dS G X1 w2 := by rcases hsp2 with h | h <;> omega
        by_cases h3 : 1 ≤ dS G X1 w3
        · have hna31 : ¬ G.Adj w3 w1 := fun e => no_adj_X w1 hw1W w3 hw3W h1ge h3 e.symm
          have hna32 : ¬ G.Adj w3 w2 := fun e => no_adj_X w2 hw2W w3 hw3W h2ge h3 e.symm
          simp only [hna31, hna32, if_false] at hfw3
          rcases hsp1 with h | h <;> rcases hsp2 with h' | h' <;> rcases hsp3 with h'' | h'' <;> omega
        · rcases hsp1 with h | h <;> rcases hsp2 with h' | h' <;> rcases hsp3 with h'' | h'' <;>
            split_ifs at hfw3 <;> omega
      · rcases hsp1 with h | h <;> rcases hsp2 with h' | h' <;> split_ifs at hfw2 <;> omega
  · have hb8eq : b = 8 := by omega
    have hP2L1 : p2 + Lstar.card ≤ 1 := by omega
    have hL_uniq : ∀ u ∈ Lstar, ∀ v ∈ Lstar, u = v := Finset.card_le_one.mp (by omega)
    have hL_noP2 : ∀ u ∈ Lstar, p2 = 0 := fun u hu => by
      have := Finset.card_pos.mpr ⟨u, hu⟩; omega
    by_cases h1lt : dS G (X1 ∪ Y1) w1 ≤ 1
    · omega
    by_cases h1eq2 : dS G (X1 ∪ Y1) w1 = 2
    · have hadj21 : G.Adj w2 w1 := by
        by_contra hna
        simp only [hna, if_false] at hfw2
        rcases hsp2 with h | h <;> omega
      have hw2L : w2 ∈ Lstar := by
        by_contra hnot
        have := ha2_3 hnot
        rcases hsp2 with h | h <;> split_ifs at hfw2 <;> omega
      have hP2_0 := hL_noP2 w2 hw2L
      have ha2_ge2 : 2 ≤ dS G X1 w2 := by
        rcases hsp2 with h | h <;> split_ifs at hfw2 <;> omega
      have ha1_ge1 : 1 ≤ dS G X1 w1 := by rcases hsp1 with h | h <;> omega
      exact no_adj_X w2 hw2W w1 hw1W ha2_ge2 ha1_ge1 hadj21
    · have ha1_ge3 : 3 ≤ dS G X1 w1 := by rcases hsp1 with h | h <;> omega
      by_cases h2pos : 1 ≤ dS G X1 w2
      · have hna21 : ¬ G.Adj w2 w1 := fun e => no_adj_X w1 hw1W w2 hw2W (by omega) h2pos e.symm
        simp only [hna21, if_false] at hfw2
        by_cases h1L : w1 ∈ Lstar
        · have hP2_0 := hL_noP2 w1 h1L
          have h2nL : w2 ∉ Lstar := fun h => h21 (hL_uniq w2 h w1 h1L)
          have h3nL : w3 ∉ Lstar := fun h => h31 (hL_uniq w3 h w1 h1L)
          have ha2 := ha2_3 h2nL
          have ha3 := ha3_3 h3nL
          have ha2_ge2 : 2 ≤ dS G X1 w2 := by rcases hsp2 with h | h <;> omega
          by_cases h3pos : 1 ≤ dS G X1 w3
          · have hna31 : ¬ G.Adj w3 w1 := fun e => no_adj_X w1 hw1W w3 hw3W (by omega) h3pos e.symm
            have hna32 : ¬ G.Adj w3 w2 := fun e => no_adj_X w2 hw2W w3 hw3W ha2_ge2 h3pos e.symm
            simp only [hna31, hna32, if_false] at hfw3
            rcases hsp1 with h | h <;> rcases hsp2 with h' | h' <;> rcases hsp3 with h'' | h'' <;> omega
          · rcases hsp1 with h | h <;> rcases hsp2 with h' | h' <;> rcases hsp3 with h'' | h'' <;>
              split_ifs at hfw3 <;> omega
        · have ha1 := ha1_3 h1L
          by_cases h2L : w2 ∈ Lstar
          · have hP2_0 := hL_noP2 w2 h2L
            have h3nL : w3 ∉ Lstar := fun h => h32 (hL_uniq w3 h w2 h2L)
            have ha3 := ha3_3 h3nL
            have ha2_ge2 : 2 ≤ dS G X1 w2 := by rcases hsp1 with h | h <;> rcases hsp2 with h' | h' <;> omega
            by_cases h3pos : 1 ≤ dS G X1 w3
            · have hna31 : ¬ G.Adj w3 w1 := fun e => no_adj_X w1 hw1W w3 hw3W (by omega) h3pos e.symm
              have hna32 : ¬ G.Adj w3 w2 := fun e => no_adj_X w2 hw2W w3 hw3W ha2_ge2 h3pos e.symm
              simp only [hna31, hna32, if_false] at hfw3
              rcases hsp1 with h | h <;> rcases hsp2 with h' | h' <;> rcases hsp3 with h'' | h'' <;> omega
            · rcases hsp1 with h | h <;> rcases hsp2 with h' | h' <;> rcases hsp3 with h'' | h'' <;>
                split_ifs at hfw3 <;> omega
          · have ha2 := ha2_3 h2L
            rcases hsp1 with h | h <;> rcases hsp2 with h' | h' <;> omega
      · by_cases h1L : w1 ∈ Lstar
        · have hP2_0 := hL_noP2 w1 h1L
          rcases hsp1 with h | h <;> rcases hsp2 with h' | h' <;> split_ifs at hfw2 <;> omega
        · have ha1 := ha1_3 h1L
          rcases hsp1 with h | h <;> rcases hsp2 with h' | h' <;> split_ifs at hfw2 <;> omega
end K1AndAbsorb
section Main
open Classical F7
theorem g4_low : G4.G4LowStmt := by
  intro c hc hno i P Q L cfg hP6 hQ9
  obtain ⟨hPQ, -, -, iP, iQ, hd5, hcount, h100, hnd, hmem, hfwd⟩ := cfg
  set G := c i with hGdef
  have hfree : ¬ cycleGraph 7 ⊑ G := hno i
  have hBA : ∀ v ∈ Q, 5 ≤ dS G P v := by
    intro v hv
    have h := hd5 v (Finset.mem_union_right P hv)
    change 5 ≤ dS G (P ∪ Q) v at h
    rw [dS_union hPQ] at h
    have : dS G Q v = 0 := by
      unfold dS; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact fun w hw => iQ v hv w hw
    omega
  have hcross : ((P ×ˢ Q).filter (fun p => G.Adj p.1 p.2)).card = ∑ u ∈ P, dS G Q u := by
    rw [Finset.card_filter, Finset.sum_product]
    exact Finset.sum_congr rfl (fun u _ => by rw [dS_eq_sum])
  have hmiss : ∑ u ∈ P, (Q.card - dS G Q u) + 8 ≤ Q.card := by
    have h1 : ∑ u ∈ P, (Q.card - dS G Q u) + ∑ u ∈ P, dS G Q u = 6 * Q.card := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun u _ =>
        Nat.sub_add_cancel (dS_le_card (G := G) Q u)), Finset.sum_const, hP6, smul_eq_mul]
    rw [hP6] at hcount
    have : (6 - 5) * (Q.card - 5) = Q.card - 5 := by simp
    omega
  have hQ8 : 8 ≤ Q.card := by omega
  have hmiss1 : ∀ u ∈ P, Q.card - dS G Q u ≤ 1 := by
    intro u hu
    have h1 : Q.card - dS G Q u ≤ ∑ x ∈ P, (Q.card - dS G Q x) :=
      Finset.single_le_sum (f := fun x => Q.card - dS G Q x) (fun _ _ => Nat.zero_le _) hu
    omega
  have comA : ∀ u ∈ P, ∀ u' ∈ P, u ≠ u' →
      8 ≤ (Q.filter (fun y => G.Adj u y ∧ G.Adj u' y)).card := by
    intro u hu u' hu' huu
    have hsub : Q ⊆ Q.filter (fun y => G.Adj u y ∧ G.Adj u' y) ∪
        (Q.filter (fun y => ¬ G.Adj u y) ∪ Q.filter (fun y => ¬ G.Adj u' y)) := by
      intro y hy
      simp only [Finset.mem_union, Finset.mem_filter]
      by_cases h1 : G.Adj u y <;> by_cases h2 : G.Adj u' y <;> simp_all
    have h1 := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    have e1 := fsplit' Q (G.Adj u)
    have e2 := fsplit' Q (G.Adj u')
    change dS G Q u + _ = _ at e1
    change dS G Q u' + _ = _ at e2
    have h2 : (Q.card - dS G Q u) + (Q.card - dS G Q u') ≤
        ∑ x ∈ P, (Q.card - dS G Q x) := by
      rw [← Finset.add_sum_erase P _ hu, ← Finset.add_sum_erase (P.erase u) _
        (Finset.mem_erase.mpr ⟨Ne.symm huu, hu'⟩)]
      omega
    omega
  set O := Finset.univ \ (P ∪ Q) with hOdef
  have hOeq : L.toFinset = O := by
    ext w; simp only [List.mem_toFinset, O, Finset.mem_sdiff, Finset.mem_univ, true_and]; exact hmem w
  have hOcard : O.card + Q.card = 19 := by
    rw [hOdef, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, Finset.card_union_of_disjoint hPQ, hP6]
    omega
  set f := G4.fw G (P ∪ Q) L with hfdef
  have hf_le5 : ∀ w ∈ O, f w ≤ 5 := by
    intro w hw
    have hwL : w ∈ L := (hmem w).mpr (Finset.mem_sdiff.mp hw).2
    have hidx : L.idxOf w < L.length := List.idxOf_lt_length_iff.mpr hwL
    have hget : L[L.idxOf w] = w := List.getElem_idxOf hidx
    have h := hfwd (L.idxOf w) hidx
    rw [hget] at h
    exact h
  have hD_O : ∑ w ∈ O, (5 - f w) + 5 ≤ Q.card := by
    have hcs := G4.chain_sum (G := G) (P ∪ Q) L hnd (fun w hw => (hmem w).mp hw)
    have huniv : (P ∪ Q) ∪ L.toFinset = Finset.univ := by
      rw [hOeq, hOdef, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
    rw [huniv, E2_univ, hOeq, ← hfdef] at hcs
    have hEPQ : E2 G (P ∪ Q) = 2 * ∑ u ∈ P, dS G Q u := by
      rw [Finset.union_comm, G4.E2_union_indep Q P hPQ.symm iQ, E2_zero_of_indep iP, zero_add]
    have hsum_deg : ∑ u ∈ P, dS G Q u ≤ 6 * Q.card := by
      calc ∑ u ∈ P, dS G Q u ≤ ∑ _u ∈ P, Q.card := Finset.sum_le_sum (fun u _ => dS_le_card Q u)
        _ = 6 * Q.card := by rw [Finset.sum_const, hP6, smul_eq_mul]
    have hsum5 : ∑ w ∈ O, (5 - f w) + ∑ w ∈ O, f w = 5 * O.card := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun w hw => Nat.sub_add_cancel (hf_le5 w hw)),
        Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  have hT : ∀ S : Finset (Fin 25), S.card = 13 → E2 G S ≤ 6 → False := fun S hS hE =>
    t13c c hc hno i S hS hE
  have pos_inj : ∀ {K : Finset (Fin 25)}, P ∪ Q ⊆ K →
      ∀ x, x ∉ K → ∀ y, y ∉ K → L.idxOf x = L.idxOf y → x = y := by
    intro K hsub x hx y hy heq
    have hxL : x ∈ L := (hmem x).mpr (fun h => hx (hsub h))
    have hyL : y ∈ L := (hmem y).mpr (fun h => hy (hsub h))
    have hix := List.idxOf_lt_length_iff.mpr hxL
    have hiy := List.idxOf_lt_length_iff.mpr hyL
    calc x = L[L.idxOf x] := (List.getElem_idxOf hix).symm
      _ = L[L.idxOf y] := by simp [heq]
      _ = y := List.getElem_idxOf hiy
  have fw_bound : ∀ {K : Finset (Fin 25)}, P ∪ Q ⊆ K → ∀ w, w ∉ K →
      f w ≤ dS G K w + ((Finset.univ \ K).filter (fun y => G.Adj w y ∧ L.idxOf w < L.idxOf y)).card := by
    intro K hsub w hw
    have hpart : ((P ∪ Q ∪ (L.drop (L.idxOf w + 1)).toFinset).filter (G.Adj w)) ⊆
        K.filter (G.Adj w) ∪ (Finset.univ \ K).filter (fun y => G.Adj w y ∧ L.idxOf w < L.idxOf y) := by
      intro y hy
      rw [Finset.mem_filter] at hy
      by_cases hyK : y ∈ K
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hyK, hy.2⟩)
      · apply Finset.mem_union_right
        refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyK⟩, hy.2, ?_⟩
        rcases Finset.mem_union.mp hy.1 with hPQy | hdrop
        · exact absurd (hsub hPQy) hyK
        · have hd := (G4.mem_drop_idx hnd y (L.idxOf w + 1)).mp (List.mem_toFinset.mp hdrop)
          omega
    exact (Finset.card_le_card hpart).trans (Finset.card_union_le _ _)
  have hD_sub : ∀ {K : Finset (Fin 25)}, P ∪ Q ⊆ K →
      ∑ w ∈ Finset.univ \ K, (5 - f w) ≤ 5 := by
    intro K hsub
    have hsubO : Finset.univ \ K ⊆ O := by
      intro w hw
      rw [hOdef]
      rw [Finset.mem_sdiff] at hw ⊢
      exact ⟨hw.1, fun h => hw.2 (hsub h)⟩
    have := Finset.sum_le_sum_of_subset (f := fun w => 5 - f w) hsubO
    omega
  set Q2 := O.filter (fun w => 2 ≤ dS G Q w) with hQ2def
  set P2 := O.filter (fun w => 2 ≤ dS G P w) with hP2def
  set X1 := P ∪ Q2 with hX1def
  set Y1 := Q ∪ P2 with hY1def
  obtain ⟨hdX1Y1, hiX1, hiY1, hK3, hK4X, hK4Y, hK5⟩ := k1_paths hPQ iP iQ hBA hP6 comA hfree
  have hPQ_sub_K1 : P ∪ Q ⊆ X1 ∪ Y1 := by
    intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ h)
  have hPQ_sub_K1s : P ∪ Q ⊆ Y1 ∪ X1 := by rw [Finset.union_comm Y1 X1]; exact hPQ_sub_K1
  have R1 : Rob G X1 Y1 := rob_of_paths hdX1Y1 hiX1 hiY1 hfree
    (fun x hx y hy => (hK3 x hx y hy).mono hPQ_sub_K1)
    (fun x hx x' hx' hne => (hK4X x hx x' hx' hne).mono hPQ_sub_K1)
    (fun y hy y' hy' hne => (hK4Y y hy y' hy' hne).mono hPQ_sub_K1)
    (fun x hx y hy => (hK5 x hx y hy).mono hPQ_sub_K1)
  have hX1_le9 : X1.card ≤ 9 := y_le9 R1.swap hT hfree (Fintype.card_fin 25) L.idxOf
    (pos_inj hPQ_sub_K1s) f (fw_bound hPQ_sub_K1s) (hD_sub hPQ_sub_K1s)
  have hY1_le9 : Y1.card ≤ 9 := y_le9 R1 hT hfree (Fintype.card_fin 25) L.idxOf
    (pos_inj hPQ_sub_K1) f (fw_bound hPQ_sub_K1) (hD_sub hPQ_sub_K1)
  have hdPQ2 : Disjoint P Q2 := Finset.disjoint_left.mpr (fun w hwP hwQ2 =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hwQ2).1).2 (Finset.mem_union_left Q hwP))
  have hdQP2 : Disjoint Q P2 := Finset.disjoint_left.mpr (fun w hwQ hwP2 =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hwP2).1).2 (Finset.mem_union_right P hwQ))
  have hQ2_le3 : Q2.card ≤ 3 := by
    have : X1.card = P.card + Q2.card := Finset.card_union_of_disjoint hdPQ2
    omega
  set W := Finset.univ \ (X1 ∪ Y1) with hWdef
  have hW_sub_O : W ⊆ O := fun w hw =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun h => (Finset.mem_sdiff.mp hw).2 (hPQ_sub_K1 h)⟩
  have hW_degPQ : ∀ w ∈ W, dS G P w ≤ 1 ∧ dS G Q w ≤ 1 := by
    intro w hw
    have hwO := hW_sub_O hw
    have hwK := (Finset.mem_sdiff.mp hw).2
    constructor
    · by_contra h
      exact hwK (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwO, by omega⟩)))
    · by_contra h
      exact hwK (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwO, by omega⟩)))
  set Lstar := W.filter (fun w => 1 ≤ dS G P w ∧ 1 ≤ dS G Q2 w) with hLdef
  have hL_wit : ∀ ℓ ∈ Lstar, ℓ ∉ X1 ∪ Y1 ∧ (∃ u ∈ P, G.Adj ℓ u) ∧ (∃ q ∈ Q2, G.Adj ℓ q) := by
    intro ℓ hℓ
    obtain ⟨hℓW, hℓP, hℓQ2⟩ := Finset.mem_filter.mp hℓ
    obtain ⟨u, hu⟩ := pick' (s := P.filter (G.Adj ℓ)) (by unfold dS at hℓP; omega)
    obtain ⟨q, hq⟩ := pick' (s := Q2.filter (G.Adj ℓ)) (by unfold dS at hℓQ2; omega)
    exact ⟨(Finset.mem_sdiff.mp hℓW).2,
      ⟨u, (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2⟩,
      ⟨q, (Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2⟩⟩
  have hd_Y1_L : Disjoint Y1 Lstar := Finset.disjoint_left.mpr (fun w hwY hwL =>
    (hL_wit w hwL).1 (Finset.mem_union_right X1 hwY))
  have hPQ_sub_KL : P ∪ Q ⊆ X1 ∪ (Y1 ∪ Lstar) :=
    hPQ_sub_K1.trans (Finset.union_subset_union_right Finset.subset_union_left)
  have R_abs : Rob G X1 (Y1 ∪ Lstar) := rob_absorb hQ8 hmiss1 comA
    (fun q hq => (Finset.mem_filter.mp hq).2) hdPQ2 hfree hdX1Y1 hiX1 hiY1 hK3 hK4X hK4Y hK5 R1 hL_wit
  have hYL_le9 : (Y1 ∪ Lstar).card ≤ 9 := y_le9 R_abs hT hfree (Fintype.card_fin 25) L.idxOf
    (pos_inj hPQ_sub_KL) f (fw_bound hPQ_sub_KL) (hD_sub hPQ_sub_KL)
  have hPL_bound : Q.card + P2.card + Lstar.card ≤ 9 := by
    rw [Finset.card_union_of_disjoint hd_Y1_L, Finset.card_union_of_disjoint hdQP2] at hYL_le9
    exact hYL_le9
  have hatt_split : ∀ w ∈ W, dS G (X1 ∪ Y1) w = dS G X1 w + dS G Y1 w ∧
      (dS G X1 w = 0 ∨ dS G Y1 w = 0) := by
    intro w hw
    have hwK := (Finset.mem_sdiff.mp hw).2
    refine ⟨dS_union hdX1Y1 w, ?_⟩
    by_cases ha : dS G X1 w = 0
    · exact Or.inl ha
    · exact Or.inr (noX R1.swap (by rwa [Finset.union_comm]) (by omega))
  have ha_le : ∀ w ∈ W, dS G X1 w ≤ 4 ∧ (w ∉ Lstar → dS G X1 w ≤ 3) := by
    intro w hw
    have h1 : dS G X1 w = dS G P w + dS G Q2 w := dS_union hdPQ2 w
    have h2 : dS G P w ≤ 1 := (hW_degPQ w hw).1
    have h3 : dS G Q2 w ≤ 3 := (dS_le_card Q2 w).trans hQ2_le3
    refine ⟨by omega, fun hnot => ?_⟩
    have : ¬ (1 ≤ dS G P w ∧ 1 ≤ dS G Q2 w) := fun h => hnot (Finset.mem_filter.mpr ⟨hw, h⟩)
    omega
  have hc_le : ∀ w ∈ W, dS G Y1 w ≤ 1 + P2.card := by
    intro w hw
    have h1 : dS G Y1 w = dS G Q w + dS G P2 w := dS_union hdQP2 w
    have h2 : dS G Q w ≤ 1 := (hW_degPQ w hw).2
    have h3 : dS G P2 w ≤ P2.card := dS_le_card P2 w
    omega
  have no_adj_X : ∀ u ∈ W, ∀ v ∈ W, 2 ≤ dS G X1 u → 1 ≤ dS G X1 v → ¬ G.Adj u v := by
    intro u hu v hv hu2 hv1 huv
    obtain ⟨s', hs'⟩ := pick' (s := X1.filter (G.Adj v)) (by unfold dS at hv1; omega)
    obtain ⟨hs'X, hvs'⟩ := Finset.mem_filter.mp hs'
    obtain ⟨s, hs⟩ := pick' (s := (X1.filter (G.Adj u)).erase s') (by
      have := Finset.pred_card_le_card_erase (s := X1.filter (G.Adj u)) (a := s')
      unfold dS at hu2; omega)
    obtain ⟨hsX, hus⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase hs)
    exact R1.m4X u v (Finset.mem_sdiff.mp hu).2 (Finset.mem_sdiff.mp hv).2 huv
      s hsX s' hs'X (Finset.ne_of_mem_erase hs) hus hvs'
  have hW_card : 7 ≤ W.card := by
    have hX1Y1c : (X1 ∪ Y1).card = X1.card + Y1.card := Finset.card_union_of_disjoint hdX1Y1
    rw [hWdef, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, hX1Y1c]
    omega
  obtain ⟨w1, hw1W, hmax1⟩ := Finset.exists_max_image W L.idxOf (Finset.card_pos.mp (by omega))
  set W1 := W.erase w1 with hW1def
  have hW1_card : 6 ≤ W1.card := by rw [hW1def, Finset.card_erase_of_mem hw1W]; omega
  obtain ⟨w2, hw2W1, hmax2⟩ := Finset.exists_max_image W1 L.idxOf (Finset.card_pos.mp (by omega))
  have hw2W : w2 ∈ W := Finset.mem_of_mem_erase hw2W1
  have h21 : w2 ≠ w1 := Finset.ne_of_mem_erase hw2W1
  set W2 := W1.erase w2 with hW2def
  have hW2_card : 5 ≤ W2.card := by rw [hW2def, Finset.card_erase_of_mem hw2W1]; omega
  obtain ⟨w3, hw3W2, hmax3⟩ := Finset.exists_max_image W2 L.idxOf (Finset.card_pos.mp (by omega))
  have hw3W1 : w3 ∈ W1 := Finset.mem_of_mem_erase hw3W2
  have hw3W : w3 ∈ W := Finset.mem_of_mem_erase hw3W1
  have h32 : w3 ≠ w2 := Finset.ne_of_mem_erase hw3W2
  have h31 : w3 ≠ w1 := Finset.ne_of_mem_erase hw3W1
  have hfw1 : f w1 ≤ dS G (X1 ∪ Y1) w1 := by
    have h := fw_bound hPQ_sub_K1 w1 (Finset.mem_sdiff.mp hw1W).2
    have hemp : (W.filter (fun y => G.Adj w1 y ∧ L.idxOf w1 < L.idxOf y)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro y hy ⟨_, hlt⟩
      have := hmax1 y hy; omega
    rw [← hWdef, hemp, add_zero] at h
    exact h
  have hfw2 : f w2 ≤ dS G (X1 ∪ Y1) w2 + if G.Adj w2 w1 then 1 else 0 := by
    have h := fw_bound hPQ_sub_K1 w2 (Finset.mem_sdiff.mp hw2W).2
    have hle : (W.filter (fun y => G.Adj w2 y ∧ L.idxOf w2 < L.idxOf y)).card ≤
        if G.Adj w2 w1 then 1 else 0 := by
      split_ifs with hadj
      · refine Finset.card_le_one.mpr (fun x hx y hy => ?_)
        have hxW := (Finset.mem_filter.mp hx).1
        have hyW := (Finset.mem_filter.mp hy).1
        have hx1 : x = w1 := by
          by_contra hne
          have := hmax2 x (Finset.mem_erase.mpr ⟨hne, hxW⟩)
          have := (Finset.mem_filter.mp hx).2.2; omega
        have hy1 : y = w1 := by
          by_contra hne
          have := hmax2 y (Finset.mem_erase.mpr ⟨hne, hyW⟩)
          have := (Finset.mem_filter.mp hy).2.2; omega
        exact hx1.trans hy1.symm
      · rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro y hy ⟨hay, hlt⟩
        by_cases hy1 : y = w1
        · exact hadj (hy1 ▸ hay)
        · have := hmax2 y (Finset.mem_erase.mpr ⟨hy1, hy⟩); omega
    rw [← hWdef] at h; omega
  have hfw3 : f w3 ≤ dS G (X1 ∪ Y1) w3 + (if G.Adj w3 w1 then 1 else 0) +
      (if G.Adj w3 w2 then 1 else 0) := by
    have h := fw_bound hPQ_sub_K1 w3 (Finset.mem_sdiff.mp hw3W).2
    have hsub : W.filter (fun y => G.Adj w3 y ∧ L.idxOf w3 < L.idxOf y) ⊆
        ({w1, w2} : Finset (Fin 25)).filter (G.Adj w3) := by
      intro y hy
      obtain ⟨hyW, hay, hlt⟩ := Finset.mem_filter.mp hy
      refine Finset.mem_filter.mpr ⟨?_, hay⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases hy1 : y = w1
      · exact Or.inl hy1
      · by_cases hy2 : y = w2
        · exact Or.inr hy2
        · exfalso
          have := hmax3 y (Finset.mem_erase.mpr ⟨hy2, Finset.mem_erase.mpr ⟨hy1, hyW⟩⟩)
          omega
    rw [← hWdef] at h
    have hpair : (({w1, w2} : Finset (Fin 25)).filter (G.Adj w3)).card =
        (if G.Adj w3 w1 then 1 else 0) + (if G.Adj w3 w2 then 1 else 0) := by
      change dS G {w1, w2} w3 = _
      exact dS_pair h21.symm
    have := (Finset.card_le_card hsub).trans (le_of_eq hpair)
    omega
  have hD3 : (5 - f w1) + (5 - f w2) + (5 - f w3) + 5 ≤ Q.card := by
    have hsub : ({w1, w2, w3} : Finset (Fin 25)) ⊆ O := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hW_sub_O hw1W
      · exact hW_sub_O hw2W
      · exact hW_sub_O hw3W
    have hsum := Finset.sum_le_sum_of_subset (f := fun w => 5 - f w) hsub
    rw [Finset.sum_insert (by simp [h21.symm, h31.symm]), Finset.sum_pair h32.symm] at hsum
    omega
  exact pos_contra hQ8 hQ9 hPL_bound hw1W hw2W hw3W h21 h31 h32
    hatt_split ha_le hc_le no_adj_X hfw1 hfw2 hfw3 hD3
theorem g4_stmt : F7.G4Stmt := G4.g4_of_low g4_low
end Main
end G4b
end Erdos556N7
end
theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H2_R1_H2_R1.H4 := Erdos556N7.G4b.g4_stmt
