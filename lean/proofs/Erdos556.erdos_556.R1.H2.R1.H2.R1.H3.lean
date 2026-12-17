import OMAReductions.R_Erdos556_erdos_556_R1_H2_R1_H2_R1
import Mathlib

-- Step Erdos556.erdos_556.R1.H2.R1.H2.R1.H3: hypothesis H3 of reduction Erdos556.erdos_556.R1.H2.R1.H2.R1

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
namespace LB2
open SimpleGraph F7 G4
section Ore
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem E2_even (S : Finset V) : ∃ m, E2 G S = 2 * m :=
  ⟨_, (EG.two_mul_card_edgeFinset_induce (G := G) S).symm⟩
omit [Fintype V] in
theorem E2_bip {S : Finset V} (h : Bip G S) : 2 * E2 G S ≤ S.card * S.card := by
  obtain ⟨col, hcol⟩ := h
  set U := S.filter (fun v => col v = true)
  set W := S.filter (fun v => ¬ col v = true)
  have hd : Disjoint U W := Finset.disjoint_filter_filter_not S _ _
  have huw : U ∪ W = S := Finset.filter_union_filter_not_eq (fun v => col v = true) S
  have hcard : U.card + W.card = S.card := by
    rw [← Finset.card_union_of_disjoint hd, huw]
  have hU : ∀ u ∈ U, dS G S u ≤ W.card := by
    intro u hu
    have huS := (Finset.mem_filter.mp hu).1
    have huC := (Finset.mem_filter.mp hu).2
    have hsub : S.filter (G.Adj u) ⊆ W := by
      intro v hv
      obtain ⟨hvS, huv⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr ⟨hvS, fun e => hcol u huS v hvS huv (huC.trans e.symm)⟩
    exact Finset.card_le_card hsub
  have hW : ∀ w ∈ W, dS G S w ≤ U.card := by
    intro w hw
    have hwS := (Finset.mem_filter.mp hw).1
    have hwC := (Finset.mem_filter.mp hw).2
    have hsub : S.filter (G.Adj w) ⊆ U := by
      intro v hv
      obtain ⟨hvS, hwv⟩ := Finset.mem_filter.mp hv
      refine Finset.mem_filter.mpr ⟨hvS, ?_⟩
      have hne := hcol w hwS v hvS hwv
      cases hcw : col w <;> cases hcv : col v <;> simp_all
    exact Finset.card_le_card hsub
  have hE : E2 G S ≤ 2 * (U.card * W.card) := by
    unfold E2
    rw [← huw, Finset.sum_union hd]
    have s1 : ∑ u ∈ U, dS G (U ∪ W) u ≤ U.card * W.card := by
      rw [huw]
      calc ∑ u ∈ U, dS G S u ≤ ∑ _u ∈ U, W.card := Finset.sum_le_sum hU
        _ = U.card * W.card := by rw [Finset.sum_const, smul_eq_mul]
    have s2 : ∑ w ∈ W, dS G (U ∪ W) w ≤ W.card * U.card := by
      rw [huw]
      calc ∑ w ∈ W, dS G S w ≤ ∑ _w ∈ W, U.card := Finset.sum_le_sum hW
        _ = W.card * U.card := by rw [Finset.sum_const, smul_eq_mul]
    rw [Nat.mul_comm W.card U.card] at s2
    omega
  have hsq : 4 * (U.card * W.card) ≤ (U.card + W.card) * (U.card + W.card) := by
    rcases le_or_gt U.card W.card with hle | hlt
    · have : (W.card - U.card) * (W.card - U.card) + 4 * (U.card * W.card) =
          (U.card + W.card) * (U.card + W.card) := by
        zify [hle]; ring
      omega
    · have hle : W.card ≤ U.card := le_of_lt hlt
      have : (U.card - W.card) * (U.card - W.card) + 4 * (U.card * W.card) =
          (U.card + W.card) * (U.card + W.card) := by
        zify [hle]; ring
      omega
  rw [hcard] at hsq
  omega
def PathOn (G : SimpleGraph V) (S : Finset V) (k : ℕ) : Prop :=
  ∃ f : ℕ → V, (∀ i < k, f i ∈ S) ∧ (∀ i < k, ∀ j < k, f i = f j → i = j) ∧
    (∀ i, i + 1 < k → G.Adj (f i) (f (i + 1)))
omit [Fintype V] in
theorem ore_common {S : Finset V}
    (hore : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ G.Adj u v → S.card ≤ dS G S u + dS G S v)
    {u v : V} (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v) (hn : ¬ G.Adj u v) :
    ∃ z ∈ S, G.Adj u z ∧ G.Adj v z := by
  have h1 : S.filter (G.Adj u) ⊆ (S.erase u).erase v := by
    intro z hz
    obtain ⟨hzS, huz⟩ := Finset.mem_filter.mp hz
    refine Finset.mem_erase.mpr ⟨fun e => hn (e ▸ huz),
      Finset.mem_erase.mpr ⟨fun e => G.irrefl (e ▸ huz), hzS⟩⟩
  have h2 : S.filter (G.Adj v) ⊆ (S.erase u).erase v := by
    intro z hz
    obtain ⟨hzS, hvz⟩ := Finset.mem_filter.mp hz
    refine Finset.mem_erase.mpr ⟨fun e => G.irrefl (e ▸ hvz),
      Finset.mem_erase.mpr ⟨fun e => hn (e ▸ hvz.symm), hzS⟩⟩
  have hU := Finset.card_le_card (Finset.union_subset h1 h2)
  have h2le : 2 ≤ S.card := Finset.one_lt_card.mpr ⟨u, hu, v, hv, huv⟩
  have hec : ((S.erase u).erase v).card = S.card - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hv⟩), Finset.card_erase_of_mem hu]
    omega
  have hi := Finset.card_union_add_card_inter (S.filter (G.Adj u)) (S.filter (G.Adj v))
  have hdeg := hore u hu v hv huv hn
  unfold dS at hdeg
  have hpos : 0 < (S.filter (G.Adj u) ∩ S.filter (G.Adj v)).card := by omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
  obtain ⟨hzu, hzv⟩ := Finset.mem_inter.mp hz
  exact ⟨z, (Finset.mem_filter.mp hzu).1, (Finset.mem_filter.mp hzu).2, (Finset.mem_filter.mp hzv).2⟩
omit [Fintype V] in
theorem ore_path3 {S : Finset V} (h3 : 3 ≤ S.card)
    (hore : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ G.Adj u v → S.card ≤ dS G S u + dS G S v) :
    PathOn G S 3 := by
  obtain ⟨u, v, w, hu, hv, hw, huv, huw, hvw⟩ := Finset.two_lt_card_iff.mp (by omega : 2 < S.card)
  have mk3 : ∀ a b c, a ∈ S → b ∈ S → c ∈ S → a ≠ b → a ≠ c → b ≠ c →
      G.Adj a b → G.Adj b c → PathOn G S 3 := by
    intro a b c ha hb hc hab hac hbc h1 h2
    refine ⟨fun i => if i = 0 then a else if i = 1 then b else c, ?_, ?_, ?_⟩
    · intro i hi; interval_cases i <;> assumption
    · intro i hi j hj e; interval_cases i <;> interval_cases j <;> simp_all
    · intro i hi
      have hi2 : i < 2 := by omega
      interval_cases i <;> simp_all
  by_cases h1 : G.Adj u v
  · by_cases h2 : G.Adj u w
    · exact mk3 v u w hv hu hw huv.symm hvw huw h1.symm h2
    · obtain ⟨z, hz, huz, hwz⟩ := ore_common hore hu hw huw h2
      by_cases hzv : z = v
      · exact mk3 u v w hu hv hw huv huw hvw h1 (hzv ▸ hwz).symm
      · exact mk3 u z w hu hz hw (fun e => G.irrefl (e ▸ huz)) huw
          (fun e => G.irrefl (e ▸ hwz)) huz hwz.symm
  · obtain ⟨z, hz, huz, hvz⟩ := ore_common hore hu hv huv h1
    exact mk3 u z v hu hz hv (fun e => G.irrefl (e ▸ huz)) huv
      (fun e => G.irrefl (e ▸ hvz)) huz hvz.symm
theorem ore_cycle {S : Finset V} (h3 : 3 ≤ S.card)
    (hore : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ G.Adj u v → S.card ≤ dS G S u + dS G S v) :
    CycOn G S S.card := by
  classical
  let P : ℕ → Prop := fun k => PathOn G S k
  set k := Nat.findGreatest P S.card with hk_def
  have hP3 : P 3 := ore_path3 h3 hore
  have hk3 : 3 ≤ k := Nat.le_findGreatest h3 hP3
  have hkle : k ≤ S.card := Nat.findGreatest_le S.card
  have hPk : P k := Nat.findGreatest_spec (Nat.zero_le _) (by
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    exact ⟨fun _ => u, fun i hi => by omega, fun i hi => by omega, fun i hi => by omega⟩)
  have hmax : ∀ m, k < m → m ≤ S.card → ¬ P m := fun m hm hms =>
    Nat.findGreatest_is_greatest hm hms
  obtain ⟨f, hfS, hfinj, hfadj⟩ := hPk
  set T := (Finset.range k).image f with hT_def
  have hTsub : T ⊆ S := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    exact hfS i (Finset.mem_range.mp hi)
  have hTcard : T.card = k := by
    rw [hT_def, Finset.card_image_of_injOn (fun a ha b hb e =>
      hfinj a (Finset.mem_range.mp ha) b (Finset.mem_range.mp hb) e), Finset.card_range]
  have hN0 : ∀ z ∈ S, G.Adj (f 0) z → z ∈ T := by
    intro z hzS hfz
    by_contra hzT
    have hzne : ∀ i < k, z ≠ f i := fun i hi e =>
      hzT (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, e.symm⟩)
    have hlt : k < S.card := by
      have : T.card < S.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hTsub,
        fun e => hzT (e ▸ hzS)⟩)
      omega
    refine hmax (k + 1) (by omega) (by omega) ⟨fun i => if i = 0 then z else f (i - 1), ?_, ?_, ?_⟩
    · intro i hi; dsimp only; split_ifs with h0
      · exact hzS
      · exact hfS (i - 1) (by omega)
    · intro i hi j hj e
      dsimp only at e
      split_ifs at e with hi0 hj0 hj0
      · omega
      · exact absurd e (hzne (j - 1) (by omega))
      · exact absurd e.symm (hzne (i - 1) (by omega))
      · have := hfinj (i - 1) (by omega) (j - 1) (by omega) e; omega
    · intro i hi
      dsimp only
      by_cases hi0 : i = 0
      · subst hi0; simp [hfz.symm]
      · simp only [hi0, if_false, show ¬ (i + 1 = 0) by omega]
        have e : i + 1 - 1 = (i - 1) + 1 := by omega
        rw [e]; exact hfadj (i - 1) (by omega)
  have hNk : ∀ z ∈ S, G.Adj (f (k - 1)) z → z ∈ T := by
    intro z hzS hfz
    by_contra hzT
    have hzne : ∀ i < k, z ≠ f i := fun i hi e =>
      hzT (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, e.symm⟩)
    have hlt : k < S.card := by
      have : T.card < S.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hTsub,
        fun e => hzT (e ▸ hzS)⟩)
      omega
    refine hmax (k + 1) (by omega) (by omega) ⟨fun i => if i < k then f i else z, ?_, ?_, ?_⟩
    · intro i hi; dsimp only; split_ifs with hik
      · exact hfS i hik
      · exact hzS
    · intro i hi j hj e
      dsimp only at e
      split_ifs at e with hik hjk hjk
      · exact hfinj i hik j hjk e
      · exact absurd e.symm (hzne i hik)
      · exact absurd e (hzne j hjk)
      · omega
    · intro i hi
      dsimp only
      by_cases hi1 : i + 1 < k
      · simp only [show i < k by omega, hi1, if_true]
        exact hfadj i hi1
      · have hik : i = k - 1 := by omega
        subst hik
        simp only [show k - 1 < k by omega, if_true, hi1, if_false]
        exact hfz
  have hcyc : ∃ g : ℕ → V, (∀ i < k, g i ∈ T) ∧ (∀ i < k, ∀ j < k, g i = g j → i = j) ∧
      (∀ i, i + 1 < k → G.Adj (g i) (g (i + 1))) ∧ G.Adj (g (k - 1)) (g 0) := by
    by_cases hcl : G.Adj (f 0) (f (k - 1))
    · exact ⟨f, fun i hi => Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩,
        hfinj, hfadj, hcl.symm⟩
    · have hne : f 0 ≠ f (k - 1) := fun e => by have := hfinj 0 (by omega) (k - 1) (by omega) e; omega
      have hsum := hore (f 0) (hfS 0 (by omega)) (f (k - 1)) (hfS (k - 1) (by omega)) hne hcl
      set A := (Finset.range (k - 1)).filter (fun i => G.Adj (f 0) (f (i + 1)))
      set B := (Finset.range (k - 1)).filter (fun i => G.Adj (f (k - 1)) (f i))
      have hAc : dS G S (f 0) ≤ A.card := by
        have hsub : S.filter (G.Adj (f 0)) ⊆ A.image (fun i => f (i + 1)) := by
          intro z hz
          obtain ⟨hzS, hfz⟩ := Finset.mem_filter.mp hz
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (hN0 z hzS hfz)
          have hj' := Finset.mem_range.mp hj
          have hj0 : j ≠ 0 := fun e => G.irrefl (e ▸ hfz)
          refine Finset.mem_image.mpr ⟨j - 1, Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by omega), ?_⟩, ?_⟩
          · rwa [show j - 1 + 1 = j by omega]
          · rw [show j - 1 + 1 = j by omega]
        exact (Finset.card_le_card hsub).trans Finset.card_image_le
      have hBc : dS G S (f (k - 1)) ≤ B.card := by
        have hsub : S.filter (G.Adj (f (k - 1))) ⊆ B.image f := by
          intro z hz
          obtain ⟨hzS, hfz⟩ := Finset.mem_filter.mp hz
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (hNk z hzS hfz)
          have hj' := Finset.mem_range.mp hj
          have hjk : j ≠ k - 1 := fun e => G.irrefl (e ▸ hfz)
          exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by omega), hfz⟩, rfl⟩
        exact (Finset.card_le_card hsub).trans Finset.card_image_le
      have hU : (A ∪ B).card ≤ k - 1 := by
        calc (A ∪ B).card ≤ (Finset.range (k - 1)).card := Finset.card_le_card (Finset.union_subset
              (Finset.filter_subset _ _) (Finset.filter_subset _ _))
          _ = k - 1 := Finset.card_range _
      have hi := Finset.card_union_add_card_inter A B
      have hpos : 0 < (A ∩ B).card := by omega
      obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
      obtain ⟨hjA, hjB⟩ := Finset.mem_inter.mp hj
      have hjlt : j < k - 1 := Finset.mem_range.mp (Finset.mem_filter.mp hjA).1
      have h0j1 : G.Adj (f 0) (f (j + 1)) := (Finset.mem_filter.mp hjA).2
      have hkj : G.Adj (f (k - 1)) (f j) := (Finset.mem_filter.mp hjB).2
      let idx : ℕ → ℕ := fun r => if r ≤ j then r else k + j - r
      have hidx_lt : ∀ r < k, idx r < k := fun r hr => by dsimp only [idx]; split_ifs <;> omega
      have hidx_inj : ∀ r < k, ∀ r' < k, idx r = idx r' → r = r' := fun r hr r' hr' e => by
        dsimp only [idx] at e; split_ifs at e <;> omega
      refine ⟨fun r => f (idx r), fun r hr => Finset.mem_image.mpr ⟨idx r, Finset.mem_range.mpr (hidx_lt r hr), rfl⟩,
        fun r hr r' hr' e => hidx_inj r hr r' hr' (hfinj _ (hidx_lt r hr) _ (hidx_lt r' hr') e), ?_, ?_⟩
      · intro r hr
        dsimp only [idx]
        by_cases hrj : r < j
        · simp only [show r ≤ j by omega, show r + 1 ≤ j by omega, if_true]
          exact hfadj r (by omega)
        · by_cases hreq : r = j
          · subst hreq
            simp only [le_refl, if_true, show ¬ (r + 1 ≤ r) by omega, if_false,
              show k + r - (r + 1) = k - 1 by omega]
            exact hkj.symm
          · simp only [show ¬ (r ≤ j) by omega, show ¬ (r + 1 ≤ j) by omega, if_false]
            have e : k + j - r = (k + j - (r + 1)) + 1 := by omega
            rw [e]
            exact (hfadj (k + j - (r + 1)) (by omega)).symm
      · dsimp only [idx]
        simp only [show ¬ (k - 1 ≤ j) by omega, if_false, Nat.zero_le, if_true,
          show k + j - (k - 1) = j + 1 by omega]
        exact h0j1.symm
  obtain ⟨g, hgT, hginj, hgadj, hgcl⟩ := hcyc
  have hkeq : k = S.card := by
    by_contra hne
    have hlt : k < S.card := by omega
    have hdiff : 0 < (S \ T).card := by
      rw [Finset.card_sdiff_of_subset hTsub, hTcard]; omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hdiff
    obtain ⟨huS, huT⟩ := Finset.mem_sdiff.mp hu
    have hTimg : (Finset.range k).image g = T := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro v hv; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv; exact hgT i (Finset.mem_range.mp hi)
      · rw [Finset.card_image_of_injOn (fun a ha b hb e =>
          hginj a (Finset.mem_range.mp ha) b (Finset.mem_range.mp hb) e), Finset.card_range, hTcard]
    have hex : ∃ w ∈ S, w ∉ T ∧ ∃ j < k, G.Adj w (g j) := by
      have hg0T : g 0 ∈ T := hgT 0 (by omega)
      have hg0S : g 0 ∈ S := hTsub hg0T
      by_cases hadj : G.Adj u (g 0)
      · exact ⟨u, huS, huT, 0, by omega, hadj⟩
      · obtain ⟨z, hzS, huz, hgz⟩ := ore_common hore huS hg0S (fun e => huT (e ▸ hg0T)) hadj
        by_cases hzT : z ∈ T
        · rw [← hTimg] at hzT
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hzT
          exact ⟨u, huS, huT, j, Finset.mem_range.mp hj, huz⟩
        · exact ⟨z, hzS, hzT, 0, by omega, hgz.symm⟩
    obtain ⟨w, hwS, hwT, j, hjk, hwj⟩ := hex
    have hwne : ∀ r < k, w ≠ g r := fun r hr e => hwT (e ▸ hgT r hr)
    refine hmax (k + 1) (by omega) (by omega)
      ⟨fun r => if r = 0 then w else g (CaseA.sh k j (r - 1)), ?_, ?_, ?_⟩
    · intro r hr; dsimp only; split_ifs with h0
      · exact hwS
      · exact hTsub (hgT _ (CaseA.sh_lt hjk (by omega)))
    · intro r hr r' hr' e
      dsimp only at e
      split_ifs at e with hr0 hr'0 hr'0
      · omega
      · exact absurd e (hwne _ (CaseA.sh_lt hjk (by omega)))
      · exact absurd e.symm (hwne _ (CaseA.sh_lt hjk (by omega)))
      · have := CaseA.sh_inj (l := k) (i := j) (by omega) (by omega)
          (hginj _ (CaseA.sh_lt hjk (by omega)) _ (CaseA.sh_lt hjk (by omega)) e)
        omega
    · intro r hr
      dsimp only
      by_cases hr0 : r = 0
      · subst hr0
        simp only [if_true, show ¬ (0 + 1 = 0) by omega, if_false]
        have : CaseA.sh k j (0 + 1 - 1) = j := by unfold CaseA.sh; split_ifs <;> omega
        rw [this]; exact hwj
      · simp only [hr0, if_false, show ¬ (r + 1 = 0) by omega]
        have e1 : r + 1 - 1 = (r - 1) + 1 := by omega
        rw [e1, CaseA.sh_succ hjk (by omega)]
        exact CaseA.cadj hgadj hgcl (CaseA.sh_lt hjk (by omega))
  rw [← hkeq]
  exact ⟨g, hk3, fun i hi => hTsub (hgT i hi), hginj, hgadj, hgcl⟩
theorem dirac_cycle {S : Finset V} (h3 : 3 ≤ S.card) (hd : ∀ u ∈ S, S.card ≤ 2 * dS G S u) :
    CycOn G S S.card :=
  ore_cycle h3 (fun u hu v hv _ _ => by have := hd u hu; have := hd v hv; omega)
end Ore
section ExBounds
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem ex7 (hfree : ¬ cycleGraph 7 ⊑ G) {S : Finset V} (hS : S.card = 7) : E2 G S ≤ 32 := by
  by_contra h
  obtain ⟨m, hm⟩ := E2_even (G := G) S
  have h34 : 34 ≤ E2 G S := by omega
  have hcyc : CycOn G S 7 := by
    rw [← hS]
    refine ore_cycle (by omega) (fun u hu v hv huv hn => ?_)
    have e1 := E2_erase (G := G) hu
    have hv' : v ∈ S.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
    have e2 := E2_erase (G := G) hv'
    have hdv : dS G (S.erase u) v = dS G S v := by
      have hsub : (S.erase u).filter (G.Adj v) = S.filter (G.Adj v) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨fun e => hn (e ▸ h.2).symm, h.1⟩, h.2⟩⟩
      unfold dS; rw [hsub]
    have hle := E2_le (G := G) ((S.erase u).erase v)
    have hcard : ((S.erase u).erase v).card = 5 := by
      rw [Finset.card_erase_of_mem hv', Finset.card_erase_of_mem hu, hS]
    rw [hcard] at hle
    omega
  exact no_cyc7 hfree S hcyc
theorem ex8 (hfree : ¬ cycleGraph 7 ⊑ G) {S : Finset V} (hS : S.card = 8) : E2 G S ≤ 38 := by
  by_contra h
  obtain ⟨m, hm⟩ := E2_even (G := G) S
  have h40 : 40 ≤ E2 G S := by omega
  by_cases hlow : ∃ v ∈ S, dS G S v ≤ 3
  · obtain ⟨v, hv, hdv⟩ := hlow
    have e := E2_erase (G := G) hv
    have h7 := ex7 hfree (S := S.erase v) (by rw [Finset.card_erase_of_mem hv, hS])
    omega
  · simp only [not_exists, not_and, not_le] at hlow
    have h8 : CycOn G S 8 := by
      rw [← hS]; exact dirac_cycle (by omega) (fun u hu => by have := hlow u hu; omega)
    by_cases hb : Bip G S
    · have := E2_bip hb; rw [hS] at this; omega
    · obtain ⟨Z, hA, hZS⟩ := CorB.anchor_of_cyc8 h8
      have := Pz.pz hA hfree 8 S hS (by norm_num) (by norm_num) hZS hb
      omega
theorem ex9 (hfree : ¬ cycleGraph 7 ⊑ G) {S : Finset V} (hS : S.card = 9) : E2 G S ≤ 46 := by
  by_contra h
  obtain ⟨m, hm⟩ := E2_even (G := G) S
  have h48 : 48 ≤ E2 G S := by omega
  by_cases hlow : ∃ v ∈ S, dS G S v ≤ 4
  · obtain ⟨v, hv, hdv⟩ := hlow
    have e := E2_erase (G := G) hv
    have h8 := ex8 hfree (S := S.erase v) (by rw [Finset.card_erase_of_mem hv, hS])
    omega
  · simp only [not_exists, not_and, not_le] at hlow
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have h8' : CycOn G (S.erase v) 8 := by
      have hc : (S.erase v).card = 8 := by rw [Finset.card_erase_of_mem hv, hS]
      rw [← hc]
      refine dirac_cycle (by omega) (fun u hu => ?_)
      have huS := Finset.mem_of_mem_erase hu
      have hdu := hlow u huS
      have hle : dS G S u ≤ dS G (S.erase v) u + 1 := by
        rw [dS_eq_sum, dS_eq_sum, ← Finset.add_sum_erase S _ hv]
        split_ifs <;> omega
      omega
    obtain ⟨f, h3, hfS, hfinj, hfadj, hfcl⟩ := h8'
    have h8 : CycOn G S 8 := ⟨f, h3, fun i hi => Finset.mem_of_mem_erase (hfS i hi), hfinj, hfadj, hfcl⟩
    by_cases hb : Bip G S
    · have := E2_bip hb; rw [hS] at this; omega
    · obtain ⟨Z, hA, hZS⟩ := CorB.anchor_of_cyc8 h8
      have := Pz.pz hA hfree 9 S hS (by norm_num) (by norm_num) hZS hb
      omega
theorem caseA_le11 (hfree : ¬ cycleGraph 7 ⊑ G) {S : Finset V} (hSk : S.card ≤ 11)
    (h8 : ¬ CycOn G S 8) (hlong : ∃ m, 9 ≤ m ∧ CycOn G S m) :
    E2 G S ≤ (if S.card ≤ 10 then 54 else 60) := by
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
  have hCsub : C ⊆ S := by
    intro v hv; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv; exact hS i (Finset.mem_range.mp hi)
  have hCcard : C.card = l := by
    rw [hC, Finset.card_image_of_injOn (fun a ha b hb e =>
      hinj a (Finset.mem_range.mp ha) b (Finset.mem_range.mp hb) e), Finset.card_range]
  have hll : l ≤ S.card := by rw [← hCcard]; exact Finset.card_le_card hCsub
  set O := S \ C with hO
  have hdisj : Disjoint C O := Finset.disjoint_sdiff
  have hSsplit : C ∪ O = S := Finset.union_sdiff_of_subset hCsub
  have hOcard : O.card = S.card - l := by rw [hO, Finset.card_sdiff_of_subset hCsub, hCcard]
  have hCdeg : ∀ v ∈ C, dS G C v ≤ 4 := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    have hi' := Finset.mem_range.mp hi
    have hsub : C.filter (G.Adj (f i)) ⊆
        ({1, l - 1, l - 5, 5} : Finset ℕ).image (fun t => f (CaseA.sh l i t)) := by
      intro w hw
      obtain ⟨hwC, hadjw⟩ := Finset.mem_filter.mp hw
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hwC
      have hj' := Finset.mem_range.mp hj
      have hij : i ≠ j := fun e => G.irrefl (e ▸ hadjw)
      obtain ⟨t, ht1, htl, e1, e2⟩ := CaseA.sh_back hi' hj' hij
      refine Finset.mem_image.mpr ⟨t, ?_, by rw [e1]⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hne
      have c1 : CycOn G S (t + 1) := CaseA.arc_chord hS hinj hadj hcl hi' (by omega) htl (by rw [e1]; exact hadjw)
      have c2 : CycOn G S (l - t + 1) :=
        CaseA.arc_chord hS hinj hadj hcl hj' (by omega) (by omega) (by rw [e2]; exact hadjw.symm)
      by_cases h6 : t + 1 ≤ 6
      · by_cases h6' : l - t + 1 ≤ 6
        · omega
        · exact hnone (l - t + 1) (by omega) (by omega) c2
      · exact hnone (t + 1) (by omega) (by omega) c1
    unfold dS
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans Finset.card_le_four)
  have hOdeg : ∀ x ∈ O, dS G C x ≤ l - 4 := by
    intro x hx
    obtain ⟨hxS, hxC⟩ := Finset.mem_sdiff.mp hx
    have hxf : ∀ j < l, x ≠ f j := fun j hj e =>
      hxC (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, e.symm⟩)
    by_cases h0 : dS G C x = 0
    · omega
    · obtain ⟨w, hw⟩ := Finset.card_pos.mp (by unfold dS at h0; omega : 0 < (C.filter (G.Adj x)).card)
      obtain ⟨hwC, hxw⟩ := Finset.mem_filter.mp hw
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hwC
      have hi' := Finset.mem_range.mp hi
      have hsub4 : C.filter (G.Adj x) ⊆
          C \ ({CaseA.sh l i 3, CaseA.sh l i 4, CaseA.sh l i 5, CaseA.sh l i 6} : Finset ℕ).image f := by
        intro u hu
        obtain ⟨huC, hxu⟩ := Finset.mem_filter.mp hu
        refine Finset.mem_sdiff.mpr ⟨huC, fun hbad => ?_⟩
        obtain ⟨r, hr, hru⟩ := Finset.mem_image.mp hbad
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · have hlt : l - 3 < l := by omega
          have eback : CaseA.sh l (CaseA.sh l i 3) (l - 3) = i := by
            unfold CaseA.sh; split_ifs <;> omega
          exact hnone (l - 3 + 2) (by omega) (by omega)
            (CaseA.arc_out hS hinj hadj hcl hxS hxf (CaseA.sh_lt hi' (by omega)) (by omega) hlt
              (hru ▸ hxu) (by rw [eback]; exact hxw))
        · have hlt : l - 4 < l := by omega
          have eback : CaseA.sh l (CaseA.sh l i 4) (l - 4) = i := by
            unfold CaseA.sh; split_ifs <;> omega
          exact hnone (l - 4 + 2) (by omega) (by omega)
            (CaseA.arc_out hS hinj hadj hcl hxS hxf (CaseA.sh_lt hi' (by omega)) (by omega) hlt
              (hru ▸ hxu) (by rw [eback]; exact hxw))
        · exact hnone 7 (by norm_num) (by omega)
            (CaseA.arc_out hS hinj hadj hcl hxS hxf hi' (by norm_num) (by omega) hxw (hru ▸ hxu))
        · exact hnone 8 (by norm_num) (by omega)
            (CaseA.arc_out hS hinj hadj hcl hxS hxf hi' (by norm_num) (by omega) hxw (hru ▸ hxu))
      have h4sub : ({CaseA.sh l i 3, CaseA.sh l i 4, CaseA.sh l i 5, CaseA.sh l i 6} : Finset ℕ).image f ⊆ C := by
        intro u hu
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        refine Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr ?_, rfl⟩
        rcases hr with rfl | rfl | rfl | rfl <;> exact CaseA.sh_lt hi' (by omega)
      have h4card : (({CaseA.sh l i 3, CaseA.sh l i 4, CaseA.sh l i 5, CaseA.sh l i 6} : Finset ℕ).image f).card = 4 := by
        have h1 : ({CaseA.sh l i 3, CaseA.sh l i 4, CaseA.sh l i 5, CaseA.sh l i 6} : Finset ℕ).card = 4 := by
          have ne34 : CaseA.sh l i 3 ≠ CaseA.sh l i 4 := fun e => by have := CaseA.sh_inj (l := l) (i := i) (by omega) (by omega) e; omega
          have ne35 : CaseA.sh l i 3 ≠ CaseA.sh l i 5 := fun e => by have := CaseA.sh_inj (l := l) (i := i) (by omega) (by omega) e; omega
          have ne36 : CaseA.sh l i 3 ≠ CaseA.sh l i 6 := fun e => by have := CaseA.sh_inj (l := l) (i := i) (by omega) (by omega) e; omega
          have ne45 : CaseA.sh l i 4 ≠ CaseA.sh l i 5 := fun e => by have := CaseA.sh_inj (l := l) (i := i) (by omega) (by omega) e; omega
          have ne46 : CaseA.sh l i 4 ≠ CaseA.sh l i 6 := fun e => by have := CaseA.sh_inj (l := l) (i := i) (by omega) (by omega) e; omega
          have ne56 : CaseA.sh l i 5 ≠ CaseA.sh l i 6 := fun e => by have := CaseA.sh_inj (l := l) (i := i) (by omega) (by omega) e; omega
          simp [ne34, ne35, ne36, ne45, ne46, ne56]
        rw [Finset.card_image_of_injOn (fun a ha b hb e => by
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
          have ha' : a < l := by rcases ha with rfl | rfl | rfl | rfl <;> exact CaseA.sh_lt hi' (by omega)
          have hb' : b < l := by rcases hb with rfl | rfl | rfl | rfl <;> exact CaseA.sh_lt hi' (by omega)
          exact hinj a ha' b hb' e), h1]
      have hcard := Finset.card_le_card hsub4
      rw [Finset.card_sdiff_of_subset h4sub, hCcard, h4card] at hcard
      exact hcard
  have hE : E2 G S = ∑ v ∈ C, dS G C v + 2 * ∑ x ∈ O, dS G C x + E2 G O := by
    unfold E2
    rw [← hSsplit, Finset.sum_union hdisj]
    have e1 : ∀ v, dS G (C ∪ O) v = dS G C v + dS G O v := fun v => dS_union hdisj v
    simp only [e1, Finset.sum_add_distrib]
    rw [CaseA.sum_cross C O]
    ring
  have b1 : ∑ v ∈ C, dS G C v ≤ 4 * l := by
    calc ∑ v ∈ C, dS G C v ≤ ∑ _v ∈ C, 4 := Finset.sum_le_sum hCdeg
      _ = 4 * l := by rw [Finset.sum_const, hCcard, smul_eq_mul, mul_comm]
  have b2 : ∑ x ∈ O, dS G C x ≤ (l - 4) * (S.card - l) := by
    calc ∑ x ∈ O, dS G C x ≤ ∑ _x ∈ O, (l - 4) := Finset.sum_le_sum hOdeg
      _ = (l - 4) * (S.card - l) := by rw [Finset.sum_const, hOcard, smul_eq_mul, mul_comm]
  have b3 : E2 G O ≤ (S.card - l) * (S.card - l - 1) := by
    have := E2_le (G := G) O; rwa [hOcard] at this
  rw [hE]
  split_ifs with h10
  · have hl9' : 9 ≤ l := hl9
    have hl10 : l ≤ 10 := by omega
    have hsc9 : 9 ≤ S.card := by omega
    interval_cases l <;> interval_cases hsc : S.card <;> omega
  · have hsc : S.card = 11 := by omega
    have hl9' : 9 ≤ l := hl9
    have hl11 : l ≤ 11 := by omega
    rw [hsc] at b2 b3
    interval_cases l <;> omega
theorem ex10 (hfree : ¬ cycleGraph 7 ⊑ G) {S : Finset V} (hS : S.card = 10) : E2 G S ≤ 54 := by
  by_contra h
  obtain ⟨m, hm, hc⟩ := EG.long_cycle_on (G := G) S 7 (by norm_num) (by rw [hS]; omega)
  by_cases h8 : CycOn G S 8
  · by_cases hb : Bip G S
    · have := E2_bip hb; rw [hS] at this; omega
    · obtain ⟨Z, hA, hZS⟩ := CorB.anchor_of_cyc8 h8
      have := Pz.pz hA hfree 10 S hS (by norm_num) (by norm_num) hZS hb
      omega
  · have hm9 : 9 ≤ m := by
      rcases Nat.lt_or_ge m 9 with hlt | hge
      · interval_cases m
        · exact absurd hc (no_cyc7 hfree S)
        · exact absurd hc h8
      · exact hge
    have := caseA_le11 hfree (by omega : S.card ≤ 11) h8 ⟨m, hm9, hc⟩
    rw [hS] at this; simp at this; omega
theorem ex11 (hfree : ¬ cycleGraph 7 ⊑ G) {S : Finset V} (hS : S.card = 11) : E2 G S ≤ 60 := by
  by_contra h
  obtain ⟨m, hm, hc⟩ := EG.long_cycle_on (G := G) S 7 (by norm_num) (by rw [hS]; omega)
  by_cases h8 : CycOn G S 8
  · by_cases hb : Bip G S
    · have := E2_bip hb; rw [hS] at this; omega
    · obtain ⟨Z, hA, hZS⟩ := CorB.anchor_of_cyc8 h8
      have := Pz.pz hA hfree 11 S hS (by norm_num) (by norm_num) hZS hb
      omega
  · have hm9 : 9 ≤ m := by
      rcases Nat.lt_or_ge m 9 with hlt | hge
      · interval_cases m
        · exact absurd hc (no_cyc7 hfree S)
        · exact absurd hc h8
      · exact hge
    have := caseA_le11 hfree (by omega : S.card ≤ 11) h8 ⟨m, hm9, hc⟩
    rw [hS] at this; simp at this; omega
end ExBounds
section Dense
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
def Dense4 (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V) : Prop :=
  ∀ S ⊆ W, S.card = 4 → 7 ≤ E2 G S
theorem E2_union_disj (X Y : Finset V) (hd : Disjoint X Y) :
    E2 G (X ∪ Y) = E2 G X + E2 G Y + 2 * ∑ x ∈ X, dS G Y x := by
  unfold E2
  rw [Finset.sum_union hd]
  have e1 : ∀ v, dS G (X ∪ Y) v = dS G X v + dS G Y v := fun v => dS_union hd v
  simp only [e1, Finset.sum_add_distrib]
  rw [CaseA.sum_cross X Y]
  ring
theorem dense4_cut {W X Y : Finset V} (hD : Dense4 G W) (hX : X ⊆ W) (hY : Y ⊆ W)
    (hd : Disjoint X Y) (hX1 : 1 ≤ X.card) (hY1 : 1 ≤ Y.card)
    (hno : ∀ x ∈ X, ∀ y ∈ Y, ¬ G.Adj x y) : X.card + Y.card ≤ 3 := by
  by_contra h4
  have hpick : ∃ S ⊆ X ∪ Y, S.card = 4 ∧ 1 ≤ (S ∩ X).card ∧ 1 ≤ (S ∩ Y).card := by
    obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
    obtain ⟨y0, hy0⟩ := Finset.card_pos.mp (by omega : 0 < Y.card)
    have hxy : x0 ≠ y0 := fun e => Finset.disjoint_left.mp hd hx0 (e ▸ hy0)
    set U := ((X ∪ Y).erase x0).erase y0
    have hUc : U.card = X.card + Y.card - 2 := by
      have hyU : y0 ∈ (X ∪ Y).erase x0 := Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_union_right X hy0⟩
      rw [Finset.card_erase_of_mem hyU, Finset.card_erase_of_mem (Finset.mem_union_left Y hx0),
        Finset.card_union_of_disjoint hd]
      omega
    obtain ⟨T, hTU, hTc⟩ := Finset.exists_subset_card_eq (n := 2) (s := U) (by omega)
    have hxT : x0 ∉ T := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hTU h)).2).1 rfl
    have hyT : y0 ∉ T := fun h => (Finset.mem_erase.mp (hTU h)).1 rfl
    refine ⟨insert x0 (insert y0 T), ?_, ?_, ?_, ?_⟩
    · intro z hz
      simp only [Finset.mem_insert] at hz
      rcases hz with rfl | rfl | hz
      · exact Finset.mem_union_left Y hx0
      · exact Finset.mem_union_right X hy0
      · exact (Finset.mem_erase.mp (Finset.mem_erase.mp (hTU hz)).2).2
    · rw [Finset.card_insert_of_notMem (by simp [hxy, hxT]), Finset.card_insert_of_notMem hyT, hTc]
    · exact Finset.card_pos.mpr ⟨x0, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hx0⟩⟩
    · exact Finset.card_pos.mpr ⟨y0, Finset.mem_inter.mpr
        ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hy0⟩⟩
  obtain ⟨S, hSsub, hSc, hSX, hSY⟩ := hpick
  have hS7 := hD S (hSsub.trans (Finset.union_subset hX hY)) hSc
  set SX := S ∩ X
  set SY := S ∩ Y
  have hSdisj : Disjoint SX SY := Finset.disjoint_left.mpr (fun z h1 h2 =>
    Finset.disjoint_left.mp hd (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2)
  have hSunion : SX ∪ SY = S := by
    ext z; simp only [SX, SY, Finset.mem_union, Finset.mem_inter]
    exact ⟨fun h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h,
      fun h => by rcases Finset.mem_union.mp (hSsub h) with hx | hy <;> [left; right] <;> exact ⟨h, ‹_›⟩⟩
  have hScard : SX.card + SY.card = 4 := by rw [← Finset.card_union_of_disjoint hSdisj, hSunion, hSc]
  have hE : E2 G S = E2 G SX + E2 G SY + 2 * ∑ x ∈ SX, dS G SY x := by
    rw [← hSunion]; exact E2_union_disj SX SY hSdisj
  have hcross : ∑ x ∈ SX, dS G SY x = 0 := Finset.sum_eq_zero (fun x hx => by
    unfold dS; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun y hy => hno x (Finset.mem_inter.mp hx).2 y (Finset.mem_inter.mp hy).2)
  have h1 := E2_le (G := G) SX
  have h2 := E2_le (G := G) SY
  have h3 : SX.card * (SX.card - 1) + SY.card * (SY.card - 1) ≤ 6 := by
    have hSX3 : SX.card ≤ 3 := by omega
    have hSY3 : SY.card ≤ 3 := by omega
    interval_cases h : SX.card <;> interval_cases h' : SY.card <;> omega
  omega
theorem dense4_deg {W : Finset V} (hD : Dense4 G W) {w : V} (hw : w ∈ W) :
    W.card ≤ dS G W w + 3 := by
  set N := (W.erase w).filter (fun u => ¬ G.Adj w u)
  have hsub : N ⊆ W := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
  have hdisj : Disjoint ({w} : Finset V) N := Finset.disjoint_singleton_left.mpr
    (fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl)
  have hNle : N.card ≤ 2 := by
    by_cases h0 : N.card = 0
    · omega
    · have := dense4_cut hD (Finset.singleton_subset_iff.mpr hw) hsub hdisj (by simp) (by omega)
        (fun x hx y hy => by
          rw [Finset.mem_singleton.mp hx]
          exact (Finset.mem_filter.mp hy).2)
      simp at this; omega
  have hpart := Finset.card_filter_add_card_filter_not (s := W.erase w) (G.Adj w)
  have hfeq : (W.erase w).filter (G.Adj w) = W.filter (G.Adj w) := by
    ext u; simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨fun e => G.irrefl (e ▸ h.2), h.1⟩, h.2⟩⟩
  rw [hfeq, Finset.card_erase_of_mem hw] at hpart
  change dS G W w + N.card = W.card - 1 at hpart
  have hW1 : 1 ≤ W.card := Finset.card_pos.mpr ⟨w, hw⟩
  omega
theorem dense4_le6 (hfree : ¬ cycleGraph 7 ⊑ G) {W : Finset V} (hD : Dense4 G W) : W.card ≤ 6 := by
  by_contra h
  obtain ⟨S, hSW, hSc⟩ := Finset.exists_subset_card_eq (n := 7) (s := W) (by omega)
  have hDS : Dense4 G S := fun T hT hTc => hD T (hT.trans hSW) hTc
  have h7 : CycOn G S 7 := by
    rw [← hSc]
    exact dirac_cycle (by omega) (fun u hu => by have := dense4_deg hDS hu; omega)
  exact no_cyc7 hfree S h7
theorem dense4_no_class4 (hfree : ¬ cycleGraph 7 ⊑ G) {W C : Finset V} (hD : Dense4 G W)
    (hW : W.card = 6) (hCW : C ⊆ W) (hC4 : 4 ≤ C.card) {y : V} (hyW : y ∉ W)
    (hCy : ∀ v ∈ C, G.Adj v y) : False := by
  have h6 : CycOn G W 6 := by
    rw [← hW]
    exact dirac_cycle (by omega) (fun u hu => by have := dense4_deg hD hu; omega)
  obtain ⟨f, -, hfW, hfinj, hfadj, hfcl⟩ := h6
  set I := (Finset.range 6).filter (fun i => f i ∈ C)
  have hIc : I.card = C.card := by
    have himg : (Finset.range 6).image f = W := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro v hv; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv; exact hfW i (Finset.mem_range.mp hi)
      · rw [Finset.card_image_of_injOn (fun a ha b hb e =>
          hfinj a (Finset.mem_range.mp ha) b (Finset.mem_range.mp hb) e), Finset.card_range, hW]
    have heq : I.image f = C := by
      ext v; simp only [I, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨i, ⟨_, hfi⟩, rfl⟩; exact hfi
      · intro hv
        have hvW : v ∈ (Finset.range 6).image f := himg.symm ▸ hCW hv
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hvW
        exact ⟨i, ⟨Finset.mem_range.mp hi, hv⟩, rfl⟩
    rw [← heq, Finset.card_image_of_injOn (fun a ha b hb e =>
      hfinj a (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
            b (Finset.mem_range.mp (Finset.mem_filter.mp hb).1) e)]
  have hex : ∃ i < 6, f i ∈ C ∧ f (CaseA.sh 6 i 1) ∈ C := by
    by_contra hno
    simp only [not_exists, not_and] at hno
    have p01 : (I ∩ {0, 1}).card ≤ 1 := by
      by_contra h2
      have h0 : 0 ∈ I := by
        by_contra h0; have : I ∩ {0, 1} ⊆ {1} := fun x hx => by
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx.2 with rfl | rfl; exact absurd hx.1 h0; rfl
        have := Finset.card_le_card this; simp at this; omega
      have h1 : 1 ∈ I := by
        by_contra h1; have : I ∩ {0, 1} ⊆ {0} := fun x hx => by
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx.2 with rfl | rfl; rfl; exact absurd hx.1 h1
        have := Finset.card_le_card this; simp at this; omega
      exact hno 0 (by norm_num) (Finset.mem_filter.mp h0).2 (by simpa [CaseA.sh] using (Finset.mem_filter.mp h1).2)
    have p23 : (I ∩ {2, 3}).card ≤ 1 := by
      by_contra h2
      have h0 : 2 ∈ I := by
        by_contra h0; have : I ∩ {2, 3} ⊆ {3} := fun x hx => by
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx.2 with rfl | rfl; exact absurd hx.1 h0; rfl
        have := Finset.card_le_card this; simp at this; omega
      have h1 : 3 ∈ I := by
        by_contra h1; have : I ∩ {2, 3} ⊆ {2} := fun x hx => by
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx.2 with rfl | rfl; rfl; exact absurd hx.1 h1
        have := Finset.card_le_card this; simp at this; omega
      exact hno 2 (by norm_num) (Finset.mem_filter.mp h0).2 (by simpa [CaseA.sh] using (Finset.mem_filter.mp h1).2)
    have p45 : (I ∩ {4, 5}).card ≤ 1 := by
      by_contra h2
      have h0 : 4 ∈ I := by
        by_contra h0; have : I ∩ {4, 5} ⊆ {5} := fun x hx => by
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx.2 with rfl | rfl; exact absurd hx.1 h0; rfl
        have := Finset.card_le_card this; simp at this; omega
      have h1 : 5 ∈ I := by
        by_contra h1; have : I ∩ {4, 5} ⊆ {4} := fun x hx => by
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx.2 with rfl | rfl; rfl; exact absurd hx.1 h1
        have := Finset.card_le_card this; simp at this; omega
      exact hno 4 (by norm_num) (Finset.mem_filter.mp h0).2 (by simpa [CaseA.sh] using (Finset.mem_filter.mp h1).2)
    have hcov : I ⊆ (I ∩ {0, 1}) ∪ ((I ∩ {2, 3}) ∪ (I ∩ {4, 5})) := by
      intro x hx
      have hx6 : x < 6 := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
      interval_cases x <;> simp [hx]
    have := (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    omega
  obtain ⟨i, hi6, hiC, hi1C⟩ := hex
  let g : ℕ → V := fun r => f (CaseA.sh 6 i r)
  have hgW : ∀ r < 6, g r ∈ W := fun r hr => hfW _ (CaseA.sh_lt hi6 hr)
  have hginj : ∀ r < 6, ∀ r' < 6, g r = g r' → r = r' := fun r hr r' hr' e =>
    CaseA.sh_inj (l := 6) (i := i) hr hr' (hfinj _ (CaseA.sh_lt hi6 hr) _ (CaseA.sh_lt hi6 hr') e)
  have hgadj : ∀ r < 5, G.Adj (g r) (g (r + 1)) := fun r hr => by
    show G.Adj (f (CaseA.sh 6 i r)) (f (CaseA.sh 6 i (r + 1)))
    rw [CaseA.sh_succ hi6 (by omega)]
    exact CaseA.cadj hfadj hfcl (CaseA.sh_lt hi6 (by omega))
  have hg50 : G.Adj (g 5) (g 0) := by
    have e0 : CaseA.sh 6 i 0 = i := by unfold CaseA.sh; split_ifs <;> omega
    have e5 : (if CaseA.sh 6 i 5 + 1 < 6 then CaseA.sh 6 i 5 + 1 else 0) = i := by
      unfold CaseA.sh; split_ifs <;> omega
    have hstep := CaseA.cadj hfadj hfcl (p := CaseA.sh 6 i 5) (CaseA.sh_lt hi6 (by norm_num))
    rw [e5] at hstep
    show G.Adj (f (CaseA.sh 6 i 5)) (f (CaseA.sh 6 i 0))
    rw [e0]; exact hstep
  have hg0 : g 0 = f i := by show f (CaseA.sh 6 i 0) = f i; unfold CaseA.sh; split_ifs <;> [rfl; omega]
  have hyne : ∀ r < 6, y ≠ g r := fun r hr e => hyW (e ▸ hgW r hr)
  have hne : ∀ r < 6, ∀ r' < 6, r ≠ r' → g r ≠ g r' := fun r hr r' hr' h e => h (hginj r hr r' hr' e)
  refine c7 hfree (x0 := y) (x1 := g 1) (x2 := g 2) (x3 := g 3) (x4 := g 4) (x5 := g 5) (x6 := g 0)
    ?_ (hCy (g 1) hi1C).symm (hgadj 1 (by norm_num)) (hgadj 2 (by norm_num))
    (hgadj 3 (by norm_num)) (hgadj 4 (by norm_num)) hg50 (hCy (g 0) (hg0 ▸ hiC))
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    not_false_eq_true, and_true]
  refine ⟨⟨hyne 1 (by norm_num), hyne 2 (by norm_num), hyne 3 (by norm_num),
    hyne 4 (by norm_num), hyne 5 (by norm_num), hyne 0 (by norm_num)⟩,
    ⟨hne 1 (by norm_num) 2 (by norm_num) (by norm_num), hne 1 (by norm_num) 3 (by norm_num) (by norm_num),
     hne 1 (by norm_num) 4 (by norm_num) (by norm_num), hne 1 (by norm_num) 5 (by norm_num) (by norm_num),
     hne 1 (by norm_num) 0 (by norm_num) (by norm_num)⟩,
    ⟨hne 2 (by norm_num) 3 (by norm_num) (by norm_num), hne 2 (by norm_num) 4 (by norm_num) (by norm_num),
     hne 2 (by norm_num) 5 (by norm_num) (by norm_num), hne 2 (by norm_num) 0 (by norm_num) (by norm_num)⟩,
    ⟨hne 3 (by norm_num) 4 (by norm_num) (by norm_num), hne 3 (by norm_num) 5 (by norm_num) (by norm_num),
     hne 3 (by norm_num) 0 (by norm_num) (by norm_num)⟩,
    ⟨hne 4 (by norm_num) 5 (by norm_num) (by norm_num), hne 4 (by norm_num) 0 (by norm_num) (by norm_num)⟩,
    hne 5 (by norm_num) 0 (by norm_num) (by norm_num)⟩
end Dense
section FCBip
open Classical
structure BipCfg (c : Fin 3 → SimpleGraph (Fin 25)) (i : Fin 3) (P Q : Finset (Fin 25)) : Prop where
  disj : Disjoint P Q
  iP : ∀ u ∈ P, ∀ u' ∈ P, ¬ (c i).Adj u u'
  iQ : ∀ v ∈ Q, ∀ v' ∈ Q, ¬ (c i).Adj v v'
  p7 : 7 ≤ P.card
  q7 : 7 ≤ Q.card
  p12 : P.card ≤ 12
  q12 : Q.card ≤ 12
  f1 : ∀ r, r ∉ P ∪ Q → dS (c i) P r = 0 ∨ dS (c i) Q r = 0
  faP : ∀ r r', r ∉ P ∪ Q → r' ∉ P ∪ Q → (c i).Adj r r' →
    ∀ x ∈ P, ∀ x' ∈ P, x ≠ x' → (c i).Adj r x → (c i).Adj r' x' → False
  faQ : ∀ r r', r ∉ P ∪ Q → r' ∉ P ∪ Q → (c i).Adj r r' →
    ∀ y ∈ Q, ∀ y' ∈ Q, y ≠ y' → (c i).Adj r y → (c i).Adj r' y' → False
theorem BipCfg.symm {c : Fin 3 → SimpleGraph (Fin 25)} {i : Fin 3} {P Q : Finset (Fin 25)}
    (h : BipCfg c i P Q) : BipCfg c i Q P :=
  ⟨h.disj.symm, h.iQ, h.iP, h.q7, h.p7, h.q12, h.p12,
   fun r hr => (h.f1 r (by rwa [Finset.union_comm])).symm,
   fun r r' hr hr' => h.faQ r r' (by rwa [Finset.union_comm]) (by rwa [Finset.union_comm]),
   fun r r' hr hr' => h.faP r r' (by rwa [Finset.union_comm]) (by rwa [Finset.union_comm])⟩
def NoCommon (c : Fin 3 → SimpleGraph (Fin 25)) (i : Fin 3) (P Q : Finset (Fin 25)) : Prop :=
  ∀ r r' k, r ∉ P ∪ Q → r' ∉ P ∪ Q → k ∉ P ∪ Q →
    1 ≤ dS (c i) P r → 1 ≤ dS (c i) Q r' → (c i).Adj r k → (c i).Adj r' k → False
theorem NoCommon.symm {c : Fin 3 → SimpleGraph (Fin 25)} {i : Fin 3} {P Q : Finset (Fin 25)}
    (h : NoCommon c i P Q) : NoCommon c i Q P :=
  fun r r' k hr hr' hk h1 h2 ha hb =>
    h r' r k (by rwa [Finset.union_comm]) (by rwa [Finset.union_comm]) (by rwa [Finset.union_comm])
      h2 h1 hb ha
theorem t13B (c : Fin 3 → SimpleGraph (Fin 25)) (hc : (⊤ : SimpleGraph (Fin 25)).IsEdgeColouring c)
    (hno : ∀ i, ¬ cycleGraph 7 ⊑ c i) (i : Fin 3) (B S : Finset (Fin 25))
    (hB : ∀ u ∈ B, ∀ v ∈ B, ¬ (c i).Adj u v) (hd : Disjoint B S)
    (hcard : B.card + S.card = 13) : 7 ≤ E2 (c i) S + 2 * ∑ x ∈ S, dS (c i) B x := by
  by_contra h
  exact t13c c hc hno i (B ∪ S) (by rw [Finset.card_union_of_disjoint hd]; omega)
    (by rw [E2_union_indep B S hd hB]; omega)
theorem class_of_adj {c : Fin 3 → SimpleGraph (Fin 25)} {i : Fin 3} {P Q : Finset (Fin 25)}
    (hB : BipCfg c i P Q) {r r' : Fin 25} (hr : r ∉ P ∪ Q) (hr' : r' ∉ P ∪ Q)
    (hrr : (c i).Adj r r') (h1 : 1 ≤ dS (c i) Q r) (h2 : 1 ≤ dS (c i) Q r') :
    ∃ y ∈ Q, (dS (c i) Q r = 1 ∧ (c i).Adj r y) ∧ (dS (c i) Q r' = 1 ∧ (c i).Adj r' y) := by
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (by unfold dS at h2; omega : 0 < (Q.filter ((c i).Adj r')).card)
  obtain ⟨hyQ, hry⟩ := Finset.mem_filter.mp hy
  have eq1 : ∀ y1 ∈ Q, (c i).Adj r y1 → y1 = y := fun y1 hy1 h =>
    by_contra fun e => hB.faQ r r' hr hr' hrr y1 hy1 y hyQ e h hry
  obtain ⟨y0, hy0⟩ := Finset.card_pos.mp (by unfold dS at h1; omega : 0 < (Q.filter ((c i).Adj r)).card)
  obtain ⟨hy0Q, hry0⟩ := Finset.mem_filter.mp hy0
  have e0 : y0 = y := eq1 y0 hy0Q hry0
  have eq2 : ∀ y1 ∈ Q, (c i).Adj r' y1 → y1 = y := fun y1 hy1 h =>
    by_contra fun e => hB.faQ r r' hr hr' hrr y0 hy0Q y1 hy1 (fun e' => e (e'.symm.trans e0)) hry0 h
  have one : ∀ w, (∀ y1 ∈ Q, (c i).Adj w y1 → y1 = y) → 1 ≤ dS (c i) Q w → dS (c i) Q w = 1 := by
    intro w hw h
    have hsub : Q.filter ((c i).Adj w) ⊆ {y} := fun v hv => by
      rw [Finset.mem_singleton]; exact hw v (Finset.mem_filter.mp hv).1 (Finset.mem_filter.mp hv).2
    have := Finset.card_le_card hsub; rw [Finset.card_singleton] at this
    unfold dS at h ⊢; omega
  exact ⟨y, hyQ, ⟨one r eq1 h1, e0 ▸ hry0⟩, ⟨one r' eq2 h2, hry⟩⟩
theorem E2_univ_bip {G : SimpleGraph (Fin 25)} {P Q : Finset (Fin 25)}
    (hPQ : Disjoint P Q) (iP : ∀ u ∈ P, ∀ u' ∈ P, ¬ G.Adj u u')
    (iQ : ∀ v ∈ Q, ∀ v' ∈ Q, ¬ G.Adj v v') :
    let R := Finset.univ \ (P ∪ Q)
    E2 G Finset.univ = 2 * (∑ u ∈ P, dS G Q u) + 2 * (∑ r ∈ R, dS G P r) +
      2 * (∑ r ∈ R, dS G Q r) + E2 G R := by
  intro R
  have hd : Disjoint (P ∪ Q) R := Finset.disjoint_sdiff
  have hun : (P ∪ Q) ∪ R = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
  have ePQ : E2 G (P ∪ Q) = 2 * ∑ u ∈ P, dS G Q u := by
    rw [E2_union_disj P Q hPQ]
    have h0P : E2 G P = 0 := Finset.sum_eq_zero (fun u hu => by
      unfold dS; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact fun v hv => iP u hu v hv)
    have h0Q : E2 G Q = 0 := Finset.sum_eq_zero (fun u hu => by
      unfold dS; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact fun v hv => iQ u hu v hv)
    omega
  rw [← hun, E2_union_disj (P ∪ Q) R hd, ePQ, CaseA.sum_cross (P ∪ Q) R]
  have hsum : ∑ r ∈ R, dS G (P ∪ Q) r = (∑ r ∈ R, dS G P r) + (∑ r ∈ R, dS G Q r) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun r _ => dS_union hPQ r)
  rw [hsum]; ring
theorem fc_bip_hi (c : Fin 3 → SimpleGraph (Fin 25))
    (hc : (⊤ : SimpleGraph (Fin 25)).IsEdgeColouring c) (hno : ∀ i, ¬ cycleGraph 7 ⊑ c i)
    (i : Fin 3) {P Q : Finset (Fin 25)} (hB : BipCfg c i P Q) (hle : P.card ≤ Q.card)
    (hcase : 10 ≤ P.card ∨ 11 ≤ Q.card ∨ (P.card = 9 ∧ Q.card = 10)) : False := by
  set R := Finset.univ \ (P ∪ Q) with hR
  have memR : ∀ r, r ∈ R ↔ r ∉ P ∪ Q := fun r => by rw [hR]; simp
  have hRc : R.card + P.card + Q.card = 25 := by
    rw [hR, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_union_of_disjoint hB.disj]
    have := Finset.card_le_univ (P ∪ Q)
    rw [Finset.card_union_of_disjoint hB.disj, Fintype.card_fin] at this; omega
  have dR : ∀ S ⊆ R, Disjoint P S ∧ Disjoint Q S := fun S hS =>
    ⟨Finset.disjoint_left.mpr (fun x hx hxS => (memR x).mp (hS hxS) (Finset.mem_union_left Q hx)),
     Finset.disjoint_left.mpr (fun x hx hxS => (memR x).mp (hS hxS) (Finset.mem_union_right P hx))⟩
  have small : ∀ B S : Finset (Fin 25), (∀ u ∈ B, ∀ v ∈ B, ¬ (c i).Adj u v) → S ⊆ R →
      (∀ r ∈ S, dS (c i) B r = 0) → Disjoint B S → 10 ≤ B.card → B.card ≤ 12 →
      S.card + B.card ≤ 12 := by
    intro B S hBi _ h0 hd h10 h12
    by_contra h
    obtain ⟨T, hTS, hTc⟩ := Finset.exists_subset_card_eq (n := 13 - B.card) (s := S) (by omega)
    have h7 := t13B c hc hno i B T hBi (Finset.disjoint_of_subset_right hTS hd) (by omega)
    rw [Finset.sum_eq_zero (fun r hr => h0 r (hTS hr))] at h7
    have := E2_le (G := c i) T; rw [hTc] at this
    have : (13 - B.card) * (13 - B.card - 1) ≤ 6 := by
      interval_cases h : B.card <;> omega
    omega
  set A := R.filter (fun r => dS (c i) Q r = 0) with hA_def
  set RQ := R.filter (fun r => 1 ≤ dS (c i) Q r) with hRQ_def
  have hARQ_disj : Disjoint A RQ := Finset.disjoint_left.mpr (fun r h1 h2 => by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega)
  have hARQ_un : A ∪ RQ = R := by
    ext r; simp only [A, RQ, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hr; by_cases h0 : dS (c i) Q r = 0 <;> [left; right] <;> exact ⟨hr, by omega⟩
  have hARQ_card : A.card + RQ.card = R.card := by
    rw [← Finset.card_union_of_disjoint hARQ_disj, hARQ_un]
  have hRQ_noP : ∀ r ∈ RQ, dS (c i) P r = 0 := fun r hr => by
    have hr' := Finset.mem_filter.mp hr
    rcases hB.f1 r ((memR r).mp hr'.1) with h0 | h0
    · exact h0
    · omega
  have hA_noQ : ∀ r ∈ A, dS (c i) Q r = 0 := fun r hr => (Finset.mem_filter.mp hr).2
  have hA1 : 10 ≤ Q.card → A.card + Q.card ≤ 12 := fun hq10 =>
    small Q A hB.iQ (Finset.filter_subset _ _) hA_noQ (dR _ (Finset.filter_subset _ _)).2 hq10 hB.q12
  rcases hcase with hp10 | hq11 | ⟨hp9, hq10⟩
  ·
    have h1 := hA1 (by omega)
    set B := R.filter (fun r => dS (c i) P r = 0)
    have h2 := small P B hB.iP (Finset.filter_subset _ _) (fun r hr => (Finset.mem_filter.mp hr).2)
      (dR _ (Finset.filter_subset _ _)).1 hp10 hB.p12
    have hcov : R ⊆ A ∪ B := fun r hr => by
      rcases hB.f1 r ((memR r).mp hr) with h0 | h0
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr, h0⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hr, h0⟩)
    have := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    omega
  ·
    have hA_le := hA1 (by omega)
    have iQe : ∀ y, ∀ u ∈ Q.erase y, ∀ v ∈ Q.erase y, ¬ (c i).Adj u v := fun y u hu v hv =>
      hB.iQ u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv)
    have smallC : ∀ y ∈ Q, (R.filter (fun r => dS (c i) Q r = 1 ∧ (c i).Adj r y)).card + Q.card ≤ 13 := by
      intro y hy
      by_contra h
      set Cy := R.filter (fun r => dS (c i) Q r = 1 ∧ (c i).Adj r y)
      obtain ⟨S, hS, hSc⟩ := Finset.exists_subset_card_eq (n := 14 - Q.card) (s := Cy) (by omega)
      have hSR : S ⊆ R := hS.trans (Finset.filter_subset _ _)
      have h7 := t13B c hc hno i (Q.erase y) S (iQe y)
        (Finset.disjoint_of_subset_left (Finset.erase_subset y Q) (dR S hSR).2)
        (by rw [Finset.card_erase_of_mem hy]; omega)
      rw [Finset.sum_eq_zero (fun r hr => by
        have h' := (Finset.mem_filter.mp (hS hr)).2
        have hsub : (Q.erase y).filter ((c i).Adj r) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro v hv hrv
          have hvQ := Finset.mem_of_mem_erase hv
          have hvne := Finset.ne_of_mem_erase hv
          have h2 : ({v, y} : Finset (Fin 25)) ⊆ Q.filter ((c i).Adj r) := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨hvQ, hrv⟩
            · exact Finset.mem_filter.mpr ⟨hy, h'.2⟩
          have hc2 := Finset.card_le_card h2
          rw [Finset.card_pair hvne] at hc2
          unfold dS at h'; omega
        unfold dS; rw [hsub]; rfl)] at h7
      have := E2_le (G := c i) S; rw [hSc] at this
      have : (14 - Q.card) * (14 - Q.card - 1) ≤ 6 := by
        have := hB.q12; interval_cases hq : Q.card <;> omega
      omega
    rcases Nat.lt_or_ge Q.card 12 with hq11' | hq12
    ·
      have hqeq : Q.card = 11 := by omega
      have hRQsz : 13 - P.card ≤ RQ.card := by omega
      obtain ⟨S, hSRQ, hSc⟩ := Finset.exists_subset_card_eq (n := 13 - P.card) (s := RQ) hRQsz
      have hSR : S ⊆ R := hSRQ.trans (Finset.filter_subset _ _)
      have hdeg1 : ∀ r ∈ S, dS (c i) S r ≤ 1 := by
        intro r hr
        by_contra h2
        obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by unfold dS at h2; omega : 1 < (S.filter ((c i).Adj r)).card)
        obtain ⟨huS, hru⟩ := Finset.mem_filter.mp hu
        obtain ⟨hvS, hrv⟩ := Finset.mem_filter.mp hv
        have hrQ := (Finset.mem_filter.mp (hSRQ hr)).2
        have huQ := (Finset.mem_filter.mp (hSRQ huS)).2
        have hvQ := (Finset.mem_filter.mp (hSRQ hvS)).2
        obtain ⟨y1, hy1Q, ⟨hry1_1, hry1⟩, ⟨huy1_1, huy1⟩⟩ :=
          class_of_adj hB ((memR r).mp (hSR hr)) ((memR u).mp (hSR huS)) hru hrQ huQ
        obtain ⟨y2, hy2Q, ⟨_, hry2⟩, ⟨hvy2_1, hvy2⟩⟩ :=
          class_of_adj hB ((memR r).mp (hSR hr)) ((memR v).mp (hSR hvS)) hrv hrQ hvQ
        have hy12 : y2 = y1 := by
          by_contra hne
          have hsub : ({y1, y2} : Finset (Fin 25)) ⊆ Q.filter ((c i).Adj r) := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨by assumption, by assumption⟩
          have := Finset.card_le_card hsub; rw [Finset.card_pair (Ne.symm hne)] at this
          unfold dS at hry1_1; omega
        subst hy12
        have h3sub : ({r, u, v} : Finset (Fin 25)) ⊆ R.filter (fun w => dS (c i) Q w = 1 ∧ (c i).Adj w y2) := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hSR hr, hry1_1, hry2⟩
          · exact Finset.mem_filter.mpr ⟨hSR huS, huy1_1, huy1⟩
          · exact Finset.mem_filter.mpr ⟨hSR hvS, hvy2_1, hvy2⟩
        have hru_ne : r ≠ u := fun e => (c i).irrefl (e ▸ hru)
        have hrv_ne : r ≠ v := fun e => (c i).irrefl (e ▸ hrv)
        have hc3 : ({r, u, v} : Finset (Fin 25)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hru_ne, hrv_ne]), Finset.card_pair huv]
        have := Finset.card_le_card h3sub; rw [hc3] at this
        have := smallC y2 hy2Q
        omega
      have hE : E2 (c i) S ≤ 6 := by
        have hsum : E2 (c i) S ≤ S.card := by
          unfold E2
          calc ∑ r ∈ S, dS (c i) S r ≤ ∑ _r ∈ S, 1 := Finset.sum_le_sum hdeg1
            _ = S.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
        have := hB.p7; omega
      have h7 := t13B c hc hno i P S hB.iP (dR S hSR).1 (by have := hB.p7; omega)
      rw [Finset.sum_eq_zero (fun r hr => hRQ_noP r (hSRQ hr))] at h7
      omega
    ·
      have hqeq : Q.card = 12 := by have := hB.q12; omega
      have hA0 : A = ∅ := Finset.card_eq_zero.mp (by omega)
      have hRQeq : RQ = R := by rw [← hARQ_un, hA0, Finset.empty_union]
      refine a12 c hc hno i (P ∪ R) (by rw [Finset.card_union_of_disjoint (dR R (Finset.Subset.refl _)).1]; omega) ?_
      intro u hu v hv huv
      rw [Finset.mem_union] at hu hv
      rcases hu with hu | hu <;> rcases hv with hv | hv
      · exact hB.iP u hu v hv huv
      · have h0 := hRQ_noP v (hRQeq.symm ▸ hv)
        have : u ∈ P.filter ((c i).Adj v) := Finset.mem_filter.mpr ⟨hu, huv.symm⟩
        unfold dS at h0; rw [Finset.card_eq_zero] at h0; rw [h0] at this; simp at this
      · have h0 := hRQ_noP u (hRQeq.symm ▸ hu)
        have : v ∈ P.filter ((c i).Adj u) := Finset.mem_filter.mpr ⟨hv, huv⟩
        unfold dS at h0; rw [Finset.card_eq_zero] at h0; rw [h0] at this; simp at this
      · have huQ := (Finset.mem_filter.mp (hRQeq.symm ▸ hu)).2
        have hvQ := (Finset.mem_filter.mp (hRQeq.symm ▸ hv)).2
        obtain ⟨y, hyQ, ⟨hu1, huy⟩, ⟨hv1, hvy⟩⟩ :=
          class_of_adj hB ((memR u).mp hu) ((memR v).mp hv) huv huQ hvQ
        have h2sub : ({u, v} : Finset (Fin 25)) ⊆ R.filter (fun w => dS (c i) Q w = 1 ∧ (c i).Adj w y) := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hu, hu1, huy⟩
          · exact Finset.mem_filter.mpr ⟨hv, hv1, hvy⟩
        have hc2 := Finset.card_le_card h2sub
        rw [Finset.card_pair (fun e => (c i).irrefl (e ▸ huv))] at hc2
        have := smallC y hyQ; omega
  ·
    have hA_le := hA1 (by omega)
    have hDRQ : Dense4 (c i) RQ := by
      intro S hS hSc
      have hSR : S ⊆ R := hS.trans (Finset.filter_subset _ _)
      have h7 := t13B c hc hno i P S hB.iP (dR S hSR).1 (by omega)
      rw [Finset.sum_eq_zero (fun r hr => hRQ_noP r (hS hr))] at h7
      omega
    obtain ⟨r0, hr0⟩ := Finset.card_pos.mp (by omega : 0 < RQ.card)
    have hd0 := dense4_deg hDRQ hr0
    obtain ⟨r1, hr1⟩ := Finset.card_pos.mp (by unfold dS at hd0; omega : 0 < (RQ.filter ((c i).Adj r0)).card)
    obtain ⟨hr1RQ, hr01⟩ := Finset.mem_filter.mp hr1
    obtain ⟨y, hyQ, ⟨hr0_1, hr0y⟩, _⟩ := class_of_adj hB ((memR r0).mp (Finset.filter_subset _ _ hr0))
      ((memR r1).mp (Finset.filter_subset _ _ hr1RQ)) hr01
      (Finset.mem_filter.mp hr0).2 (Finset.mem_filter.mp hr1RQ).2
    set Cy := RQ.filter (fun r => dS (c i) Q r = 1 ∧ (c i).Adj r y)
    have hCy_all : Cy = RQ := by
      by_contra hne
      set Rest := RQ \ Cy
      have hRest_pos : 1 ≤ Rest.card := by
        have hsub : Cy ⊆ RQ := Finset.filter_subset _ _
        have hCle : Cy.card ≤ RQ.card := Finset.card_le_card hsub
        have hsd : Rest.card = RQ.card - Cy.card := Finset.card_sdiff_of_subset hsub
        by_contra h0
        exact hne (Finset.eq_of_subset_of_card_le hsub (by omega))
      have hCy_pos : 1 ≤ Cy.card := Finset.card_pos.mpr ⟨r0, Finset.mem_filter.mpr ⟨hr0, hr0_1, hr0y⟩⟩
      have hnoE : ∀ u ∈ Cy, ∀ v ∈ Rest, ¬ (c i).Adj u v := by
        intro u hu v hv huv
        obtain ⟨huRQ, hu1, huy⟩ := Finset.mem_filter.mp hu
        obtain ⟨hvRQ, hvC⟩ := Finset.mem_sdiff.mp hv
        obtain ⟨y', hy'Q, ⟨_, huy'⟩, ⟨hv1, hvy'⟩⟩ := class_of_adj hB
          ((memR u).mp (Finset.filter_subset _ _ huRQ)) ((memR v).mp (Finset.filter_subset _ _ hvRQ))
          huv (Finset.mem_filter.mp huRQ).2 (Finset.mem_filter.mp hvRQ).2
        have hy' : y' = y := by
          by_contra hye
          have hsub : ({y, y'} : Finset (Fin 25)) ⊆ Q.filter ((c i).Adj u) := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨by assumption, by assumption⟩
          have := Finset.card_le_card hsub; rw [Finset.card_pair (Ne.symm hye)] at this
          unfold dS at hu1; omega
        exact hvC (Finset.mem_filter.mpr ⟨hvRQ, hv1, hy' ▸ hvy'⟩)
      have hCsub : Cy ⊆ RQ := Finset.filter_subset _ _
      have hcut := dense4_cut hDRQ hCsub Finset.sdiff_subset
        Finset.disjoint_sdiff hCy_pos hRest_pos hnoE
      rw [Finset.card_sdiff_of_subset hCsub] at hcut
      have hCle : Cy.card ≤ RQ.card := Finset.card_le_card hCsub
      omega
    have hDR : Dense4 (c i) R := by
      intro S hS hSc
      have iQe : ∀ u ∈ Q.erase y, ∀ v ∈ Q.erase y, ¬ (c i).Adj u v := fun u hu v hv =>
        hB.iQ u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv)
      have h7 := t13B c hc hno i (Q.erase y) S iQe
        (Finset.disjoint_of_subset_left (Finset.erase_subset y Q) (dR S hS).2)
        (by rw [Finset.card_erase_of_mem hyQ]; omega)
      rw [Finset.sum_eq_zero (fun r hr => by
        have hrR := hS hr
        rw [← hARQ_un] at hrR
        rcases Finset.mem_union.mp hrR with hrA | hrRQ
        · have h0 := hA_noQ r hrA
          have := dS_mono (G := c i) (Finset.erase_subset y Q) r; omega
        · have hCy' := Finset.mem_filter.mp (hCy_all.symm ▸ hrRQ)
          have hsub : (Q.erase y).filter ((c i).Adj r) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro v hv hrv
            have h2 : ({v, y} : Finset (Fin 25)) ⊆ Q.filter ((c i).Adj r) := by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hv, hrv⟩
              · exact Finset.mem_filter.mpr ⟨hyQ, hCy'.2.2⟩
            have hc2 := Finset.card_le_card h2; rw [Finset.card_pair (Finset.ne_of_mem_erase hv)] at hc2
            have := hCy'.2.1; unfold dS at this; omega
          unfold dS; rw [hsub]; rfl)] at h7
      omega
    exact dense4_no_class4 (hno i) hDR (C := RQ) (by omega) (Finset.filter_subset _ _) (by omega)
      (fun hyR => (memR y).mp hyR (Finset.mem_union_right P hyQ))
      (fun v hv => by have hvC : v ∈ Cy := hCy_all.symm ▸ hv; exact (Finset.mem_filter.mp hvC).2.2)
theorem dense4_RQ_single_class {c : Fin 3 → SimpleGraph (Fin 25)} {i : Fin 3}
    {P Q W : Finset (Fin 25)} (hB : BipCfg c i P Q)
    (hWR : ∀ r ∈ W, r ∉ P ∪ Q) (hWQ : ∀ r ∈ W, 1 ≤ dS (c i) Q r)
    (hDW : Dense4 (c i) W) (hW4 : 4 ≤ W.card) :
    ∃ y ∈ Q, ∀ r ∈ W, dS (c i) Q r = 1 ∧ (c i).Adj r y := by
  obtain ⟨r0, hr0⟩ := Finset.card_pos.mp (by omega : 0 < W.card)
  have hd0 := dense4_deg hDW hr0
  obtain ⟨r1, hr1⟩ := Finset.card_pos.mp (by unfold dS at hd0; omega : 0 < (W.filter ((c i).Adj r0)).card)
  obtain ⟨hr1W, hr01⟩ := Finset.mem_filter.mp hr1
  obtain ⟨y, hyQ, ⟨hr0_1, hr0y⟩, _⟩ := class_of_adj hB (hWR r0 hr0) (hWR r1 hr1W) hr01
    (hWQ r0 hr0) (hWQ r1 hr1W)
  refine ⟨y, hyQ, ?_⟩
  set Cy := W.filter (fun r => dS (c i) Q r = 1 ∧ (c i).Adj r y)
  have hCy_all : Cy = W := by
    by_contra hne
    set Rest := W \ Cy
    have hRest_pos : 1 ≤ Rest.card := by
      have hsub : Cy ⊆ W := Finset.filter_subset _ _
      have hCle : Cy.card ≤ W.card := Finset.card_le_card hsub
      have hsd : Rest.card = W.card - Cy.card := Finset.card_sdiff_of_subset hsub
      by_contra h0; exact hne (Finset.eq_of_subset_of_card_le hsub (by omega))
    have hCy_pos : 1 ≤ Cy.card := Finset.card_pos.mpr ⟨r0, Finset.mem_filter.mpr ⟨hr0, hr0_1, hr0y⟩⟩
    have hnoE : ∀ u ∈ Cy, ∀ v ∈ Rest, ¬ (c i).Adj u v := by
      intro u hu v hv huv
      obtain ⟨huW, hu1, huy⟩ := Finset.mem_filter.mp hu
      obtain ⟨hvW, hvC⟩ := Finset.mem_sdiff.mp hv
      obtain ⟨y', hy'Q, ⟨_, huy'⟩, ⟨hv1, hvy'⟩⟩ :=
        class_of_adj hB (hWR u huW) (hWR v hvW) huv (hWQ u huW) (hWQ v hvW)
      have hy' : y' = y := by
        by_contra hye
        have hsub : ({y, y'} : Finset (Fin 25)) ⊆ Q.filter ((c i).Adj u) := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨by assumption, by assumption⟩
        have := Finset.card_le_card hsub; rw [Finset.card_pair (Ne.symm hye)] at this
        unfold dS at hu1; omega
      exact hvC (Finset.mem_filter.mpr ⟨hvW, hv1, hy' ▸ hvy'⟩)
    have hCsub : Cy ⊆ W := Finset.filter_subset _ _
    have hcut := dense4_cut hDW hCsub Finset.sdiff_subset
      Finset.disjoint_sdiff hCy_pos hRest_pos hnoE
    rw [Finset.card_sdiff_of_subset hCsub] at hcut
    have hCle : Cy.card ≤ W.card := Finset.card_le_card hCsub
    omega
  intro r hr
  have hrC : r ∈ Cy := hCy_all.symm ▸ hr
  exact (Finset.mem_filter.mp hrC).2
theorem fc_bip_99 (c : Fin 3 → SimpleGraph (Fin 25))
    (hc : (⊤ : SimpleGraph (Fin 25)).IsEdgeColouring c) (hno : ∀ i, ¬ cycleGraph 7 ⊑ c i)
    (i : Fin 3) {P Q : Finset (Fin 25)} (hB : BipCfg c i P Q) (hp9 : P.card = 9) (hq9 : Q.card = 9)
    (h100 : 200 ≤ E2 (c i) Finset.univ) (hnc : NoCommon c i P Q) : False := by
  have caseI : ∀ P Q : Finset (Fin 25), BipCfg c i P Q → P.card = 9 → Q.card = 9 →
      NoCommon c i P Q → 4 ≤ ((Finset.univ \ (P ∪ Q)).filter (fun r => 1 ≤ dS (c i) Q r)).card →
      False := by
    intro P Q hB hp9 hq9 hnc hRQ4
    set R := Finset.univ \ (P ∪ Q) with hR
    have memR : ∀ r, r ∈ R ↔ r ∉ P ∪ Q := fun r => by rw [hR]; simp
    have hRc : R.card = 7 := by
      rw [hR, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_union_of_disjoint hB.disj, hp9, hq9]
    have dR : ∀ S ⊆ R, Disjoint P S ∧ Disjoint Q S := fun S hS =>
      ⟨Finset.disjoint_left.mpr (fun x hx hxS => (memR x).mp (hS hxS) (Finset.mem_union_left Q hx)),
       Finset.disjoint_left.mpr (fun x hx hxS => (memR x).mp (hS hxS) (Finset.mem_union_right P hx))⟩
    set RP := R.filter (fun r => 1 ≤ dS (c i) P r)
    set RQ := R.filter (fun r => 1 ≤ dS (c i) Q r)
    set Z := R.filter (fun r => dS (c i) P r = 0 ∧ dS (c i) Q r = 0)
    have hd_PQ : Disjoint RP RQ := Finset.disjoint_left.mpr (fun r h1 h2 => by
      have hr := (Finset.mem_filter.mp h1).1
      rcases hB.f1 r ((memR r).mp hr) with h0 | h0
      · have := (Finset.mem_filter.mp h1).2; omega
      · have := (Finset.mem_filter.mp h2).2; omega)
    have hd_PZ : Disjoint RP Z := Finset.disjoint_left.mpr (fun r h1 h2 => by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2.1; omega)
    have hd_QZ : Disjoint RQ Z := Finset.disjoint_left.mpr (fun r h1 h2 => by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2.2; omega)
    have hpart : RP ∪ (RQ ∪ Z) = R := by
      ext r; simp only [RP, RQ, Z, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hr
        by_cases hp : 1 ≤ dS (c i) P r
        · exact Or.inl ⟨hr, hp⟩
        · by_cases hq : 1 ≤ dS (c i) Q r
          · exact Or.inr (Or.inl ⟨hr, hq⟩)
          · exact Or.inr (Or.inr ⟨hr, by omega, by omega⟩)
    have hcards : RP.card + RQ.card + Z.card = 7 := by
      have hd1 : Disjoint RP (RQ ∪ Z) := Finset.disjoint_union_right.mpr ⟨hd_PQ, hd_PZ⟩
      rw [← hRc, ← hpart, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd_QZ]; omega
    set B := RQ ∪ Z
    have hBsub : B ⊆ R := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hB_noP : ∀ r ∈ B, dS (c i) P r = 0 := fun r hr => by
      rcases Finset.mem_union.mp hr with h1 | h1
      · rcases hB.f1 r ((memR r).mp (Finset.filter_subset _ _ h1)) with h0 | h0
        · exact h0
        · have := (Finset.mem_filter.mp h1).2; omega
      · exact (Finset.mem_filter.mp h1).2.1
    have hDB : Dense4 (c i) B := fun S hS hSc => by
      have h7 := t13B c hc hno i P S hB.iP (dR S (hS.trans hBsub)).1 (by omega)
      rw [Finset.sum_eq_zero (fun r hr => hB_noP r (hS hr))] at h7; omega
    have hDRQ : Dense4 (c i) RQ := fun S hS hSc => hDB S (hS.trans Finset.subset_union_left) hSc
    obtain ⟨y, hyQ, hRQy⟩ := dense4_RQ_single_class hB
      (fun r hr => (memR r).mp (Finset.filter_subset _ _ hr))
      (fun r hr => (Finset.mem_filter.mp hr).2) hDRQ hRQ4
    have hBle6 := dense4_le6 (hno i) hDB
    have hBne6 : B.card ≠ 6 := fun h6 =>
      dense4_no_class4 (hno i) hDB h6 Finset.subset_union_left hRQ4
        (fun hyB => (memR y).mp (hBsub hyB) (Finset.mem_union_right P hyQ))
        (fun v hv => (hRQy v hv).2)
    have hBle5 : RQ.card + Z.card ≤ 5 := by
      have : B.card = RQ.card + Z.card := Finset.card_union_of_disjoint hd_QZ; omega
    have hBnbr : ∀ b ∈ B, ∃ q ∈ RQ, (c i).Adj b q := by
      intro b hb
      by_contra hnoq
      simp only [not_exists, not_and] at hnoq
      rcases Finset.mem_union.mp hb with hbQ | hbZ
      · have hcut := dense4_cut hDB (Finset.singleton_subset_iff.mpr hb)
          ((Finset.erase_subset b RQ).trans Finset.subset_union_left)
          (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase b RQ)) (by simp)
          (by rw [Finset.card_erase_of_mem hbQ]; omega)
          (fun x hx v hv => by rw [Finset.mem_singleton.mp hx]; exact hnoq v (Finset.mem_of_mem_erase hv))
        rw [Finset.card_singleton, Finset.card_erase_of_mem hbQ] at hcut; omega
      · have hcut := dense4_cut hDB (Finset.singleton_subset_iff.mpr hb) Finset.subset_union_left
          (Finset.disjoint_singleton_left.mpr (fun h => Finset.disjoint_left.mp hd_QZ h hbZ)) (by simp)
          (by omega) (fun x hx v hv => by rw [Finset.mem_singleton.mp hx]; exact hnoq v hv)
        rw [Finset.card_singleton] at hcut; omega
    have hnoRPB : ∀ r ∈ RP, ∀ b ∈ B, ¬ (c i).Adj r b := by
      intro r hr b hb hrb
      obtain ⟨q, hq, hbq⟩ := hBnbr b hb
      exact hnc r q b ((memR r).mp (Finset.filter_subset _ _ hr))
        ((memR q).mp (Finset.filter_subset _ _ hq)) ((memR b).mp (hBsub hb))
        (Finset.mem_filter.mp hr).2 (Finset.mem_filter.mp hq).2 hrb hbq.symm
    have hRPZ3 : RP.card + Z.card ≤ 3 := by
      by_contra h4
      have hZpos : 1 ≤ Z.card := by omega
      have hRPpos : 1 ≤ RP.card := by omega
      set A := RP ∪ Z
      have hAsub : A ⊆ R := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hA_noQ : ∀ r ∈ A, dS (c i) Q r = 0 := fun r hr => by
        rcases Finset.mem_union.mp hr with h1 | h1
        · rcases hB.f1 r ((memR r).mp (Finset.filter_subset _ _ h1)) with h0 | h0
          · have := (Finset.mem_filter.mp h1).2; omega
          · exact h0
        · exact (Finset.mem_filter.mp h1).2.2
      have hDA : Dense4 (c i) A := fun S hS hSc => by
        have h7 := t13B c hc hno i Q S hB.iQ (dR S (hS.trans hAsub)).2 (by omega)
        rw [Finset.sum_eq_zero (fun r hr => hA_noQ r (hS hr))] at h7; omega
      have hcut := dense4_cut hDA Finset.subset_union_left Finset.subset_union_right hd_PZ hRPpos hZpos
        (fun r hr z hz => hnoRPB r hr z (Finset.mem_union_right RQ hz))
      omega
    have hE2R : E2 (c i) R = E2 (c i) RP + E2 (c i) B := by
      have hd1 : Disjoint RP B := Finset.disjoint_union_right.mpr ⟨hd_PQ, hd_PZ⟩
      rw [← hpart, E2_union_disj RP B hd1]
      have h0 : ∑ r ∈ RP, dS (c i) B r = 0 := Finset.sum_eq_zero (fun r hr => by
        unfold dS; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact fun b hb => hnoRPB r hr b hb)
      omega
    have hsumQ : ∑ r ∈ R, dS (c i) Q r = RQ.card := by
      have hd1 : Disjoint RP B := Finset.disjoint_union_right.mpr ⟨hd_PQ, hd_PZ⟩
      rw [← hpart, Finset.sum_union hd1, Finset.sum_union hd_QZ]
      have s1 : ∑ r ∈ RP, dS (c i) Q r = 0 := Finset.sum_eq_zero (fun r hr => by
        rcases hB.f1 r ((memR r).mp (Finset.filter_subset _ _ hr)) with h0 | h0
        · have := (Finset.mem_filter.mp hr).2; omega
        · exact h0)
      have s2 : ∑ r ∈ RQ, dS (c i) Q r = RQ.card := by
        calc ∑ r ∈ RQ, dS (c i) Q r = ∑ _r ∈ RQ, 1 := Finset.sum_congr rfl (fun r hr => (hRQy r hr).1)
          _ = RQ.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
      have s3 : ∑ r ∈ Z, dS (c i) Q r = 0 := Finset.sum_eq_zero (fun r hr => (Finset.mem_filter.mp hr).2.2)
      omega
    have hZle1 : Z.card ≤ 1 := by omega
    by_cases hZ1 : Z.card = 1
    ·
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < RQ.card)
      set T := Z ∪ {v}
      have hTd : Disjoint Z {v} := Finset.disjoint_singleton_right.mpr
        (fun h => Finset.disjoint_left.mp hd_QZ hv h)
      have hTsub : T ⊆ B := Finset.union_subset Finset.subset_union_right
        (Finset.singleton_subset_iff.mpr (Finset.mem_union_left Z hv))
      have hdRT : Disjoint RP T := Finset.disjoint_of_subset_right hTsub
        (Finset.disjoint_union_right.mpr ⟨hd_PQ, hd_PZ⟩)
      set S := RP ∪ T
      have hSc : S.card = 4 := by
        rw [Finset.card_union_of_disjoint hdRT, Finset.card_union_of_disjoint hTd, Finset.card_singleton]; omega
      have hSR : S ⊆ R := Finset.union_subset (Finset.filter_subset _ _) (hTsub.trans hBsub)
      have h7 := t13B c hc hno i Q S hB.iQ (dR S hSR).2 (by omega)
      have hEs : E2 (c i) S = E2 (c i) RP + E2 (c i) T := by
        rw [E2_union_disj RP T hdRT]
        have h0 : ∑ r ∈ RP, dS (c i) T r = 0 := Finset.sum_eq_zero (fun r hr => by
          unfold dS; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          exact fun t ht => hnoRPB r hr t (hTsub ht))
        omega
      have hsumS : ∑ r ∈ S, dS (c i) Q r = 1 := by
        rw [Finset.sum_union hdRT, Finset.sum_union hTd, Finset.sum_singleton]
        have s1 : ∑ r ∈ RP, dS (c i) Q r = 0 := Finset.sum_eq_zero (fun r hr => by
          rcases hB.f1 r ((memR r).mp (Finset.filter_subset _ _ hr)) with h0 | h0
          · have := (Finset.mem_filter.mp hr).2; omega
          · exact h0)
        have s2 : ∑ r ∈ Z, dS (c i) Q r = 0 := Finset.sum_eq_zero (fun r hr => (Finset.mem_filter.mp hr).2.2)
        rw [s1, s2, (hRQy v hv).1]; omega
      have e1 := E2_le (G := c i) RP
      have e2 := E2_le (G := c i) T
      have hTc : T.card = 2 := by rw [Finset.card_union_of_disjoint hTd, Finset.card_singleton]; omega
      rw [hTc] at e2
      have hRP2 : RP.card = 2 := by omega
      rw [hRP2] at e1
      omega
    ·
      have hZ0 : Z = ∅ := Finset.card_eq_zero.mp (by omega)
      have hBeq : B = RQ := by dsimp only [B]; rw [hZ0, Finset.union_empty]
      have hRP_deg1 : ∀ r ∈ RP, 1 ≤ dS (c i) RP r := by
        by_cases hRP2 : RP.card = 2
        ·
          obtain ⟨v1, hv1, v2, hv2, hv12⟩ := Finset.one_lt_card.mp (by omega : 1 < RQ.card)
          set T : Finset (Fin 25) := {v1, v2}
          have hTsub : T ⊆ B := fun x hx => by
            simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> exact Finset.mem_union_left Z (by assumption)
          have hdRT : Disjoint RP T := Finset.disjoint_of_subset_right hTsub
            (Finset.disjoint_union_right.mpr ⟨hd_PQ, hd_PZ⟩)
          set S := RP ∪ T
          have hTc : T.card = 2 := Finset.card_pair hv12
          have hSc : S.card = 4 := by rw [Finset.card_union_of_disjoint hdRT, hRP2, hTc]
          have hSR : S ⊆ R := Finset.union_subset (Finset.filter_subset _ _) (hTsub.trans hBsub)
          have h7 := t13B c hc hno i Q S hB.iQ (dR S hSR).2 (by omega)
          have hEs : E2 (c i) S = E2 (c i) RP + E2 (c i) T := by
            rw [E2_union_disj RP T hdRT]
            have h0 : ∑ r ∈ RP, dS (c i) T r = 0 := Finset.sum_eq_zero (fun r hr => by
              unfold dS; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              exact fun t ht => hnoRPB r hr t (hTsub ht))
            omega
          have hsumS : ∑ r ∈ S, dS (c i) Q r = 2 := by
            rw [Finset.sum_union hdRT, Finset.sum_pair hv12]
            have s1 : ∑ r ∈ RP, dS (c i) Q r = 0 := Finset.sum_eq_zero (fun r hr => by
              rcases hB.f1 r ((memR r).mp (Finset.filter_subset _ _ hr)) with h0 | h0
              · have := (Finset.mem_filter.mp hr).2; omega
              · exact h0)
            rw [s1, (hRQy v1 hv1).1, (hRQy v2 hv2).1]; norm_num
          have eT := E2_le (G := c i) T; rw [hTc] at eT
          have hRPpos : 1 ≤ E2 (c i) RP := by omega
          intro r hr
          obtain ⟨u, v, hu, hv, huv, hRPeq⟩ : ∃ u v, u ∈ RP ∧ v ∈ RP ∧ u ≠ v ∧ RP = {u, v} := by
            obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < RP.card)
            refine ⟨u, v, hu, hv, huv, (Finset.eq_of_subset_of_card_le ?_ ?_).symm⟩
            · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption
            · rw [Finset.card_pair huv, hRP2]
          by_contra h0
          have hn : ¬ (c i).Adj u v := by
            intro hadj
            rw [hRPeq] at hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
            rcases hr with rfl | rfl
            · have : v ∈ RP.filter ((c i).Adj r) := Finset.mem_filter.mpr ⟨hv, hadj⟩
              have := Finset.card_pos.mpr ⟨v, this⟩; unfold dS at h0; omega
            · have : u ∈ RP.filter ((c i).Adj r) := Finset.mem_filter.mpr ⟨hu, hadj.symm⟩
              have := Finset.card_pos.mpr ⟨u, this⟩; unfold dS at h0; omega
          have h0E : E2 (c i) RP = 0 := by
            rw [hRPeq]; unfold E2; rw [Finset.sum_pair huv]
            have du : dS (c i) {u, v} u = 0 := by
              unfold dS; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl; exact (c i).irrefl; exact hn
            have dv : dS (c i) {u, v} v = 0 := by
              unfold dS; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl; exact fun h => hn h.symm; exact (c i).irrefl
            omega
          omega
        ·
          have hRP3 : RP.card = 3 := by omega
          obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < RQ.card)
          have hdRv : Disjoint RP {v} := Finset.disjoint_singleton_right.mpr
            (fun h => Finset.disjoint_left.mp hd_PQ h hv)
          set S := RP ∪ {v}
          have hSc : S.card = 4 := by rw [Finset.card_union_of_disjoint hdRv, Finset.card_singleton, hRP3]
          have hSR : S ⊆ R := Finset.union_subset (Finset.filter_subset _ _)
            (Finset.singleton_subset_iff.mpr (Finset.filter_subset _ _ hv))
          have h7 := t13B c hc hno i Q S hB.iQ (dR S hSR).2 (by omega)
          have hEs : E2 (c i) S = E2 (c i) RP := by
            rw [E2_union_disj RP {v} hdRv]
            have h0 : ∑ r ∈ RP, dS (c i) {v} r = 0 := Finset.sum_eq_zero (fun r hr => by
              unfold dS; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro x hx; rw [Finset.mem_singleton.mp hx]; exact hnoRPB r hr v (Finset.mem_union_left Z hv))
            have h0v : E2 (c i) {v} = 0 := by
              have := E2_le (G := c i) {v}; simp at this; omega
            omega
          have hsumS : ∑ r ∈ S, dS (c i) Q r = 1 := by
            rw [Finset.sum_union hdRv, Finset.sum_singleton]
            have s1 : ∑ r ∈ RP, dS (c i) Q r = 0 := Finset.sum_eq_zero (fun r hr => by
              rcases hB.f1 r ((memR r).mp (Finset.filter_subset _ _ hr)) with h0 | h0
              · have := (Finset.mem_filter.mp hr).2; omega
              · exact h0)
            rw [s1, (hRQy v hv).1]
          intro r hr
          by_contra h0
          have he := E2_erase (G := c i) hr
          have hle := E2_le (G := c i) (RP.erase r)
          rw [Finset.card_erase_of_mem hr, hRP3] at hle
          omega
      have hRP_light : ∀ r ∈ RP, dS (c i) P r = 1 := by
        intro r hr
        have hd := hRP_deg1 r hr
        obtain ⟨r', hr'⟩ := Finset.card_pos.mp (by unfold dS at hd; omega : 0 < (RP.filter ((c i).Adj r)).card)
        obtain ⟨hr'RP, hrr'⟩ := Finset.mem_filter.mp hr'
        obtain ⟨_, _, ⟨h1, _⟩, _⟩ := class_of_adj hB.symm
          (by rw [Finset.union_comm]; exact (memR r).mp (Finset.filter_subset _ _ hr))
          (by rw [Finset.union_comm]; exact (memR r').mp (Finset.filter_subset _ _ hr'RP))
          hrr' (Finset.mem_filter.mp hr).2 (Finset.mem_filter.mp hr'RP).2
        exact h1
      have hsumP : ∑ r ∈ R, dS (c i) P r = RP.card := by
        have hd1 : Disjoint RP B := Finset.disjoint_union_right.mpr ⟨hd_PQ, hd_PZ⟩
        rw [← hpart, Finset.sum_union hd1]
        have s1 : ∑ r ∈ RP, dS (c i) P r = RP.card := by
          calc ∑ r ∈ RP, dS (c i) P r = ∑ _r ∈ RP, 1 := Finset.sum_congr rfl hRP_light
            _ = RP.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
        have s2 : ∑ r ∈ B, dS (c i) P r = 0 := Finset.sum_eq_zero hB_noP
        omega
      have huniv := E2_univ_bip (G := c i) hB.disj hB.iP hB.iQ
      dsimp only at huniv
      have hPQe : ∑ u ∈ P, dS (c i) Q u ≤ 81 := by
        calc ∑ u ∈ P, dS (c i) Q u ≤ ∑ _u ∈ P, Q.card := Finset.sum_le_sum (fun u _ => dS_le_card Q u)
          _ = P.card * Q.card := by rw [Finset.sum_const, smul_eq_mul]
          _ = 81 := by rw [hp9, hq9]
      have eRP := E2_le (G := c i) RP
      have eRQ := E2_le (G := c i) RQ
      rw [← hR] at huniv
      rw [hBeq] at hE2R
      have hRP_cases : RP.card = 2 ∨ RP.card = 3 := by omega
      rcases hRP_cases with h2 | h3
      · have h5 : RQ.card = 5 := by omega
        rw [h2] at eRP; rw [h5] at eRQ; omega
      · have h4 : RQ.card = 4 := by omega
        rw [h3] at eRP; rw [h4] at eRQ; omega
  set R := Finset.univ \ (P ∪ Q) with hR
  set RP := R.filter (fun r => 1 ≤ dS (c i) P r)
  set RQ := R.filter (fun r => 1 ≤ dS (c i) Q r)
  by_cases hQ4 : 4 ≤ RQ.card
  · exact caseI P Q hB hp9 hq9 hnc hQ4
  by_cases hP4 : 4 ≤ RP.card
  · exact caseI Q P hB.symm hq9 hp9 hnc.symm (by rw [Finset.union_comm]; exact hP4)
  have memR : ∀ r, r ∈ R ↔ r ∉ P ∪ Q := fun r => by rw [hR]; simp
  have hRc : R.card = 7 := by
    rw [hR, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_union_of_disjoint hB.disj, hp9, hq9]
  have dR : ∀ S ⊆ R, Disjoint P S ∧ Disjoint Q S := fun S hS =>
    ⟨Finset.disjoint_left.mpr (fun x hx hxS => (memR x).mp (hS hxS) (Finset.mem_union_left Q hx)),
     Finset.disjoint_left.mpr (fun x hx hxS => (memR x).mp (hS hxS) (Finset.mem_union_right P hx))⟩
  set Z := R.filter (fun r => dS (c i) P r = 0 ∧ dS (c i) Q r = 0)
  have hd_PQ : Disjoint RP RQ := Finset.disjoint_left.mpr (fun r h1 h2 => by
    rcases hB.f1 r ((memR r).mp (Finset.filter_subset _ _ h1)) with h0 | h0
    · have := (Finset.mem_filter.mp h1).2; omega
    · have := (Finset.mem_filter.mp h2).2; omega)
  have hd_PZ : Disjoint RP Z := Finset.disjoint_left.mpr (fun r h1 h2 => by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2.1; omega)
  have hd_QZ : Disjoint RQ Z := Finset.disjoint_left.mpr (fun r h1 h2 => by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2.2; omega)
  have hpart : RP ∪ (RQ ∪ Z) = R := by
    ext r; simp only [RP, RQ, Z, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hr
      by_cases hp : 1 ≤ dS (c i) P r
      · exact Or.inl ⟨hr, hp⟩
      · by_cases hq : 1 ≤ dS (c i) Q r
        · exact Or.inr (Or.inl ⟨hr, hq⟩)
        · exact Or.inr (Or.inr ⟨hr, by omega, by omega⟩)
  have hcards : RP.card + RQ.card + Z.card = 7 := by
    have hd1 : Disjoint RP (RQ ∪ Z) := Finset.disjoint_union_right.mpr ⟨hd_PQ, hd_PZ⟩
    rw [← hRc, ← hpart, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd_QZ]; omega
  set A := RP ∪ Z
  set B := RQ ∪ Z
  have hAsub : A ⊆ R := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hBsub : B ⊆ R := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hDA : Dense4 (c i) A := fun S hS hSc => by
    have h7 := t13B c hc hno i Q S hB.iQ (dR S (hS.trans hAsub)).2 (by omega)
    rw [Finset.sum_eq_zero (fun r hr => by
      rcases Finset.mem_union.mp (hS hr) with h1 | h1
      · rcases hB.f1 r ((memR r).mp (Finset.filter_subset _ _ h1)) with h0 | h0
        · have := (Finset.mem_filter.mp h1).2; omega
        · exact h0
      · exact (Finset.mem_filter.mp h1).2.2)] at h7
    omega
  have hDB : Dense4 (c i) B := fun S hS hSc => by
    have h7 := t13B c hc hno i P S hB.iP (dR S (hS.trans hBsub)).1 (by omega)
    rw [Finset.sum_eq_zero (fun r hr => by
      rcases Finset.mem_union.mp (hS hr) with h1 | h1
      · rcases hB.f1 r ((memR r).mp (Finset.filter_subset _ _ h1)) with h0 | h0
        · exact h0
        · have := (Finset.mem_filter.mp h1).2; omega
      · exact (Finset.mem_filter.mp h1).2.1)] at h7
    omega
  have hAle6 := dense4_le6 (hno i) hDA
  have hBle6 := dense4_le6 (hno i) hDB
  have hRP1 : 1 ≤ RP.card := by
    have : B.card = RQ.card + Z.card := Finset.card_union_of_disjoint hd_QZ; omega
  have hRQ1 : 1 ≤ RQ.card := by
    have : A.card = RP.card + Z.card := Finset.card_union_of_disjoint hd_PZ; omega
  set Z1 := Z.filter (fun z => dS (c i) RP z = 0)
  set Z2 := Z.filter (fun z => dS (c i) RQ z = 0)
  have hZcov : Z ⊆ Z1 ∪ Z2 := by
    intro z hz
    by_cases h1 : dS (c i) RP z = 0
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz, h1⟩)
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz, ?_⟩)
      by_contra h2
      obtain ⟨r, hr⟩ := Finset.card_pos.mp (by unfold dS at h1; omega : 0 < (RP.filter ((c i).Adj z)).card)
      obtain ⟨r', hr'⟩ := Finset.card_pos.mp (by unfold dS at h2; omega : 0 < (RQ.filter ((c i).Adj z)).card)
      obtain ⟨hrRP, hzr⟩ := Finset.mem_filter.mp hr
      obtain ⟨hr'RQ, hzr'⟩ := Finset.mem_filter.mp hr'
      exact hnc r r' z ((memR r).mp (Finset.filter_subset _ _ hrRP))
        ((memR r').mp (Finset.filter_subset _ _ hr'RQ)) ((memR z).mp (Finset.filter_subset _ _ hz))
        (Finset.mem_filter.mp hrRP).2 (Finset.mem_filter.mp hr'RQ).2 hzr.symm hzr'.symm
  have hZ1le : RP.card + Z1.card ≤ 3 := by
    by_cases h0 : Z1.card = 0
    · omega
    · exact dense4_cut hDA Finset.subset_union_left
        ((Finset.filter_subset _ _).trans Finset.subset_union_right)
        (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hd_PZ) hRP1 (by omega)
        (fun r hr z hz hrz => by
          have h0' := (Finset.mem_filter.mp hz).2
          have : r ∈ RP.filter ((c i).Adj z) := Finset.mem_filter.mpr ⟨hr, hrz.symm⟩
          unfold dS at h0'; rw [Finset.card_eq_zero] at h0'; rw [h0'] at this; simp at this)
  have hZ2le : RQ.card + Z2.card ≤ 3 := by
    by_cases h0 : Z2.card = 0
    · omega
    · exact dense4_cut hDB Finset.subset_union_left
        ((Finset.filter_subset _ _).trans Finset.subset_union_right)
        (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hd_QZ) hRQ1 (by omega)
        (fun r hr z hz hrz => by
          have h0' := (Finset.mem_filter.mp hz).2
          have : r ∈ RQ.filter ((c i).Adj z) := Finset.mem_filter.mpr ⟨hr, hrz.symm⟩
          unfold dS at h0'; rw [Finset.card_eq_zero] at h0'; rw [h0'] at this; simp at this)
  have hZc := (Finset.card_le_card hZcov).trans (Finset.card_union_le Z1 Z2)
  omega
theorem fc_bip_810 (c : Fin 3 → SimpleGraph (Fin 25))
    (hc : (⊤ : SimpleGraph (Fin 25)).IsEdgeColouring c) (hno : ∀ i, ¬ cycleGraph 7 ⊑ c i)
    (i : Fin 3) {P Q : Finset (Fin 25)} (hB : BipCfg c i P Q) (hp8 : P.card = 8) (hq10 : Q.card = 10)
    (h100 : 200 ≤ E2 (c i) Finset.univ) (hnc : NoCommon c i P Q) : False := by
  set R := Finset.univ \ (P ∪ Q) with hR
  have memR : ∀ r, r ∈ R ↔ r ∉ P ∪ Q := fun r => by rw [hR]; simp
  have hRc : R.card = 7 := by
    rw [hR, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_union_of_disjoint hB.disj, hp8, hq10]
  have dR : ∀ S ⊆ R, Disjoint P S ∧ Disjoint Q S := fun S hS =>
    ⟨Finset.disjoint_left.mpr (fun x hx hxS => (memR x).mp (hS hxS) (Finset.mem_union_left Q hx)),
     Finset.disjoint_left.mpr (fun x hx hxS => (memR x).mp (hS hxS) (Finset.mem_union_right P hx))⟩
  set A := R.filter (fun r => dS (c i) Q r = 0)
  set RQ := R.filter (fun r => 1 ≤ dS (c i) Q r)
  have hd_ARQ : Disjoint A RQ := Finset.disjoint_left.mpr (fun r h1 h2 => by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega)
  have hARQ_un : A ∪ RQ = R := by
    ext r; simp only [A, RQ, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hr; by_cases h0 : dS (c i) Q r = 0 <;> [left; right] <;> exact ⟨hr, by omega⟩
  have hARQ_c : A.card + RQ.card = 7 := by
    rw [← hRc, ← hARQ_un, Finset.card_union_of_disjoint hd_ARQ]
  have hRQ_noP : ∀ r ∈ RQ, dS (c i) P r = 0 := fun r hr => by
    rcases hB.f1 r ((memR r).mp (Finset.filter_subset _ _ hr)) with h0 | h0
    · exact h0
    · have := (Finset.mem_filter.mp hr).2; omega
  have hA_noQ : ∀ r ∈ A, dS (c i) Q r = 0 := fun r hr => (Finset.mem_filter.mp hr).2
  have hAle2 : A.card ≤ 2 := by
    by_contra h3
    obtain ⟨S, hSA, hSc⟩ := Finset.exists_subset_card_eq (n := 3) (s := A) (by omega)
    have h7 := t13B c hc hno i Q S hB.iQ (dR S (hSA.trans (Finset.filter_subset _ _))).2 (by omega)
    rw [Finset.sum_eq_zero (fun r hr => hA_noQ r (hSA hr))] at h7
    have := E2_le (G := c i) S; rw [hSc] at this; omega
  let Cy : Fin 25 → Finset (Fin 25) := fun y => RQ.filter (fun r => dS (c i) Q r = 1 ∧ (c i).Adj r y)
  have hDAy : ∀ y ∈ Q, Dense4 (c i) (A ∪ Cy y) := by
    intro y hy S hS hSc
    have hSR : S ⊆ R := hS.trans (Finset.union_subset (Finset.filter_subset _ _)
      ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)))
    have iQe : ∀ u ∈ Q.erase y, ∀ v ∈ Q.erase y, ¬ (c i).Adj u v := fun u hu v hv =>
      hB.iQ u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv)
    have h7 := t13B c hc hno i (Q.erase y) S iQe
      (Finset.disjoint_of_subset_left (Finset.erase_subset y Q) (dR S hSR).2)
      (by rw [Finset.card_erase_of_mem hy]; omega)
    rw [Finset.sum_eq_zero (fun r hr => by
      rcases Finset.mem_union.mp (hS hr) with hrA | hrC
      · have h0 := hA_noQ r hrA; have := dS_mono (G := c i) (Finset.erase_subset y Q) r; omega
      · have hC := (Finset.mem_filter.mp hrC).2
        have hsub : (Q.erase y).filter ((c i).Adj r) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro v hv hrv
          have h2 : ({v, y} : Finset (Fin 25)) ⊆ Q.filter ((c i).Adj r) := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hv, hrv⟩
            · exact Finset.mem_filter.mpr ⟨hy, hC.2⟩
          have hc2 := Finset.card_le_card h2; rw [Finset.card_pair (Finset.ne_of_mem_erase hv)] at hc2
          have := hC.1; unfold dS at this; omega
        unfold dS; rw [hsub]; rfl)] at h7
    omega
  have hCyle : ∀ y ∈ Q, A.card + (Cy y).card ≤ 5 := by
    intro y hy
    have hd : Disjoint A (Cy y) := Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hd_ARQ
    have hD := hDAy y hy
    have hle6 := dense4_le6 (hno i) hD
    rw [Finset.card_union_of_disjoint hd] at hle6
    by_contra h6
    have heq6 : (A ∪ Cy y).card = 6 := by rw [Finset.card_union_of_disjoint hd]; omega
    exact dense4_no_class4 (hno i) hD heq6 Finset.subset_union_right (by omega)
      (fun hyW => by
        have hWR : A ∪ Cy y ⊆ R := Finset.union_subset (Finset.filter_subset _ _)
          ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
        exact (memR y).mp (hWR hyW) (Finset.mem_union_right P hy))
      (fun v hv => (Finset.mem_filter.mp hv).2.2)
  have hRQ5 : ∀ S ⊆ RQ, S.card = 5 → 7 ≤ E2 (c i) S := by
    intro S hS hSc
    have hSR : S ⊆ R := hS.trans (Finset.filter_subset _ _)
    have h7 := t13B c hc hno i P S hB.iP (dR S hSR).1 (by omega)
    rw [Finset.sum_eq_zero (fun r hr => hRQ_noP r (hS hr))] at h7; omega
  let sameG : Fin 25 → Fin 25 → Prop := fun u v => u = v ∨ ∃ y ∈ Q, u ∈ Cy y ∧ v ∈ Cy y
  have sameG_refl : ∀ u, sameG u u := fun _ => Or.inl rfl
  have sameG_symm : ∀ u v, sameG u v → sameG v u := fun u v h => by
    rcases h with rfl | ⟨y, hy, hu, hv⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨y, hy, hv, hu⟩
  have sameG_trans : ∀ u v w, sameG u v → sameG v w → sameG u w := by
    intro u v w h1 h2
    rcases h1 with rfl | ⟨y1, hy1, hu1, hv1⟩
    · exact h2
    · rcases h2 with rfl | ⟨y2, hy2, hv2, hw2⟩
      · exact Or.inr ⟨y1, hy1, hu1, hv1⟩
      · have hy12 : y1 = y2 := by
          by_contra hne
          have hsub : ({y1, y2} : Finset (Fin 25)) ⊆ Q.filter ((c i).Adj v) := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨hy1, (Finset.mem_filter.mp hv1).2.2⟩
            · exact Finset.mem_filter.mpr ⟨hy2, (Finset.mem_filter.mp hv2).2.2⟩
          have := Finset.card_le_card hsub; rw [Finset.card_pair hne] at this
          have h1' := (Finset.mem_filter.mp hv1).2.1; unfold dS at h1'; omega
        exact Or.inr ⟨y1, hy1, hu1, hy12 ▸ hw2⟩
  have adj_sameG : ∀ u ∈ RQ, ∀ v ∈ RQ, (c i).Adj u v → sameG u v := by
    intro u hu v hv huv
    obtain ⟨y, hyQ, ⟨hu1, huy⟩, ⟨hv1, hvy⟩⟩ := class_of_adj hB
      ((memR u).mp (Finset.filter_subset _ _ hu)) ((memR v).mp (Finset.filter_subset _ _ hv))
      huv (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
    exact Or.inr ⟨y, hyQ, Finset.mem_filter.mpr ⟨hu, hu1, huy⟩, Finset.mem_filter.mpr ⟨hv, hv1, hvy⟩⟩
  let cls : Fin 25 → Finset (Fin 25) := fun u => RQ.filter (sameG u)
  have cls_le : ∀ u ∈ RQ, A.card + (cls u).card ≤ 5 := by
    intro u hu
    by_cases h1 : dS (c i) Q u = 1
    · obtain ⟨y, hy⟩ := Finset.card_pos.mp (by unfold dS at h1; omega : 0 < (Q.filter ((c i).Adj u)).card)
      obtain ⟨hyQ, huy⟩ := Finset.mem_filter.mp hy
      have hsub : cls u ⊆ Cy y := by
        intro v hv
        obtain ⟨hvRQ, hsg⟩ := Finset.mem_filter.mp hv
        rcases hsg with rfl | ⟨y', hy'Q, hu', hv'⟩
        · exact Finset.mem_filter.mpr ⟨hvRQ, h1, huy⟩
        · have hy' : y' = y := by
            by_contra hne
            have h2 : ({y, y'} : Finset (Fin 25)) ⊆ Q.filter ((c i).Adj u) := by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨hyQ, huy⟩
              · exact Finset.mem_filter.mpr ⟨hy'Q, (Finset.mem_filter.mp hu').2.2⟩
            have := Finset.card_le_card h2; rw [Finset.card_pair (Ne.symm hne)] at this
            unfold dS at h1; omega
          exact hy' ▸ hv'
      have := Finset.card_le_card hsub; have := hCyle y hyQ; omega
    · have hsub : cls u ⊆ {u} := by
        intro v hv
        obtain ⟨_, hsg⟩ := Finset.mem_filter.mp hv
        rcases hsg with rfl | ⟨y, _, hu', _⟩
        · exact Finset.mem_singleton_self _
        · exact absurd (Finset.mem_filter.mp hu').2.1 h1
      have := Finset.card_le_card hsub; rw [Finset.card_singleton] at this; omega
  have no3cls : ∀ u1 ∈ RQ, ∀ u2 ∈ RQ, ∀ u3 ∈ RQ,
      ¬ sameG u1 u2 → ¬ sameG u1 u3 → ¬ sameG u2 u3 → False := by
    intro u1 hu1 u2 hu2 u3 hu3 h12 h13 h23
    set G1 := cls u1
    set G2 := cls u2
    set G3 := cls u3
    have hd12 : Disjoint G1 G2 := Finset.disjoint_left.mpr (fun x h1 h2 =>
      h12 (sameG_trans u1 x u2 (Finset.mem_filter.mp h1).2 (sameG_symm _ _ (Finset.mem_filter.mp h2).2)))
    have hd13 : Disjoint G1 G3 := Finset.disjoint_left.mpr (fun x h1 h2 =>
      h13 (sameG_trans u1 x u3 (Finset.mem_filter.mp h1).2 (sameG_symm _ _ (Finset.mem_filter.mp h2).2)))
    have hd23 : Disjoint G2 G3 := Finset.disjoint_left.mpr (fun x h1 h2 =>
      h23 (sameG_trans u2 x u3 (Finset.mem_filter.mp h1).2 (sameG_symm _ _ (Finset.mem_filter.mp h2).2)))
    have hno_between : ∀ X Y : Finset (Fin 25), ∀ a b, X = cls a → Y = cls b → ¬ sameG a b →
        ∀ x ∈ X, ∀ y ∈ Y, ¬ (c i).Adj x y := by
      intro X Y a b hX hY hab x hx y hy hxy
      rw [hX] at hx; rw [hY] at hy
      have hxRQ := (Finset.mem_filter.mp hx).1; have hyRQ := (Finset.mem_filter.mp hy).1
      exact hab (sameG_trans a x b (Finset.mem_filter.mp hx).2
        (sameG_trans x y b (adj_sameG x hxRQ y hyRQ hxy) (sameG_symm _ _ (Finset.mem_filter.mp hy).2)))
    have pick3 : ∀ s1 s2 s3, s1 ≤ G1.card → s2 ≤ G2.card → s3 ≤ G3.card →
        s1 + s2 + s3 = 5 → s1 * (s1 - 1) + s2 * (s2 - 1) + s3 * (s3 - 1) ≤ 6 → False := by
      intro s1 s2 s3 h1 h2 h3 hsum hsq
      obtain ⟨T1, hT1, hT1c⟩ := Finset.exists_subset_card_eq h1
      obtain ⟨T2, hT2, hT2c⟩ := Finset.exists_subset_card_eq h2
      obtain ⟨T3, hT3, hT3c⟩ := Finset.exists_subset_card_eq h3
      have td12 : Disjoint T1 T2 := Finset.disjoint_of_subset_left hT1 (Finset.disjoint_of_subset_right hT2 hd12)
      have td13 : Disjoint T1 T3 := Finset.disjoint_of_subset_left hT1 (Finset.disjoint_of_subset_right hT3 hd13)
      have td23 : Disjoint T2 T3 := Finset.disjoint_of_subset_left hT2 (Finset.disjoint_of_subset_right hT3 hd23)
      set S := T1 ∪ (T2 ∪ T3)
      have hSsub : S ⊆ RQ := Finset.union_subset (hT1.trans (Finset.filter_subset _ _))
        (Finset.union_subset (hT2.trans (Finset.filter_subset _ _)) (hT3.trans (Finset.filter_subset _ _)))
      have hSc : S.card = 5 := by
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨td12, td13⟩),
          Finset.card_union_of_disjoint td23, hT1c, hT2c, hT3c]; omega
      have h7 := hRQ5 S hSsub hSc
      have hE : E2 (c i) S = E2 (c i) T1 + E2 (c i) T2 + E2 (c i) T3 := by
        rw [E2_union_disj T1 (T2 ∪ T3) (Finset.disjoint_union_right.mpr ⟨td12, td13⟩),
          E2_union_disj T2 T3 td23]
        have z1 : ∑ x ∈ T1, dS (c i) (T2 ∪ T3) x = 0 := Finset.sum_eq_zero (fun x hx => by
          unfold dS; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro y hy; rcases Finset.mem_union.mp hy with hy2 | hy3
          · exact hno_between G1 G2 u1 u2 rfl rfl h12 x (hT1 hx) y (hT2 hy2)
          · exact hno_between G1 G3 u1 u3 rfl rfl h13 x (hT1 hx) y (hT3 hy3))
        have z2 : ∑ x ∈ T2, dS (c i) T3 x = 0 := Finset.sum_eq_zero (fun x hx => by
          unfold dS; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          exact fun y hy => hno_between G2 G3 u2 u3 rfl rfl h23 x (hT2 hx) y (hT3 hy))
        omega
      have e1 := E2_le (G := c i) T1; rw [hT1c] at e1
      have e2 := E2_le (G := c i) T2; rw [hT2c] at e2
      have e3 := E2_le (G := c i) T3; rw [hT3c] at e3
      omega
    by_cases h4 : (RQ \ (G1 ∪ (G2 ∪ G3))).Nonempty
    ·
      obtain ⟨u4, hu4m⟩ := h4
      obtain ⟨hu4RQ, hu4not⟩ := Finset.mem_sdiff.mp hu4m
      have h14 : ¬ sameG u1 u4 := fun h => hu4not (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu4RQ, h⟩))
      have h24 : ¬ sameG u2 u4 := fun h => hu4not (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu4RQ, h⟩)))
      have h34 : ¬ sameG u3 u4 := fun h => hu4not (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu4RQ, h⟩)))
      set F4 : Finset (Fin 25) := {u1, u2, u3, u4}
      have hne12 : u1 ≠ u2 := fun e => h12 (e ▸ sameG_refl u1)
      have hne13 : u1 ≠ u3 := fun e => h13 (e ▸ sameG_refl u1)
      have hne14 : u1 ≠ u4 := fun e => h14 (e ▸ sameG_refl u1)
      have hne23 : u2 ≠ u3 := fun e => h23 (e ▸ sameG_refl u2)
      have hne24 : u2 ≠ u4 := fun e => h24 (e ▸ sameG_refl u2)
      have hne34 : u3 ≠ u4 := fun e => h34 (e ▸ sameG_refl u3)
      have hF4c : F4.card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [hne12, hne13, hne14]),
          Finset.card_insert_of_notMem (by simp [hne23, hne24]), Finset.card_pair hne34]
      have hF4sub : F4 ⊆ RQ := by
        intro x hx; simp only [F4, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
      have hdiff_pos : 0 < (RQ \ F4).card := by rw [Finset.card_sdiff_of_subset hF4sub, hF4c]; omega
      obtain ⟨u5, hu5m⟩ := Finset.card_pos.mp hdiff_pos
      obtain ⟨hu5RQ, hu5F4⟩ := Finset.mem_sdiff.mp hu5m
      set S := insert u5 F4
      have hSc : S.card = 5 := by rw [Finset.card_insert_of_notMem hu5F4, hF4c]
      have hSsub : S ⊆ RQ := Finset.insert_subset hu5RQ hF4sub
      have h7 := hRQ5 S hSsub hSc
      have hF4_ind : E2 (c i) F4 = 0 := Finset.sum_eq_zero (fun x hx => by
        unfold dS; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro y hy hxy
        have hsg := adj_sameG x (hF4sub hx) y (hF4sub hy) hxy
        simp only [F4, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
        · exact (c i).irrefl hxy
        · exact h12 hsg
        · exact h13 hsg
        · exact h14 hsg
        · exact h12 (sameG_symm _ _ hsg)
        · exact (c i).irrefl hxy
        · exact h23 hsg
        · exact h24 hsg
        · exact h13 (sameG_symm _ _ hsg)
        · exact h23 (sameG_symm _ _ hsg)
        · exact (c i).irrefl hxy
        · exact h34 hsg
        · exact h14 (sameG_symm _ _ hsg)
        · exact h24 (sameG_symm _ _ hsg)
        · exact h34 (sameG_symm _ _ hsg)
        · exact (c i).irrefl hxy)
      have hu5_le1 : dS (c i) F4 u5 ≤ 1 := by
        by_contra h2
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by unfold dS at h2; omega : 1 < (F4.filter ((c i).Adj u5)).card)
        obtain ⟨haF, hua⟩ := Finset.mem_filter.mp ha
        obtain ⟨hbF, hub⟩ := Finset.mem_filter.mp hb
        have hsg := sameG_trans a u5 b (sameG_symm _ _ (adj_sameG u5 hu5RQ a (hF4sub haF) hua))
          (adj_sameG u5 hu5RQ b (hF4sub hbF) hub)
        simp only [F4, Finset.mem_insert, Finset.mem_singleton] at haF hbF
        rcases haF with rfl | rfl | rfl | rfl <;> rcases hbF with rfl | rfl | rfl | rfl
        · exact hab rfl
        · exact h12 hsg
        · exact h13 hsg
        · exact h14 hsg
        · exact h12 (sameG_symm _ _ hsg)
        · exact hab rfl
        · exact h23 hsg
        · exact h24 hsg
        · exact h13 (sameG_symm _ _ hsg)
        · exact h23 (sameG_symm _ _ hsg)
        · exact hab rfl
        · exact h34 hsg
        · exact h14 (sameG_symm _ _ hsg)
        · exact h24 (sameG_symm _ _ hsg)
        · exact h34 (sameG_symm _ _ hsg)
        · exact hab rfl
      have hE := E2_erase (G := c i) (S := S) (x := u5) (Finset.mem_insert_self u5 F4)
      rw [Finset.erase_insert hu5F4, hF4_ind] at hE
      have hd5 : dS (c i) S u5 = dS (c i) F4 u5 := by rw [← dS_erase_self, Finset.erase_insert hu5F4]
      omega
    ·
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h4
      have hGsum : G1.card + G2.card + G3.card = RQ.card := by
        have heq : G1 ∪ (G2 ∪ G3) = RQ := Finset.Subset.antisymm
          (Finset.union_subset (Finset.filter_subset _ _)
            (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))) h4
        rw [← heq, Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hd12, hd13⟩),
          Finset.card_union_of_disjoint hd23]; omega
      have hG1 : 1 ≤ G1.card := Finset.card_pos.mpr ⟨u1, Finset.mem_filter.mpr ⟨hu1, sameG_refl u1⟩⟩
      have hG2 : 1 ≤ G2.card := Finset.card_pos.mpr ⟨u2, Finset.mem_filter.mpr ⟨hu2, sameG_refl u2⟩⟩
      have hG3 : 1 ≤ G3.card := Finset.card_pos.mpr ⟨u3, Finset.mem_filter.mpr ⟨hu3, sameG_refl u3⟩⟩
      by_cases g12 : 2 ≤ G1.card ∧ 2 ≤ G2.card
      · exact pick3 2 2 1 g12.1 g12.2 hG3 (by norm_num) (by norm_num)
      by_cases g13 : 2 ≤ G1.card ∧ 2 ≤ G3.card
      · exact pick3 2 1 2 g13.1 hG2 g13.2 (by norm_num) (by norm_num)
      by_cases g23 : 2 ≤ G2.card ∧ 2 ≤ G3.card
      · exact pick3 1 2 2 hG1 g23.1 g23.2 (by norm_num) (by norm_num)
      by_cases g1 : 3 ≤ G1.card
      · exact pick3 3 1 1 g1 hG2 hG3 (by norm_num) (by norm_num)
      by_cases g2 : 3 ≤ G2.card
      · exact pick3 1 3 1 hG1 g2 hG3 (by norm_num) (by norm_num)
      exact pick3 1 1 3 hG1 hG2 (by omega) (by norm_num) (by norm_num)
  obtain ⟨u1, hu1⟩ := Finset.card_pos.mp (by omega : 0 < RQ.card)
  set C1 := cls u1
  have hC1_le : A.card + C1.card ≤ 5 := cls_le u1 hu1
  have hC1sub : C1 ⊆ RQ := Finset.filter_subset _ _
  have hrest_pos : 0 < (RQ \ C1).card := by
    rw [Finset.card_sdiff_of_subset hC1sub]; omega
  obtain ⟨u2, hu2m⟩ := Finset.card_pos.mp hrest_pos
  obtain ⟨hu2, hu2C1⟩ := Finset.mem_sdiff.mp hu2m
  have h12 : ¬ sameG u1 u2 := fun h => hu2C1 (Finset.mem_filter.mpr ⟨hu2, h⟩)
  set C2 := cls u2
  have hC2_le : A.card + C2.card ≤ 5 := cls_le u2 hu2
  have hd12 : Disjoint C1 C2 := Finset.disjoint_left.mpr (fun x h1 h2 =>
    h12 (sameG_trans u1 x u2 (Finset.mem_filter.mp h1).2 (sameG_symm _ _ (Finset.mem_filter.mp h2).2)))
  have hRQ_split : C1 ∪ C2 = RQ := by
    refine Finset.Subset.antisymm (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) ?_
    intro x hx
    by_contra hnot
    exact no3cls u1 hu1 u2 hu2 x hx h12
      (fun h => hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h⟩)))
      (fun h => hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, h⟩)))
  have hC12_sum : C1.card + C2.card = RQ.card := by
    rw [← hRQ_split, Finset.card_union_of_disjoint hd12]
  have hC1_ge2 : 2 ≤ C1.card := by omega
  have hC2_ge2 : 2 ≤ C2.card := by omega
  have hno12 : ∀ x ∈ C1, ∀ y ∈ C2, ¬ (c i).Adj x y := fun x hx y hy hxy =>
    h12 (sameG_trans u1 x u2 (Finset.mem_filter.mp hx).2
      (sameG_trans x y u2 (adj_sameG x (Finset.filter_subset _ _ hx) y (Finset.filter_subset _ _ hy) hxy)
        (sameG_symm _ _ (Finset.mem_filter.mp hy).2)))
  have cls_is_Cy : ∀ u ∈ RQ, 2 ≤ (cls u).card → ∃ y ∈ Q, cls u = Cy y := by
    intro u hu h2
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by
      have huin : u ∈ cls u := Finset.mem_filter.mpr ⟨hu, sameG_refl u⟩
      rw [Finset.card_erase_of_mem huin]; omega : 0 < ((cls u).erase u).card)
    have hvu := Finset.ne_of_mem_erase hv
    have hvC := Finset.mem_of_mem_erase hv
    rcases (Finset.mem_filter.mp hvC).2 with hEq | ⟨y, hyQ, huCy, _⟩
    · exact absurd hEq.symm hvu
    · refine ⟨y, hyQ, ?_⟩
      ext w; simp only [cls, Cy, Finset.mem_filter]
      constructor
      · rintro ⟨hwRQ, hsg⟩
        rcases hsg with rfl | ⟨y', hy'Q, hu', hw'⟩
        · exact (Finset.mem_filter.mp huCy)
        · have hy' : y' = y := by
            by_contra hne
            have hsub : ({y, y'} : Finset (Fin 25)) ⊆ Q.filter ((c i).Adj u) := by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨hyQ, (Finset.mem_filter.mp huCy).2.2⟩
              · exact Finset.mem_filter.mpr ⟨hy'Q, (Finset.mem_filter.mp hu').2.2⟩
            have := Finset.card_le_card hsub; rw [Finset.card_pair (Ne.symm hne)] at this
            have h1 := (Finset.mem_filter.mp huCy).2.1; unfold dS at h1; omega
          exact Finset.mem_filter.mp (hy' ▸ hw')
      · rintro ⟨hwRQ, hw1, hwy⟩
        exact ⟨hwRQ, Or.inr ⟨y, hyQ, huCy, Finset.mem_filter.mpr ⟨hwRQ, hw1, hwy⟩⟩⟩
  obtain ⟨y1, hy1Q, hC1eq⟩ := cls_is_Cy u1 hu1 hC1_ge2
  obtain ⟨y2, hy2Q, hC2eq⟩ := cls_is_Cy u2 hu2 hC2_ge2
  change C1 = Cy y1 at hC1eq
  change C2 = Cy y2 at hC2eq
  have hRQ_light : ∀ r ∈ RQ, dS (c i) Q r = 1 := fun r hr => by
    rw [← hRQ_split] at hr
    rcases Finset.mem_union.mp hr with h1 | h2
    · exact (Finset.mem_filter.mp (hC1eq ▸ h1)).2.1
    · exact (Finset.mem_filter.mp (hC2eq ▸ h2)).2.1
  have hE2RQ : E2 (c i) RQ = E2 (c i) C1 + E2 (c i) C2 := by
    rw [← hRQ_split, E2_union_disj C1 C2 hd12]
    have h0 : ∑ x ∈ C1, dS (c i) C2 x = 0 := Finset.sum_eq_zero (fun x hx => by
      unfold dS; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact fun y hy => hno12 x hx y hy)
    omega
  have hsumQ : ∑ r ∈ R, dS (c i) Q r = RQ.card := by
    rw [← hARQ_un, Finset.sum_union hd_ARQ]
    have s1 : ∑ r ∈ A, dS (c i) Q r = 0 := Finset.sum_eq_zero hA_noQ
    have s2 : ∑ r ∈ RQ, dS (c i) Q r = RQ.card := by
      calc ∑ r ∈ RQ, dS (c i) Q r = ∑ _r ∈ RQ, 1 := Finset.sum_congr rfl hRQ_light
        _ = RQ.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
    omega
  have huniv := E2_univ_bip (G := c i) hB.disj hB.iP hB.iQ
  dsimp only at huniv; rw [← hR] at huniv
  have hPQe : ∑ u ∈ P, dS (c i) Q u ≤ 80 := by
    calc ∑ u ∈ P, dS (c i) Q u ≤ ∑ _u ∈ P, Q.card := Finset.sum_le_sum (fun u _ => dS_le_card Q u)
      _ = P.card * Q.card := by rw [Finset.sum_const, smul_eq_mul]
      _ = 80 := by rw [hp8, hq10]
  have hAc : A.card = 0 ∨ A.card = 1 ∨ A.card = 2 := by omega
  rcases hAc with hA0 | hA1 | hA2
  ·
    have hAemp : A = ∅ := Finset.card_eq_zero.mp hA0
    have hRQeq : RQ = R := by rw [← hARQ_un, hAemp, Finset.empty_union]
    have hsumP : ∑ r ∈ R, dS (c i) P r = 0 := Finset.sum_eq_zero (fun r hr => hRQ_noP r (hRQeq.symm ▸ hr))
    have e1 := E2_le (G := c i) C1
    have e2 := E2_le (G := c i) C2
    have hC1_bound : C1.card ≤ 5 := by omega
    have hC2_bound : C2.card ≤ 5 := by omega
    have hRQ7 : RQ.card = 7 := by omega
    have : E2 (c i) RQ ≤ 22 := by
      interval_cases hc1 : C1.card <;> interval_cases hc2 : C2.card <;> omega
    rw [← hRQeq] at huniv hsumP hsumQ; omega
  ·
    obtain ⟨a, haEq⟩ := Finset.card_eq_one.mp hA1
    have haA : a ∈ A := haEq ▸ Finset.mem_singleton_self a
    have haR : a ∈ R := Finset.filter_subset _ _ haA
    by_cases haZ : dS (c i) P a = 0
    · have hsumP : ∑ r ∈ R, dS (c i) P r = 0 := by
        rw [← hARQ_un, Finset.sum_union hd_ARQ, haEq, Finset.sum_singleton, haZ,
          Finset.sum_eq_zero hRQ_noP]; norm_num
      have hER : E2 (c i) R = E2 (c i) RQ + 2 * dS (c i) RQ a := by
        rw [← hARQ_un, E2_union_disj A RQ hd_ARQ, haEq, Finset.sum_singleton]
        have h0 : E2 (c i) {a} = 0 := by have := E2_le (G := c i) {a}; simp at this; omega
        omega
      have hd_le : dS (c i) RQ a ≤ 6 := by have := dS_le_card (G := c i) RQ a; omega
      have e1 := E2_le (G := c i) C1
      have e2 := E2_le (G := c i) C2
      have hC1_bound : C1.card ≤ 4 := by omega
      have hC2_bound : C2.card ≤ 4 := by omega
      have : E2 (c i) RQ ≤ 14 := by
        interval_cases hc1 : C1.card <;> interval_cases hc2 : C2.card <;> omega
      omega
    ·
      have haP : 1 ≤ dS (c i) P a := by omega
      have hkill : ∀ C : Finset (Fin 25), ∀ y ∈ Q, C = Cy y → 3 ≤ C.card → False := by
        intro C y hyQ hCeq hC3
        obtain ⟨c0, c1, c2, hc0, hc1, hc2, h01, h02, h12'⟩ := Finset.two_lt_card_iff.mp (by omega : 2 < C.card)
        set S : Finset (Fin 25) := {a, c0, c1, c2}
        have hCsub : C ⊆ RQ := by rw [hCeq]; exact Finset.filter_subset _ _
        have hac0 : a ≠ c0 := fun e => Finset.disjoint_left.mp hd_ARQ haA (e ▸ hCsub hc0)
        have hac1 : a ≠ c1 := fun e => Finset.disjoint_left.mp hd_ARQ haA (e ▸ hCsub hc1)
        have hac2 : a ≠ c2 := fun e => Finset.disjoint_left.mp hd_ARQ haA (e ▸ hCsub hc2)
        have hSc : S.card = 4 := by
          rw [Finset.card_insert_of_notMem (by simp [hac0, hac1, hac2]),
            Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12']
        have hSsub : S ⊆ A ∪ Cy y := by
          intro x hx; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact Finset.mem_union_left _ haA
          · exact Finset.mem_union_right _ (hCeq ▸ hc0)
          · exact Finset.mem_union_right _ (hCeq ▸ hc1)
          · exact Finset.mem_union_right _ (hCeq ▸ hc2)
        have h7 := hDAy y hyQ S hSsub hSc
        obtain ⟨m, hm⟩ := E2_even (G := c i) S
        have h8 : 8 ≤ E2 (c i) S := by omega
        have hnc3 : ∀ x ∈ ({c0, c1, c2} : Finset (Fin 25)), ∀ z ∈ ({c0, c1, c2} : Finset (Fin 25)),
            (c i).Adj x z → ¬ (c i).Adj a x := fun x hx z hz hxz hax => by
          have hxR : x ∈ RQ := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> exact hCsub ‹_›
          have hzR : z ∈ RQ := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl <;> exact hCsub ‹_›
          exact hnc a z x ((memR a).mp haR) ((memR z).mp (Finset.filter_subset _ _ hzR))
            ((memR x).mp (Finset.filter_subset _ _ hxR)) haP (Finset.mem_filter.mp hzR).2 hax hxz.symm
        have hE4 : E2 (c i) S = 2 * ((if (c i).Adj a c0 then 1 else 0) + (if (c i).Adj a c1 then 1 else 0) +
            (if (c i).Adj a c2 then 1 else 0) + (if (c i).Adj c0 c1 then 1 else 0) +
            (if (c i).Adj c0 c2 then 1 else 0) + (if (c i).Adj c1 c2 then 1 else 0)) := by
          unfold E2
          rw [Finset.sum_insert (by simp [hac0, hac1, hac2]),
            Finset.sum_insert (by simp [h01, h02]), Finset.sum_pair h12']
          have expand : ∀ w, dS (c i) S w = (if (c i).Adj w a then 1 else 0) +
              (if (c i).Adj w c0 then 1 else 0) + (if (c i).Adj w c1 then 1 else 0) +
              (if (c i).Adj w c2 then 1 else 0) := fun w => by
            rw [dS_eq_sum, Finset.sum_insert (by simp [hac0, hac1, hac2]),
              Finset.sum_insert (by simp [h01, h02]), Finset.sum_pair h12']; ring
          rw [expand a, expand c0, expand c1, expand c2]
          simp only [(c i).irrefl, if_false]
          have s0 : ((c i).Adj c0 a ↔ (c i).Adj a c0) := (c i).adj_comm c0 a
          have s1 : ((c i).Adj c1 a ↔ (c i).Adj a c1) := (c i).adj_comm c1 a
          have s2 : ((c i).Adj c2 a ↔ (c i).Adj a c2) := (c i).adj_comm c2 a
          have s3 : ((c i).Adj c1 c0 ↔ (c i).Adj c0 c1) := (c i).adj_comm c1 c0
          have s4 : ((c i).Adj c2 c0 ↔ (c i).Adj c0 c2) := (c i).adj_comm c2 c0
          have s5 : ((c i).Adj c2 c1 ↔ (c i).Adj c1 c2) := (c i).adj_comm c2 c1
          simp only [s0, s1, s2, s3, s4, s5]
          ring
        have k01a := hnc3 c0 (by simp) c1 (by simp)
        have k01b := hnc3 c1 (by simp) c0 (by simp)
        have k02a := hnc3 c0 (by simp) c2 (by simp)
        have k02b := hnc3 c2 (by simp) c0 (by simp)
        have k12a := hnc3 c1 (by simp) c2 (by simp)
        have k12b := hnc3 c2 (by simp) c1 (by simp)
        have b01 : (if (c i).Adj c0 c1 then 1 else 0) + (if (c i).Adj a c0 then 1 else 0) ≤ 1 := by
          split_ifs with h1 h2; exact absurd h2 (k01a h1); all_goals omega
        have b01b : (if (c i).Adj c0 c1 then 1 else 0) + (if (c i).Adj a c1 then 1 else 0) ≤ 1 := by
          split_ifs with h1 h2; exact absurd h2 (k01b h1.symm); all_goals omega
        have b02 : (if (c i).Adj c0 c2 then 1 else 0) + (if (c i).Adj a c0 then 1 else 0) ≤ 1 := by
          split_ifs with h1 h2; exact absurd h2 (k02a h1); all_goals omega
        have b02b : (if (c i).Adj c0 c2 then 1 else 0) + (if (c i).Adj a c2 then 1 else 0) ≤ 1 := by
          split_ifs with h1 h2; exact absurd h2 (k02b h1.symm); all_goals omega
        have b12 : (if (c i).Adj c1 c2 then 1 else 0) + (if (c i).Adj a c1 then 1 else 0) ≤ 1 := by
          split_ifs with h1 h2; exact absurd h2 (k12a h1); all_goals omega
        have b12b : (if (c i).Adj c1 c2 then 1 else 0) + (if (c i).Adj a c2 then 1 else 0) ≤ 1 := by
          split_ifs with h1 h2; exact absurd h2 (k12b h1.symm); all_goals omega
        omega
      by_cases h3 : 3 ≤ C1.card
      · exact hkill C1 y1 hy1Q hC1eq h3
      · exact hkill C2 y2 hy2Q hC2eq (by omega)
  ·
    have h7RQ := hRQ5 RQ (Finset.Subset.refl _) (by omega)
    obtain ⟨m, hm⟩ := E2_even (G := c i) RQ
    have h8RQ : 8 ≤ E2 (c i) RQ := by omega
    have e1 := E2_le (G := c i) C1
    have e2 := E2_le (G := c i) C2
    have hC1_le3 : C1.card ≤ 3 := by omega
    have hC2_le3 : C2.card ≤ 3 := by omega
    have finish2 : ∀ K3 K2 : Finset (Fin 25), ∀ y3 ∈ Q, ∀ y2' ∈ Q,
        K3 = Cy y3 → K2 = Cy y2' → Disjoint K3 K2 → K3 ∪ K2 = RQ →
        K3.card = 3 → K2.card = 2 → E2 (c i) K3 = 6 → E2 (c i) K2 = 2 → False := by
      intro K3 K2 y3 hy3 y2' hy2' hK3eq hK2eq hd32 h32un hK3c hK2c hEK3 hEK2
      have hK3sub : K3 ⊆ RQ := by rw [hK3eq]; exact Finset.filter_subset _ _
      have hK2sub : K2 ⊆ RQ := by rw [hK2eq]; exact Finset.filter_subset _ _
      have hK3_cliq : ∀ u ∈ K3, ∀ v ∈ K3, u ≠ v → (c i).Adj u v := by
        intro u hu v hv huv
        by_contra hn
        have := E2_lt_of_nonadj (G := c i) K3 hu hv huv hn
        rw [hK3c] at this; omega
      have hK2_cliq : ∀ u ∈ K2, ∀ v ∈ K2, u ≠ v → (c i).Adj u v := by
        intro u hu v hv huv
        by_contra hn
        have := E2_lt_of_nonadj (G := c i) K2 hu hv huv hn
        rw [hK2c] at this; omega
      have hRQ_nbr : ∀ c0 ∈ RQ, ∃ c1 ∈ RQ, (c i).Adj c0 c1 := by
        intro c0 hc0
        rw [← h32un] at hc0
        rcases Finset.mem_union.mp hc0 with hc3 | hc2
        · obtain ⟨c1, hc1⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hc3, hK3c]; norm_num : 0 < (K3.erase c0).card)
          exact ⟨c1, hK3sub (Finset.mem_of_mem_erase hc1), hK3_cliq c0 hc3 c1 (Finset.mem_of_mem_erase hc1) (Finset.ne_of_mem_erase hc1).symm⟩
        · obtain ⟨c1, hc1⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hc2, hK2c]; norm_num : 0 < (K2.erase c0).card)
          exact ⟨c1, hK2sub (Finset.mem_of_mem_erase hc1), hK2_cliq c0 hc2 c1 (Finset.mem_of_mem_erase hc1) (Finset.ne_of_mem_erase hc1).symm⟩
      have hRP_noRQ : ∀ r ∈ A, 1 ≤ dS (c i) P r → ∀ q ∈ RQ, ¬ (c i).Adj r q := by
        intro r hr hrP q hq hrq
        obtain ⟨q', hq', hqq'⟩ := hRQ_nbr q hq
        exact hnc r q' q ((memR r).mp (Finset.filter_subset _ _ hr))
          ((memR q').mp (Finset.filter_subset _ _ hq')) ((memR q).mp (Finset.filter_subset _ _ hq))
          hrP (Finset.mem_filter.mp hq').2 hrq hqq'.symm
      obtain ⟨z1, hz1, z2, hz2, hz12⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
      have hAeq : A = {z1, z2} := (Finset.eq_of_subset_of_card_le (by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption) (by rw [Finset.card_pair hz12, hA2])).symm
      obtain ⟨c4, hc4, c5, hc5, hc45⟩ := Finset.one_lt_card.mp (by omega : 1 < K2.card)
      have hK2p : K2 = {c4, c5} := (Finset.eq_of_subset_of_card_le (by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption) (by rw [Finset.card_pair hc45, hK2c])).symm
      have hc45_adj : (c i).Adj c4 c5 := hK2_cliq c4 hc4 c5 hc5 hc45
      have kill_RP : ∀ r z, r ∈ A → z ∈ A → r ≠ z → A = {r, z} → 1 ≤ dS (c i) P r → False := by
        intro r z hrA hzA hrz hArz hrP
        have hD := hDAy y2' hy2'
        have hdAK : Disjoint A K2 := Finset.disjoint_of_subset_right hK2sub hd_ARQ
        have hSc : (A ∪ K2).card = 4 := by rw [Finset.card_union_of_disjoint hdAK, hA2, hK2c]
        have h7 := hD (A ∪ K2) (by rw [hK2eq]) hSc
        obtain ⟨m', hm'⟩ := E2_even (G := c i) (A ∪ K2)
        have h8 : 8 ≤ E2 (c i) (A ∪ K2) := by omega
        have hrc4 : ¬ (c i).Adj r c4 := hRP_noRQ r hrA hrP c4 (hK2sub hc4)
        have hrc5 : ¬ (c i).Adj r c5 := hRP_noRQ r hrA hrP c5 (hK2sub hc5)
        have hzc4 : (c i).Adj r z → ¬ (c i).Adj z c4 := fun hrz' hzc4' =>
          hnc r c4 z ((memR r).mp (Finset.filter_subset _ _ hrA))
            ((memR c4).mp (Finset.filter_subset _ _ (hK2sub hc4)))
            ((memR z).mp (Finset.filter_subset _ _ hzA))
            hrP (Finset.mem_filter.mp (hK2sub hc4)).2 hrz' hzc4'.symm
        have hzc5 : (c i).Adj r z → ¬ (c i).Adj z c5 := fun hrz' hzc5' =>
          hnc r c5 z ((memR r).mp (Finset.filter_subset _ _ hrA))
            ((memR c5).mp (Finset.filter_subset _ _ (hK2sub hc5)))
            ((memR z).mp (Finset.filter_subset _ _ hzA))
            hrP (Finset.mem_filter.mp (hK2sub hc5)).2 hrz' hzc5'.symm
        have hE := E2_union_disj (G := c i) A K2 hdAK
        rw [hEK2] at hE
        have hEA : E2 (c i) A = 2 * (if (c i).Adj r z then 1 else 0) := by
          rw [hArz]; unfold E2; rw [Finset.sum_pair hrz]
          have dr : dS (c i) {r, z} r = if (c i).Adj r z then 1 else 0 := by
            rw [dS_eq_sum, Finset.sum_pair hrz]; simp
          have dz : dS (c i) {r, z} z = if (c i).Adj r z then 1 else 0 := by
            rw [dS_eq_sum, Finset.sum_pair hrz]; simp [(c i).adj_comm z r]
          omega
        have hcross : ∑ x ∈ A, dS (c i) K2 x = (if (c i).Adj z c4 then 1 else 0) +
            (if (c i).Adj z c5 then 1 else 0) := by
          rw [hArz, Finset.sum_pair hrz, hK2p]
          have dr : dS (c i) {c4, c5} r = 0 := by
            rw [dS_eq_sum, Finset.sum_pair hc45]; simp [hrc4, hrc5]
          have dz : dS (c i) {c4, c5} z = (if (c i).Adj z c4 then 1 else 0) +
              (if (c i).Adj z c5 then 1 else 0) := by
            rw [dS_eq_sum, Finset.sum_pair hc45]
          omega
        by_cases erz : (c i).Adj r z
        · have h4' := hzc4 erz; have h5' := hzc5 erz
          simp only [erz, h4', h5', if_true, if_false] at hEA hcross; omega
        · simp only [erz, if_false] at hEA
          split_ifs at hcross <;> omega
      by_cases h1P : 1 ≤ dS (c i) P z1
      · exact kill_RP z1 z2 hz1 hz2 hz12 hAeq h1P
      by_cases h2P : 1 ≤ dS (c i) P z2
      · exact kill_RP z2 z1 hz2 hz1 hz12.symm (by rw [hAeq, Finset.pair_comm]) h2P
      have hz1P : dS (c i) P z1 = 0 := by omega
      have hz2P : dS (c i) P z2 = 0 := by omega
      have hD3 := hDAy y3 hy3
      rw [← hK3eq] at hD3
      have hdAK3 : Disjoint A K3 := Finset.disjoint_of_subset_right hK3sub hd_ARQ
      have hdist : ∃ x1 ∈ K3, ∃ x2 ∈ K3, x1 ≠ x2 ∧ (c i).Adj z1 x1 ∧ (c i).Adj z2 x2 := by
        have h1 : ∃ x1 ∈ K3, (c i).Adj z1 x1 := by
          by_contra hno1
          simp only [not_exists, not_and] at hno1
          have hcut := dense4_cut hD3 (Finset.singleton_subset_iff.mpr (Finset.mem_union_left K3 hz1))
            Finset.subset_union_right
            (Finset.disjoint_singleton_left.mpr (fun h => Finset.disjoint_left.mp hdAK3 hz1 h))
            (by simp) (by omega) (fun x hx y hy => by rw [Finset.mem_singleton.mp hx]; exact hno1 y hy)
          rw [Finset.card_singleton, hK3c] at hcut; omega
        have h2 : ∃ x2 ∈ K3, (c i).Adj z2 x2 := by
          by_contra hno2
          simp only [not_exists, not_and] at hno2
          have hcut := dense4_cut hD3 (Finset.singleton_subset_iff.mpr (Finset.mem_union_left K3 hz2))
            Finset.subset_union_right
            (Finset.disjoint_singleton_left.mpr (fun h => Finset.disjoint_left.mp hdAK3 hz2 h))
            (by simp) (by omega) (fun x hx y hy => by rw [Finset.mem_singleton.mp hx]; exact hno2 y hy)
          rw [Finset.card_singleton, hK3c] at hcut; omega
        obtain ⟨x1, hx1, hzx1⟩ := h1
        obtain ⟨x2, hx2, hzx2⟩ := h2
        by_cases hne : x1 ≠ x2
        · exact ⟨x1, hx1, x2, hx2, hne, hzx1, hzx2⟩
        · have hne' : x1 = x2 := not_not.mp hne; subst hne'
          by_contra hno_other
          have hno_er : ∀ z ∈ A, ∀ y ∈ K3.erase x1, ¬ (c i).Adj z y := by
            intro z hz y hy hzy
            have hyK := Finset.mem_of_mem_erase hy
            have hyne := Finset.ne_of_mem_erase hy
            rw [hAeq] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact hno_other ⟨y, hyK, x1, hx1, hyne, hzy, hzx2⟩
            · exact hno_other ⟨x1, hx1, y, hyK, hyne.symm, hzx1, hzy⟩
          have hcut := dense4_cut hD3 Finset.subset_union_left
            ((Finset.erase_subset x1 K3).trans Finset.subset_union_right)
            (Finset.disjoint_of_subset_right (Finset.erase_subset x1 K3) hdAK3)
            (by omega) (by rw [Finset.card_erase_of_mem hx1, hK3c]; norm_num) hno_er
          rw [Finset.card_erase_of_mem hx1, hA2, hK3c] at hcut; omega
      obtain ⟨x1, hx1, x2, hx2, hx12, hz1x1, hz2x2⟩ := hdist
      obtain ⟨x3, hx3m⟩ := Finset.card_pos.mp (by
        have hx2e : x2 ∈ K3.erase x1 := Finset.mem_erase.mpr ⟨hx12.symm, hx2⟩
        rw [Finset.card_erase_of_mem hx2e, Finset.card_erase_of_mem hx1, hK3c]; norm_num :
        0 < ((K3.erase x1).erase x2).card)
      have hx3ne2 := Finset.ne_of_mem_erase hx3m
      have hx3e1 := Finset.mem_of_mem_erase hx3m
      have hx3ne1 := Finset.ne_of_mem_erase hx3e1
      have hx3 := Finset.mem_of_mem_erase hx3e1
      have hx13 : (c i).Adj x1 x3 := hK3_cliq x1 hx1 x3 hx3 hx3ne1.symm
      have hx32 : (c i).Adj x3 x2 := hK3_cliq x3 hx3 x2 hx2 hx3ne2
      have neAK3 : ∀ a ∈ A, ∀ b ∈ K3, a ≠ b := fun a ha b hb e => Finset.disjoint_left.mp hdAK3 ha (e ▸ hb)
      have neAK2 : ∀ a ∈ A, ∀ b ∈ K2, a ≠ b := fun a ha b hb e =>
        Finset.disjoint_left.mp (Finset.disjoint_of_subset_right hK2sub hd_ARQ) ha (e ▸ hb)
      have ne32 : ∀ a ∈ K3, ∀ b ∈ K2, a ≠ b := fun a ha b hb e => Finset.disjoint_left.mp hd32 ha (e ▸ hb)
      have hnom1 : ¬ ((c i).Adj z1 c4 ∧ (c i).Adj z2 c5) := by
        rintro ⟨h1, h2⟩
        refine c7 (hno i) (x0 := z1) (x1 := x1) (x2 := x3) (x3 := x2) (x4 := z2) (x5 := c5) (x6 := c4)
          ?_ hz1x1 hx13 hx32 hz2x2.symm h2 hc45_adj.symm h1.symm
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
          not_false_eq_true, and_true]
        exact ⟨⟨neAK3 _ hz1 _ hx1, neAK3 _ hz1 _ hx3, neAK3 _ hz1 _ hx2, hz12, neAK2 _ hz1 _ hc5, neAK2 _ hz1 _ hc4⟩,
          ⟨hx3ne1.symm, hx12, (neAK3 _ hz2 _ hx1).symm, ne32 _ hx1 _ hc5, ne32 _ hx1 _ hc4⟩,
          ⟨hx3ne2, (neAK3 _ hz2 _ hx3).symm, ne32 _ hx3 _ hc5, ne32 _ hx3 _ hc4⟩,
          ⟨(neAK3 _ hz2 _ hx2).symm, ne32 _ hx2 _ hc5, ne32 _ hx2 _ hc4⟩,
          ⟨neAK2 _ hz2 _ hc5, neAK2 _ hz2 _ hc4⟩, hc45.symm⟩
      have hnom2 : ¬ ((c i).Adj z1 c5 ∧ (c i).Adj z2 c4) := by
        rintro ⟨h1, h2⟩
        refine c7 (hno i) (x0 := z1) (x1 := x1) (x2 := x3) (x3 := x2) (x4 := z2) (x5 := c4) (x6 := c5)
          ?_ hz1x1 hx13 hx32 hz2x2.symm h2 hc45_adj h1.symm
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
          not_false_eq_true, and_true]
        exact ⟨⟨neAK3 _ hz1 _ hx1, neAK3 _ hz1 _ hx3, neAK3 _ hz1 _ hx2, hz12, neAK2 _ hz1 _ hc4, neAK2 _ hz1 _ hc5⟩,
          ⟨hx3ne1.symm, hx12, (neAK3 _ hz2 _ hx1).symm, ne32 _ hx1 _ hc4, ne32 _ hx1 _ hc5⟩,
          ⟨hx3ne2, (neAK3 _ hz2 _ hx3).symm, ne32 _ hx3 _ hc4, ne32 _ hx3 _ hc5⟩,
          ⟨(neAK3 _ hz2 _ hx2).symm, ne32 _ hx2 _ hc4, ne32 _ hx2 _ hc5⟩,
          ⟨neAK2 _ hz2 _ hc4, neAK2 _ hz2 _ hc5⟩, hc45⟩
      have hZ_K2 : ∑ z ∈ A, dS (c i) K2 z ≤ 2 := by
        rw [hAeq, Finset.sum_pair hz12, hK2p, dS_eq_sum, dS_eq_sum, Finset.sum_pair hc45, Finset.sum_pair hc45]
        have b1 : (if (c i).Adj z1 c4 then 1 else 0) + (if (c i).Adj z2 c5 then 1 else 0) ≤ 1 := by
          split_ifs with h1 h2; exact absurd ⟨h1, h2⟩ hnom1; all_goals omega
        have b2 : (if (c i).Adj z1 c5 then 1 else 0) + (if (c i).Adj z2 c4 then 1 else 0) ≤ 1 := by
          split_ifs with h1 h2; exact absurd ⟨h1, h2⟩ hnom2; all_goals omega
        omega
      have hZ_K3 : ∑ z ∈ A, dS (c i) K3 z ≤ 6 := by
        calc ∑ z ∈ A, dS (c i) K3 z ≤ ∑ _z ∈ A, K3.card := Finset.sum_le_sum (fun z _ => dS_le_card K3 z)
          _ = 6 := by rw [Finset.sum_const, smul_eq_mul, hA2, hK3c]
      have hER : E2 (c i) R ≤ 26 := by
        rw [← hARQ_un, E2_union_disj A RQ hd_ARQ]
        have hEA := E2_le (G := c i) A; rw [hA2] at hEA
        have hcross : ∑ z ∈ A, dS (c i) RQ z = (∑ z ∈ A, dS (c i) K3 z) + (∑ z ∈ A, dS (c i) K2 z) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun z _ => by rw [← h32un, dS_union hd32])
        have hERQ8 : E2 (c i) RQ = 8 := by
          rw [← h32un, E2_union_disj K3 K2 hd32]
          have h0 : ∑ x ∈ K3, dS (c i) K2 x = 0 := Finset.sum_eq_zero (fun x hx => by
            unfold dS; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro y hy hxy
            have hsg := adj_sameG x (hK3sub hx) y (hK2sub hy) hxy
            rw [hK3eq] at hx; rw [hK2eq] at hy
            rcases hsg with rfl | ⟨y', hy'Q, hx', hy'⟩
            · exact Finset.disjoint_left.mp hd32 (hK3eq.symm ▸ hx) (hK2eq.symm ▸ hy)
            · have e1' : y' = y3 := by
                by_contra hne
                have h2 : ({y3, y'} : Finset (Fin 25)) ⊆ Q.filter ((c i).Adj x) := by
                  intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                  rcases hw with rfl | rfl
                  · exact Finset.mem_filter.mpr ⟨hy3, (Finset.mem_filter.mp hx).2.2⟩
                  · exact Finset.mem_filter.mpr ⟨hy'Q, (Finset.mem_filter.mp hx').2.2⟩
                have := Finset.card_le_card h2; rw [Finset.card_pair (Ne.symm hne)] at this
                have h1 := (Finset.mem_filter.mp hx).2.1; unfold dS at h1; omega
              exact Finset.disjoint_left.mp hd32 (hK3eq.symm ▸ (e1' ▸ hy')) (hK2eq.symm ▸ hy))
          omega
        omega
      have hsumP : ∑ r ∈ R, dS (c i) P r = 0 := by
        rw [← hARQ_un, Finset.sum_union hd_ARQ, hAeq, Finset.sum_pair hz12, hz1P, hz2P,
          Finset.sum_eq_zero hRQ_noP]; norm_num
      omega
    by_cases hC13 : C1.card = 3
    · have hC22 : C2.card = 2 := by omega
      rw [hC13] at e1; rw [hC22] at e2
      exact finish2 C1 C2 y1 hy1Q y2 hy2Q hC1eq hC2eq hd12 hRQ_split hC13 hC22 (by omega) (by omega)
    · have hC12 : C1.card = 2 := by omega
      have hC23 : C2.card = 3 := by omega
      rw [hC12] at e1; rw [hC23] at e2
      exact finish2 C2 C1 y2 hy2Q y1 hy1Q hC2eq hC1eq hd12.symm (by rw [Finset.union_comm]; exact hRQ_split)
        hC23 hC12 (by omega) (by omega)
end FCBip
end LB2
end Erdos556N7
end
section
namespace Erdos556N7
namespace LB
open SimpleGraph F7 G4
def mu (q a b m k : ℕ) : ℕ :=
  min (if a + k ≤ q then a else 100) (min (if b + k ≤ q then b else 100)
    (if m + k ≤ q + 1 then m - 1 else 100))
def ck4 : Bool :=
  (List.range' 7 6).all fun p => (List.range' 7 6).all fun q => (List.range' 5 (q - 4)).all fun a =>
    (List.range' 5 (q - 4)).all fun b => (List.range' (max a b) (q + 1 - max a b)).all fun m =>
      decide (m ≤ a + b → (p - 5) * (q - 5) < (q - a) + (q - b) + (p - 2) * mu q a b m 5 + 3)
def ck5 : Bool :=
  (List.range' 7 6).all fun p => (List.range' 7 6).all fun q => (List.range' 4 (q - 4)).all fun a =>
    (List.range' 4 (q - 4)).all fun b => (List.range' (max a b) (q - max a b)).all fun m =>
      decide (m ≤ a + b → (p - 5) * (q - 5) < (q - 1 - a) + (q - 1 - b) +
        (p - 2) * mu (q - 1) a b m 4 + (if p = 12 ∧ q = 12 then 3 else 0) + 3)
def ck6 : Bool :=
  (List.range' 9 3).all fun a => (List.range' 4 8).all fun b =>
    (List.range' (max a b) (12 - max a b)).all fun m =>
      decide (m ≤ a + b → 49 < (11 - a) + (11 - b) + 10 * mu 11 a b m 4 + 3)
theorem ck4_ok : ck4 = true := by decide +kernel
theorem ck5_ok : ck5 = true := by decide +kernel
theorem ck6_ok : ck6 = true := by decide +kernel
theorem n4 {p q a b m : ℕ} (hp : 7 ≤ p) (hp' : p ≤ 12) (hq : 7 ≤ q) (hq' : q ≤ 12) (ha : 5 ≤ a)
    (ha' : a ≤ q) (hb : 5 ≤ b) (hb' : b ≤ q) (hma : a ≤ m) (hmb : b ≤ m) (hm : m ≤ a + b)
    (hmq : m ≤ q) : (p - 5) * (q - 5) < (q - a) + (q - b) + (p - 2) * mu q a b m 5 + 3 := by
  have h := ck4_ok
  simp only [ck4, List.all_eq_true, List.mem_range'_1, decide_eq_true_eq] at h
  exact h p ⟨hp, by omega⟩ q ⟨hq, by omega⟩ a ⟨ha, by omega⟩ b ⟨hb, by omega⟩ m
    ⟨by omega, by omega⟩ hm
theorem n5 {p q a b m : ℕ} (hp : 7 ≤ p) (hp' : p ≤ 12) (hq : 7 ≤ q) (hq' : q ≤ 12) (ha : 4 ≤ a)
    (ha' : a ≤ q - 1) (hb : 4 ≤ b) (hb' : b ≤ q - 1) (hma : a ≤ m) (hmb : b ≤ m) (hm : m ≤ a + b)
    (hmq : m ≤ q - 1) : (p - 5) * (q - 5) < (q - 1 - a) + (q - 1 - b) +
      (p - 2) * mu (q - 1) a b m 4 + (if p = 12 ∧ q = 12 then 3 else 0) + 3 := by
  have h := ck5_ok
  simp only [ck5, List.all_eq_true, List.mem_range'_1, decide_eq_true_eq] at h
  exact h p ⟨hp, by omega⟩ q ⟨hq, by omega⟩ a ⟨ha, by omega⟩ b ⟨hb, by omega⟩ m
    ⟨by omega, by omega⟩ hm
theorem n6 {a b m : ℕ} (ha : 9 ≤ a) (ha' : a ≤ 11) (hb : 4 ≤ b) (hb' : b ≤ 11) (hma : a ≤ m)
    (hmb : b ≤ m) (hm : m ≤ a + b) (hmq : m ≤ 11) :
    49 < (11 - a) + (11 - b) + 10 * mu 11 a b m 4 + 3 := by
  have h := ck6_ok
  simp only [ck6, List.all_eq_true, List.mem_range'_1, decide_eq_true_eq] at h
  exact h a ⟨ha, by omega⟩ b ⟨hb, by omega⟩ m ⟨by omega, by omega⟩ hm
section Gen
theorem pick' {α : Type*} {s : Finset α} (h : 0 < s.card) : ∃ x, x ∈ s := Finset.card_pos.mp h
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem dS_erase_eq {S : Finset V} {y : V} (hy : y ∈ S) (v : V) :
    dS G S v = dS G (S.erase y) v + (if G.Adj v y then 1 else 0) := by
  rw [dS_eq_sum, dS_eq_sum, ← Finset.add_sum_erase S _ hy]; ring
theorem gp4 (X Y : Finset V) {x x' : V} (hx : x ∈ X) (hx' : x' ∈ X) (hxx : x ≠ x') (k : ℕ)
    (hk : ∀ z ∈ X, k ≤ dS G Y z)
    (hno : ∀ y ∈ Y, ∀ y' ∈ Y, ∀ z ∈ X, y ≠ y' → z ≠ x → z ≠ x' → G.Adj x y → G.Adj z y →
      G.Adj z y' → G.Adj x' y' → False) :
    (Y.card - dS G Y x) + (Y.card - dS G Y x') + (X.card - 2) * mu Y.card (dS G Y x) (dS G Y x')
      ((Y.filter (G.Adj x) ∪ Y.filter (G.Adj x')).card) k ≤ ∑ v ∈ X, (Y.card - dS G Y v) := by
  have hD : (Y.filter (G.Adj x)).card = dS G Y x := rfl
  have hD' : (Y.filter (G.Adj x')).card = dS G Y x' := rfl
  have hz : ∀ z ∈ (X.erase x).erase x', mu Y.card (dS G Y x) (dS G Y x')
      ((Y.filter (G.Adj x) ∪ Y.filter (G.Adj x')).card) k ≤ Y.card - dS G Y z := by
    intro z hz
    have hzx' := Finset.ne_of_mem_erase hz
    have hzx := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hz)
    have hzX := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
    have hkz := hk z hzX
    have hNz : (Y.filter (G.Adj z)).card = dS G Y z := rfl
    have l1 := dS_le_card (G := G) Y x
    have l2 := dS_le_card (G := G) Y x'
    by_cases h1 : ∀ y ∈ Y, G.Adj z y → ¬ G.Adj x y
    · have hsub : Y.filter (G.Adj z) ⊆ Y \ Y.filter (G.Adj x) := by
        intro y hy
        rw [Finset.mem_filter] at hy
        exact Finset.mem_sdiff.mpr ⟨hy.1, fun h => h1 y hy.1 hy.2 (Finset.mem_filter.mp h).2⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)] at this
      unfold mu
      refine le_trans (min_le_left _ _) ?_
      rw [if_pos (by omega)]
      omega
    by_cases h2 : ∀ y ∈ Y, G.Adj z y → ¬ G.Adj x' y
    · have hsub : Y.filter (G.Adj z) ⊆ Y \ Y.filter (G.Adj x') := by
        intro y hy
        rw [Finset.mem_filter] at hy
        exact Finset.mem_sdiff.mpr ⟨hy.1, fun h => h2 y hy.1 hy.2 (Finset.mem_filter.mp h).2⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)] at this
      unfold mu
      refine le_trans (min_le_right _ _) (le_trans (min_le_left _ _) ?_)
      rw [if_pos (by omega)]
      omega
    simp only [not_forall, not_not] at h1 h2
    obtain ⟨y0, hy0, hzy0, hxy0⟩ := h1
    obtain ⟨y1, hy1, hzy1, hxy1⟩ := h2
    have e01 : y0 = y1 := by
      by_contra e; exact hno y0 hy0 y1 hy1 z hzX e hzx hzx' hxy0 hzy0 hzy1 hxy1
    have hsub : Y.filter (G.Adj z) ⊆ insert y0 (Y \ (Y.filter (G.Adj x) ∪ Y.filter (G.Adj x'))) := by
      intro y hy
      rw [Finset.mem_filter] at hy
      rw [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases hyx : G.Adj x y
      · left; by_contra e
        exact hno y hy.1 y1 hy1 z hzX (fun e' => e (e'.trans e01.symm)) hzx hzx' hyx hy.2 hzy1 hxy1
      by_cases hyx' : G.Adj x' y
      · left; by_contra e
        exact hno y0 hy0 y hy.1 z hzX (fun e' => e e'.symm) hzx hzx' hxy0 hzy0 hy.2 hyx'
      right; exact ⟨hy.1, by tauto⟩
    have h3 := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    have hU : Y.filter (G.Adj x) ∪ Y.filter (G.Adj x') ⊆ Y :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [Finset.card_sdiff_of_subset hU] at h3
    have hm1 : 1 ≤ (Y.filter (G.Adj x) ∪ Y.filter (G.Adj x')).card :=
      Finset.card_pos.mpr ⟨y0, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hy0, hxy0⟩)⟩
    have hmY := Finset.card_le_card hU
    unfold mu
    refine le_trans (min_le_right _ _) (le_trans (min_le_right _ _) ?_)
    rw [if_pos (by omega)]
    omega
  have hsum := Finset.sum_le_sum hz
  rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hxx, hx'⟩),
    Finset.card_erase_of_mem hx] at hsum
  rw [← Finset.add_sum_erase X _ hx, ← Finset.add_sum_erase (X.erase x) _
    (Finset.mem_erase.mpr ⟨Ne.symm hxx, hx'⟩)]
  have : X.card - 1 - 1 = X.card - 2 := by omega
  rw [this] at hsum
  omega
structure Adm (G : SimpleGraph V) [DecidableRel G.Adj] (P Q : Finset V) : Prop where
  disj : Disjoint P Q
  iP : ∀ u ∈ P, ∀ u' ∈ P, ¬ G.Adj u u'
  iQ : ∀ v ∈ Q, ∀ v' ∈ Q, ¬ G.Adj v v'
  p7 : 7 ≤ P.card
  q7 : 7 ≤ Q.card
  p12 : P.card ≤ 12
  q12 : Q.card ≤ 12
  dP : ∀ u ∈ P, 5 ≤ dS G Q u
  dQ : ∀ v ∈ Q, 5 ≤ dS G P v
  bud : P.card * Q.card + 3 ≤ (∑ u ∈ P, dS G Q u) + (P.card - 5) * (Q.card - 5)
theorem Adm.symm {P Q : Finset V} (h : Adm G P Q) : Adm G Q P := by
  refine ⟨h.disj.symm, h.iQ, h.iP, h.q7, h.p7, h.q12, h.p12, h.dQ, h.dP, ?_⟩
  have := h.bud
  rw [CaseA.sum_cross P Q] at this
  rw [Nat.mul_comm Q.card, Nat.mul_comm (Q.card - 5)]
  exact this
theorem Adm.miss {P Q : Finset V} (h : Adm G P Q) :
    ∑ u ∈ P, (Q.card - dS G Q u) + 3 ≤ (P.card - 5) * (Q.card - 5) := by
  have h1 : ∑ u ∈ P, (Q.card - dS G Q u) + ∑ u ∈ P, dS G Q u = P.card * Q.card := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun u _ =>
      Nat.sub_add_cancel (dS_le_card (G := G) Q u)), Finset.sum_const, smul_eq_mul]
  have := h.bud
  omega
theorem miss_erase (P Q : Finset V) {y : V} (hy : y ∈ Q) :
    ∑ v ∈ P, (Q.card - dS G Q v) =
      ∑ v ∈ P, ((Q.erase y).card - dS G (Q.erase y) v) + (P.card - dS G P y) := by
  have h1 : ∀ v ∈ P, (Q.card - dS G Q v) + (if G.Adj v y then 1 else 0) =
      ((Q.erase y).card - dS G (Q.erase y) v) + 1 := by
    intro v _
    rw [dS_erase_eq hy v, Finset.card_erase_of_mem hy]
    have := dS_le_card (G := G) (Q.erase y) v
    rw [Finset.card_erase_of_mem hy] at this
    have : 1 ≤ Q.card := Finset.card_pos.mpr ⟨y, hy⟩
    split_ifs <;> omega
  have h2 : ∑ v ∈ P, (if G.Adj v y then 1 else 0) = dS G P y := by
    rw [dS_eq_sum]
    exact Finset.sum_congr rfl (fun v _ => by
      by_cases h : G.Adj v y
      · simp [h, h.symm]
      · have h' : ¬ G.Adj y v := fun e => h e.symm
        simp [h, h'])
  have h3 := Finset.sum_congr rfl h1
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h2] at h3
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at h3
  have := dS_le_card (G := G) P y
  omega
end Gen
section Paths
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {P Q : Finset V} (hA : Adm G P Q) (hfree : ¬ cycleGraph 7 ⊑ G)
include hA hfree
omit [Fintype V] hfree in
theorem nd_big {r x y z y' x' r' : V} (hr : r ∉ P ∪ Q) (hr' : r' ∉ P ∪ Q) (hrr : r ≠ r')
    (hx : x ∈ P) (hz : z ∈ P) (hx' : x' ∈ P) (hy : y ∈ Q) (hy' : y' ∈ Q)
    (hxz : x ≠ z) (hxx : x ≠ x') (hzx : z ≠ x') (hyy : y ≠ y') :
    [r, x, y, z, y', x', r'].Nodup := by
  have nPQ : ∀ {a b}, a ∈ P → b ∈ Q → a ≠ b := fun ha hb e =>
    Finset.disjoint_left.mp hA.disj ha (e ▸ hb)
  have nR : ∀ {a w}, w ∉ P ∪ Q → a ∈ P ∪ Q → w ≠ a := fun hw ha e => hw (e ▸ ha)
  have mP : ∀ {a}, a ∈ P → a ∈ P ∪ Q := fun ha => Finset.mem_union_left Q ha
  have mQ : ∀ {a}, a ∈ Q → a ∈ P ∪ Q := fun ha => Finset.mem_union_right P ha
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true]
  exact ⟨⟨nR hr (mP hx), nR hr (mQ hy), nR hr (mP hz), nR hr (mQ hy'), nR hr (mP hx'), hrr⟩,
    ⟨nPQ hx hy, hxz, nPQ hx hy', hxx, fun e => nR hr' (mP hx) e.symm⟩,
    ⟨(nPQ hz hy).symm, hyy, (nPQ hx' hy).symm, fun e => nR hr' (mQ hy) e.symm⟩,
    ⟨nPQ hz hy', hzx, fun e => nR hr' (mP hz) e.symm⟩,
    ⟨(nPQ hx' hy').symm, fun e => nR hr' (mQ hy') e.symm⟩, fun e => nR hr' (mP hx') e.symm,
    not_false⟩
theorem fa {r r' x x' : V} (hr : r ∉ P ∪ Q) (hr' : r' ∉ P ∪ Q) (hrr : G.Adj r r')
    (hx : x ∈ P) (hx' : x' ∈ P) (hxx : x ≠ x') (h1 : G.Adj r x) (h2 : G.Adj r' x') : False := by
  have hg := gp4 (G := G) P Q hx hx' hxx 5 hA.dP (fun y hy y' hy' z hz hyy hzx hzx' a1 a2 a3 a4 =>
    c7 hfree (nd_big hA hr hr' (G.ne_of_adj hrr) hx hz hx' hy hy' (Ne.symm hzx) hxx hzx' hyy)
      h1 a1 a2.symm a3 a4.symm h2.symm hrr.symm)
  have hm := hA.miss
  have a5 := hA.dP x hx
  have b5 := hA.dP x' hx'
  have hU : Q.filter (G.Adj x) ∪ Q.filter (G.Adj x') ⊆ Q :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have := n4 (p := P.card) (q := Q.card) (a := dS G Q x) (b := dS G Q x')
    (m := (Q.filter (G.Adj x) ∪ Q.filter (G.Adj x')).card) hA.p7 hA.p12 hA.q7 hA.q12 a5
    (dS_le_card _ _) b5 (dS_le_card _ _) (Finset.card_le_card Finset.subset_union_left)
    (Finset.card_le_card Finset.subset_union_right) (Finset.card_union_le _ _)
    (Finset.card_le_card hU)
  omega
omit [Fintype V] in
theorem c7_rpq {r p1 q1 p2 q2 p3 q3 : V} (hr : r ∉ P ∪ Q) (h1 : p1 ∈ P) (h2 : p2 ∈ P) (h3 : p3 ∈ P)
    (k1 : q1 ∈ Q) (k2 : q2 ∈ Q) (k3 : q3 ∈ Q) (n12 : p1 ≠ p2) (n13 : p1 ≠ p3) (n23 : p2 ≠ p3)
    (m12 : q1 ≠ q2) (m13 : q1 ≠ q3) (m23 : q2 ≠ q3) (e1 : G.Adj r p1) (e2 : G.Adj p1 q1)
    (e3 : G.Adj q1 p2) (e4 : G.Adj p2 q2) (e5 : G.Adj q2 p3) (e6 : G.Adj p3 q3) (e7 : G.Adj q3 r) :
    False := by
  have nPQ : ∀ {a b}, a ∈ P → b ∈ Q → a ≠ b := fun ha hb e =>
    Finset.disjoint_left.mp hA.disj ha (e ▸ hb)
  have nR : ∀ {a}, a ∈ P ∪ Q → r ≠ a := fun ha e => hr (e ▸ ha)
  have mP : ∀ {a}, a ∈ P → a ∈ P ∪ Q := fun ha => Finset.mem_union_left Q ha
  have mQ : ∀ {a}, a ∈ Q → a ∈ P ∪ Q := fun ha => Finset.mem_union_right P ha
  have hnd : [r, p1, q1, p2, q2, p3, q3].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true]
    exact ⟨⟨nR (mP h1), nR (mQ k1), nR (mP h2), nR (mQ k2), nR (mP h3), nR (mQ k3)⟩,
      ⟨nPQ h1 k1, n12, nPQ h1 k2, n13, nPQ h1 k3⟩, ⟨(nPQ h2 k1).symm, m12, (nPQ h3 k1).symm, m13⟩,
      ⟨nPQ h2 k2, n23, nPQ h2 k3⟩, ⟨(nPQ h3 k2).symm, m23⟩, nPQ h3 k3, not_false⟩
  exact c7 hfree hnd e1 e2 e3 e4 e5 e6 e7
theorem f1 {r x y : V} (hr : r ∉ P ∪ Q) (hx : x ∈ P) (hy : y ∈ Q) (h1 : G.Adj r x)
    (h2 : G.Adj r y) : False := by
  by_cases hex : P.card = 12 ∧ Q.card = 12 ∧ 10 ≤ dS G P y
  ·
    obtain ⟨hp12, hq12, hg⟩ := hex
    have hm := hA.symm.miss
    obtain ⟨y2, hy2⟩ := pick' (s := (Q.filter (G.Adj x)).erase y) (by
      have := Finset.pred_card_le_card_erase (s := Q.filter (G.Adj x)) (a := y)
      have := hA.dP x hx; unfold dS at this; omega)
    have hy2y := Finset.ne_of_mem_erase hy2
    obtain ⟨hy2Q, hxy2⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase hy2)
    have hk : ∀ z ∈ Q, 4 ≤ dS G (P.erase x) z := fun z hz => by
      have := dS_erase_eq (G := G) hx z; have := hA.dQ z hz; split_ifs at * <;> omega
    have hg' := gp4 (G := G) Q (P.erase x) hy hy2Q (Ne.symm hy2y) 4 hk
      (fun a ha b hb z hz hab hzy hzy2 a1 a2 a3 a4 =>
        c7_rpq hA hfree hr hx (Finset.mem_of_mem_erase hb) (Finset.mem_of_mem_erase ha) hy2Q hz hy
          (Finset.ne_of_mem_erase hb).symm (Finset.ne_of_mem_erase ha).symm (Ne.symm hab)
          (Ne.symm hzy2) hy2y hzy h1 hxy2 a4 a3.symm a2 a1.symm h2.symm)
    rw [miss_erase Q P hx] at hm
    have hPe : (P.erase x).card = 11 := by rw [Finset.card_erase_of_mem hx, hp12]
    rw [hPe] at hg' hm
    have ha9 : 9 ≤ dS G (P.erase x) y := by
      have := dS_erase_eq (G := G) hx y; split_ifs at this <;> omega
    have hU : (P.erase x).filter (G.Adj y) ∪ (P.erase x).filter (G.Adj y2) ⊆ P.erase x :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have l1 := dS_le_card (G := G) (P.erase x) y
    have l2 := dS_le_card (G := G) (P.erase x) y2
    rw [hPe] at l1 l2
    have := n6 ha9 l1 (hk y2 hy2Q) l2 (Finset.card_le_card Finset.subset_union_left)
      (Finset.card_le_card Finset.subset_union_right) (Finset.card_union_le _ _)
      (by have := Finset.card_le_card hU; rw [hPe] at this; exact this)
    rw [hp12, hq12] at hm
    rw [hq12] at hg'
    norm_num at hm hg' this
    omega
  · have hm := hA.miss
    obtain ⟨x2, hx2⟩ := pick' (s := (P.filter (G.Adj y)).erase x) (by
      have := Finset.pred_card_le_card_erase (s := P.filter (G.Adj y)) (a := x)
      have := hA.dQ y hy; unfold dS at this; omega)
    have hx2x := Finset.ne_of_mem_erase hx2
    obtain ⟨hx2P, hyx2⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase hx2)
    have hk : ∀ z ∈ P, 4 ≤ dS G (Q.erase y) z := fun z hz => by
      have := dS_erase_eq (G := G) hy z; have := hA.dP z hz; split_ifs at * <;> omega
    have hg' := gp4 (G := G) P (Q.erase y) hx hx2P (Ne.symm hx2x) 4 hk
      (fun a ha b hb z hz hab hzx hzx2 a1 a2 a3 a4 =>
        c7_rpq hA hfree hr hx hz hx2P (Finset.mem_of_mem_erase ha) (Finset.mem_of_mem_erase hb) hy
          (Ne.symm hzx) (Ne.symm hx2x) hzx2 hab (Finset.ne_of_mem_erase ha)
          (Finset.ne_of_mem_erase hb) h1 a1 a2.symm a3 a4.symm hyx2.symm h2.symm)
    rw [miss_erase P Q hy] at hm
    have hQe : (Q.erase y).card = Q.card - 1 := Finset.card_erase_of_mem hy
    rw [hQe] at hg' hm
    have hU : (Q.erase y).filter (G.Adj x) ∪ (Q.erase y).filter (G.Adj x2) ⊆ Q.erase y :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have l1 := dS_le_card (G := G) (Q.erase y) x
    have l2 := dS_le_card (G := G) (Q.erase y) x2
    rw [hQe] at l1 l2
    have := n5 (p := P.card) hA.p7 hA.p12 hA.q7 hA.q12 (hk x hx) l1 (hk x2 hx2P) l2
      (Finset.card_le_card Finset.subset_union_left) (Finset.card_le_card Finset.subset_union_right)
      (Finset.card_union_le _ _) (by have := Finset.card_le_card hU; rw [hQe] at this; exact this)
    have hg5 := dS_le_card (G := G) P y
    have hextra : (if P.card = 12 ∧ Q.card = 12 then 3 else 0) ≤ P.card - dS G P y := by
      split_ifs with h
      · have : ¬ 10 ≤ dS G P y := fun h' => hex ⟨h.1, h.2, h'⟩
        omega
      · omega
    omega
end Paths
section Grow
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
def Maximal (G : SimpleGraph V) [DecidableRel G.Adj] (P Q : Finset V) : Prop :=
  ∀ r ∉ P ∪ Q, (5 ≤ dS G P r → 1 ≤ dS G Q r) ∧ (5 ≤ dS G Q r → 1 ≤ dS G P r)
omit [Fintype V] in
theorem Maximal.symm {P Q : Finset V} (h : Maximal G P Q) : Maximal G Q P :=
  fun r hr => ⟨(h r (by rwa [Finset.union_comm])).2, (h r (by rwa [Finset.union_comm])).1⟩
theorem sum_adj (P : Finset V) (r : V) :
    ∑ v ∈ P, (if G.Adj v r then 1 else 0) = dS G P r := by
  rw [dS_eq_sum]
  exact Finset.sum_congr rfl (fun v _ => by
    by_cases h : G.Adj v r
    · simp [h, h.symm]
    · have h' : ¬ G.Adj r v := fun e => h e.symm
      simp [h, h'])
theorem addQ {P Q : Finset V} (hA : Adm G P Q)
    (hA12 : ∀ S : Finset V, 13 ≤ S.card → (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) → False)
    {r : V} (hr : r ∉ P ∪ Q) (h5 : 5 ≤ dS G P r) (h0 : dS G Q r = 0) : Adm G P (insert r Q) := by
  have hrQ : r ∉ Q := fun h => hr (Finset.mem_union_right P h)
  have hrP : r ∉ P := fun h => hr (Finset.mem_union_left Q h)
  have hnQ : ∀ v ∈ Q, ¬ G.Adj r v := fun v hv e => by
    have : v ∈ Q.filter (G.Adj r) := Finset.mem_filter.mpr ⟨hv, e⟩
    unfold dS at h0; rw [Finset.card_eq_zero] at h0; rw [h0] at this; simp at this
  have iQ' : ∀ u ∈ insert r Q, ∀ v ∈ insert r Q, ¬ G.Adj u v := by
    intro u hu v hv e
    rw [Finset.mem_insert] at hu hv
    rcases hu with rfl | hu <;> rcases hv with rfl | hv
    · exact G.loopless.irrefl _ e
    · exact hnQ v hv e
    · exact hnQ u hu e.symm
    · exact hA.iQ u hu v hv e
  have hcard : (insert r Q).card = Q.card + 1 := Finset.card_insert_of_notMem hrQ
  have hq11 : Q.card ≤ 11 := by
    by_contra h
    exact hA12 (insert r Q) (by have := hA.q12; omega) iQ'
  have hsum : ∑ u ∈ P, dS G (insert r Q) u = ∑ u ∈ P, dS G Q u + dS G P r := by
    rw [← sum_adj P r, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [dS_erase_eq (Finset.mem_insert_self r Q) u, Finset.erase_insert hrQ]
  have q7 := hA.q7
  refine ⟨Finset.disjoint_insert_right.mpr ⟨hrP, hA.disj⟩, hA.iP, iQ', hA.p7, by omega, hA.p12,
    by omega, fun u hu => (hA.dP u hu).trans (dS_mono (Finset.subset_insert r Q) u), ?_, ?_⟩
  · intro v hv
    rw [Finset.mem_insert] at hv
    rcases hv with rfl | hv
    · exact h5
    · exact hA.dQ v hv
  · rw [hsum, hcard]
    have hb := hA.bud
    have e1 : Q.card + 1 - 5 = (Q.card - 5) + 1 := by have := hA.q7; omega
    rw [e1, Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_one]
    have := hA.p7
    omega
theorem grow (hA12 : ∀ S : Finset V, 13 ≤ S.card → (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) → False) :
    ∀ n, ∀ P Q : Finset V, (P ∪ Q).card + n = Fintype.card V → Adm G P Q →
      ∃ P' Q', Adm G P' Q' ∧ Maximal G P' Q' := by
  intro n
  induction n with
  | zero =>
    intro P Q hn hA
    refine ⟨P, Q, hA, fun r hr => absurd (?_ : r ∈ P ∪ Q) hr⟩
    have : P ∪ Q = Finset.univ := Finset.eq_univ_of_card _ (by omega)
    rw [this]; exact Finset.mem_univ r
  | succ n ih =>
    intro P Q hn hA
    by_cases hM : Maximal G P Q
    · exact ⟨P, Q, hA, hM⟩
    unfold Maximal at hM
    simp only [not_forall, not_and_or, not_le] at hM
    obtain ⟨r, hr, h | h⟩ := hM
    · have hA' := addQ hA hA12 hr h.1 (by omega)
      refine ih P (insert r Q) ?_ hA'
      rw [Finset.union_insert, Finset.card_insert_of_notMem hr]; omega
    · have hA' := (addQ hA.symm hA12 (by rwa [Finset.union_comm]) h.1 (by omega)).symm
      refine ih (insert r P) Q ?_ hA'
      rw [Finset.insert_union, Finset.card_insert_of_notMem hr]; omega
end Grow
section SmallPaths
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem pf3s {P Q : Finset V} (hA : Adm G P Q) (hbud : (P.card - 5) * (Q.card - 5) ≤ 18)
    {x y : V} (hx : x ∈ P) (hy : y ∈ Q) :
    ∃ y' ∈ Q, ∃ x' ∈ P, y' ≠ y ∧ x' ≠ x ∧ G.Adj x y' ∧ G.Adj y' x' ∧ G.Adj x' y := by
  by_contra hno
  simp only [not_exists, not_and] at hno
  set A := (Q.filter (G.Adj x)).erase y
  set B := (P.filter (G.Adj y)).erase x
  have hA4 : 4 ≤ A.card := by
    have h1 : (Q.filter (G.Adj x)).card - 1 ≤ A.card := Finset.pred_card_le_card_erase
    have h2 := hA.dP x hx; unfold dS at h2; omega
  have hB4 : 4 ≤ B.card := by
    have h1 : (P.filter (G.Adj y)).card - 1 ≤ B.card := Finset.pred_card_le_card_erase
    have h2 := hA.dQ y hy; unfold dS at h2; omega
  have hAsub : A ⊆ Q := (Finset.erase_subset _ _).trans (Finset.filter_subset _ _)
  have hBsub : B ⊆ P := (Finset.erase_subset _ _).trans (Finset.filter_subset _ _)
  have hmissB : ∀ x' ∈ B, A.card ≤ Q.card - dS G Q x' := by
    intro x' hx'
    have hx'ne : x' ≠ x := Finset.ne_of_mem_erase hx'
    obtain ⟨hx'P, hyx'⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase hx')
    have hsub : Q.filter (G.Adj x') ⊆ Q \ A := by
      intro y' hy'
      obtain ⟨hy'Q, hx'y'⟩ := Finset.mem_filter.mp hy'
      refine Finset.mem_sdiff.mpr ⟨hy'Q, fun hy'A => ?_⟩
      have hy'ne : y' ≠ y := Finset.ne_of_mem_erase hy'A
      have hxy' := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hy'A)).2
      exact hno y' hy'Q x' hx'P hy'ne hx'ne hxy' hx'y'.symm hyx'.symm
    have hc := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset hAsub] at hc
    have hle := Finset.card_le_card hAsub
    unfold dS; omega
  have hsumB : B.card * A.card ≤ ∑ x' ∈ P, (Q.card - dS G Q x') := by
    calc B.card * A.card = ∑ _x' ∈ B, A.card := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ x' ∈ B, (Q.card - dS G Q x') := Finset.sum_le_sum hmissB
      _ ≤ ∑ x' ∈ P, (Q.card - dS G Q x') :=
          Finset.sum_le_sum_of_subset_of_nonneg hBsub (fun _ _ _ => Nat.zero_le _)
  have h16 : 16 ≤ B.card * A.card := by
    calc 16 = 4 * 4 := by norm_num
      _ ≤ B.card * A.card := Nat.mul_le_mul hB4 hA4
  have hm := hA.miss
  omega
theorem pf2 {P Q : Finset V} (hA : Adm G P Q) (hsum : P.card + Q.card ≤ 17)
    {x x' : V} (hx : x ∈ P) (hx' : x' ∈ P) (hxx : x ≠ x') :
    ∃ y ∈ Q, G.Adj x y ∧ G.Adj x' y := by
  by_contra hno
  simp only [not_exists, not_and] at hno
  have hdisj : Disjoint (Q.filter (G.Adj x)) (Q.filter (G.Adj x')) :=
    Finset.disjoint_left.mpr (fun y hy1 hy2 =>
      hno y (Finset.mem_filter.mp hy1).1 (Finset.mem_filter.mp hy1).2 (Finset.mem_filter.mp hy2).2)
  have hu := Finset.card_le_card (Finset.union_subset (Finset.filter_subset (G.Adj x) Q)
    (Finset.filter_subset (G.Adj x') Q))
  rw [Finset.card_union_of_disjoint hdisj] at hu
  change dS G Q x + dS G Q x' ≤ Q.card at hu
  have hdx := hA.dP x hx
  have hdx' := hA.dP x' hx'
  have h2miss : (Q.card - dS G Q x) + (Q.card - dS G Q x') ≤ ∑ u ∈ P, (Q.card - dS G Q u) := by
    rw [← Finset.add_sum_erase P _ hx,
      ← Finset.add_sum_erase (P.erase x) _ (Finset.mem_erase.mpr ⟨hxx.symm, hx'⟩)]
    omega
  have hm := hA.miss
  have hp7 := hA.p7
  have hq10 : 10 ≤ Q.card := by omega
  have hp_eq : P.card = 7 := by omega
  have hq_eq : Q.card = 10 := by omega
  rw [hp_eq] at hm; rw [hq_eq] at hm h2miss
  omega
end SmallPaths
section FC
open Classical
variable (c : Fin 3 → SimpleGraph (Fin 25)) (hc : (⊤ : SimpleGraph (Fin 25)).IsEdgeColouring c)
  (hno : ∀ i, ¬ cycleGraph 7 ⊑ c i) (i : Fin 3)
theorem bipCfg_of_adm {P Q : Finset (Fin 25)} (hA : Adm (c i) P Q) (hf : ¬ cycleGraph 7 ⊑ c i) :
    LB2.BipCfg c i P Q := by
  refine ⟨hA.disj, hA.iP, hA.iQ, hA.p7, hA.q7, hA.p12, hA.q12, ?_, ?_, ?_⟩
  · intro r hr
    by_contra h
    push Not at h
    obtain ⟨x, hx⟩ := pick' (s := P.filter ((c i).Adj r)) (by unfold dS at h; omega)
    obtain ⟨y, hy⟩ := pick' (s := Q.filter ((c i).Adj r)) (by unfold dS at h; omega)
    exact f1 hA hf hr (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1
      (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  · intro r r' hr hr' hrr x hx x' hx' hxx h1 h2
    exact fa hA hf hr hr' hrr hx hx' hxx h1 h2
  · intro r r' hr hr' hrr y hy y' hy' hyy h1 h2
    exact fa hA.symm hf (by rwa [Finset.union_comm]) (by rwa [Finset.union_comm]) hrr hy hy' hyy h1 h2
theorem noCommon_of_adm {P Q : Finset (Fin 25)} (hA : Adm (c i) P Q) (hf : ¬ cycleGraph 7 ⊑ c i)
    (hbud : (P.card - 5) * (Q.card - 5) ≤ 18) : LB2.NoCommon c i P Q := by
  intro r r' k hr hr' hk hP hQ hrk hr'k
  obtain ⟨x, hx⟩ := pick' (s := P.filter ((c i).Adj r)) (by unfold dS at hP; omega)
  obtain ⟨y, hy⟩ := pick' (s := Q.filter ((c i).Adj r')) (by unfold dS at hQ; omega)
  obtain ⟨hxP, hrx⟩ := Finset.mem_filter.mp hx
  obtain ⟨hyQ, hr'y⟩ := Finset.mem_filter.mp hy
  have hrr' : r ≠ r' := by
    intro e; subst e
    exact f1 hA hf hr hxP hyQ hrx hr'y
  have hrk_ne : r ≠ k := fun e => (c i).irrefl (e ▸ hrk)
  have hr'k_ne : r' ≠ k := fun e => (c i).irrefl (e ▸ hr'k)
  obtain ⟨y', hy'Q, x', hx'P, hy'y, hx'x, hxy', hy'x', hx'y⟩ := pf3s hA hbud hxP hyQ
  have nePQ : ∀ a ∈ P, ∀ b ∈ Q, a ≠ b := fun a ha b hb e => Finset.disjoint_left.mp hA.disj ha (e ▸ hb)
  have neR : ∀ w, w ∉ P ∪ Q → ∀ a ∈ P ∪ Q, w ≠ a := fun w hw a ha e => hw (e ▸ ha)
  refine c7 hf (x0 := k) (x1 := r) (x2 := x) (x3 := y') (x4 := x') (x5 := y) (x6 := r')
    ?_ hrk.symm hrx hxy' hy'x' hx'y hr'y.symm hr'k
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    not_false_eq_true, and_true]
  exact ⟨⟨hrk_ne.symm, neR k hk x (Finset.mem_union_left Q hxP), neR k hk y' (Finset.mem_union_right P hy'Q),
      neR k hk x' (Finset.mem_union_left Q hx'P), neR k hk y (Finset.mem_union_right P hyQ), hr'k_ne.symm⟩,
    ⟨neR r hr x (Finset.mem_union_left Q hxP), neR r hr y' (Finset.mem_union_right P hy'Q),
      neR r hr x' (Finset.mem_union_left Q hx'P), neR r hr y (Finset.mem_union_right P hyQ), hrr'⟩,
    ⟨nePQ x hxP y' hy'Q, hx'x.symm, nePQ x hxP y hyQ, (neR r' hr' x (Finset.mem_union_left Q hxP)).symm⟩,
    ⟨(nePQ x' hx'P y' hy'Q).symm, hy'y, (neR r' hr' y' (Finset.mem_union_right P hy'Q)).symm⟩,
    ⟨nePQ x' hx'P y hyQ, (neR r' hr' x' (Finset.mem_union_left Q hx'P)).symm⟩,
    (neR r' hr' y (Finset.mem_union_right P hyQ)).symm⟩
theorem fa_ext {P Q : Finset (Fin 25)} (hA : Adm (c i) P Q) (hf : ¬ cycleGraph 7 ⊑ c i)
    (hsum : P.card + Q.card ≤ 17) :
    let R := Finset.univ \ (P ∪ Q)
    let HP := R.filter (fun r => 2 ≤ dS (c i) P r)
    let HQ := R.filter (fun r => 2 ≤ dS (c i) Q r)
    let P1 := P ∪ HQ
    let Q1 := Q ∪ HP
    ∀ r r', r ∉ P1 ∪ Q1 → r' ∉ P1 ∪ Q1 → (c i).Adj r r' →
      ∀ u ∈ P1, ∀ u' ∈ P1, u ≠ u' → (c i).Adj r u → (c i).Adj r' u' → False := by
  intro R HP HQ P1 Q1
  have hbud : (P.card - 5) * (Q.card - 5) ≤ 18 := by
    have := hA.p7; have := hA.q7
    have hp10 : P.card ≤ 10 := by omega
    have hq10 : Q.card ≤ 10 := by omega
    interval_cases hp : P.card <;> interval_cases hq : Q.card <;> omega
  have memR : ∀ w, w ∈ R ↔ w ∉ P ∪ Q := fun w => by simp [R]
  have nePQ : ∀ a ∈ P, ∀ b ∈ Q, a ≠ b := fun a ha b hb e => Finset.disjoint_left.mp hA.disj ha (e ▸ hb)
  have neR : ∀ w, w ∉ P ∪ Q → ∀ a ∈ P ∪ Q, w ≠ a := fun w hw a ha e => hw (e ▸ ha)
  have hnotPQ : ∀ w, w ∉ P1 ∪ Q1 → w ∉ P ∪ Q := fun w hw h => by
    rcases Finset.mem_union.mp h with hP | hQ
    · exact hw (Finset.mem_union_left Q1 (Finset.mem_union_left HQ hP))
    · exact hw (Finset.mem_union_right P1 (Finset.mem_union_left HP hQ))
  have hnotHQ : ∀ w, w ∉ P1 ∪ Q1 → w ∉ HQ := fun w hw h =>
    hw (Finset.mem_union_left Q1 (Finset.mem_union_right P h))
  have hPQ_cross : ∀ r r', r ∉ P1 ∪ Q1 → r' ∉ P1 ∪ Q1 → (c i).Adj r r' →
      ∀ u ∈ P, ∀ u' ∈ HQ, (c i).Adj r u → (c i).Adj r' u' → False := by
    intro r r' hr hr' hrr u hu u' hu' hru hr'u'
    have hu'R : u' ∉ P ∪ Q := (memR u').mp (Finset.filter_subset _ _ hu')
    have hu'2 : 2 ≤ dS (c i) Q u' := (Finset.mem_filter.mp hu').2
    obtain ⟨y', hy'⟩ := pick' (s := Q.filter ((c i).Adj u')) (by unfold dS at hu'2; omega)
    obtain ⟨hy'Q, hu'y'⟩ := Finset.mem_filter.mp hy'
    obtain ⟨y1, hy1Q, x1, hx1P, hy1y', hx1u, huy1, hy1x1, hx1y'⟩ := pf3s hA hbud hu hy'Q
    have hrr_ne : r ≠ r' := fun e => (c i).irrefl (e ▸ hrr)
    have hru'_ne : r ≠ u' := fun e => hnotHQ r hr (e ▸ hu')
    have hr'u'_ne : r' ≠ u' := fun e => hnotHQ r' hr' (e ▸ hu')
    refine c7 hf (x0 := r) (x1 := u) (x2 := y1) (x3 := x1) (x4 := y') (x5 := u') (x6 := r')
      ?_ hru huy1 hy1x1 hx1y' hu'y'.symm hr'u'.symm hrr.symm
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      not_false_eq_true, and_true]
    exact ⟨⟨neR r (hnotPQ r hr) u (Finset.mem_union_left Q hu),
        neR r (hnotPQ r hr) y1 (Finset.mem_union_right P hy1Q),
        neR r (hnotPQ r hr) x1 (Finset.mem_union_left Q hx1P),
        neR r (hnotPQ r hr) y' (Finset.mem_union_right P hy'Q), hru'_ne, hrr_ne⟩,
      ⟨nePQ u hu y1 hy1Q, hx1u.symm, nePQ u hu y' hy'Q,
        (neR u' hu'R u (Finset.mem_union_left Q hu)).symm,
        (neR r' (hnotPQ r' hr') u (Finset.mem_union_left Q hu)).symm⟩,
      ⟨(nePQ x1 hx1P y1 hy1Q).symm, hy1y',
        (neR u' hu'R y1 (Finset.mem_union_right P hy1Q)).symm,
        (neR r' (hnotPQ r' hr') y1 (Finset.mem_union_right P hy1Q)).symm⟩,
      ⟨nePQ x1 hx1P y' hy'Q,
        (neR u' hu'R x1 (Finset.mem_union_left Q hx1P)).symm,
        (neR r' (hnotPQ r' hr') x1 (Finset.mem_union_left Q hx1P)).symm⟩,
      ⟨(neR u' hu'R y' (Finset.mem_union_right P hy'Q)).symm,
        (neR r' (hnotPQ r' hr') y' (Finset.mem_union_right P hy'Q)).symm⟩, hr'u'_ne.symm⟩
  intro r r' hr hr' hrr u hu u' hu' huu hru hr'u'
  rcases Finset.mem_union.mp hu with huP | huHQ <;> rcases Finset.mem_union.mp hu' with hu'P | hu'HQ
  · exact fa hA hf (hnotPQ r hr) (hnotPQ r' hr') hrr huP hu'P huu hru hr'u'
  · exact hPQ_cross r r' hr hr' hrr u huP u' hu'HQ hru hr'u'
  · exact hPQ_cross r' r hr' hr hrr.symm u' hu'P u huHQ hr'u' hru
  ·
    have huR : u ∉ P ∪ Q := (memR u).mp (Finset.filter_subset _ _ huHQ)
    have hu'R : u' ∉ P ∪ Q := (memR u').mp (Finset.filter_subset _ _ hu'HQ)
    have hu2 : 2 ≤ dS (c i) Q u := (Finset.mem_filter.mp huHQ).2
    have hu'2 : 2 ≤ dS (c i) Q u' := (Finset.mem_filter.mp hu'HQ).2
    obtain ⟨y, hy⟩ := pick' (s := Q.filter ((c i).Adj u)) (by unfold dS at hu2; omega)
    obtain ⟨hyQ, huy⟩ := Finset.mem_filter.mp hy
    obtain ⟨y', hy'⟩ := pick' (s := (Q.filter ((c i).Adj u')).erase y) (by
      have := Finset.pred_card_le_card_erase (s := Q.filter ((c i).Adj u')) (a := y)
      unfold dS at hu'2; omega)
    have hy'y : y' ≠ y := Finset.ne_of_mem_erase hy'
    obtain ⟨hy'Q, hu'y'⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase hy')
    obtain ⟨x, hxP, hyx, hy'x⟩ := pf2 hA.symm (by omega) hyQ hy'Q hy'y.symm
    have hrr_ne : r ≠ r' := fun e => (c i).irrefl (e ▸ hrr)
    have hru_ne : r ≠ u := fun e => hnotHQ r hr (e ▸ huHQ)
    have hru'_ne : r ≠ u' := fun e => hnotHQ r hr (e ▸ hu'HQ)
    have hr'u_ne : r' ≠ u := fun e => hnotHQ r' hr' (e ▸ huHQ)
    have hr'u'_ne : r' ≠ u' := fun e => hnotHQ r' hr' (e ▸ hu'HQ)
    refine c7 hf (x0 := r) (x1 := u) (x2 := y) (x3 := x) (x4 := y') (x5 := u') (x6 := r')
      ?_ hru huy hyx hy'x.symm hu'y'.symm hr'u'.symm hrr.symm
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      not_false_eq_true, and_true]
    exact ⟨⟨hru_ne, neR r (hnotPQ r hr) y (Finset.mem_union_right P hyQ),
        neR r (hnotPQ r hr) x (Finset.mem_union_left Q hxP),
        neR r (hnotPQ r hr) y' (Finset.mem_union_right P hy'Q), hru'_ne, hrr_ne⟩,
      ⟨neR u huR y (Finset.mem_union_right P hyQ), neR u huR x (Finset.mem_union_left Q hxP),
        neR u huR y' (Finset.mem_union_right P hy'Q), huu, hr'u_ne.symm⟩,
      ⟨(nePQ x hxP y hyQ).symm, hy'y.symm, (neR u' hu'R y (Finset.mem_union_right P hyQ)).symm,
        (neR r' (hnotPQ r' hr') y (Finset.mem_union_right P hyQ)).symm⟩,
      ⟨nePQ x hxP y' hy'Q, (neR u' hu'R x (Finset.mem_union_left Q hxP)).symm,
        (neR r' (hnotPQ r' hr') x (Finset.mem_union_left Q hxP)).symm⟩,
      ⟨(neR u' hu'R y' (Finset.mem_union_right P hy'Q)).symm,
        (neR r' (hnotPQ r' hr') y' (Finset.mem_union_right P hy'Q)).symm⟩, hr'u'_ne.symm⟩
include hc hno
theorem fc_small (P Q : Finset (Fin 25)) (hA : Adm (c i) P Q) (hM : Maximal (c i) P Q)
    (hle : P.card ≤ Q.card) (hsum : P.card + Q.card ≤ 17) (h100 : 200 ≤ E2 (c i) Finset.univ) :
    False := by
  have hf := hno i
  have hbud : (P.card - 5) * (Q.card - 5) ≤ 18 := by
    have := hA.p7; have := hA.q7
    have hp10 : P.card ≤ 10 := by omega
    have hq10 : Q.card ≤ 10 := by omega
    interval_cases hp : P.card <;> interval_cases hq : Q.card <;> omega
  have hB0 := bipCfg_of_adm c i hA hf
  have hnc0 := noCommon_of_adm c i hA hf hbud
  set R := Finset.univ \ (P ∪ Q) with hR
  have memR : ∀ r, r ∈ R ↔ r ∉ P ∪ Q := fun r => by rw [hR]; simp
  have hRc : R.card + P.card + Q.card = 25 := by
    rw [hR, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_union_of_disjoint hA.disj]
    have := Finset.card_le_univ (P ∪ Q)
    rw [Finset.card_union_of_disjoint hA.disj, Fintype.card_fin] at this; omega
  set HP := R.filter (fun r => 2 ≤ dS (c i) P r) with hHP_def
  set HQ := R.filter (fun r => 2 ≤ dS (c i) Q r) with hHQ_def
  have hd_HPHQ : Disjoint HP HQ := Finset.disjoint_left.mpr (fun r h1 h2 => by
    rcases hB0.f1 r ((memR r).mp (Finset.filter_subset _ _ h1)) with h0 | h0
    · have := (Finset.mem_filter.mp h1).2; omega
    · have := (Finset.mem_filter.mp h2).2; omega)
  have hd_PHQ : Disjoint P HQ := Finset.disjoint_left.mpr (fun x hx hHQ =>
    (memR x).mp (Finset.filter_subset _ _ hHQ) (Finset.mem_union_left Q hx))
  have hd_QHP : Disjoint Q HP := Finset.disjoint_left.mpr (fun x hx hHP =>
    (memR x).mp (Finset.filter_subset _ _ hHP) (Finset.mem_union_right P hx))
  have hd_PHP : Disjoint P HP := Finset.disjoint_left.mpr (fun x hx hHP =>
    (memR x).mp (Finset.filter_subset _ _ hHP) (Finset.mem_union_left Q hx))
  have hd_QHQ : Disjoint Q HQ := Finset.disjoint_left.mpr (fun x hx hHQ =>
    (memR x).mp (Finset.filter_subset _ _ hHQ) (Finset.mem_union_right P hx))
  set P1 := P ∪ HQ
  set Q1 := Q ∪ HP
  have hd_P1Q1 : Disjoint P1 Q1 := Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_right.mpr ⟨hA.disj, hd_PHP⟩,
     Finset.disjoint_union_right.mpr ⟨hd_QHQ.symm, hd_HPHQ.symm⟩⟩
  have hP1c : P1.card = P.card + HQ.card := Finset.card_union_of_disjoint hd_PHQ
  have hQ1c : Q1.card = Q.card + HP.card := Finset.card_union_of_disjoint hd_QHP
  have hno_heavy_P : ∀ v ∈ HP, ∀ w ∈ R, 1 ≤ dS (c i) P w → ¬ (c i).Adj v w := by
    intro v hv w hw hwP hvw
    obtain ⟨x, hx⟩ := pick' (s := P.filter ((c i).Adj w)) (by unfold dS at hwP; omega)
    obtain ⟨hxP, hwx⟩ := Finset.mem_filter.mp hx
    have hv2 := (Finset.mem_filter.mp hv).2
    obtain ⟨x', hx'⟩ := pick' (s := (P.filter ((c i).Adj v)).erase x) (by
      have := Finset.pred_card_le_card_erase (s := P.filter ((c i).Adj v)) (a := x)
      unfold dS at hv2; omega)
    exact hB0.faP v w ((memR v).mp (Finset.filter_subset _ _ hv)) ((memR w).mp hw) hvw
      x' (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx')).1 x hxP
      (Finset.ne_of_mem_erase hx') (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx')).2 hwx
  have hno_heavy_Q : ∀ u ∈ HQ, ∀ w ∈ R, 1 ≤ dS (c i) Q w → ¬ (c i).Adj u w := by
    intro u hu w hw hwQ huw
    obtain ⟨y, hy⟩ := pick' (s := Q.filter ((c i).Adj w)) (by unfold dS at hwQ; omega)
    obtain ⟨hyQ, hwy⟩ := Finset.mem_filter.mp hy
    have hu2 := (Finset.mem_filter.mp hu).2
    obtain ⟨y', hy'⟩ := pick' (s := (Q.filter ((c i).Adj u)).erase y) (by
      have := Finset.pred_card_le_card_erase (s := Q.filter ((c i).Adj u)) (a := y)
      unfold dS at hu2; omega)
    exact hB0.faQ u w ((memR u).mp (Finset.filter_subset _ _ hu)) ((memR w).mp hw) huw
      y' (Finset.mem_filter.mp (Finset.mem_of_mem_erase hy')).1 y hyQ
      (Finset.ne_of_mem_erase hy') (Finset.mem_filter.mp (Finset.mem_of_mem_erase hy')).2 hwy
  have iP1 : ∀ u ∈ P1, ∀ u' ∈ P1, ¬ (c i).Adj u u' := by
    intro u hu u' hu' huu
    rcases Finset.mem_union.mp hu with huP | huHQ <;> rcases Finset.mem_union.mp hu' with hu'P | hu'HQ
    · exact hA.iP u huP u' hu'P huu
    · have hu'2 := (Finset.mem_filter.mp hu'HQ).2
      rcases hB0.f1 u' ((memR u').mp (Finset.filter_subset _ _ hu'HQ)) with h0 | h0
      · have : u ∈ P.filter ((c i).Adj u') := Finset.mem_filter.mpr ⟨huP, huu.symm⟩
        unfold dS at h0; rw [Finset.card_eq_zero] at h0; rw [h0] at this; simp at this
      · omega
    · have hu2 := (Finset.mem_filter.mp huHQ).2
      rcases hB0.f1 u ((memR u).mp (Finset.filter_subset _ _ huHQ)) with h0 | h0
      · have : u' ∈ P.filter ((c i).Adj u) := Finset.mem_filter.mpr ⟨hu'P, huu⟩
        unfold dS at h0; rw [Finset.card_eq_zero] at h0; rw [h0] at this; simp at this
      · omega
    · exact hno_heavy_Q u huHQ u' (Finset.filter_subset _ _ hu'HQ) (by have := (Finset.mem_filter.mp hu'HQ).2; omega) huu
  have iQ1 : ∀ v ∈ Q1, ∀ v' ∈ Q1, ¬ (c i).Adj v v' := by
    intro v hv v' hv' hvv
    rcases Finset.mem_union.mp hv with hvQ | hvHP <;> rcases Finset.mem_union.mp hv' with hv'Q | hv'HP
    · exact hA.iQ v hvQ v' hv'Q hvv
    · have hv'2 := (Finset.mem_filter.mp hv'HP).2
      rcases hB0.f1 v' ((memR v').mp (Finset.filter_subset _ _ hv'HP)) with h0 | h0
      · omega
      · have : v ∈ Q.filter ((c i).Adj v') := Finset.mem_filter.mpr ⟨hvQ, hvv.symm⟩
        unfold dS at h0; rw [Finset.card_eq_zero] at h0; rw [h0] at this; simp at this
    · have hv2 := (Finset.mem_filter.mp hvHP).2
      rcases hB0.f1 v ((memR v).mp (Finset.filter_subset _ _ hvHP)) with h0 | h0
      · omega
      · have : v' ∈ Q.filter ((c i).Adj v) := Finset.mem_filter.mpr ⟨hv'Q, hvv⟩
        unfold dS at h0; rw [Finset.card_eq_zero] at h0; rw [h0] at this; simp at this
    · exact hno_heavy_P v hvHP v' (Finset.filter_subset _ _ hv'HP) (by have := (Finset.mem_filter.mp hv'HP).2; omega) hvv
  have hP1_12 : P1.card ≤ 12 := by by_contra h; exact a12 c hc hno i P1 (by omega) iP1
  have hQ1_12 : Q1.card ≤ 12 := by by_contra h; exact a12 c hc hno i Q1 (by omega) iQ1
  have hF1_1 : ∀ r, r ∉ P1 ∪ Q1 → dS (c i) P1 r = 0 ∨ dS (c i) Q1 r = 0 := by
    intro r hr
    by_contra h
    push Not at h
    have hrR : r ∈ R := (memR r).mpr (fun hm => by
      rcases Finset.mem_union.mp hm with hP | hQ
      · exact hr (Finset.mem_union_left Q1 (Finset.mem_union_left HQ hP))
      · exact hr (Finset.mem_union_right P1 (Finset.mem_union_left HP hQ)))
    obtain ⟨u, hu⟩ := pick' (s := P1.filter ((c i).Adj r)) (by unfold dS at h; omega)
    obtain ⟨v, hv⟩ := pick' (s := Q1.filter ((c i).Adj r)) (by unfold dS at h; omega)
    obtain ⟨hu1, hru⟩ := Finset.mem_filter.mp hu
    obtain ⟨hv1, hrv⟩ := Finset.mem_filter.mp hv
    rcases Finset.mem_union.mp hu1 with huP | huHQ <;> rcases Finset.mem_union.mp hv1 with hvQ | hvHP
    · exact f1 hA hf ((memR r).mp hrR) huP hvQ hru hrv
    · exact hno_heavy_P v hvHP r hrR (Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨huP, hru⟩⟩) hrv.symm
    · exact hno_heavy_Q u huHQ r hrR (Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hvQ, hrv⟩⟩) hru.symm
    · exact hnc0 v u r ((memR v).mp (Finset.filter_subset _ _ hvHP))
        ((memR u).mp (Finset.filter_subset _ _ huHQ)) ((memR r).mp hrR)
        (by have := (Finset.mem_filter.mp hvHP).2; omega)
        (by have := (Finset.mem_filter.mp huHQ).2; omega) hrv.symm hru.symm
  have hB1 : LB2.BipCfg c i P1 Q1 := by
    refine ⟨hd_P1Q1, iP1, iQ1, by have := hA.p7; omega, by have := hA.q7; omega, hP1_12, hQ1_12,
      hF1_1, fa_ext c i hA hf hsum, ?_⟩
    intro r r' hr hr' hrr y hy y' hy' hyy h1 h2
    have hsym := fa_ext c i hA.symm hf (by omega)
    dsimp only at hsym
    rw [Finset.union_comm Q P] at hsym
    have hr'1 : r ∉ Q1 ∪ P1 := by rwa [Finset.union_comm Q1 P1]
    have hr'2 : r' ∉ Q1 ∪ P1 := by rwa [Finset.union_comm Q1 P1]
    exact hsym r r' hr'1 hr'2 hrr y hy y' hy' hyy h1 h2
  have hdegR : ∑ r ∈ R, dS (c i) P r + ∑ r ∈ R, dS (c i) Q r ≤ R.card + 3 * (HP.card + HQ.card) := by
    have h1 : ∀ r ∈ R, dS (c i) P r + dS (c i) Q r ≤ 1 + (if r ∈ HP ∪ HQ then 3 else 0) := by
      intro r hr
      have hMr := hM r ((memR r).mp hr)
      rcases hB0.f1 r ((memR r).mp hr) with hP0 | hQ0
      · have hQ4 : dS (c i) Q r ≤ 4 := by by_contra h5; have := hMr.2 (by omega); omega
        split_ifs with hmem
        · omega
        · have : ¬ 2 ≤ dS (c i) Q r := fun h2 => hmem (Finset.mem_union_right HP (Finset.mem_filter.mpr ⟨hr, h2⟩))
          omega
      · have hP4 : dS (c i) P r ≤ 4 := by by_contra h5; have := hMr.1 (by omega); omega
        split_ifs with hmem
        · omega
        · have : ¬ 2 ≤ dS (c i) P r := fun h2 => hmem (Finset.mem_union_left HQ (Finset.mem_filter.mpr ⟨hr, h2⟩))
          omega
    have hsum1 : ∑ r ∈ R, (dS (c i) P r + dS (c i) Q r) ≤ ∑ r ∈ R, (1 + if r ∈ HP ∪ HQ then 3 else 0) :=
      Finset.sum_le_sum h1
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hsum1
    have hsub : HP ∪ HQ ⊆ R := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hsum2 : ∑ r ∈ R, (if r ∈ HP ∪ HQ then 3 else 0) = 3 * (HP.card + HQ.card) := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub,
        Finset.sum_const, smul_eq_mul, Finset.card_union_of_disjoint hd_HPHQ, mul_comm]
    omega
  have huniv := LB2.E2_univ_bip (G := c i) hA.disj hA.iP hA.iQ
  dsimp only at huniv; rw [← hR] at huniv
  have hER : E2 (c i) R ≤ (if R.card = 8 then 38 else if R.card = 9 then 46 else if R.card = 10 then 54 else 60) := by
    have hR8 : 8 ≤ R.card := by omega
    have hR11 : R.card ≤ 11 := by have := hA.p7; have := hA.q7; omega
    interval_cases hr : R.card
    · simpa using LB2.ex8 hf hr
    · simpa using LB2.ex9 hf hr
    · simpa using LB2.ex10 hf hr
    · simpa using LB2.ex11 hf hr
  by_cases hhi : 11 ≤ P1.card ∨ 11 ≤ Q1.card ∨ 19 ≤ P1.card + Q1.card
  · rcases le_or_gt P1.card Q1.card with hle1 | hgt1
    · exact LB2.fc_bip_hi c hc hno i hB1 hle1 (by omega)
    · exact LB2.fc_bip_hi c hc hno i hB1.symm (by omega) (by omega)
  by_cases hlo : P1.card + Q1.card ≤ 17
  · have hPQe : ∑ u ∈ P, dS (c i) Q u ≤ P.card * Q.card := by
      calc ∑ u ∈ P, dS (c i) Q u ≤ ∑ _u ∈ P, Q.card := Finset.sum_le_sum (fun u _ => dS_le_card Q u)
        _ = P.card * Q.card := by rw [Finset.sum_const, smul_eq_mul]
    have hp7 := hA.p7; have hq7 := hA.q7
    have hp8 : P.card ≤ 8 := by omega
    have hq10 : Q.card ≤ 10 := by omega
    have hRc_eq : R.card = 25 - P.card - Q.card := by omega
    interval_cases hp : P.card <;> interval_cases hq : Q.card
    all_goals first | omega | (norm_num at hRc_eq; simp only [hRc_eq] at hER; norm_num at hER; omega)
  have h18 : P1.card + Q1.card = 18 := by omega
  have hP1_10 : P1.card ≤ 10 := by omega
  have hQ1_10 : Q1.card ≤ 10 := by omega
  by_cases hcross : ∀ u ∈ HQ, ∀ v ∈ HP, ∃ y ∈ Q, ∃ x ∈ P, (c i).Adj u y ∧ (c i).Adj v x ∧ (c i).Adj x y
  ·
    have hnc1 : LB2.NoCommon c i P1 Q1 := by
      intro r r' k hr hr' hk hP1r hQ1r' hrk hr'k
      have hnotPQ : ∀ w, w ∉ P1 ∪ Q1 → w ∉ P ∪ Q := fun w hw hm => by
        rcases Finset.mem_union.mp hm with hP | hQ
        · exact hw (Finset.mem_union_left Q1 (Finset.mem_union_left HQ hP))
        · exact hw (Finset.mem_union_right P1 (Finset.mem_union_left HP hQ))
      have hnotHP : ∀ w, w ∉ P1 ∪ Q1 → w ∉ HP := fun w hw h =>
        hw (Finset.mem_union_right P1 (Finset.mem_union_right Q h))
      have hnotHQ : ∀ w, w ∉ P1 ∪ Q1 → w ∉ HQ := fun w hw h =>
        hw (Finset.mem_union_left Q1 (Finset.mem_union_right P h))
      have hrr' : r ≠ r' := by
        intro e; subst e
        rcases hF1_1 r hr with h0 | h0 <;> omega
      have hrk_ne : r ≠ k := fun e => (c i).irrefl (e ▸ hrk)
      have hr'k_ne : r' ≠ k := fun e => (c i).irrefl (e ▸ hr'k)
      obtain ⟨u, hu⟩ := pick' (s := P1.filter ((c i).Adj r)) (by unfold dS at hP1r; omega)
      obtain ⟨v, hv⟩ := pick' (s := Q1.filter ((c i).Adj r')) (by unfold dS at hQ1r'; omega)
      obtain ⟨hu1, hru⟩ := Finset.mem_filter.mp hu
      obtain ⟨hv1, hr'v⟩ := Finset.mem_filter.mp hv
      have nePQ : ∀ a ∈ P, ∀ b ∈ Q, a ≠ b := fun a ha b hb e => Finset.disjoint_left.mp hA.disj ha (e ▸ hb)
      have neR : ∀ w, w ∉ P ∪ Q → ∀ a ∈ P ∪ Q, w ≠ a := fun w hw a ha e => hw (e ▸ ha)
      rcases Finset.mem_union.mp hu1 with huP | huHQ <;> rcases Finset.mem_union.mp hv1 with hvQ | hvHP
      · exact hnc0 r r' k (hnotPQ r hr) (hnotPQ r' hr') (hnotPQ k hk)
          (Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨huP, hru⟩⟩)
          (Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hvQ, hr'v⟩⟩) hrk hr'k
      ·
        have hvR : v ∉ P ∪ Q := (memR v).mp (Finset.filter_subset _ _ hvHP)
        have hv2 := (Finset.mem_filter.mp hvHP).2
        obtain ⟨x, hx⟩ := pick' (s := (P.filter ((c i).Adj v)).erase u) (by
          have := Finset.pred_card_le_card_erase (s := P.filter ((c i).Adj v)) (a := u)
          unfold dS at hv2; omega)
        have hxu : x ≠ u := Finset.ne_of_mem_erase hx
        obtain ⟨hxP, hvx⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)
        obtain ⟨y, hyQ, huy, hxy⟩ := pf2 hA hsum huP hxP hxu.symm
        refine c7 hf (x0 := k) (x1 := r) (x2 := u) (x3 := y) (x4 := x) (x5 := v) (x6 := r')
          ?_ hrk.symm hru huy hxy.symm hvx.symm hr'v.symm hr'k
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
          not_false_eq_true, and_true]
        exact ⟨⟨hrk_ne.symm, neR k (hnotPQ k hk) u (Finset.mem_union_left Q huP),
            neR k (hnotPQ k hk) y (Finset.mem_union_right P hyQ),
            neR k (hnotPQ k hk) x (Finset.mem_union_left Q hxP),
            fun e => hnotHP k hk (e ▸ hvHP), hr'k_ne.symm⟩,
          ⟨neR r (hnotPQ r hr) u (Finset.mem_union_left Q huP),
            neR r (hnotPQ r hr) y (Finset.mem_union_right P hyQ),
            neR r (hnotPQ r hr) x (Finset.mem_union_left Q hxP),
            fun e => hnotHP r hr (e ▸ hvHP), hrr'⟩,
          ⟨nePQ u huP y hyQ, hxu.symm, (neR v hvR u (Finset.mem_union_left Q huP)).symm,
            (neR r' (hnotPQ r' hr') u (Finset.mem_union_left Q huP)).symm⟩,
          ⟨(nePQ x hxP y hyQ).symm, (neR v hvR y (Finset.mem_union_right P hyQ)).symm,
            (neR r' (hnotPQ r' hr') y (Finset.mem_union_right P hyQ)).symm⟩,
          ⟨(neR v hvR x (Finset.mem_union_left Q hxP)).symm,
            (neR r' (hnotPQ r' hr') x (Finset.mem_union_left Q hxP)).symm⟩,
          fun e => hnotHP r' hr' (e.symm ▸ hvHP)⟩
      ·
        have huR : u ∉ P ∪ Q := (memR u).mp (Finset.filter_subset _ _ huHQ)
        have hu2 := (Finset.mem_filter.mp huHQ).2
        obtain ⟨y, hy⟩ := pick' (s := (Q.filter ((c i).Adj u)).erase v) (by
          have := Finset.pred_card_le_card_erase (s := Q.filter ((c i).Adj u)) (a := v)
          unfold dS at hu2; omega)
        have hyv : y ≠ v := Finset.ne_of_mem_erase hy
        obtain ⟨hyQ, huy⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase hy)
        obtain ⟨x, hxP, hyx, hvx⟩ := pf2 hA.symm (by omega) hyQ hvQ hyv
        refine c7 hf (x0 := k) (x1 := r) (x2 := u) (x3 := y) (x4 := x) (x5 := v) (x6 := r')
          ?_ hrk.symm hru huy hyx hvx.symm hr'v.symm hr'k
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
          not_false_eq_true, and_true]
        exact ⟨⟨hrk_ne.symm, fun e => hnotHQ k hk (e ▸ huHQ),
            neR k (hnotPQ k hk) y (Finset.mem_union_right P hyQ),
            neR k (hnotPQ k hk) x (Finset.mem_union_left Q hxP),
            neR k (hnotPQ k hk) v (Finset.mem_union_right P hvQ), hr'k_ne.symm⟩,
          ⟨fun e => hnotHQ r hr (e ▸ huHQ),
            neR r (hnotPQ r hr) y (Finset.mem_union_right P hyQ),
            neR r (hnotPQ r hr) x (Finset.mem_union_left Q hxP),
            neR r (hnotPQ r hr) v (Finset.mem_union_right P hvQ), hrr'⟩,
          ⟨neR u huR y (Finset.mem_union_right P hyQ), neR u huR x (Finset.mem_union_left Q hxP),
            neR u huR v (Finset.mem_union_right P hvQ), fun e => hnotHQ r' hr' (e.symm ▸ huHQ)⟩,
          ⟨(nePQ x hxP y hyQ).symm, hyv, (neR r' (hnotPQ r' hr') y (Finset.mem_union_right P hyQ)).symm⟩,
          ⟨nePQ x hxP v hvQ, (neR r' (hnotPQ r' hr') x (Finset.mem_union_left Q hxP)).symm⟩,
          (neR r' (hnotPQ r' hr') v (Finset.mem_union_right P hvQ)).symm⟩
      ·
        have huR : u ∉ P ∪ Q := (memR u).mp (Finset.filter_subset _ _ huHQ)
        have hvR : v ∉ P ∪ Q := (memR v).mp (Finset.filter_subset _ _ hvHP)
        obtain ⟨y, hyQ, x, hxP, huy, hvx, hxy⟩ := hcross u huHQ v hvHP
        have huv : u ≠ v := fun e => Finset.disjoint_left.mp hd_HPHQ (e ▸ hvHP) huHQ
        refine c7 hf (x0 := k) (x1 := r) (x2 := u) (x3 := y) (x4 := x) (x5 := v) (x6 := r')
          ?_ hrk.symm hru huy hxy.symm hvx.symm hr'v.symm hr'k
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
          not_false_eq_true, and_true]
        exact ⟨⟨hrk_ne.symm, fun e => hnotHQ k hk (e ▸ huHQ),
            neR k (hnotPQ k hk) y (Finset.mem_union_right P hyQ),
            neR k (hnotPQ k hk) x (Finset.mem_union_left Q hxP),
            fun e => hnotHP k hk (e ▸ hvHP), hr'k_ne.symm⟩,
          ⟨fun e => hnotHQ r hr (e ▸ huHQ),
            neR r (hnotPQ r hr) y (Finset.mem_union_right P hyQ),
            neR r (hnotPQ r hr) x (Finset.mem_union_left Q hxP),
            fun e => hnotHP r hr (e ▸ hvHP), hrr'⟩,
          ⟨neR u huR y (Finset.mem_union_right P hyQ), neR u huR x (Finset.mem_union_left Q hxP),
            huv, fun e => hnotHQ r' hr' (e.symm ▸ huHQ)⟩,
          ⟨(nePQ x hxP y hyQ).symm, (neR v hvR y (Finset.mem_union_right P hyQ)).symm,
            (neR r' (hnotPQ r' hr') y (Finset.mem_union_right P hyQ)).symm⟩,
          ⟨(neR v hvR x (Finset.mem_union_left Q hxP)).symm,
            (neR r' (hnotPQ r' hr') x (Finset.mem_union_left Q hxP)).symm⟩,
          fun e => hnotHP r' hr' (e.symm ▸ hvHP)⟩
    have hcases : P1.card = 8 ∨ P1.card = 9 ∨ P1.card = 10 := by omega
    rcases hcases with h8 | h9 | h10
    · exact LB2.fc_bip_810 c hc hno i hB1 h8 (by omega) h100 hnc1
    · exact LB2.fc_bip_99 c hc hno i hB1 h9 (by omega) h100 hnc1
    · exact LB2.fc_bip_810 c hc hno i hB1.symm (by omega) h10 h100 hnc1.symm
  ·
    push Not at hcross
    obtain ⟨u, huHQ, v, hvHP, hnoxy⟩ := hcross
    have hu2 := (Finset.mem_filter.mp huHQ).2
    have hv2 := (Finset.mem_filter.mp hvHP).2
    set Nu := Q.filter ((c i).Adj u)
    set Nv := P.filter ((c i).Adj v)
    have hNu2 : 2 ≤ Nu.card := hu2
    have hNv2 : 2 ≤ Nv.card := hv2
    have hNuSub : Nu ⊆ Q := Finset.filter_subset _ _
    have hNvSub : Nv ⊆ P := Finset.filter_subset _ _
    have hmissNv : ∀ x ∈ Nv, Nu.card ≤ Q.card - dS (c i) Q x := by
      intro x hx
      obtain ⟨hxP, hvx⟩ := Finset.mem_filter.mp hx
      have hsub : Q.filter ((c i).Adj x) ⊆ Q \ Nu := by
        intro y hy
        obtain ⟨hyQ, hxy⟩ := Finset.mem_filter.mp hy
        exact Finset.mem_sdiff.mpr ⟨hyQ, fun hyNu => hnoxy y hyQ x hxP (Finset.mem_filter.mp hyNu).2 hvx hxy⟩
      have hc' := Finset.card_le_card hsub
      rw [Finset.card_sdiff_of_subset hNuSub] at hc'
      have hle' := Finset.card_le_card hNuSub
      unfold dS; omega
    have hmiss4 : 4 ≤ ∑ x ∈ P, (Q.card - dS (c i) Q x) := by
      have h4 : 4 ≤ Nv.card * Nu.card := by
        calc 4 = 2 * 2 := by norm_num
          _ ≤ Nv.card * Nu.card := Nat.mul_le_mul hNv2 hNu2
      calc 4 ≤ Nv.card * Nu.card := h4
        _ = ∑ _x ∈ Nv, Nu.card := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ x ∈ Nv, (Q.card - dS (c i) Q x) := Finset.sum_le_sum hmissNv
        _ ≤ ∑ x ∈ P, (Q.card - dS (c i) Q x) :=
            Finset.sum_le_sum_of_subset_of_nonneg hNvSub (fun _ _ _ => Nat.zero_le _)
    have hPQe : ∑ x ∈ P, dS (c i) Q x + 4 ≤ P.card * Q.card := by
      have hsum_id : ∑ x ∈ P, (Q.card - dS (c i) Q x) + ∑ x ∈ P, dS (c i) Q x = P.card * Q.card := by
        rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun x _ =>
          Nat.sub_add_cancel (dS_le_card (G := c i) Q x)), Finset.sum_const, smul_eq_mul]
      omega
    have hm := hA.miss
    have hHQ1 : 1 ≤ HQ.card := Finset.card_pos.mpr ⟨u, huHQ⟩
    have hHP1 : 1 ≤ HP.card := Finset.card_pos.mpr ⟨v, hvHP⟩
    have hp7 := hA.p7; have hq7 := hA.q7
    have hp8 : P.card ≤ 8 := by omega
    have hq9 : Q.card ≤ 9 := by omega
    interval_cases hp : P.card <;> interval_cases hq : Q.card
    all_goals first | omega | (have hRc' : R.card = 9 := (by omega); simp only [hRc'] at hER; norm_num at hER; omega)
theorem fc_all (P Q : Finset (Fin 25)) (hA : Adm (c i) P Q) (hM : Maximal (c i) P Q)
    (hle : P.card ≤ Q.card) (h100 : 200 ≤ E2 (c i) Finset.univ) : False := by
  have hf := hno i
  have hB := bipCfg_of_adm c i hA hf
  by_cases hhi : 10 ≤ P.card ∨ 11 ≤ Q.card ∨ (P.card = 9 ∧ Q.card = 10)
  · exact LB2.fc_bip_hi c hc hno i hB hle hhi
  by_cases h99 : P.card = 9 ∧ Q.card = 9
  · exact LB2.fc_bip_99 c hc hno i hB h99.1 h99.2 h100
      (noCommon_of_adm c i hA hf (by rw [h99.1, h99.2]; norm_num))
  by_cases h810 : P.card = 8 ∧ Q.card = 10
  · exact LB2.fc_bip_810 c hc hno i hB h810.1 h810.2 h100
      (noCommon_of_adm c i hA hf (by rw [h810.1, h810.2]; norm_num))
  exact fc_small c hc hno i P Q hA hM hle (by have := hA.p7; have := hA.q12; omega) h100
end FC
theorem lemB_stmt : F7.LemBStmt := by
  classical
  intro c hc hno i P Q L cfg hP7
  obtain ⟨hPQ, hle, hQ12, iP, iQ, hd5, hcount, h100, -, -, -⟩ := cfg
  have hA : Adm (c i) P Q := by
    refine ⟨hPQ, iP, iQ, hP7, by omega, by omega, hQ12, ?_, ?_, ?_⟩
    · intro u hu
      have h := hd5 u (Finset.mem_union_left Q hu)
      change 5 ≤ dS (c i) (P ∪ Q) u at h
      rw [dS_union hPQ] at h
      have h0 : dS (c i) P u = 0 := by
        unfold dS; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact fun w hw => iP u hu w hw
      omega
    · intro v hv
      have h := hd5 v (Finset.mem_union_right P hv)
      change 5 ≤ dS (c i) (P ∪ Q) v at h
      rw [dS_union hPQ] at h
      have h0 : dS (c i) Q v = 0 := by
        unfold dS; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact fun w hw => iQ v hv w hw
      omega
    · have hcross : ((P ×ˢ Q).filter (fun p => (c i).Adj p.1 p.2)).card = ∑ u ∈ P, dS (c i) Q u := by
        rw [Finset.card_filter, Finset.sum_product]
        exact Finset.sum_congr rfl (fun u _ => by rw [dS_eq_sum])
      rwa [← hcross]
  have hle_univ : (P ∪ Q).card ≤ Fintype.card (Fin 25) := Finset.card_le_univ _
  obtain ⟨P', Q', hA', hM'⟩ := grow (G := c i) (fun S hS hI => a12 c hc hno i S hS hI)
    (Fintype.card (Fin 25) - (P ∪ Q).card) P Q (by omega) hA
  have hE200 : 200 ≤ E2 (c i) Finset.univ := by rw [E2_univ]; omega
  rcases le_or_gt P'.card Q'.card with hle' | hgt'
  · exact fc_all c hc hno i P' Q' hA' hM' hle' hE200
  · exact fc_all c hc hno i Q' P' hA'.symm hM'.symm (le_of_lt hgt') hE200
end LB
theorem lemB_stmt : F7.LemBStmt := LB.lemB_stmt
end Erdos556N7
end
theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H2_R1_H2_R1.H3 := Erdos556N7.LB.lemB_stmt
