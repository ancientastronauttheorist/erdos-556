import OMAReductions.R_Erdos556_erdos_556_R1_H2_R1
import Mathlib

-- Reduction Erdos556.erdos_556.R1.H2.R1.H1.R1 of step Erdos556.erdos_556.R1.H2.R1.H1
-- Splits R_3(C_5) <= 17 into four independent sub-512 KiB leaves:
--   H1: L2 (C_5-free on Fin 17 with alpha <= 6 has deg sum <= 90) + S8/RedR (alpha >= 7 yields Class 16' base)
--   H2: Class 16' structural bounds (not_GA5_W3, GA5_GB4_W_sub_WA, Q2_unified)
--   H3: Class 16' structural bounds (not_GA4_W4, not_443)
--   H4: Class 16' impossibility given those structural bounds (branches I, II, III)

namespace OMA.R_Erdos556_erdos_556_R1_H2_R1_H1_R1

open SimpleGraph Finset
open scoped SimpleGraph
open Classical

def H1 : Prop :=
  (∀ (G : SimpleGraph (Fin 17)), ¬ cycleGraph 5 ⊑ G →
    (∀ S : Finset (Fin 17), S.card = 7 → ∃ u ∈ S, ∃ v ∈ S, G.Adj u v) →
    ∑ v : Fin 17, G.degree v ≤ 90) ∧
  (∀ (c : Fin 3 → SimpleGraph (Fin 17)),
    (⊤ : SimpleGraph (Fin 17)).IsEdgeColouring c →
    (∀ q, ¬ cycleGraph 5 ⊑ c q) →
    ∀ (i : Fin 3) (S : Finset (Fin 17)), S.card = 7 →
    (∀ u ∈ S, ∀ v ∈ S, ¬ (c i).Adj u v) →
    ∃ (R Bl G : Fin 3) (A B : Finset (Fin 17)),
      A.card = 3 ∧ B.card = 3 ∧ Disjoint A B ∧
      (∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → (c R).Adj a a') ∧
      (∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → (c R).Adj b b') ∧
      (∀ a ∈ A, ∀ b ∈ B, (c Bl).Adj a b) ∧
      (∀ s ∈ A ∪ B, ∀ s' ∈ A ∪ B, ¬ (c G).Adj s s') ∧
      (∀ x y : Fin 17, x ≠ y → (c R).Adj x y ∨ (c Bl).Adj x y ∨ (c G).Adj x y) ∧
      (∀ x y, ¬ ((c R).Adj x y ∧ (c Bl).Adj x y)) ∧
      (∀ x y, ¬ ((c R).Adj x y ∧ (c G).Adj x y)) ∧
      (∀ x y, ¬ ((c Bl).Adj x y ∧ (c G).Adj x y)) ∧
      (∀ q (T : Finset (Fin 17)), 8 ≤ T.card → (∀ x ∈ T, ∀ y ∈ T, ¬ (c q).Adj x y) → False))

def H2 : Prop :=
  ∀ (c : Fin 3 → SimpleGraph (Fin 17)) (R Bl G : Fin 3) (A B : Finset (Fin 17)),
    (A.card = 3 ∧ B.card = 3 ∧ Disjoint A B ∧
      (∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → (c R).Adj a a') ∧
      (∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → (c R).Adj b b') ∧
      (∀ a ∈ A, ∀ b ∈ B, (c Bl).Adj a b) ∧
      (∀ s ∈ A ∪ B, ∀ s' ∈ A ∪ B, ¬ (c G).Adj s s') ∧
      (∀ q, ¬ cycleGraph 5 ⊑ c q) ∧
      (∀ x y : Fin 17, x ≠ y → (c R).Adj x y ∨ (c Bl).Adj x y ∨ (c G).Adj x y) ∧
      (∀ x y, ¬ ((c R).Adj x y ∧ (c Bl).Adj x y)) ∧
      (∀ x y, ¬ ((c R).Adj x y ∧ (c G).Adj x y)) ∧
      (∀ x y, ¬ ((c Bl).Adj x y ∧ (c G).Adj x y)) ∧
      (∀ q (T : Finset (Fin 17)), 8 ≤ T.card → (∀ x ∈ T, ∀ y ∈ T, ¬ (c q).Adj x y) → False)) →
    let O := (A ∪ B)ᶜ
    let GA2 := O.filter (fun x => 2 ≤ (A.filter ((c G).Adj x)).card)
    let GB2 := O.filter (fun x => 2 ≤ (B.filter ((c G).Adj x)).card)
    let GA' := GA2 \ GB2
    let GB' := GB2 \ GA2
    let W := O \ (GA2 ∪ GB2)
    let UA := O.filter (fun x => (A.filter ((c Bl).Adj x)).Nonempty)
    let UB := O.filter (fun x => (B.filter ((c Bl).Adj x)).Nonempty)
    (5 ≤ GA'.card → W.card ≤ 2) ∧
    (5 ≤ GA'.card → 4 ≤ GB'.card → W ∩ UA = ∅ ∧ W ∩ (O \ (UA ∪ UB)) = ∅ ∧ W.card ≤ 1) ∧
    (∀ z ∈ GA2 ∩ GB2, ∀ v ∈ GB2, v ≠ z → ∀ x1 ∈ GA', ∀ y1 ∈ GA', (c G).Adj x1 y1 → W.card ≤ 2)

def H3 : Prop :=
  ∀ (c : Fin 3 → SimpleGraph (Fin 17)) (R Bl G : Fin 3) (A B : Finset (Fin 17)),
    (A.card = 3 ∧ B.card = 3 ∧ Disjoint A B ∧
      (∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → (c R).Adj a a') ∧
      (∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → (c R).Adj b b') ∧
      (∀ a ∈ A, ∀ b ∈ B, (c Bl).Adj a b) ∧
      (∀ s ∈ A ∪ B, ∀ s' ∈ A ∪ B, ¬ (c G).Adj s s') ∧
      (∀ q, ¬ cycleGraph 5 ⊑ c q) ∧
      (∀ x y : Fin 17, x ≠ y → (c R).Adj x y ∨ (c Bl).Adj x y ∨ (c G).Adj x y) ∧
      (∀ x y, ¬ ((c R).Adj x y ∧ (c Bl).Adj x y)) ∧
      (∀ x y, ¬ ((c R).Adj x y ∧ (c G).Adj x y)) ∧
      (∀ x y, ¬ ((c Bl).Adj x y ∧ (c G).Adj x y)) ∧
      (∀ q (T : Finset (Fin 17)), 8 ≤ T.card → (∀ x ∈ T, ∀ y ∈ T, ¬ (c q).Adj x y) → False)) →
    let O := (A ∪ B)ᶜ
    let GA2 := O.filter (fun x => 2 ≤ (A.filter ((c G).Adj x)).card)
    let GB2 := O.filter (fun x => 2 ≤ (B.filter ((c G).Adj x)).card)
    let GA' := GA2 \ GB2
    let GB' := GB2 \ GA2
    let W := O \ (GA2 ∪ GB2)
    (4 ≤ GA'.card → 4 ≤ W.card → False) ∧
    (GA'.card = 4 → GB'.card = 4 → W.card = 3 → False)

def H4 : Prop :=
  ∀ (c : Fin 3 → SimpleGraph (Fin 17)) (R Bl G : Fin 3) (A B : Finset (Fin 17)),
    (A.card = 3 ∧ B.card = 3 ∧ Disjoint A B ∧
      (∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → (c R).Adj a a') ∧
      (∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → (c R).Adj b b') ∧
      (∀ a ∈ A, ∀ b ∈ B, (c Bl).Adj a b) ∧
      (∀ s ∈ A ∪ B, ∀ s' ∈ A ∪ B, ¬ (c G).Adj s s') ∧
      (∀ q, ¬ cycleGraph 5 ⊑ c q) ∧
      (∀ x y : Fin 17, x ≠ y → (c R).Adj x y ∨ (c Bl).Adj x y ∨ (c G).Adj x y) ∧
      (∀ x y, ¬ ((c R).Adj x y ∧ (c Bl).Adj x y)) ∧
      (∀ x y, ¬ ((c R).Adj x y ∧ (c G).Adj x y)) ∧
      (∀ x y, ¬ ((c Bl).Adj x y ∧ (c G).Adj x y)) ∧
      (∀ q (T : Finset (Fin 17)), 8 ≤ T.card → (∀ x ∈ T, ∀ y ∈ T, ¬ (c q).Adj x y) → False)) →
    let O := (A ∪ B)ᶜ
    let GA2 := O.filter (fun x => 2 ≤ (A.filter ((c G).Adj x)).card)
    let GB2 := O.filter (fun x => 2 ≤ (B.filter ((c G).Adj x)).card)
    let GA' := GA2 \ GB2
    let GB' := GB2 \ GA2
    let W := O \ (GA2 ∪ GB2)
    let UA := O.filter (fun x => (A.filter ((c Bl).Adj x)).Nonempty)
    let UB := O.filter (fun x => (B.filter ((c Bl).Adj x)).Nonempty)
    ((5 ≤ GA'.card → W.card ≤ 2) ∧ (5 ≤ GB'.card → W.card ≤ 2)) →
    ((5 ≤ GA'.card → 4 ≤ GB'.card → W ∩ UA = ∅ ∧ W ∩ (O \ (UA ∪ UB)) = ∅ ∧ W.card ≤ 1) ∧
     (5 ≤ GB'.card → 4 ≤ GA'.card → W ∩ UB = ∅ ∧ W ∩ (O \ (UA ∪ UB)) = ∅ ∧ W.card ≤ 1)) →
    ((∀ z ∈ GA2 ∩ GB2, ∀ v ∈ GB2, v ≠ z → ∀ x1 ∈ GA', ∀ y1 ∈ GA', (c G).Adj x1 y1 → W.card ≤ 2) ∧
     (∀ z ∈ GA2 ∩ GB2, ∀ v ∈ GA2, v ≠ z → ∀ x1 ∈ GB', ∀ y1 ∈ GB', (c G).Adj x1 y1 → W.card ≤ 2)) →
    ((4 ≤ GA'.card → 4 ≤ W.card → False) ∧ (4 ≤ GB'.card → 4 ≤ W.card → False) ∧
     (GA'.card = 4 → GB'.card = 4 → W.card = 3 → False)) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos556_erdos_556_R1_H2_R1.H1 := by
  intro ⟨hL2, hRed⟩ h2 h3 h4 c hc
  by_contra hno
  have hno' : ∀ i : Fin 3, ¬ cycleGraph 5 ⊑ c i := fun i hi => hno ⟨i, hi⟩
  have halpha : ∀ i (S : Finset (Fin 17)), S.card = 7 → ∃ u ∈ S, ∃ v ∈ S, (c i).Adj u v := by
    intro i S hS
    by_contra hind
    push Not at hind
    obtain ⟨R, Bl, G, A, B, cA, cB, dAB, rA, rB, bAB, gS, cov, dRB, dRG, dBG, k8⟩ :=
      hRed c hc hno' i S hS hind
    have hcfg : A.card = 3 ∧ B.card = 3 ∧ Disjoint A B ∧
        (∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → (c R).Adj a a') ∧
        (∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → (c R).Adj b b') ∧
        (∀ a ∈ A, ∀ b ∈ B, (c Bl).Adj a b) ∧
        (∀ s ∈ A ∪ B, ∀ s' ∈ A ∪ B, ¬ (c G).Adj s s') ∧
        (∀ q, ¬ cycleGraph 5 ⊑ c q) ∧
        (∀ x y : Fin 17, x ≠ y → (c R).Adj x y ∨ (c Bl).Adj x y ∨ (c G).Adj x y) ∧
        (∀ x y, ¬ ((c R).Adj x y ∧ (c Bl).Adj x y)) ∧
        (∀ x y, ¬ ((c R).Adj x y ∧ (c G).Adj x y)) ∧
        (∀ x y, ¬ ((c Bl).Adj x y ∧ (c G).Adj x y)) ∧
        (∀ q (T : Finset (Fin 17)), 8 ≤ T.card → (∀ x ∈ T, ∀ y ∈ T, ¬ (c q).Adj x y) → False) :=
      ⟨cA, cB, dAB, rA, rB, bAB, gS, hno', cov, dRB, dRG, dBG, k8⟩
    have hcfg' : B.card = 3 ∧ A.card = 3 ∧ Disjoint B A ∧
        (∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → (c R).Adj b b') ∧
        (∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → (c R).Adj a a') ∧
        (∀ b ∈ B, ∀ a ∈ A, (c Bl).Adj b a) ∧
        (∀ s ∈ B ∪ A, ∀ s' ∈ B ∪ A, ¬ (c G).Adj s s') ∧
        (∀ q, ¬ cycleGraph 5 ⊑ c q) ∧
        (∀ x y : Fin 17, x ≠ y → (c R).Adj x y ∨ (c Bl).Adj x y ∨ (c G).Adj x y) ∧
        (∀ x y, ¬ ((c R).Adj x y ∧ (c Bl).Adj x y)) ∧
        (∀ x y, ¬ ((c R).Adj x y ∧ (c G).Adj x y)) ∧
        (∀ x y, ¬ ((c Bl).Adj x y ∧ (c G).Adj x y)) ∧
        (∀ q (T : Finset (Fin 17)), 8 ≤ T.card → (∀ x ∈ T, ∀ y ∈ T, ¬ (c q).Adj x y) → False) :=
      ⟨cB, cA, dAB.symm, rB, rA, fun b hb a ha => (bAB a ha b hb).symm,
       fun s hs s' hs' => gS s (by rwa [union_comm]) s' (by rwa [union_comm]),
       hno', cov, dRB, dRG, dBG, k8⟩
    have p2A := h2 c R Bl G A B hcfg
    have p2B := h2 c R Bl G B A hcfg'
    have p3A := h3 c R Bl G A B hcfg
    have p3B := h3 c R Bl G B A hcfg'
    have hBA : B ∪ A = A ∪ B := union_comm B A
    simp only [hBA] at p2B p3B
    have hU1 : (A ∪ B)ᶜ.filter (fun x => 2 ≤ (B.filter ((c G).Adj x)).card) ∪
               (A ∪ B)ᶜ.filter (fun x => 2 ≤ (A.filter ((c G).Adj x)).card) =
               (A ∪ B)ᶜ.filter (fun x => 2 ≤ (A.filter ((c G).Adj x)).card) ∪
               (A ∪ B)ᶜ.filter (fun x => 2 ≤ (B.filter ((c G).Adj x)).card) := union_comm _ _
    have hI1 : (A ∪ B)ᶜ.filter (fun x => 2 ≤ (B.filter ((c G).Adj x)).card) ∩
               (A ∪ B)ᶜ.filter (fun x => 2 ≤ (A.filter ((c G).Adj x)).card) =
               (A ∪ B)ᶜ.filter (fun x => 2 ≤ (A.filter ((c G).Adj x)).card) ∩
               (A ∪ B)ᶜ.filter (fun x => 2 ≤ (B.filter ((c G).Adj x)).card) := inter_comm _ _
    have hU2 : (A ∪ B)ᶜ.filter (fun x => (B.filter ((c Bl).Adj x)).Nonempty) ∪
               (A ∪ B)ᶜ.filter (fun x => (A.filter ((c Bl).Adj x)).Nonempty) =
               (A ∪ B)ᶜ.filter (fun x => (A.filter ((c Bl).Adj x)).Nonempty) ∪
               (A ∪ B)ᶜ.filter (fun x => (B.filter ((c Bl).Adj x)).Nonempty) := union_comm _ _
    simp only [hU1, hI1, hU2] at p2B p3B
    exact h4 c R Bl G A B hcfg
      ⟨p2A.1, p2B.1⟩ ⟨p2A.2.1, p2B.2.1⟩ ⟨p2A.2.2, p2B.2.2⟩ ⟨p3A.1, p3B.1, p3A.2⟩
  have hcover : ∀ v : Fin 17, 16 ≤ ∑ i : Fin 3, (c i).degree v := by
    intro v
    have hsub : (Finset.univ.erase v : Finset (Fin 17)) ⊆
        Finset.univ.biUnion (fun i : Fin 3 => (c i).neighborFinset v) := by
      intro u hu
      have hne : v ≠ u := (Finset.ne_of_mem_erase hu).symm
      have hadj : ∃ i : Fin 3, (c i).Adj v u := by
        apply SimpleGraph.iSup_adj.mp
        rw [← hc.1]
        exact (SimpleGraph.top_adj v u).mpr hne
      rcases hadj with ⟨i, hi⟩
      exact Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ i, (SimpleGraph.mem_neighborFinset (c i) v u).mpr hi⟩
    have hcard : 16 ≤ (Finset.univ.biUnion (fun i : Fin 3 => (c i).neighborFinset v)).card := by
      have h16 : (Finset.univ.erase v : Finset (Fin 17)).card = 16 := by simp
      rw [← h16]
      exact Finset.card_le_card hsub
    calc 16 ≤ (Finset.univ.biUnion (fun i : Fin 3 => (c i).neighborFinset v)).card := hcard
      _ ≤ ∑ i : Fin 3, ((c i).neighborFinset v).card := Finset.card_biUnion_le
      _ = ∑ i : Fin 3, (c i).degree v :=
            Finset.sum_congr rfl fun i _ => SimpleGraph.card_neighborFinset_eq_degree _ _
  have htot : 272 ≤ ∑ i : Fin 3, ∑ v : Fin 17, (c i).degree v := by
    rw [Finset.sum_comm]
    calc 272 = ∑ _v : Fin 17, 16 := by decide
      _ ≤ ∑ v : Fin 17, ∑ i : Fin 3, (c i).degree v := Finset.sum_le_sum fun v _ => hcover v
  have hle : ∀ i : Fin 3, ∑ v : Fin 17, (c i).degree v ≤ 90 :=
    fun i => hL2 (c i) (hno' i) (halpha i)
  have h3s : ∑ i : Fin 3, ∑ v : Fin 17, (c i).degree v ≤ ∑ _i : Fin 3, 90 :=
    Finset.sum_le_sum fun i _ => hle i
  have h270 : ∑ _i : Fin 3, 90 = 270 := by decide
  omega

end OMA.R_Erdos556_erdos_556_R1_H2_R1_H1_R1
