import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1

namespace H9R3Certs

open SimpleGraph Finset
open scoped Classical

def CycleBounds : Prop :=
  (∀ (m d : ℕ) (_hm : 5 ≤ m) (_hd : 1 ≤ d),
    let L := m + d
    ∀ G : SimpleGraph (Fin L ⊕ Fin L),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ i : Fin L, G.Adj (Sum.inl i) (Sum.inr i)) →
      (∀ i : Fin L, G.Adj (Sum.inr i) (Sum.inl ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩)) →
      (∀ k : ℕ, m ≤ k → k < L → ¬ (cycleGraph (2 * k) ⊑ G)) →
      2 * (Finset.univ.filter fun p : Fin L × Fin L =>
        G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤
        if d ≤ m - 2 then 4 * L + (m - 2 - d) * L else 4 * L) ∧
  (∀ (m d : ℕ) (_hm : 5 ≤ m) (_hd : 1 ≤ d),
    let L := m + d
    ∀ S : Finset (Fin L),
      (∀ x ∈ S, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 →
        (⟨(x.val + t) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) ∉ S) →
      S.card ≤ 2 * (L / (d + 3)) + min 2 (L % (d + 3))) ∧
  (∀ (m d1 d2 : ℕ) (_hm : 5 ≤ m) (_hd1 : 1 ≤ d1) (_hd12 : d1 ≤ d2),
    let L1 := m + d1
    let L2 := m + d2
    ∀ G : SimpleGraph (Fin (L1 + L2) ⊕ Fin (L1 + L2)),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ i : Fin L1, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩)) →
      (∀ i : Fin L1, G.Adj (Sum.inr ⟨i.val, by omega⟩)
        (Sum.inl ⟨(i.val + 1) % L1, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L1); omega⟩)) →
      (∀ i : Fin L2, G.Adj (Sum.inl ⟨L1 + i.val, by omega⟩) (Sum.inr ⟨L1 + i.val, by omega⟩)) →
      (∀ i : Fin L2, G.Adj (Sum.inr ⟨L1 + i.val, by omega⟩)
        (Sum.inl ⟨L1 + (i.val + 1) % L2, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L2); omega⟩)) →
      (∀ k : ℕ, m ≤ k → k < L1 → ¬ (cycleGraph (2 * k) ⊑ G)) →
      (Finset.univ.filter fun p : Fin (L1 + L2) × Fin (L1 + L2) =>
        ((p.1.val < L1 ∧ L1 ≤ p.2.val) ∨ (L1 ≤ p.1.val ∧ p.2.val < L1)) ∧
          G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤
        L2 * (2 * (L1 / (d1 + 3)) + min 2 (L1 % (d1 + 3))) + 3 * (L1 + L2))

def KneserBounds : Prop :=
  ∀ (L : ℕ) [NeZero L], 10 ≤ L →
    ∀ (S T : Finset (ZMod L)), S.Nonempty → T.Nonempty →
      (∀ x ∈ S, x + 2 ∉ S) → (∀ y ∈ T, y + 2 ∉ T) →
      let D := (S ×ˢ T).image (fun p : ZMod L × ZMod L => p.1 - p.2)
      (L < 3 * S.card → L < 3 * T.card → 3 * L ≤ 5 * D.card) ∧
      (2 * L < 5 * S.card → 2 * L < 5 * T.card → 5 * L ≤ 7 * D.card) ∧
      (3 * L < 7 * S.card → 3 * L < 7 * T.card → 3 * L ≤ 4 * D.card) ∧
      (∀ k : ℕ, 3 ≤ k →
        (∃ a : ZMod L, ∀ t : ℕ, t < k → a + (t : ZMod L) ∉ D) →
        2 * S.card + T.card ≤ L - k + 2 + L / (k - 1))

def phi1 {a b : ℕ} (S : Finset (Fin a ⊕ Fin b)) (u : Fin a ⊕ Fin b → ℕ) : ℕ :=
  (∑ v ∈ S, u v) - ((S.image u).max.getD 0)

def phi2 {a b : ℕ} (S : Finset (Fin a ⊕ Fin b)) (u : Fin a ⊕ Fin b → ℕ) : ℕ :=
  (∑ v ∈ S, u v) - ((S.offDiag.image (fun p => u p.1 + u p.2)).max.getD 0)

noncomputable def bipEdgesIn {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b))
    (S : Finset (Fin a ⊕ Fin b)) : ℕ :=
  (Finset.univ.filter fun p : Fin a × Fin b =>
    Sum.inl p.1 ∈ S ∧ Sum.inr p.2 ∈ S ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)).card

def Top2CoreEngine : Prop :=
  (∀ (D a b u_min : ℕ), 1 ≤ D → 2 * D ≤ u_min → 3 ≤ a + b →
    ∀ G : SimpleGraph (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      ∀ u : Fin a ⊕ Fin b → ℕ, (∀ v, u_min ≤ u v) →
      phi2 (Finset.univ : Finset (Fin a ⊕ Fin b)) u < D * bipEdgesIn G Finset.univ →
      ∃ K : Finset (Fin a ⊕ Fin b), 4 ≤ K.card ∧
        (G.induce (K : Set (Fin a ⊕ Fin b))).Connected ∧
        (∀ x : (K : Set (Fin a ⊕ Fin b)),
          ((G.induce (K : Set (Fin a ⊕ Fin b))).induce {z | z ≠ x}).Connected) ∧
        (∀ x y : (K : Set (Fin a ⊕ Fin b)), x ≠ y →
          ((G.induce (K : Set (Fin a ⊕ Fin b))).induce {z | z ≠ x ∧ z ≠ y}).Connected) ∧
        phi2 K u < D * bipEdgesIn G K ∧
        ∀ v ∈ K, u_min < D * (K.filter (G.Adj v)).card) ∧
  (∀ (D a b u_min : ℕ), 1 ≤ D → 2 * D ≤ u_min →
    ∀ G : SimpleGraph (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      ∀ (u : Fin a ⊕ Fin b → ℕ) (K E : Finset (Fin a ⊕ Fin b)),
        E ⊆ K → 3 ≤ (K \ E).card → (∀ v ∈ K, u_min ≤ u v) →
        (∀ v ∈ K, (E.filter (G.Adj v)).card ≤ 1) →
        phi2 K u < D * bipEdgesIn G K →
        phi2 (K \ E) (fun v => u v - D) < D * bipEdgesIn G (K \ E))

def FiniteEngines : Prop :=
  (∀ (L d : ℕ) [NeZero L], 6 ≤ L → 1 ≤ d →
    ∀ (S T : Finset (ZMod L)), S.Nonempty → T.Nonempty →
      (∀ x ∈ S, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → x + (t : ZMod L) ∉ S) →
      (∀ y ∈ T, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → y + (t : ZMod L) ∉ T) →
      let D := (S ×ˢ T).image (fun p : ZMod L × ZMod L => p.1 - p.2)
      (∀ k : ℕ, 2 * d + 3 ≤ k → k < L →
        (∃ a : ZMod L, ∀ t : ℕ, t < k → a + (t : ZMod L) ∉ D) →
        (d + 3) * (S.card + T.card) ≤ 2 * (L + 2 * d + 3 - k)) ∧
      (∀ k : ℕ, d + 2 ≤ k → k ≤ 2 * d + 2 → k < L →
        (∃ a : ZMod L, ∀ t : ℕ, t < k → a + (t : ZMod L) ∉ D) →
        (k - d) * S.card + (d + 3) * T.card ≤ 2 * L) ∧
      (d = 1 → (3 : ZMod L) ∉ D → (-(3 : ZMod L)) ∉ D → 5 * (S.card + T.card) ≤ 4 * L) ∧
      (d = 2 → (3 : ZMod L) ∉ D → (4 : ZMod L) ∉ D → (-(3 : ZMod L)) ∉ D → (-(4 : ZMod L)) ∉ D →
        3 * (S.card + T.card) ≤ 2 * L)) ∧
  (∀ (m : ℕ) (_hm : 6 ≤ m),
    let L := m + 1
    ∀ G : SimpleGraph (Fin (L + L) ⊕ Fin (L + L)),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ i : Fin L, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩)) →
      (∀ i : Fin L, G.Adj (Sum.inr ⟨i.val, by omega⟩)
        (Sum.inl ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
      (∀ i : Fin L, G.Adj (Sum.inl ⟨L + i.val, by omega⟩) (Sum.inr ⟨L + i.val, by omega⟩)) →
      (∀ i : Fin L, G.Adj (Sum.inr ⟨L + i.val, by omega⟩)
        (Sum.inl ⟨L + (i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
      ¬ (cycleGraph (2 * m) ⊑ G) →
      2 * (Finset.univ.filter fun p : Fin (L + L) × Fin (L + L) =>
        ((p.1.val < L ∧ L ≤ p.2.val) ∨ (L ≤ p.1.val ∧ p.2.val < L)) ∧
          G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤
        if L % 4 = 0 then L * L else if L % 2 = 1 then (L - 1) * (L - 1) else (L - 2) * (L - 2)) ∧
  (∀ (D a b u_min : ℕ), 1 ≤ D → D ≤ u_min → 2 ≤ a + b →
    ∀ G : SimpleGraph (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      ∀ u : Fin a ⊕ Fin b → ℕ, (∀ v, u_min ≤ u v) →
      phi1 (Finset.univ : Finset (Fin a ⊕ Fin b)) u < D * bipEdgesIn G Finset.univ →
      ∃ K : Finset (Fin a ⊕ Fin b), 3 ≤ K.card ∧
        (G.induce (K : Set (Fin a ⊕ Fin b))).Connected ∧
        (∀ x : (K : Set (Fin a ⊕ Fin b)),
          ((G.induce (K : Set (Fin a ⊕ Fin b))).induce {z | z ≠ x}).Connected) ∧
        phi1 K u < D * bipEdgesIn G K ∧
        ∀ v ∈ K, u_min < D * (K.filter (G.Adj v)).card)

def BipGHLM : Prop :=
  ∀ (a b : ℕ), 3 ≤ a + b →
    ∀ G : SimpleGraph (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      ∀ (x y : Fin a ⊕ Fin b), x ≠ y → ¬ G.Adj x y →
        let Gxy : SimpleGraph (Fin a ⊕ Fin b) := G ⊔ SimpleGraph.fromEdgeSet {s(x, y)}
        (Gxy.Connected ∧ ∀ v : Fin a ⊕ Fin b, (Gxy.induce {w | w ≠ v}).Connected) →
        ∀ k : ℕ, 1 ≤ k →
          (∀ v : Fin a ⊕ Fin b, v ≠ x → v ≠ y →
            k + 1 ≤ (Finset.univ.filter fun w : Fin a ⊕ Fin b => G.Adj v w).card) →
          ∃ ℓ : ℕ, 2 ≤ ℓ ∧ ∀ j : ℕ, j < k →
            ∃ P : G.Walk x y, P.IsPath ∧ P.length = ℓ + 2 * j

def JacksonVZ : Prop :=
  (∀ (m a b : ℕ), 5 ≤ m →
    ∀ G : SimpleGraph (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ G)) →
      (Finset.univ.filter fun p : Fin a × Fin b =>
        G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤
        if min a b ≤ m - 1 then a * b
        else if min a b ≤ 2 * m - 2 then (m - 1) * max a b + min a b - (m - 1)
        else (m - 1) * (a + b - (2 * m - 3))) ∧
  (∀ (m a b : ℕ), 5 ≤ m → m ≤ a → m ≤ b →
    ∀ G : SimpleGraph (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (G.Connected ∧ ∀ v : Fin a ⊕ Fin b, (G.induce {w | w ≠ v}).Connected) →
      (∀ x : Fin a, (m + 3) / 2 ≤
        (Finset.univ.filter fun y : Fin b => G.Adj (Sum.inl x) (Sum.inr y)).card) →
      (∀ y : Fin b, (m + 3) / 2 ≤
        (Finset.univ.filter fun x : Fin a => G.Adj (Sum.inl x) (Sum.inr y)).card) →
      ∃ k : ℕ, m ≤ k ∧ cycleGraph (2 * k) ⊑ G)

/- ### Auxiliary Computable Functions for `H1` and `H2` -/

/-- Exact cyclic `{2..d+1}`-free bound `dCSharp m d` on `ZMod (m + d)`. -/
def dCSharp (m d : ℕ) : ℕ :=
  let L := m + d
  if d = 1 then
    if L % 4 = 0 then L / 2
    else if L % 2 = 1 then (L - 1) / 2
    else (L - 2) / 2
  else if m - 3 ≤ d then 2
  else (2 * L) / (d + 3)

/-- Exact sharp single-cycle edge bound `eCSharp m d`. -/
def eCSharp (m d : ℕ) : ℕ :=
  let L := m + d
  if m - 2 ≤ d then 2 * L
  else 2 * L + (m - 2 - d) * (L / ((d + 3) / 2))

/-- Interval `{2..d+1}`-free independence number on `[0, u)`. -/
def alphaIv (u d : ℕ) : ℕ :=
  2 * (u / (d + 3)) + min 2 (u % (d + 3))

/-- Forbidden difference predicate on `Z_{L2} x Z_{L1}` for Delsarte Cayley graph. -/
def isForbDelsarte (m d1 d2 dx dy : ℕ) : Bool :=
  let L1 := m + d1
  let L2 := m + d2
  let bad : ℕ → Bool := fun h => decide (m ≤ h ∧ h < m + d1)
  if dx = 0 ∧ dy = 0 then false
  else if dx = 0 then bad (1 + dy) || bad (1 + L1 - dy)
  else if dy = 0 then bad (1 + dx) || bad (1 + L2 - dx)
  else
    bad (1 + dx + dy) || bad (1 + dx + L1 - dy) ||
    bad (1 + L2 - dx + dy) || bad (1 + L2 - dx + L1 - dy)

/-- Analytic `1-chord+v` lower bound on killed chords for `d = 1` (`L = m + 1`, weight `W0`). -/
def minFcapD1 (L W0 : ℕ) : ℕ :=
  if 4 * W0 ≤ L then 0
  else
    let hi1 := min (W0 / 2) (L / 4)
    let vals : List ℕ :=
      (List.range (hi1 + 1)).flatMap fun n1 =>
        let n3_min := 4 * W0 - L - 3 * n1
        let n3_max := W0 - n1
        if n3_max < n3_min then []
        else
          (List.range (n3_max - n3_min + 1)).map fun k =>
            let n3 := n3_min + k
            (4 * n1 * n1 + W0 * n3) - (2 * n1 * min n1 n3 + 4 * n1 + 2 * n3)
    match vals with
    | [] => 0
    | v :: vs => vs.foldl min v

/-- Analytic `1-chord+v` lower bound on killed chords for `d = 2` (`L = m + 2`, weight `W0`). -/
def minFcapD2 (L W0 : ℕ) : ℕ :=
  if 4 * W0 ≤ L then 0
  else
    let c1 := (4 * W0 - L + 2) / 3
    6 * c1 * c1 - 8 * c1

/-- Exact cyclic `{1}`-free (no adjacent) independence number of a boolean mask on `Fin L`. -/
def alphaCycRuns (L : ℕ) (surv : ℕ → Bool) : ℕ :=
  if (List.range L).all surv then L / 2
  else
    match (List.range L).find? (fun i => !(surv i)) with
    | none => L / 2
    | some r0 =>
      let res := (List.range L).foldl (fun (st : ℕ × ℕ) idx =>
        if surv ((r0 + idx) % L) then (st.1 + 1, st.2)
        else (0, st.2 + (st.1 + 1) / 2)) (0, 0)
      res.2 + (res.1 + 1) / 2

/-- Exact `H3-1` equal-length bound for `d >= 2`. -/
def eC1C2EqualGen (m d : ℕ) : ℕ :=
  let L := m + d
  let smax := dCSharp m d
  let best :=
    ((List.range (smax + 1)).flatMap fun ns =>
      let zs := ((d + 1) * ns + 1) / 2
      let rem_s := L - (ns + zs)
      let a1 := min ns (L / 4)
      let b1 := ns - a1
      (List.range (smax + 1)).map fun nt =>
        let zt := ((d + 1) * nt + 1) / 2
        let rem_t := L - (nt + zt)
        let a2 := min nt (L / 4)
        let b2 := nt - a2
        let main := if L % 2 = 1 then ns * nt else 2 * (a1 * a2 + b1 * b2)
        main + d * (rem_s + rem_t)).foldl max 0
  2 * best

/-- Exact `H4-1C'` Case A bound for `d = 1`, odd `L = 2 * M + 1`. -/
def h41cPrimeCaseA (L : ℕ) : ℕ :=
  let M := (L - 1) / 2
  ((List.range (M + 1)).flatMap fun ns =>
    let zs := if ns ≥ 1 then ns + 1 else 0
    let rem_s := L - (ns + zs)
    (List.range (M + 1)).map fun nt =>
      if ns = M ∧ nt = M then 0
      else
        let zt := if nt ≥ 1 then nt + 1 else 0
        let rem_t := L - (nt + zt)
        ns * nt + rem_s + rem_t).foldl max 0

/-- Theorem H3-4 Divisor-Kneser coset cap `maxDfreeQR L d q r`. -/
def maxDfreeQR (L d q r : ℕ) : ℕ :=
  let h := L / q
  let cap_all := dCSharp (L - d) d
  if r = q then cap_all
  else
    let base0 :=
      if q = 2 then L / 4
      else if q % 2 = 1 then min r ((q - 1) / 2) * h
      else
        let v0 := min r (2 * (q / 4)) * h
        if q / 2 ≤ r then max v0 (L / 4 + min (r - q / 2) (q / 4) * h)
        else v0
    let base1 := if 2 ≤ q ∧ q ≤ d + 1 ∧ 2 ≤ h then min base0 (r * (h / 2)) else base0
    min cap_all base1

/-- Minimal number of `q`-cosets needed to hold a `{2..d+1}`-free set of size `w`. -/
def minRForQ (L d q w : ℕ) : ℕ :=
  if w = 0 then 0
  else
    match (List.range q).find? (fun k => decide (w ≤ maxDfreeQR L d q (k + 1))) with
    | some k => k + 1
    | none => q

/-- Maximum elements of a `d+3`-window hit by `c` cosets of `q Z_L`. -/
def missBound (q c d : ℕ) : ℕ :=
  let span := d + 3
  c * (span / q) + min c (span % q)

/-- Theorem H3-4 exact window intersection lower bound `kappaWin m d wa wb`. -/
def kappaWin (m d wa wb : ℕ) : ℕ :=
  if wa = 0 ∨ wb = 0 then 0
  else
    let L := m + d
    let divs := (List.range L).filterMap fun k =>
      let q := k + 1
      if L % q = 0 then some q else none
    divs.foldl (fun best q =>
      let h := L / q
      let ra := minRForQ L d q wa
      let rb := minRForQ L d q wb
      let c_min := min q (max ((wa + h - 1) / h) (max ((wb + h - 1) / h) (ra + rb - 1)))
      min best (c_min * h - missBound q c_min d)) (m - 3)

/-- Exact integer upper bound on `m_i + m_j` for `m_1 >= ... >= m_a >= 0`, `m_r <= cap`, `sum m <= S_tot`. -/
def maxPairSumFloor (i j cap S_tot : ℕ) : ℕ :=
  if i = j then
    if i = 0 then 2 * cap else 2 * min cap (S_tot / i)
  else
    let lo := min i j
    let hi := max i j
    let v1 := min (2 * cap) ((2 * S_tot) / hi)
    let x2 := min cap (S_tot / lo)
    let y2 := min x2 ((S_tot - lo * x2) / (hi - lo))
    max v1 (x2 + y2)

/-- Candidate zipper orderings of `rem_idxs` between endpoints `i1` and `i2` (1-indexed). -/
def bestPathMaxPairFloor (i1 i2 : ℕ) (rem : List ℕ) (cap S_tot : ℕ) : ℕ :=
  let hi_e := max i1 i2
  let lo_e := min i1 i2
  let zipA : List ℕ → Bool → List ℕ := fun l startLeft =>
    ((List.range l.length).foldl (fun (st : List ℕ × List ℕ × Bool) _ =>
      match st.1 with
      | [] => st
      | x :: xs =>
        if st.2.2 then (xs, x :: st.2.1, false)
        else
          match (x :: xs).reverse with
          | [] => st
          | y :: ys => (ys.reverse, y :: st.2.1, true)) (l, [], startLeft)).2.1.reverse
  let seqA := hi_e :: (zipA rem true ++ [lo_e])
  let seqB := hi_e :: (zipA rem false ++ [lo_e])
  let evalSeq : List ℕ → ℕ := fun s =>
    (s.zip s.tail).foldl (fun acc p => max acc (maxPairSumFloor p.1 p.2 cap S_tot)) 0
  min (evalSeq seqA) (evalSeq seqB)

/-- Exact-integer Dropped-Zipper-Hall verifier (`zhCheckOk a t y0 S_tot r_drop`). -/
def zhCheckOk (a t y0 S_tot r_drop : ℕ) : Bool :=
  let ap := a - r_drop
  if ¬ (2 ≤ t ∧ t ≤ a ∧ 2 * t > a ∧ r_drop + 2 ≤ t ∧ ap + 1 ≤ y0) then false
  else if a = t then true
  else
    let q := a - t
    let cap := y0 - t
    let Aprime := (List.range ap).map (fun j => r_drop + 1 + j)
    let i1s := (List.range (a - t + 1)).map (fun j => t + j)
    let i2s := (List.range (a - (t - 1) + 1)).map (fun j => (t - 1) + j)
    i1s.all fun i1 =>
      i2s.all fun i2 =>
        if i1 = i2 then true
        else
          let avail := Aprime.filter (fun x => decide (x ≠ i1 ∧ x ≠ i2))
          (List.range (ap - 1)).all fun k =>
            let rem := avail.drop (avail.length - k)
            let w := bestPathMaxPairFloor i1 i2 rem cap S_tot
            decide (w + 2 + min (2 * q) (k + 1) ≤ y0)

/- ### Engine Specifications `H1` and `H2` -/

def CrossAndChordEngines : Prop :=
  -- (1) Sharp cyclic `{2..d+1}`-free bound `dCSharp`
  (∀ (m d : ℕ) [NeZero (m + d)], 5 ≤ m → 1 ≤ d →
    ∀ S : Finset (ZMod (m + d)),
      (∀ x ∈ S, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → x + (t : ZMod (m + d)) ∉ S) →
      S.card ≤ dCSharp m d) ∧
  -- (2) Sharp single-cycle edge bound `eCSharp`
  (∀ (m d : ℕ) (_hm : 5 ≤ m) (_hd : 1 ≤ d),
    let L := m + d
    ∀ G : SimpleGraph (Fin L ⊕ Fin L),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ i : Fin L, G.Adj (Sum.inl i) (Sum.inr i)) →
      (∀ i : Fin L, G.Adj (Sum.inr i) (Sum.inl ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩)) →
      (∀ k : ℕ, m ≤ k → k < L → ¬ (cycleGraph (2 * k) ⊑ G)) →
      (Finset.univ.filter fun p : Fin L × Fin L => G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤
        eCSharp m d) ∧
  -- (3) Exact `1-chord+v` diagonal chord-kill for `d = 1` + analytic `minFcapD1` / `minFcapD2`
  (∀ (m : ℕ) (_hm : 5 ≤ m),
    let L := m + 1
    ∀ G : SimpleGraph (Fin (L + 1) ⊕ Fin L),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ i : Fin L, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr i)) →
      (∀ i : Fin L, G.Adj (Sum.inr i) (Sum.inl ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
      ¬ (cycleGraph (2 * m) ⊑ G) →
      let S : Finset (Fin L) := Finset.univ.filter fun j : Fin L => G.Adj (Sum.inl ⟨L, by omega⟩) (Sum.inr j)
      let eC := (Finset.univ.filter fun p : Fin L × Fin L => G.Adj (Sum.inl ⟨p.1.val, by omega⟩) (Sum.inr p.2)).card
      eC ≤ 2 * L + ∑ t ∈ Finset.Icc 3 (L - 2),
        alphaCycRuns L (fun p =>
          let q := (p + L - t) % L
          let inS : ℕ → Bool := fun x => decide (⟨x % L, Nat.mod_lt _ (by omega)⟩ ∈ S)
          !( (inS (p + 1) && inS (q + 1)) ||
             (inS (p + L - 1) && inS (q + L - 2)) ||
             (inS p && inS (q + 2)) ||
             (inS (p + L - 2) && inS (q + L - 1)) )) ∧
      eC ≤ 2 * L + ((m - 3) * L - minFcapD1 L S.card) / 2) ∧
  (∀ (m : ℕ) (_hm : 5 ≤ m),
    let L := m + 2
    ∀ G : SimpleGraph (Fin (L + 1) ⊕ Fin L),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ i : Fin L, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr i)) →
      (∀ i : Fin L, G.Adj (Sum.inr i) (Sum.inl ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
      ¬ (cycleGraph (2 * m) ⊑ G) → ¬ (cycleGraph (2 * (m + 1)) ⊑ G) →
      let S : Finset (Fin L) := Finset.univ.filter fun j : Fin L => G.Adj (Sum.inl ⟨L, by omega⟩) (Sum.inr j)
      let eC := (Finset.univ.filter fun p : Fin L × Fin L => G.Adj (Sum.inl ⟨p.1.val, by omega⟩) (Sum.inr p.2)).card
      eC ≤ 2 * L + ((m - 4) * L - minFcapD2 L S.card) / 2) ∧
  -- (4) Theorem H3-2 Doubleton Cylinder 2-Row Cross-Cycle Bound (`1 <= d1 < d2`)
  (∀ (m d1 d2 : ℕ) (_hm : 5 ≤ m) (_hd1 : 1 ≤ d1) (_hd12 : d1 < d2),
    let L1 := m + d1
    let L2 := m + d2
    let H := L1 - d1 - 1
    4 < H →
    ∀ G : SimpleGraph (Fin (L1 + L2) ⊕ Fin (L1 + L2)),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ i : Fin L1, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩)) →
      (∀ i : Fin L1, G.Adj (Sum.inr ⟨i.val, by omega⟩)
        (Sum.inl ⟨(i.val + 1) % L1, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L1); omega⟩)) →
      (∀ i : Fin L2, G.Adj (Sum.inl ⟨L1 + i.val, by omega⟩) (Sum.inr ⟨L1 + i.val, by omega⟩)) →
      (∀ i : Fin L2, G.Adj (Sum.inr ⟨L1 + i.val, by omega⟩)
        (Sum.inl ⟨L1 + (i.val + 1) % L2, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L2); omega⟩)) →
      (∀ k : ℕ, m ≤ k → k < L1 → ¬ (cycleGraph (2 * k) ⊑ G)) →
      let z0 := if L1 % 2 = 0 then 2 else 1
      let e12 := (Finset.univ.filter fun p : Fin (L1 + L2) × Fin (L1 + L2) =>
        ((p.1.val < L1 ∧ L1 ≤ p.2.val) ∨ (L1 ≤ p.1.val ∧ p.2.val < L1)) ∧
          G.Adj (Sum.inl p.1) (Sum.inr p.2)).card
      e12 ≤ 2 * ((L2 * ((H * dCSharp m d1 + 2 * L1 - 3 * z0) / 2)) / H) ∧
      (d1 = 1 → d2 = 2 → 3 ≤ H - 1 →
        e12 ≤ 2 * ((L2 * ((H * ((2 * L1) / 5) + 5 * L1 - 6 * z0) / 2)) / H)) ∧
      (d1 = 1 → d2 = 3 → 4 ≤ H - 1 →
        let ac24 := if L1 % 2 = 0 then 2 * (L1 / 6) else L1 / 3
        e12 ≤ 2 * ((L2 * ((H * ac24 + 6 * L1 - 7 * z0) / 2)) / H))) ∧
  -- (5) Theorem H3-1 General `d1 = d2 >= 2` + Theorem H4-1C' Rotated-Grid Odd-`L` (`d1 = d2 = 1`)
  (∀ (m d : ℕ) (_hm : 5 ≤ m) (_hd : 2 ≤ d),
    let L := m + d
    ∀ G : SimpleGraph (Fin (L + L) ⊕ Fin (L + L)),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ i : Fin L, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩)) →
      (∀ i : Fin L, G.Adj (Sum.inr ⟨i.val, by omega⟩)
        (Sum.inl ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
      (∀ i : Fin L, G.Adj (Sum.inl ⟨L + i.val, by omega⟩) (Sum.inr ⟨L + i.val, by omega⟩)) →
      (∀ i : Fin L, G.Adj (Sum.inr ⟨L + i.val, by omega⟩)
        (Sum.inl ⟨L + (i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
      (∀ k : ℕ, m ≤ k → k < L → ¬ (cycleGraph (2 * k) ⊑ G)) →
      (Finset.univ.filter fun p : Fin (L + L) × Fin (L + L) =>
        ((p.1.val < L ∧ L ≤ p.2.val) ∨ (L ≤ p.1.val ∧ p.2.val < L)) ∧
          G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤ eC1C2EqualGen m d) ∧
  (∀ (m W1 W2 : ℕ) (_hm : 6 ≤ m) (_hodd : (m + 1) % 2 = 1),
    let L := m + 1
    let M := (L - 1) / 2
    ∀ G : SimpleGraph (Fin (L + L) ⊕ Fin (L + L)),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ i : Fin L, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩)) →
      (∀ i : Fin L, G.Adj (Sum.inr ⟨i.val, by omega⟩)
        (Sum.inl ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
      (∀ i : Fin L, G.Adj (Sum.inl ⟨L + i.val, by omega⟩) (Sum.inr ⟨L + i.val, by omega⟩)) →
      (∀ i : Fin L, G.Adj (Sum.inr ⟨L + i.val, by omega⟩)
        (Sum.inl ⟨L + (i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
      ¬ (cycleGraph (2 * m) ⊑ G) →
      (∀ x : Fin L, (Finset.univ.filter fun y : Fin L =>
        G.Adj (Sum.inl ⟨L + x.val, by omega⟩) (Sum.inr ⟨y.val, by omega⟩)).card ≤ W1) →
      (∀ y : Fin L, (Finset.univ.filter fun x : Fin L =>
        G.Adj (Sum.inl ⟨L + x.val, by omega⟩) (Sum.inr ⟨y.val, by omega⟩)).card ≤ W2) →
      (∀ x : Fin L, (Finset.univ.filter fun y : Fin L =>
        G.Adj (Sum.inl ⟨x.val, by omega⟩) (Sum.inr ⟨L + y.val, by omega⟩)).card ≤ W2) →
      (∀ y : Fin L, (Finset.univ.filter fun x : Fin L =>
        G.Adj (Sum.inl ⟨x.val, by omega⟩) (Sum.inr ⟨L + y.val, by omega⟩)).card ≤ W1) →
      (Finset.univ.filter fun p : Fin (L + L) × Fin (L + L) =>
        ((p.1.val < L ∧ L ≤ p.2.val) ∨ (L ≤ p.1.val ∧ p.2.val < L)) ∧
          G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤
        2 * max (h41cPrimeCaseA L) (M * M - (M - min W1 W2) * (M - min W1 W2))) ∧
  -- (6) Universal Pure-`Int` 1D-Bracketed Tensor PSD Delsarte Bound
  (∀ (m d1 d2 : ℕ) (_hm : 5 ≤ m) (_hd1 : 1 ≤ d1) (_hd12 : d1 ≤ d2),
    let L1 := m + d1
    let L2 := m + d2
    ∀ G : SimpleGraph (Fin (L1 + L2) ⊕ Fin (L1 + L2)),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ i : Fin L1, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩)) →
      (∀ i : Fin L1, G.Adj (Sum.inr ⟨i.val, by omega⟩)
        (Sum.inl ⟨(i.val + 1) % L1, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L1); omega⟩)) →
      (∀ i : Fin L2, G.Adj (Sum.inl ⟨L1 + i.val, by omega⟩) (Sum.inr ⟨L1 + i.val, by omega⟩)) →
      (∀ i : Fin L2, G.Adj (Sum.inr ⟨L1 + i.val, by omega⟩)
        (Sum.inl ⟨L1 + (i.val + 1) % L2, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L2); omega⟩)) →
      (∀ k : ℕ, m ≤ k → k < L1 → ¬ (cycleGraph (2 * k) ⊑ G)) →
      ∀ (terms : List ((Fin L2 → ℤ) × (Fin L2 → ℤ) × (Fin L1 → ℤ) × (Fin L1 → ℤ) × ℕ))
        (D_hi M1 : ℤ), 0 < M1 →
        (∀ (x : Fin L2) (y : Fin L1),
          (terms.map fun t => (t.2.2.2.2 : ℤ) *
            (t.1 x * t.1 x + t.2.1 x * t.2.1 x) *
            (t.2.2.1 y * t.2.2.1 y + t.2.2.2.1 y * t.2.2.2.1 y)).sum ≤ D_hi) →
        (∀ (x x' : Fin L2) (y y' : Fin L1),
          (x ≠ x' ∨ y ≠ y') →
          isForbDelsarte m d1 d2 ((x.val + L2 - x'.val) % L2) ((y.val + L1 - y'.val) % L1) = false →
          (terms.map fun t => (t.2.2.2.2 : ℤ) *
            (t.1 x * t.1 x' + t.2.1 x * t.2.1 x') *
            (t.2.2.1 y * t.2.2.1 y' + t.2.2.2.1 y * t.2.2.2.1 y')).sum ≤ -M1) →
        (Finset.univ.filter fun p : Fin (L1 + L2) × Fin (L1 + L2) =>
          ((p.1.val < L1 ∧ L1 ≤ p.2.val) ∨ (L1 ≤ p.1.val ∧ p.2.val < L1)) ∧
            G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤
          2 * (1 + (D_hi / M1).toNat))

def TradeoffAndZipperEngines : Prop :=
  -- (1) Cyclic Gap-Partition Sumset Theorem (powering exact Gap-DP tradeoffs on `ZMod L`)
  (∀ (L d k : ℕ) [NeZero L], 6 ≤ L → 1 ≤ d → 1 ≤ k → k < L →
    ∀ (S T : Finset (ZMod L)), S.Nonempty →
      (∀ x ∈ S, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → x + (t : ZMod L) ∉ S) →
      (∀ y ∈ T, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → y + (t : ZMod L) ∉ T) →
      (∃ a : ZMod L, ∀ t : ℕ, t < k → a + (t : ZMod L) ∉ (S ×ˢ T).image (fun p => p.1 - p.2)) →
      ∃ gaps : List ℕ,
        gaps.length = S.card ∧
        gaps.sum = L ∧
        (∀ g ∈ gaps, g = 1 ∨ d + 2 ≤ g) ∧
        (∀ i : Fin gaps.length,
          gaps[i.val] = 1 → gaps[(i.val + 1) % gaps.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)) ≠ 1) ∧
        T.card ≤ (gaps.map fun g => alphaIv (g - k) d).sum) ∧
  -- (2) Theorem H3-4 Divisor-Kneser Window Cap (`kappaWin m d wa wb`)
  (∀ (m d : ℕ) [NeZero (m + d)], 5 ≤ m → 1 ≤ d →
    let L := m + d
    ∀ (S T : Finset (ZMod L)), S.Nonempty → T.Nonempty →
      (∀ x ∈ S, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → x + (t : ZMod L) ∉ S) →
      (∀ y ∈ T, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → y + (t : ZMod L) ∉ T) →
      let D := (S ×ˢ T).image (fun p : ZMod L × ZMod L => p.1 - p.2)
      kappaWin m d S.card T.card ≤
        ((Finset.Icc 1 (m - 3)).filter (fun r => (r : ZMod L) ∈ D)).card) ∧
  -- (3) Unified Zipper-Hall & Dropped-Zipper-Hall Common-Neighbor Path Engine
  (∀ (a y0 t S_tot r_drop : ℕ),
    zhCheckOk a t y0 S_tot r_drop = true →
    ∀ G : SimpleGraph (Fin a ⊕ Fin y0),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ x : Fin a, t ≤ (Finset.univ.filter fun y : Fin y0 => G.Adj (Sum.inl x) (Sum.inr y)).card) →
      (∀ y : Fin y0, t ≤ (Finset.univ.filter fun x : Fin a => G.Adj (Sum.inl x) (Sum.inr y)).card) →
      a * y0 ≤ (Finset.univ.filter fun p : Fin a × Fin y0 => G.Adj (Sum.inl p.1) (Sum.inr p.2)).card + S_tot →
      ∀ (y1 y2 : Fin y0), y1 ≠ y2 →
        ∀ k : ℕ, 1 ≤ k → k ≤ a - r_drop →
          ∃ P : G.Walk (Sum.inr y1) (Sum.inr y2), P.IsPath ∧ P.length = 2 * k)

/- ### Auxiliary Computable Functions for `H3.R1.H3.R1` -/

def chordBound (m d W0 : ℕ) : ℕ :=
  let L := m + d
  if d = 1 then min (eCSharp m d) (2 * L + ((m - 3) * L - minFcapD1 L W0) / 2)
  else if d = 2 then min (eCSharp m d) (2 * L + ((m - 4) * L - minFcapD2 L W0) / 2)
  else eCSharp m d

def eC1C2EqualW (m d W1 W2 : ℕ) : ℕ :=
  let L := m + d
  if d = 1 then
    let base :=
      if L % 4 = 0 then (L * L) / 2
      else if L % 2 = 1 then ((L - 1) * (L - 1)) / 2
      else ((L - 2) * (L - 2)) / 2
    if L % 2 = 1 then
      let M := (L - 1) / 2
      let wmin := min W1 W2
      min base (2 * max (h41cPrimeCaseA L) (M * M - (M - wmin) * (M - wmin)))
    else base
  else eC1C2EqualGen m d

def eC1C2Base (m d1 d2 : ℕ) : ℕ :=
  let L1 := m + d1
  let L2 := m + d2
  let b0 := min (2 * L2 * dCSharp m d1)
    (L2 * (2 * (L1 / (d1 + 3)) + min 2 (L1 % (d1 + 3))) + 3 * (L1 + L2))
  if d1 = d2 then
    if d1 = 1 then
      let eq1 :=
        if L1 % 4 = 0 then (L1 * L1) / 2
        else if L1 % 2 = 1 then ((L1 - 1) * (L1 - 1)) / 2
        else ((L1 - 2) * (L1 - 2)) / 2
      min b0 eq1
    else min b0 (eC1C2EqualGen m d1)
  else
    let H := m - 1
    let z0 := if L1 % 2 = 0 then 2 else 1
    if 4 < H then
      let b1 := min b0 (2 * ((L2 * ((H * dCSharp m d1 + 2 * L1 - 3 * z0) / 2)) / H))
      let b2 :=
        if d1 = 1 ∧ d2 = 2 ∧ 3 ≤ H - 1 then
          min b1 (2 * ((L2 * ((H * ((2 * L1) / 5) + 5 * L1 - 6 * z0) / 2)) / H))
        else b1
      if d1 = 1 ∧ d2 = 3 ∧ 4 ≤ H - 1 then
        let ac24 := if L1 % 2 = 0 then 2 * (L1 / 6) else L1 / 3
        min b2 (2 * ((L2 * ((H * ac24 + 6 * L1 - 7 * z0) / 2)) / H))
      else b2
    else b0

def e12EdgeBound (e12B : ℕ → ℕ → ℕ → ℕ) (m d1 d2 W1 W2 : ℕ) : ℕ :=
  let L1 := m + d1
  let L2 := m + d2
  let b0 := min (e12B m d1 d2) (2 * L2 * W1)
  if d1 = d2 then min b0 (min (2 * L1 * W2) (eC1C2EqualW m d1 W1 W2)) else b0

def eC21_35 (m d W0 : ℕ) : ℕ :=
  if m = 21 ∧ d = 1 ∧ W0 = 10 then 180
  else if m = 23 ∧ d = 1 ∧ W0 = 8 then 252
  else if m = 23 ∧ d = 1 ∧ W0 = 9 then 248
  else if m = 23 ∧ d = 1 ∧ W0 = 10 then 236
  else if m = 23 ∧ d = 1 ∧ W0 = 11 then 193
  else if m = 23 ∧ d = 1 ∧ W0 = 12 then 168
  else chordBound m d W0

def e12_21_35 (m d1 d2 : ℕ) : ℕ :=
  if m = 22 ∧ d1 = 1 ∧ d2 = 2 then 236
  else if m = 23 ∧ d1 = 1 ∧ d2 = 2 then 260
  else if m = 24 ∧ d1 = 1 ∧ d2 = 2 then 288
  else if m = 27 ∧ d1 = 1 ∧ d2 = 2 then 348
  else eC1C2Base m d1 d2

def gapBound (L d k s1 : ℕ) : ℕ :=
  let n2 := (s1 + 1) / 2
  if L < (s1 - n2) + n2 * (d + 2) then 0 else
  let b1 := alphaIv (L - (s1 - n2) - (n2 - 1) * (d + 2) - k) d
  if k ≤ 2 * d + 2 ∧ 2 ≤ s1 then
    if d + 2 ≤ k then max b1 ((2 * (L - s1) - 2 * n2 * (k - d - 2)) / (d + 3))
    else max b1 ((2 * (L - s1) + 2 * (min s1 ((L - s1) / (d + 1))) * (d + 2 - k)) / (d + 3))
  else b1

def tradeT (m d k s : ℕ) : ℕ :=
  let L := m + d
  if s = 0 then dCSharp m d
  else if dCSharp m d < s ∨ L ≤ k then 0
  else
    let b0 := min (dCSharp m d) (gapBound L d k s)
    let b1 := if 2 * d + 3 ≤ k ∧ k < L then min b0 ((2 * (L + 2 * d + 3 - k)) / (d + 3) - s) else b0
    let b2 := if d + 2 ≤ k ∧ k ≤ 2 * d + 2 ∧ k < L then min b1 ((2 * L - (k - d) * s) / (d + 3)) else b1
    if d = 1 ∧ 3 ≤ k ∧ k < L ∧ 10 ≤ L then min b2 (L - k + 2 + L / (k - 1) - 2 * s) else b2

def zhWin (m d a : ℕ) : ℕ :=
  let L := m + d
  if m ≤ 2 * a + d + 3 ∧ a ≤ m - 1 then
    let lo := min (d + 2) (m - 1 - a)
    let hi := max (m - 2) (d + 1 + a)
    min L (hi - lo + 1)
  else min L a

def maxCFreeEG (a b m : ℕ) : ℕ :=
  let lo := min a b
  let hi := max a b
  if lo ≤ m - 1 then a * b
  else if lo ≤ 2 * m - 2 then (m - 1) * hi + lo - (m - 1)
  else (m - 1) * (a + b - (2 * m - 3))

def symStep (dmax : ℕ) (f : List ℕ) : List ℕ :=
  (List.range (dmax + 1)).map fun s1 =>
    if s1 = 0 then dmax
    else
      let hi := f.getD s1 0
      ((List.range hi).map (fun j => j + 1)).foldl
        (fun acc s2 => if s1 ≤ f.getD s2 0 then s2 else acc) 0

def getF (m d k : ℕ) (y0_del : Bool) : List ℕ :=
  let L := m + d
  let dmax := dCSharp m d
  let f0 : List ℕ :=
    (List.range (dmax + 1)).map fun s1 =>
      if s1 = 0 then dmax
      else
        let v0 := if k < 3 then dmax else tradeT m d k s1
        if y0_del then
          if d = 1 then min v0 ((4 * L) / 5 - s1)
          else if d = 2 then min v0 ((2 * L) / 3 - s1)
          else v0
        else v0
  symStep dmax (symStep dmax f0)

def getZhF (m d a : ℕ) : List ℕ :=
  getF m d (zhWin m d a) false

def m0OfF (f : List ℕ) (W : ℕ) : ℕ :=
  let Whi := min W (f.length - 1)
  ((List.range (Whi + 1)).find? (fun M0 =>
    (List.range (Whi - M0)).all (fun j => decide (f.getD (M0 + 1 + j) 0 ≤ M0)))).elim Whi id

def excOfF (f : List ℕ) (W deg_pen : ℕ) : ℕ × ℕ :=
  let M0 := m0OfF f W
  let Whi := min W (f.length - 1)
  let best :=
    (List.range (Whi - M0)).foldl (fun acc j =>
      let w := M0 + 1 + j
      let fw := f.getD w 0
      let val := (w - M0) - deg_pen * (M0 - fw)
      max acc val) 0
  (M0, best)

def coupledSideExcessR2 (M_cur M_new W1 W2 m1 m2 : ℕ) (f1 f2 : List ℕ) : ℕ :=
  if M_cur ≤ M_new then 0
  else
    let hi1 := min W1 (f1.length - 1)
    let hi2 := min W2 (f2.length - 1)
    (List.range (hi1 - m1)).foldl (fun acc1 j1 =>
      let s1 := m1 + 1 + j1
      let v21 := f1.getD s1 0
      (List.range (hi2 - m2)).foldl (fun acc2 j2 =>
        let s2 := m2 + 1 + j2
        let v12 := f2.getD s2 0
        let e1 := min M_cur (s1 + v12) - M_new
        let e2 := min M_cur (v21 + s2) - M_new
        max acc2 (e1 + e2)) acc1) (M_cur - M_new)

def zhFastPureT1 (a t y0 : ℕ) : Bool :=
  if ¬ (2 ≤ t ∧ t ≤ a ∧ a < 2 * t ∧ a + 1 ≤ y0 ∧ 6 ≤ a) then false
  else if a = t then true
  else
    let q := a - t
    if t ≤ 2 + 2 * q ∨ y0 < 2 + 2 * q then false
    else
      let rem := y0 - 2 - 2 * q
      let denom_a := if q = 1 then t - 2 else t - 1
      decide ((q - 1) * y0 + t ≤ denom_a * (t - 2 - 2 * q)) &&
      decide (2 * q * y0 ≤ (a / 2) * rem) &&
      decide (q * y0 ≤ ((t - 2) / 2) * rem)

def zhAllA (m t aR : ℕ) : Bool :=
  (List.range (m - t)).all fun j =>
    let a := t + j
    if a + 1 ≤ aR then zhFastPureT1 a t (a + 1) && zhFastPureT1 a t aR else true

def zhYInterval (a t aR : ℕ) : ℕ × ℕ :=
  if ¬ (2 ≤ t ∧ t ≤ a ∧ a < 2 * t ∧ 6 ≤ a) then (1, 0)
  else if a = t then (a + 1, aR)
  else
    let q := a - t
    if t ≤ 2 + 2 * q then (1, 0)
    else if a / 2 ≤ 2 * q ∨ (t - 2) / 2 ≤ q then (1, 0)
    else
      let c1 := a / 2 - 2 * q
      let c2 := (t - 2) / 2 - q
      let y1 := ((a / 2) * (2 + 2 * q) + c1 - 1) / c1
      let y2 := (((t - 2) / 2) * (2 + 2 * q) + c2 - 1) / c2
      let y_lo := max (a + 1) (max y1 y2)
      let denom_a := if q = 1 then t - 2 else t - 1
      let rhs_a := denom_a * (t - 2 - 2 * q)
      if rhs_a < t then (1, 0)
      else
        let y_hi := if q = 1 then aR else min aR ((rhs_a - t) / (q - 1))
        (y_lo, y_hi)

def insertSortedNat (x : ℕ) (l : List ℕ) : List ℕ :=
  (l.foldr (fun h (acc : List ℕ × List ℕ) =>
    if x < h then (x :: h :: acc.2, h :: acc.2)
    else if x = h then (h :: acc.2, h :: acc.2)
    else (h :: acc.1, h :: acc.2)) ([x], [])).1

def sortDedupNat (xs : List ℕ) : List ℕ :=
  xs.foldl (fun acc x => insertSortedNat x acc) []

def checkLinearIv (a ylo yhi ea eb wA wya wyb lam C P_acc R_c1 mbYz extra_peel bad_tot n_max : ℕ) : Bool :=
  if yhi < ylo then true
  else
    [ylo, yhi].all fun y0 =>
      let n := a + y0
      let val_H := 1000 * (ea * y0 + eb) + lam * (wA + wya * y0 + wyb)
      decide (val_H + P_acc * n + R_c1 < C * (n - 2)) &&
      if n < n_max then
        decide (val_H + mbYz + extra_peel + lam * bad_tot + P_acc * (n + 1) + R_c1 < C * (n - 1)) &&
        decide (val_H + mbYz * (n_max - n) + extra_peel + lam * bad_tot + P_acc * n_max + R_c1 < C * (n_max - 2))
      else true

def checkCase1R1 (m d lam C W P_acc R_c1 delta1 : ℕ) : Bool :=
  if m ≤ delta1 then true
  else
    let aR := 3 * m - 1 - d
    let n_max := (m - 1) + aR
    let t_auto := max delta1 ((m + 2) / 2)
    let ts := (List.range (m - t_auto)).map (fun j => t_auto + j)
    let pK := excOfF (getF m d (delta1 - 1) false) W (delta1 - 1)
    let pKY := excOfF (getF m d (delta1 - 2) false) W (delta1 - 1)
    let M0_K := pK.1; let ex_K := pK.2
    let M0_KY := pKY.1; let ex_KY := pKY.2
    let cA0 := if delta1 < t_auto then min W M0_K else W
    let cY0 := if delta1 < t_auto then min W M0_KY else W
    let wsScan := ts.foldl (fun (st : ℕ × ℕ × ℕ × List (ℕ × ℕ)) t =>
      let cA := min st.1 (m0OfF (getF m d (t - 1) false) W)
      let cYm := min st.2.1 (m0OfF (getF m d (t - 2) false) W)
      let cYz0 := min st.2.2.1 cYm
      let cYz := if zhAllA m t aR then min cYz0 (m0OfF (getZhF m d t) W) else cYz0
      (cA, cYm, cYz, st.2.2.2 ++ [(cA, cYz)])) (cA0, cY0, cY0, [])
    let wsPairs := wsScan.2.2.2
    let deg0 := t_auto - 1
    let noCoreOk : Bool :=
      if delta1 < t_auto then
        let wslope := max M0_K M0_KY
        let wconst := ex_K + ex_KY
        let p1_hi := min (2 * deg0) n_max
        let p1 := if 2 * delta1 ≤ p1_hi then
          ([2 * delta1, p1_hi].all fun n =>
            decide (1000 * ((n * n) / 4) + lam * (W * n) + P_acc * n + R_c1 < C * (n - 2))) ||
          ([2 * delta1, p1_hi].all fun n =>
            decide (1000 * ((n * n) / 4) + lam * (wslope * n + wconst) + P_acc * n + R_c1 < C * (n - 2)))
          else true
        let n_lo2 := max (2 * delta1) (2 * deg0)
        let p2 := if n_lo2 ≤ n_max then
          ([n_lo2, n_max].all fun n =>
            decide (1000 * (deg0 * (n - deg0)) + lam * (W * n) + P_acc * n + R_c1 < C * (n - 2))) ||
          ([n_lo2, n_max].all fun n =>
            decide (1000 * (deg0 * (n - deg0)) + lam * (wslope * n + wconst) + P_acc * n + R_c1 < C * (n - 2)))
          else true
        p1 && p2
      else true
    if !noCoreOk then false
    else
      let K_lay := ts.length - 1
      (List.range ts.length).all fun r =>
        let tr := ts.getD r 0
        if n_max < 2 * tr then true
        else
          let pA := excOfF (getF m d (tr - 1) false) W (tr - 1)
          let pY := excOfF (getF m d (tr - 2) false) W (tr - 1)
          let deg_top := if r = K_lay then m - 1 else ts.getD (r + 1) 0 - 1
          let bA0 := if delta1 < t_auto then 1000 * deg0 + lam * M0_K else 0
          let bY0 := if delta1 < t_auto then 1000 * deg0 + lam * M0_KY else 0
          let mbA := (List.range r).foldl (fun acc j =>
            max acc (1000 * (ts.getD (j + 1) 0 - 1) + lam * (wsPairs.getD j (W, W)).1)) bA0
          let mbYz := (List.range r).foldl (fun acc j =>
            max acc (1000 * (ts.getD (j + 1) 0 - 1) + lam * (wsPairs.getD j (W, W)).2)) bY0
          let badA := if 0 < r then W - (wsPairs.getD (r - 1) (W, W)).1 else if delta1 < t_auto then W - M0_K else 0
          let badYz := if 0 < r then W - (wsPairs.getD (r - 1) (W, W)).2 else if delta1 < t_auto then W - M0_KY else 0
          let bad_tot := badA + badYz
          let extra_peel := 2 * (m - 1 - tr) * (mbA - mbYz)
          (List.range (m - tr)).all fun ja =>
            let a := tr + ja
            let wA := min (W * a) (pA.1 * a + pA.2)
            let zy := zhYInterval a tr aR
            let zy_lo := zy.1; let zy_hi := zy.2
            let fz := if zy_lo ≤ zy_hi then getZhF m d a else []
            let rawCuts := [tr, aR, aR + 1]
              ++ (if tr < deg_top + 1 ∧ deg_top + 1 ≤ aR then [deg_top + 1] else [])
              ++ (if tr < zy_lo ∧ zy_lo ≤ aR then [zy_lo] else [])
              ++ (if tr < zy_hi + 1 ∧ zy_hi + 1 ≤ aR then [zy_hi + 1] else [])
            let cuts := sortDedupNat rawCuts
            (List.range (cuts.length - 1)).all fun ci =>
              let ylo := cuts.getD ci 0
              let yhi := cuts.getD (ci + 1) 0 - 1
              if yhi < ylo then true
              else
                let ea := if deg_top < a ∧ deg_top + 1 ≤ ylo then deg_top else a
                let eb := if deg_top < a ∧ deg_top + 1 ≤ ylo then deg_top * (a - deg_top) else 0
                let cands : List (ℕ × ℕ) :=
                  [(W, 0), pY] ++
                  if zy_lo ≤ zy_hi ∧ zy_lo ≤ ylo ∧ yhi ≤ zy_hi then [excOfF fz W (ylo - 1)] else []
                cands.any fun p =>
                  checkLinearIv a ylo yhi ea eb wA p.1 p.2 lam C P_acc R_c1 mbYz extra_peel bad_tot n_max

def checkC1ModeR1 (m d lam C W P_acc delta : ℕ) (mode : Option ℕ) : Bool :=
  let ps : Option (ℕ × ℕ × ℕ × ℕ × ℕ) :=
    mode.elim (some (C, W, P_acc, 0, delta)) fun M0_c1 =>
      let f1 := getF m d (delta - 1) false
      if M0_c1 = m0OfF f1 W ∧ M0_c1 < W ∧ 0 < delta then
        let dp_c1 := (lam * (W - M0_c1) + delta - 1) / delta
        let dc_c1 := (2 * dp_c1 + (2 * delta - 3)) / (2 * delta - 2)
        let C_c1 := C - dc_c1
        let P_c1 := P_acc + dp_c1
        if dc_c1 < C ∧ lam * M0_c1 + P_c1 + 2000 < C_c1 then
          some (C_c1, M0_c1, P_c1, 2 * lam * (W - M0_c1), (C_c1 - lam * M0_c1 - P_c1) / 1000 + 1)
        else none
      else none
  ps.elim false fun p => checkCase1R1 m d lam p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2

def verifyR1Steps (m d lam : ℕ)
    (C W P_acc : ℕ) (steps : List (Option ℕ × ℕ)) (term : Option (Option ℕ)) : Bool :=
  (steps.foldr (fun (st : Option ℕ × ℕ) (ih : ℕ → ℕ → ℕ → Bool) => fun C W P_acc =>
    let c1m := st.1
    let M_next := st.2
    if C ≤ lam * W + P_acc + 2000 then false
    else
      let delta := (C - lam * W - P_acc) / 1000 + 1
      if delta < 3 then false
      else if !checkC1ModeR1 m d lam C W P_acc delta c1m then false
      else
        let M0 := m0OfF (getF m d (delta - 2) true) W
        if M0 ≤ M_next ∧ M_next < W then
          let dp := (lam * (W - M_next) + delta - 1) / delta
          let dc := (2 * dp + (2 * m - 3)) / (2 * m - 2)
          if lam * M_next + dp < lam * W ∧ dc < C then
            ih (C - dc) M_next (P_acc + dp)
          else false
        else false)
    (fun C W P_acc =>
      if C ≤ lam * W + P_acc + 2000 then false
      else
        let delta := (C - lam * W - P_acc) / 1000 + 1
        term.elim (decide (m ≤ delta))
          (fun c1m => decide ((m + 3) / 2 ≤ delta) && checkC1ModeR1 m d lam C W P_acc delta c1m)))
    C W P_acc

def verifyR1Box (m d eC W0 : ℕ)
    (wit : Option (ℕ × List (Option ℕ × ℕ) × Option (Option ℕ))) : Bool :=
  let target := ((4 * m - 1) * (4 * m - 2) + 2) / 3
  let aR := 3 * m - 1 - d
  let yR := 3 * m - 2 - d
  let nR := aR + yR
  let E_EG := maxCFreeEG aR yR m
  wit.elim (decide (eC + E_EG + nR * W0 < target)) fun w =>
    let lam := w.1; let steps := w.2.1; let term := w.2.2
    if lam < 1000 ∨ target ≤ eC then false
    else
      let rhs := lam * (target - eC) - (lam - 1000) * E_EG
      let c1 := if 1 < rhs then (rhs - 1) / nR else 0
      let c2 := if 2 * lam * W0 + 1 < rhs then (rhs - 2 * lam * W0 - 1) / (nR - 2) else 0
      let C := max c1 c2
      0 < C && verifyR1Steps m d lam C W0 0 steps term

/- ### Kneser Window Cap (`r = 2, 3`) -/

def mkIntervals (W : ℕ) (pts : List ℕ) : List (ℕ × ℕ) :=
  let st := pts.foldl (fun (acc : ℕ × List (ℕ × ℕ)) p =>
    if acc.1 ≤ p ∧ p ≤ W then (p + 1, acc.2 ++ [(acc.1, p)]) else acc) (1, [(0, 0)])
  if st.1 ≤ W then st.2 ++ [(st.1, W)] else st.2

def kneserIntervals (m d W : ℕ) : List (ℕ × ℕ) :=
  if W = 0 then [(0, 0)]
  else if W ≤ 8 then (0, 0) :: (List.range W).map (fun j => (j + 1, j + 1))
  else
    let L := m + d
    let jumps := (List.range (W - 1)).filterMap fun j =>
      let w := j + 2
      if kappaWin m d (w - 1) (w - 1) + 3 ≤ kappaWin m d w w then some (w - 1) else none
    let base1 := [L / 4, L / 3, (2 * L) / 5, (3 * L) / 7, W - 4, W - 2, W - 1, W] ++ jumps
    let pts1 := sortDedupNat (base1.filter fun x => decide (1 ≤ x ∧ x ≤ W))
    let pts :=
      if pts1.length ≤ 7 then pts1
      else
        let base2 := [L / 4, L / 3, (2 * L) / 5, W - 3, W - 1, W] ++ jumps.take 3
        let must := (sortDedupNat (base2.filter fun x => decide (1 ≤ x ∧ x ≤ W))).take 7
        sortDedupNat (must ++ [W])
    mkIntervals W pts

def kneserWinCapR2 (m d1 d2 W0 W1 : ℕ) : ℕ × ℕ :=
  let B := m - 3
  let ivs0 := kneserIntervals m d1 W0
  let ivs1 := kneserIntervals m d2 W1
  let scan := ivs0.foldl (fun (st : ℕ × List (ℕ × ℕ × ℕ × ℕ)) p0 =>
    let k0 := if 1 ≤ p0.1 then kappaWin m d1 p0.1 p0.1 else 0
    ivs1.foldl (fun (st2 : ℕ × List (ℕ × ℕ × ℕ × ℕ)) p1 =>
      let k1 := if 1 ≤ p1.1 then kappaWin m d2 p1.1 p1.1 else 0
      if 1 ≤ p0.1 ∧ 1 ≤ p1.1 ∧ B < k0 + k1 then
        (st2.1, (p0.1, p0.2, p1.1, p1.2) :: st2.2)
      else
        (max st2.1 (p0.2 + p1.2), st2.2)) st) (0, [])
  let W_cap := scan.1
  let high := scan.2.filter fun c => decide (W_cap < c.2.1 + c.2.2.2)
  let cliques : List (List (ℕ × ℕ × ℕ × ℕ)) :=
    high.foldl (fun cls c =>
      (cls.foldr (fun cl (acc : List (List (ℕ × ℕ × ℕ × ℕ)) × List (List (ℕ × ℕ × ℕ × ℕ))) =>
        if cl.all (fun c2 => decide (B < kappaWin m d1 c.1 c2.1 + kappaWin m d2 c.2.2.1 c2.2.2.1)) then
          ((c :: cl) :: acc.2, cl :: acc.2)
        else (cl :: acc.1, cl :: acc.2)) ([[c]], [])).1) []
  let ex_side := cliques.foldl (fun acc cl =>
    acc + cl.foldl (fun mx c => max mx (c.2.1 + c.2.2.2 - W_cap)) 0) 0
  (min (W0 + W1) W_cap, 2 * ex_side)

def kneserWinCapR3 (m d1 d2 d3 W0 W1 W2 : ℕ) : ℕ × ℕ :=
  let B := m - 3
  let ivs0 := kneserIntervals m d1 W0
  let ivs1 := kneserIntervals m d2 W1
  let ivs2 := kneserIntervals m d3 W2
  let scan := ivs0.foldl (fun (st0 : ℕ × List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ))) p0 =>
    let k0 := if 1 ≤ p0.1 then kappaWin m d1 p0.1 p0.1 else 0
    ivs1.foldl (fun (st1 : ℕ × List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ))) p1 =>
      let k1 := if 1 ≤ p1.1 then kappaWin m d2 p1.1 p1.1 else 0
      let f01 := decide (1 ≤ p0.1 ∧ 1 ≤ p1.1 ∧ B < k0 + k1)
      ivs2.foldl (fun (st2 : ℕ × List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ))) p2 =>
        let k2 := if 1 ≤ p2.1 then kappaWin m d3 p2.1 p2.1 else 0
        if f01 || decide (1 ≤ p0.1 ∧ 1 ≤ p2.1 ∧ B < k0 + k2) ||
            decide (1 ≤ p1.1 ∧ 1 ≤ p2.1 ∧ B < k1 + k2) then
          (st2.1, (p0, p1, p2) :: st2.2)
        else
          (max st2.1 (p0.2 + p1.2 + p2.2), st2.2)) st1) st0) (0, [])
  let W_cap := scan.1
  let high := scan.2.filter fun c => decide (W_cap < c.1.2 + c.2.1.2 + c.2.2.2)
  let conf (c c2 : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) : Bool :=
    decide (1 ≤ c.1.1 ∧ 1 ≤ c2.1.1 ∧ 1 ≤ c.2.1.1 ∧ 1 ≤ c2.2.1.1 ∧
      B < kappaWin m d1 c.1.1 c2.1.1 + kappaWin m d2 c.2.1.1 c2.2.1.1) ||
    decide (1 ≤ c.1.1 ∧ 1 ≤ c2.1.1 ∧ 1 ≤ c.2.2.1 ∧ 1 ≤ c2.2.2.1 ∧
      B < kappaWin m d1 c.1.1 c2.1.1 + kappaWin m d3 c.2.2.1 c2.2.2.1) ||
    decide (1 ≤ c.2.1.1 ∧ 1 ≤ c2.2.1.1 ∧ 1 ≤ c.2.2.1 ∧ 1 ≤ c2.2.2.1 ∧
      B < kappaWin m d2 c.2.1.1 c2.2.1.1 + kappaWin m d3 c.2.2.1 c2.2.2.1)
  let cliques : List (List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ))) :=
    high.foldl (fun cls c =>
      (cls.foldr (fun cl (acc : List (List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ))) × List (List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)))) =>
        if cl.all (fun c2 => conf c c2) then
          ((c :: cl) :: acc.2, cl :: acc.2)
        else (cl :: acc.1, cl :: acc.2)) ([[c]], [])).1) []
  let ex_side := cliques.foldl (fun acc cl =>
    acc + cl.foldl (fun mx c => max mx (c.1.2 + c.2.1.2 + c.2.2.2 - W_cap)) 0) 0
  (min (W0 + W1 + W2) W_cap, 2 * ex_side)

/- ### `r = 2` Endpoint Case-I & Trace Verifier -/

def checkCase1R2 (m d1 d2 lam C W W1 W2 P_acc R_c1 delta1 : ℕ) : Bool :=
  let aR := 2 * m - 1 - d1 - d2
  let bR := 2 * m - 2 - d1 - d2
  if m ≤ delta1 ∨ bR < delta1 then true
  else
    let n_max := min (aR + bR) ((m - 1) + aR)
    let a_cap := min (m - 1) aR
    let t_auto := max delta1 ((a_cap + 3) / 2)
    let ts := (List.range (a_cap + 1 - t_auto)).map (fun j => t_auto + j)
    let pA1 := excOfF (getF m d1 (delta1 - 1) false) W1 (delta1 - 1)
    let pA2 := excOfF (getF m d2 (delta1 - 1) false) W2 (delta1 - 1)
    let M0A_K := min W (pA1.1 + pA2.1); let exA_K := pA1.2 + pA2.2
    let pY1 := excOfF (getF m d1 (delta1 - 2) false) W1 (delta1 - 1)
    let pY2 := excOfF (getF m d2 (delta1 - 2) false) W2 (delta1 - 1)
    let M0Y_K := min W (pY1.1 + pY2.1); let exY_K := pY1.2 + pY2.2
    let cA0 := if delta1 < t_auto then M0A_K else W
    let cY0 := if delta1 < t_auto then M0Y_K else W
    let wsScan := ts.foldl (fun (st : ℕ × ℕ × List (ℕ × ℕ)) t =>
      let cA := min st.1 (m0OfF (getF m d1 (t - 1) false) W1 + m0OfF (getF m d2 (t - 1) false) W2)
      let cY := min st.2.1 (m0OfF (getF m d1 (t - 2) false) W1 + m0OfF (getF m d2 (t - 2) false) W2)
      (cA, cY, st.2.2 ++ [(cA, cY)])) (cA0, cY0, [])
    let wsPairs := wsScan.2.2
    let deg0 := t_auto - 1
    let noCoreOk : Bool :=
      if delta1 < t_auto then
        let wslope := max M0A_K M0Y_K
        let wconst := exA_K + exY_K
        let p1_hi := min (2 * deg0) n_max
        let p1 := if 2 * delta1 ≤ p1_hi then
          ([2 * delta1, p1_hi].all fun n =>
            decide (1000 * ((n * n) / 4) + lam * (W * n) + P_acc * n + R_c1 < C * (n - 2))) ||
          ([2 * delta1, p1_hi].all fun n =>
            decide (1000 * ((n * n) / 4) + lam * (wslope * n + wconst) + P_acc * n + R_c1 < C * (n - 2)))
          else true
        let n_lo2 := max (2 * delta1) (2 * deg0)
        let p2 := if n_lo2 ≤ n_max then
          ([n_lo2, n_max].all fun n =>
            decide (1000 * (deg0 * (n - deg0)) + lam * (W * n) + P_acc * n + R_c1 < C * (n - 2))) ||
          ([n_lo2, n_max].all fun n =>
            decide (1000 * (deg0 * (n - deg0)) + lam * (wslope * n + wconst) + P_acc * n + R_c1 < C * (n - 2)))
          else true
        p1 && p2
      else true
    if !noCoreOk then false
    else
      let K_lay := ts.length - 1
      (List.range ts.length).all fun r =>
        let tr := ts.getD r 0
        if n_max < 2 * tr then true
        else
          let qA1 := excOfF (getF m d1 (tr - 1) false) W1 (tr - 1)
          let qA2 := excOfF (getF m d2 (tr - 1) false) W2 (tr - 1)
          let M0A_tr := qA1.1 + qA2.1; let exA_tr := qA1.2 + qA2.2
          let qY1 := excOfF (getF m d1 (tr - 2) false) W1 (tr - 1)
          let qY2 := excOfF (getF m d2 (tr - 2) false) W2 (tr - 1)
          let M0Y_tr := qY1.1 + qY2.1; let exY_tr := qY1.2 + qY2.2
          let deg_top := if r = K_lay then a_cap else ts.getD (r + 1) 0 - 1
          let bA0 := if delta1 < t_auto then 1000 * deg0 + lam * M0A_K else 0
          let bY0 := if delta1 < t_auto then 1000 * deg0 + lam * M0Y_K else 0
          let mbA := (List.range r).foldl (fun acc j =>
            max acc (1000 * (ts.getD (j + 1) 0 - 1) + lam * (wsPairs.getD j (W, W)).1)) bA0
          let mbY := (List.range r).foldl (fun acc j =>
            max acc (1000 * (ts.getD (j + 1) 0 - 1) + lam * (wsPairs.getD j (W, W)).2)) bY0
          let badA := if 0 < r then W - (wsPairs.getD (r - 1) (W, W)).1 else if delta1 < t_auto then W - M0A_K else 0
          let badY := if 0 < r then W - (wsPairs.getD (r - 1) (W, W)).2 else if delta1 < t_auto then W - M0Y_K else 0
          let bad_tot := 2 * (badA + badY)
          let extra_peel := (a_cap - tr) * (mbA - mbY)
          (List.range (a_cap + 1 - tr)).all fun ja =>
            let a := tr + ja
            let wA := min (W * a) (M0A_tr * a + exA_tr)
            let y_hi_a := min aR (n_max - a)
            if y_hi_a < tr then true
            else
              let rawCuts := [tr, y_hi_a, y_hi_a + 1]
                ++ (if tr < deg_top + 1 ∧ deg_top + 1 ≤ y_hi_a then [deg_top + 1] else [])
              let cuts := sortDedupNat rawCuts
              (List.range (cuts.length - 1)).all fun ci =>
                let ylo := cuts.getD ci 0
                let yhi := cuts.getD (ci + 1) 0 - 1
                if yhi < ylo then true
                else
                  let ea := if deg_top < a ∧ deg_top + 1 ≤ ylo then deg_top else a
                  let eb := if deg_top < a ∧ deg_top + 1 ≤ ylo then deg_top * (a - deg_top) else 0
                  [(W, 0), (M0Y_tr, exY_tr)].any fun p =>
                    checkLinearIv a ylo yhi ea eb wA p.1 p.2 lam C P_acc R_c1 mbY extra_peel bad_tot n_max

def checkC1ModeR2 (m d1 d2 lam C M_cur W1 W2 P_acc delta : ℕ) (mode : Option ℕ) : Bool :=
  let ps : Option (ℕ × ℕ × ℕ × ℕ × ℕ) :=
    mode.elim (some (C, M_cur, P_acc, 0, delta)) fun M_new =>
      let f1 := getF m d1 (delta - 1) false
      let f2 := getF m d2 (delta - 1) false
      let m1 := m0OfF f1 W1; let m2 := m0OfF f2 W2
      if M_new = min M_cur (m1 + m2) ∧ M_new < M_cur ∧ 0 < delta then
        let ex := coupledSideExcessR2 M_cur M_new W1 W2 m1 m2 f1 f2
        let dp := (lam * ex + delta - 1) / delta
        let dc := (2 * dp + (2 * delta - 3)) / (2 * delta - 2)
        let C1 := C - dc; let P1 := P_acc + dp
        if dc < C ∧ lam * M_new + P1 + 2000 < C1 then
          some (C1, M_new, P1, 2 * lam * ex, (C1 - lam * M_new - P1) / 1000 + 1)
        else none
      else none
  ps.elim false fun p => checkCase1R2 m d1 d2 lam p.1 p.2.1 W1 W2 p.2.2.1 p.2.2.2.1 p.2.2.2.2

def verifyR2Steps (m d1 d2 lam W1 W2 : ℕ)
    (C M_cur P_acc : ℕ) (steps : List (Option ℕ × ℕ)) (term : Option (Option ℕ)) : Bool :=
  (steps.foldr (fun (st : Option ℕ × ℕ) (ih : ℕ → ℕ → ℕ → Bool) => fun C M_cur P_acc =>
    let c1m := st.1
    let M_new := st.2
    if C ≤ lam * M_cur + P_acc + 2000 then false
    else
      let delta := (C - lam * M_cur - P_acc) / 1000 + 1
      if delta < 3 then false
      else if !checkC1ModeR2 m d1 d2 lam C M_cur W1 W2 P_acc delta c1m then false
      else
        let f1 := getF m d1 (delta - 2) true
        let f2 := getF m d2 (delta - 2) true
        let m1 := m0OfF f1 W1; let m2 := m0OfF f2 W2
        if M_new = min M_cur (m1 + m2) ∧ M_new < M_cur then
          let ex := coupledSideExcessR2 M_cur M_new W1 W2 m1 m2 f1 f2
          let dp := (lam * ex + delta - 1) / delta
          let dc := (2 * dp + (2 * m - 3)) / (2 * m - 2)
          if lam * M_new + dp < lam * M_cur ∧ dc < C then
            ih (C - dc) M_new (P_acc + dp)
          else false
        else false)
    (fun C M_cur P_acc =>
      if C ≤ lam * M_cur + P_acc + 2000 then false
      else
        let delta := (C - lam * M_cur - P_acc) / 1000 + 1
        term.elim (decide (m ≤ delta))
          (fun c1m => decide ((m + 3) / 2 ≤ delta) && checkC1ModeR2 m d1 d2 lam C M_cur W1 W2 P_acc delta c1m)))
    C M_cur P_acc

def verifyR2Box (m d1 d2 eFixed W1 W2 : ℕ)
    (wit : Option (Bool × ℕ × List (Option ℕ × ℕ) × Option (Option ℕ))) : Bool :=
  let target := ((4 * m - 1) * (4 * m - 2) + 2) / 3
  let aR := 2 * m - 1 - d1 - d2
  let yR := 2 * m - 2 - d1 - d2
  let nR := aR + yR
  let E_EG := maxCFreeEG aR yR m
  let kn := kneserWinCapR2 m d1 d2 W1 W2
  wit.elim
    (decide (eFixed + E_EG + nR * (W1 + W2) < target) ||
     decide (eFixed + kn.2 + E_EG + nR * kn.1 < target))
    fun w =>
      let useKn := w.1; let lam := w.2.1; let steps := w.2.2.1; let term := w.2.2.2
      let Wcap := if useKn then kn.1 else W1 + W2
      let eF := if useKn then eFixed + kn.2 else eFixed
      if lam < 1000 ∨ target ≤ eF ∨ nR ≤ 2 then false
      else
        let rhs := lam * (target - eF) - (lam - 1000) * E_EG
        let c1 := if 1 < rhs then (rhs - 1) / nR else 0
        let c2 := if 2 * lam * Wcap + 1 < rhs then (rhs - 2 * lam * Wcap - 1) / (nR - 2) else 0
        let C := max c1 c2
        0 < C && verifyR2Steps m d1 d2 lam W1 W2 C Wcap 0 steps term

/- ### `r = 3` Top-1 2-Connected Core Endpoint Verifier -/

def epsAllpairsTop1 (delta u_min a_max y_max : ℕ) : ℕ :=
  ([0, 1].flatMap fun eA =>
    [0, 1].flatMap fun eY =>
      let e := eA + eY
      if e = 0 then []
      else
        let y_lo := max 1 (delta - eY); let y_hi := y_max - eY
        let a_lo := max 1 (delta - eA); let a_hi := a_max - eA
        if y_hi < y_lo ∨ a_hi < a_lo then []
        else
          [a_lo, a_hi].flatMap fun a =>
            [y_lo, y_hi].map fun y =>
              let n1 := a + y
              if n1 ≤ 1 then 0
              else
                let lhs := 1000 * (eA * y + eY * a + eA * eY)
                let base := e * u_min
                if base < lhs then (lhs - base + (n1 - 2)) / (n1 - 1) else 0).foldl max 0

def checkTcoresR3 (m d1 d2 d3 aR yR lam C W W1 W2 W3 delta t_auto : ℕ) : Bool :=
  let n_max := aR + yR
  let checkNoPeel (n_lo n_hi deg_lim : ℕ) : Bool :=
    if n_hi < n_lo then true
    else
      let p1_hi := min (2 * deg_lim) n_hi
      let ok1 := if n_lo ≤ p1_hi then
        [n_lo, p1_hi].all fun n =>
          decide (1000 * min (aR * yR) ((n * n) / 4) + lam * W * n < C * (n - 1))
        else true
      let p2_lo := max n_lo (2 * deg_lim)
      let ok2 := if p2_lo ≤ n_hi then
        ([p2_lo, n_hi].all fun n => decide (1000 * (deg_lim * (n - deg_lim)) + lam * W * n < C * (n - 1))) ||
        ([p2_lo, n_hi].all fun n => decide (1000 * (aR * yR) + lam * W * n < C * (n - 1)))
        else true
      ok1 && ok2
  if yR < t_auto then checkNoPeel (2 * delta) n_max yR
  else
    let ts := (List.range (yR + 1 - t_auto)).map (fun j => t_auto + j)
    let wsScan := ts.foldl (fun (st : ℕ × List ℕ) t =>
      let w1 := m0OfF (getF m d1 (t - 1) false) W1
      let w2 := m0OfF (getF m d2 (t - 1) false) W2
      let w3 := m0OfF (getF m d3 (t - 1) false) W3
      let cw := min st.1 (w1 + w2 + w3)
      (cw, st.2 ++ [cw])) (W, [])
    let ws := wsScan.2
    let deg0 := t_auto - 1
    if !checkNoPeel (2 * delta) n_max deg0 then false
    else
      let K_lay := ts.length - 1
      (List.range ts.length).all fun r =>
        let tr := ts.getD r 0
        let s_lo := 2 * tr
        if n_max < s_lo then true
        else
          let deg_top := if r = K_lay then yR else ts.getD (r + 1) 0 - 1
          let mb := (List.range r).foldl (fun acc j =>
            max acc (1000 * (ts.getD (j + 1) 0 - 1) + lam * ws.getD j W)) (1000 * deg0 + lam * W)
          let bad_below := (List.range r).foldl (fun acc j =>
            let prev := if j = 0 then W else ws.getD (j - 1) W
            acc + 6 * (prev - ws.getD j W)) 0
          let e1 := excOfF (getF m d1 (tr - 1) false) W1 (tr - 1)
          let e2 := excOfF (getF m d2 (tr - 1) false) W2 (tr - 1)
          let e3 := excOfF (getF m d3 (tr - 1) false) W3 (tr - 1)
          let tot_M0 := e1.1 + e2.1 + e3.1
          let tot_ex := 2 * (e1.2 + e2.2 + e3.2)
          let n_cap := if 0 < deg_top then deg_top + (aR * yR) / deg_top else n_max + 1
          let rawCuts := [s_lo, n_max, n_max + 1]
            ++ (if s_lo < 2 * deg_top ∧ 2 * deg_top ≤ n_max then [2 * deg_top] else [])
            ++ (if s_lo < n_cap ∧ n_cap ≤ n_max then [n_cap] else [])
          let cuts := sortDedupNat rawCuts
          (List.range (cuts.length - 1)).all fun ci =>
            let nlo := cuts.getD ci 0
            let nhi := cuts.getD (ci + 1) 0 - 1
            if nhi < nlo then true
            else
              let ePiece (n : ℕ) : ℕ :=
                if nhi ≤ 2 * deg_top then (n * n) / 4
                else if n_cap ≤ nlo then aR * yR
                else deg_top * (n - deg_top)
              let pieceOk (w_sl w_co : ℕ) : Bool :=
                [nlo, nhi].all fun n =>
                  let vh := 1000 * ePiece n + lam * (w_sl * n + w_co)
                  decide (vh < C * (n - 1)) &&
                  if n < n_max then
                    decide (vh + mb + lam * bad_below < C * n) &&
                    decide (vh + mb * (n_max - n) + lam * bad_below < C * (n_max - 1))
                  else true
              pieceOk W 0 || pieceOk tot_M0 tot_ex

def runR3Aux (m d1 d2 d3 aR yR lam fuel C W W1 W2 W3 : ℕ) : Bool :=
  (fuel.repeat (fun (ih : ℕ → ℕ → ℕ → ℕ → ℕ → Bool) => fun C W W1 W2 W3 =>
    if C ≤ lam * W + 1000 then false
    else
      let u_min := C - lam * W
      let delta := u_min / 1000 + 1
      if yR < delta then true
      else
        let t_auto := max delta ((aR + 2) / 2)
        if checkTcoresR3 m d1 d2 d3 aR yR lam C W W1 W2 W3 delta t_auto then true
        else if delta < 2 then false
        else
          let wn1 := m0OfF (getF m d1 (delta - 1) false) W1
          let wn2 := m0OfF (getF m d2 (delta - 1) false) W2
          let wn3 := m0OfF (getF m d3 (delta - 1) false) W3
          let drop1 := W1 - wn1; let drop2 := W2 - wn2; let drop3 := W3 - wn3
          let bestDrop := max drop1 (max drop2 drop3)
          if bestDrop = 0 then false
          else
            let tup :=
              if bestDrop = drop1 then (wn1, W2, W3)
              else if bestDrop = drop2 then (W1, wn2, W3)
              else (W1, W2, wn3)
            let W1' := tup.1; let W2' := tup.2.1; let W3' := tup.2.2
            let W' := min W (W1' + W2' + W3')
            let e1 := epsAllpairsTop1 delta u_min aR yR
            if C ≤ e1 then false
            else ih (C - e1) W' W1' W2' W3')
    (fun _ _ _ _ _ => false)) C W W1 W2 W3

def verifyR3Box (m d1 d2 d3 eFixed W1 W2 W3 : ℕ) (wit : Option (Bool × ℕ)) : Bool :=
  let target := ((4 * m - 1) * (4 * m - 2) + 2) / 3
  let aR := m - 1 - d1 - d2 - d3
  let yR := m - 2 - d1 - d2 - d3
  let nR := aR + yR
  let E_R := aR * yR
  let kn := kneserWinCapR3 m d1 d2 d3 W1 W2 W3
  wit.elim
    (decide (eFixed + E_R + nR * (W1 + W2 + W3) < target) ||
     decide (eFixed + kn.2 + E_R + nR * kn.1 < target))
    fun w =>
      let useKn := w.1; let lam := w.2
      let Wcap := if useKn then kn.1 else W1 + W2 + W3
      let eF := if useKn then eFixed + kn.2 else eFixed
      if lam < 1000 ∨ target ≤ eF ∨ aR = 0 ∨ yR = 0 then false
      else
        let rhs := lam * (target - eF) - (lam - 1000) * E_R
        let c1 := if 1 < rhs then (rhs - 1) / nR else 0
        let c2 := if lam * Wcap + 1 < rhs then (rhs - lam * Wcap - 1) / (nR - 1) else 0
        let C := max c1 c2
        0 < C && runR3Aux m d1 d2 d3 aR yR lam 20 C Wcap W1 W2 W3


lemma nat_repeat_succ_eq {α : Type*} (f : α → α) (n : ℕ) (a : α) :
    Nat.repeat f (n + 1) a = f (Nat.repeat f n a) := rfl

def r3Step (m d1 d2 d3 aR yR lam : ℕ) (ih : ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (C W W1 W2 W3 : ℕ) : Bool :=
  if C ≤ lam * W + 1000 then false
  else
    let u_min := C - lam * W
    let delta := u_min / 1000 + 1
    if yR < delta then true
    else
      let t_auto := max delta ((aR + 2) / 2)
      if checkTcoresR3 m d1 d2 d3 aR yR lam C W W1 W2 W3 delta t_auto then true
      else if delta < 2 then false
      else
        let wn1 := m0OfF (getF m d1 (delta - 1) false) W1
        let wn2 := m0OfF (getF m d2 (delta - 1) false) W2
        let wn3 := m0OfF (getF m d3 (delta - 1) false) W3
        let drop1 := W1 - wn1; let drop2 := W2 - wn2; let drop3 := W3 - wn3
        let bestDrop := max drop1 (max drop2 drop3)
        if bestDrop = 0 then false
        else
          let tup :=
            if bestDrop = drop1 then (wn1, W2, W3)
            else if bestDrop = drop2 then (W1, wn2, W3)
            else (W1, W2, wn3)
          let W1' := tup.1; let W2' := tup.2.1; let W3' := tup.2.2
          let W' := min W (W1' + W2' + W3')
          let e1 := epsAllpairsTop1 delta u_min aR yR
          if C ≤ e1 then false
          else ih (C - e1) W' W1' W2' W3'

def runR3Fast (m d1 d2 d3 aR yR lam : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _ => false
  | fuel + 1, C, W, W1, W2, W3 => r3Step m d1 d2 d3 aR yR lam (runR3Fast m d1 d2 d3 aR yR lam fuel) C W W1 W2 W3

lemma runR3Aux_fn_eq_fast (m d1 d2 d3 aR yR lam fuel : ℕ) :
    (fuel.repeat (r3Step m d1 d2 d3 aR yR lam) (fun _ _ _ _ _ => false)) =
    runR3Fast m d1 d2 d3 aR yR lam fuel := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    rw [nat_repeat_succ_eq, ih]
    rfl

lemma runR3Aux_eq_fast (m d1 d2 d3 aR yR lam fuel C W W1 W2 W3 : ℕ) :
    runR3Aux m d1 d2 d3 aR yR lam fuel C W W1 W2 W3 =
    runR3Fast m d1 d2 d3 aR yR lam fuel C W W1 W2 W3 := by
  change (fuel.repeat (r3Step m d1 d2 d3 aR yR lam) (fun _ _ _ _ _ => false)) C W W1 W2 W3 = _
  rw [runR3Aux_fn_eq_fast]

def kTab_35_1 : List (List ℕ) := [[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14],[0,0,0,0,1,2,3,4,4,6,6,8,8,10,10,11,12,14,14],[0,0,0,1,2,3,4,5,6,6,8,8,8,11,11,11,12,14,14],[0,0,1,2,3,4,4,6,6,8,8,9,9,12,12,12,12,16,16],[0,1,2,3,4,5,5,7,8,8,10,10,10,13,14,14,16,16,16],[0,2,3,4,4,5,5,8,8,8,10,10,10,14,14,14,16,16,16],[0,3,4,5,6,7,8,8,8,8,10,10,10,15,16,16,16,16,16],[0,4,4,6,6,8,8,8,8,8,10,10,10,16,16,16,16,16,16],[0,5,6,6,8,8,8,8,8,8,10,10,10,16,16,16,16,16,16],[0,6,6,8,8,10,10,10,10,10,10,10,10,18,18,20,20,22,23],[0,7,8,8,9,10,10,10,10,10,10,10,10,19,20,20,20,23,23],[0,8,8,8,9,10,10,10,10,10,10,10,10,20,20,20,20,23,23],[0,9,10,11,12,13,14,15,16,16,18,19,20,21,22,23,24,24,24],[0,10,10,11,12,14,14,16,16,16,18,20,20,22,22,23,24,24,24],[0,11,11,11,12,14,14,16,16,16,20,20,20,23,23,23,24,24,24],[0,12,12,12,12,16,16,16,16,16,20,20,20,24,24,24,24,24,24],[0,13,14,14,16,16,16,16,16,16,22,23,23,24,24,24,24,24,24],[0,14,14,14,16,16,16,16,16,16,23,23,23,24,24,24,24,24,24]]
set_option maxRecDepth 8000 in
lemma kTab_35_1_ok : (List.range 19).all (fun a => (List.range 19).all (fun b => decide (kappaWin 35 1 a b = (kTab_35_1.getD a []).getD b 0))) = true := by decide +kernel
def kTab_35_2 : List (List ℕ) := [[0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,1,2,3,4,5,6,7],[0,0,0,0,0,1,2,3,4,5,6,7,8],[0,0,0,0,1,2,3,4,5,6,7,8,9],[0,0,0,1,2,3,4,5,6,7,8,9,10],[0,0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,2,3,4,5,6,7,8,9,10,11,12,13],[0,3,4,5,6,7,8,9,10,11,12,13,14],[0,4,5,6,7,8,9,10,11,12,13,14,15],[0,5,6,7,8,9,10,11,12,13,14,15,16],[0,6,7,8,9,10,11,12,13,14,15,16,17],[0,7,8,9,10,11,12,13,14,15,16,17,18]]
set_option maxRecDepth 8000 in
lemma kTab_35_2_ok : (List.range 13).all (fun a => (List.range 13).all (fun b => decide (kappaWin 35 2 a b = (kTab_35_2.getD a []).getD b 0))) = true := by decide +kernel
def kwFast (m d a b : ℕ) : ℕ :=
  if m = 35 ∧ d = 1 ∧ a ≤ 18 ∧ b ≤ 18 then (kTab_35_1.getD a []).getD b 0
  else if m = 35 ∧ d = 2 ∧ a ≤ 12 ∧ b ≤ 12 then (kTab_35_2.getD a []).getD b 0
  else kappaWin m d a b
lemma kappaWin_eq_kwFast (m d a b : ℕ) : kappaWin m d a b = kwFast m d a b := by
  unfold kwFast; split_ifs with h0 h1
  · rcases h0 with ⟨rfl, rfl, ha, hb⟩
    have h1 := List.all_eq_true.mp kTab_35_1_ok a (List.mem_range.mpr (by omega))
    exact of_decide_eq_true (List.all_eq_true.mp h1 b (List.mem_range.mpr (by omega)))
  · rcases h1 with ⟨rfl, rfl, ha, hb⟩
    have h1 := List.all_eq_true.mp kTab_35_2_ok a (List.mem_range.mpr (by omega))
    exact of_decide_eq_true (List.all_eq_true.mp h1 b (List.mem_range.mpr (by omega)))
  · rfl
lemma kappaWin_fun_eq : kappaWin = kwFast := by funext m d a b; exact kappaWin_eq_kwFast m d a b

def kneserIntervalsGen (kw : ℕ → ℕ → ℕ → ℕ → ℕ) (m d W : ℕ) : List (ℕ × ℕ) :=
  if W = 0 then [(0, 0)]
  else if W ≤ 8 then (0, 0) :: (List.range W).map (fun j => (j + 1, j + 1))
  else
    let L := m + d
    let jumps := (List.range (W - 1)).filterMap fun j =>
      let w := j + 2
      if kw m d (w - 1) (w - 1) + 3 ≤ kw m d w w then some (w - 1) else none
    let base1 := [L / 4, L / 3, (2 * L) / 5, (3 * L) / 7, W - 4, W - 2, W - 1, W] ++ jumps
    let pts1 := sortDedupNat (base1.filter fun x => decide (1 ≤ x ∧ x ≤ W))
    let pts :=
      if pts1.length ≤ 7 then pts1
      else
        let base2 := [L / 4, L / 3, (2 * L) / 5, W - 3, W - 1, W] ++ jumps.take 3
        let must := (sortDedupNat (base2.filter fun x => decide (1 ≤ x ∧ x ≤ W))).take 7
        sortDedupNat (must ++ [W])
    mkIntervals W pts


def kneserWinCapR3Gen (kw : ℕ → ℕ → ℕ → ℕ → ℕ) (m d1 d2 d3 W0 W1 W2 : ℕ) : ℕ × ℕ :=
  let B := m - 3
  let ivs0 := kneserIntervalsGen kw m d1 W0
  let ivs1 := kneserIntervalsGen kw m d2 W1
  let ivs2 := kneserIntervalsGen kw m d3 W2
  let scan := ivs0.foldl (fun (st0 : ℕ × List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ))) p0 =>
    let k0 := if 1 ≤ p0.1 then kw m d1 p0.1 p0.1 else 0
    ivs1.foldl (fun (st1 : ℕ × List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ))) p1 =>
      let k1 := if 1 ≤ p1.1 then kw m d2 p1.1 p1.1 else 0
      let f01 := decide (1 ≤ p0.1 ∧ 1 ≤ p1.1 ∧ B < k0 + k1)
      ivs2.foldl (fun (st2 : ℕ × List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ))) p2 =>
        let k2 := if 1 ≤ p2.1 then kw m d3 p2.1 p2.1 else 0
        if f01 || decide (1 ≤ p0.1 ∧ 1 ≤ p2.1 ∧ B < k0 + k2) ||
            decide (1 ≤ p1.1 ∧ 1 ≤ p2.1 ∧ B < k1 + k2) then
          (st2.1, (p0, p1, p2) :: st2.2)
        else
          (max st2.1 (p0.2 + p1.2 + p2.2), st2.2)) st1) st0) (0, [])
  let W_cap := scan.1
  let high := scan.2.filter fun c => decide (W_cap < c.1.2 + c.2.1.2 + c.2.2.2)
  let conf (c c2 : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) : Bool :=
    decide (1 ≤ c.1.1 ∧ 1 ≤ c2.1.1 ∧ 1 ≤ c.2.1.1 ∧ 1 ≤ c2.2.1.1 ∧
      B < kw m d1 c.1.1 c2.1.1 + kw m d2 c.2.1.1 c2.2.1.1) ||
    decide (1 ≤ c.1.1 ∧ 1 ≤ c2.1.1 ∧ 1 ≤ c.2.2.1 ∧ 1 ≤ c2.2.2.1 ∧
      B < kw m d1 c.1.1 c2.1.1 + kw m d3 c.2.2.1 c2.2.2.1) ||
    decide (1 ≤ c.2.1.1 ∧ 1 ≤ c2.2.1.1 ∧ 1 ≤ c.2.2.1 ∧ 1 ≤ c2.2.2.1 ∧
      B < kw m d2 c.2.1.1 c2.2.1.1 + kw m d3 c.2.2.1 c2.2.2.1)
  let cliques : List (List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ))) :=
    high.foldl (fun cls c =>
      (cls.foldr (fun cl (acc : List (List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ))) × List (List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)))) =>
        if cl.all (fun c2 => conf c c2) then
          ((c :: cl) :: acc.2, cl :: acc.2)
        else (cl :: acc.1, cl :: acc.2)) ([[c]], [])).1) []
  let ex_side := cliques.foldl (fun acc cl =>
    acc + cl.foldl (fun mx c => max mx (c.1.2 + c.2.1.2 + c.2.2.2 - W_cap)) 0) 0
  (min (W0 + W1 + W2) W_cap, 2 * ex_side)


lemma kneserWinCapR3_eq_fast (m d1 d2 d3 W0 W1 W2 : ℕ) :
    kneserWinCapR3 m d1 d2 d3 W0 W1 W2 = kneserWinCapR3Gen kwFast m d1 d2 d3 W0 W1 W2 := by
  change kneserWinCapR3Gen kappaWin m d1 d2 d3 W0 W1 W2 = kneserWinCapR3Gen kwFast m d1 d2 d3 W0 W1 W2
  rw [kappaWin_fun_eq]

def verifyR3BoxFast (m d1 d2 d3 eFixed W1 W2 W3 : ℕ) (wit : Option (Bool × ℕ)) : Bool :=
  let target := ((4 * m - 1) * (4 * m - 2) + 2) / 3
  let aR := m - 1 - d1 - d2 - d3
  let yR := m - 2 - d1 - d2 - d3
  let nR := aR + yR
  let E_R := aR * yR
  wit.elim
    (if eFixed + E_R + nR * (W1 + W2 + W3) < target then true
     else
       let kn := kneserWinCapR3Gen kwFast m d1 d2 d3 W1 W2 W3
       decide (eFixed + kn.2 + E_R + nR * kn.1 < target))
    fun w =>
      let useKn := w.1; let lam := w.2
      if useKn then
        let kn := kneserWinCapR3Gen kwFast m d1 d2 d3 W1 W2 W3
        let Wcap := kn.1; let eF := eFixed + kn.2
        if lam < 1000 ∨ target ≤ eF ∨ aR = 0 ∨ yR = 0 then false
        else
          let rhs := lam * (target - eF) - (lam - 1000) * E_R
          let c1 := if 1 < rhs then (rhs - 1) / nR else 0
          let c2 := if lam * Wcap + 1 < rhs then (rhs - lam * Wcap - 1) / (nR - 1) else 0
          let C := max c1 c2
          0 < C && runR3Fast m d1 d2 d3 aR yR lam 20 C Wcap W1 W2 W3
      else
        let Wcap := W1 + W2 + W3; let eF := eFixed
        if lam < 1000 ∨ target ≤ eF ∨ aR = 0 ∨ yR = 0 then false
        else
          let rhs := lam * (target - eF) - (lam - 1000) * E_R
          let c1 := if 1 < rhs then (rhs - 1) / nR else 0
          let c2 := if lam * Wcap + 1 < rhs then (rhs - lam * Wcap - 1) / (nR - 1) else 0
          let C := max c1 c2
          0 < C && runR3Fast m d1 d2 d3 aR yR lam 20 C Wcap W1 W2 W3

lemma verifyR3Box_eq_fast (m d1 d2 d3 eFixed W1 W2 W3 : ℕ) (wit : Option (Bool × ℕ)) :
    verifyR3Box m d1 d2 d3 eFixed W1 W2 W3 wit =
    verifyR3BoxFast m d1 d2 d3 eFixed W1 W2 W3 wit := by
  cases wit with
  | none =>
    unfold verifyR3Box verifyR3BoxFast
    dsimp only [Option.elim]
    rw [kneserWinCapR3_eq_fast]
    by_cases h : eFixed + (m - 1 - d1 - d2 - d3) * (m - 2 - d1 - d2 - d3) +
        (m - 1 - d1 - d2 - d3 + (m - 2 - d1 - d2 - d3)) * (W1 + W2 + W3) <
        ((4 * m - 1) * (4 * m - 2) + 2) / 3
    · simp only [h, decide_true, Bool.true_or, ↓reduceIte]
    · simp only [h, decide_false, Bool.false_or, ↓reduceIte]
  | some w =>
    rcases w with ⟨useKn, lam⟩
    unfold verifyR3Box verifyR3BoxFast
    dsimp only [Option.elim]
    rw [kneserWinCapR3_eq_fast]
    cases useKn
    · simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> first | rw [runR3Aux_eq_fast] | rfl
    · simp only [↓reduceIte]
      split_ifs <;> first | rw [runR3Aux_eq_fast] | rfl

/- ### Abstract Residual Specifications (`R1Data`, `R2Data`, `R3Data`) -/

def ValidECBound (eCB : ℕ → ℕ → ℕ → ℕ) (m : ℕ) : Prop :=
  ∀ (d : ℕ) (_hd1 : 1 ≤ d) (_hd_hi : d ≤ 2 * m - 2),
    let L := m + d
    ∀ G : SimpleGraph (Fin (L + 1) ⊕ Fin L),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ i : Fin L, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr i)) →
      (∀ i : Fin L, G.Adj (Sum.inr i) (Sum.inl ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
      (∀ k : ℕ, m ≤ k → k < L → ¬ (cycleGraph (2 * k) ⊑ G)) →
      let S : Finset (Fin L) := Finset.univ.filter fun j : Fin L => G.Adj (Sum.inl ⟨L, by omega⟩) (Sum.inr j)
      let eC := (Finset.univ.filter fun p : Fin L × Fin L => G.Adj (Sum.inl ⟨p.1.val, by omega⟩) (Sum.inr p.2)).card
      eC ≤ eCB m d S.card

def ValidE12Bound (e12B : ℕ → ℕ → ℕ → ℕ) (m : ℕ) : Prop :=
  ∀ (d1 d2 : ℕ) (_hd1 : 1 ≤ d1) (_hd12 : d1 ≤ d2) (_hd_hi : d1 + d2 ≤ 2 * m - 2),
    let L1 := m + d1
    let L2 := m + d2
    ∀ G : SimpleGraph (Fin (L1 + L2) ⊕ Fin (L1 + L2)),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ i : Fin L1, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩)) →
      (∀ i : Fin L1, G.Adj (Sum.inr ⟨i.val, by omega⟩)
        (Sum.inl ⟨(i.val + 1) % L1, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L1); omega⟩)) →
      (∀ i : Fin L2, G.Adj (Sum.inl ⟨L1 + i.val, by omega⟩) (Sum.inr ⟨L1 + i.val, by omega⟩)) →
      (∀ i : Fin L2, G.Adj (Sum.inr ⟨L1 + i.val, by omega⟩)
        (Sum.inl ⟨L1 + (i.val + 1) % L2, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L2); omega⟩)) →
      (∀ k : ℕ, m ≤ k → k < L1 → ¬ (cycleGraph (2 * k) ⊑ G)) →
      (Finset.univ.filter fun p : Fin (L1 + L2) × Fin (L1 + L2) =>
        ((p.1.val < L1 ∧ L1 ≤ p.2.val) ∨ (L1 ≤ p.1.val ∧ p.2.val < L1)) ∧
          G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤ e12B m d1 d2

def R1Data (eCB : ℕ → ℕ → ℕ → ℕ) (m : ℕ) : Prop :=
  ∃ d : ℕ, 1 ≤ d ∧ d ≤ 7 ∧ ∃ W0 : ℕ, W0 ≤ dCSharp m d ∧
  ∃ (R : SimpleGraph (Fin (3 * m - 1 - d) ⊕ Fin (3 * m - 2 - d)))
    (w : Fin (3 * m - 1 - d) ⊕ Fin (3 * m - 2 - d) → ℕ),
    (∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) ∧
    (∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ R)) ∧
    (∀ v, w v ≤ W0) ∧
    (4 * m - 1) * (4 * m - 2) ≤ 3 * (eCB m d W0 +
      (Finset.univ.filter fun p : Fin (3 * m - 1 - d) × Fin (3 * m - 2 - d) =>
        R.Adj (Sum.inl p.1) (Sum.inr p.2)).card + ∑ v, w v) ∧
    (∀ x y, x ≠ y → ∀ k ℓ : ℕ, 3 ≤ k →
      (∀ j : ℕ, j < k → ∃ P : R.Walk x y, P.IsPath ∧ P.length = ℓ + 2 * j ∧ 2 ≤ P.length ∧
        P.length ≤ (if x.isLeft = y.isLeft then 2 * m - 2 else 2 * m - 3)) →
      w y ≤ tradeT m d k (w x)) ∧
    (∀ x y, x ≠ y → x.isLeft = y.isLeft → ∀ a : ℕ, 3 ≤ a → a ≤ m - 1 →
      (∀ j : ℕ, 1 ≤ j → j ≤ a → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) →
      w y ≤ tradeT m d (zhWin m d a) (w x)) ∧
    (∀ x y z, x ≠ y → R.Adj x z → R.Adj y z →
      (d = 1 → 5 * (w x + w y) ≤ 4 * (m + d)) ∧ (d = 2 → 3 * (w x + w y) ≤ 2 * (m + d)))

def R2Data (eCB e12B : ℕ → ℕ → ℕ → ℕ) (m : ℕ) : Prop :=
  ∃ d1 d2 : ℕ, 1 ≤ d1 ∧ d1 ≤ 7 ∧ d1 ≤ d2 ∧ d1 + d2 ≤ 2 * m - 2 ∧
  ∃ W1 W2 : ℕ, W1 ≤ dCSharp m d1 ∧ W2 ≤ dCSharp m d2 ∧ (d1 = d2 → W1 ≤ W2) ∧
  ∃ (R : SimpleGraph (Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2)))
    (w1 w2 : Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2) → ℕ),
    (∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) ∧
    (∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ R)) ∧
    (∀ v, w1 v ≤ W1 ∧ w2 v ≤ W2) ∧
    (4 * m - 1) * (4 * m - 2) ≤ 3 * (eCB m d1 W1 + eCB m d2 W2 +
      e12EdgeBound e12B m d1 d2 W1 W2 +
      (Finset.univ.filter fun p : Fin (2 * m - 1 - d1 - d2) × Fin (2 * m - 2 - d1 - d2) =>
        R.Adj (Sum.inl p.1) (Sum.inr p.2)).card + ∑ v, (w1 v + w2 v)) ∧
    (∀ x y, x ≠ y → ∀ k ℓ : ℕ, 3 ≤ k →
      (∀ j : ℕ, j < k → ∃ P : R.Walk x y, P.IsPath ∧ P.length = ℓ + 2 * j ∧ 2 ≤ P.length ∧
        P.length ≤ (if x.isLeft = y.isLeft then 2 * m - 2 else 2 * m - 3)) →
      w1 y ≤ tradeT m d1 k (w1 x) ∧ w2 y ≤ tradeT m d2 k (w2 x)) ∧
    (∀ x y z, x ≠ y → R.Adj x z → R.Adj y z →
      (d1 = 1 → 5 * (w1 x + w1 y) ≤ 4 * (m + d1)) ∧ (d1 = 2 → 3 * (w1 x + w1 y) ≤ 2 * (m + d1)) ∧
      (d2 = 1 → 5 * (w2 x + w2 y) ≤ 4 * (m + d2)) ∧ (d2 = 2 → 3 * (w2 x + w2 y) ≤ 2 * (m + d2))) ∧
    (∀ x y, x ≠ y → x.isLeft = y.isLeft →
      1 ≤ w1 x → 1 ≤ w1 y → 1 ≤ w2 x → 1 ≤ w2 y →
      kappaWin m d1 (w1 x) (w1 y) + kappaWin m d2 (w2 x) (w2 y) ≤ m - 3)

def R3Data (eCB e12B : ℕ → ℕ → ℕ → ℕ) (m : ℕ) : Prop :=
  ∃ d1 d2 d3 : ℕ, 1 ≤ d1 ∧ d1 ≤ 7 ∧ d1 ≤ d2 ∧ d2 ≤ d3 ∧ d1 + d2 + d3 ≤ m - 2 ∧
  ∃ W1 W2 W3 : ℕ, W1 ≤ dCSharp m d1 ∧ W2 ≤ dCSharp m d2 ∧ W3 ≤ dCSharp m d3 ∧
    (d1 = d2 → W1 ≤ W2) ∧ (d2 = d3 → W2 ≤ W3) ∧
  ∃ (R : SimpleGraph (Fin (m - 1 - d1 - d2 - d3) ⊕ Fin (m - 2 - d1 - d2 - d3)))
    (w1 w2 w3 : Fin (m - 1 - d1 - d2 - d3) ⊕ Fin (m - 2 - d1 - d2 - d3) → ℕ),
    (∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) ∧
    (∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ R)) ∧
    (∀ v, w1 v ≤ W1 ∧ w2 v ≤ W2 ∧ w3 v ≤ W3) ∧
    (4 * m - 1) * (4 * m - 2) ≤ 3 * (eCB m d1 W1 + eCB m d2 W2 + eCB m d3 W3 +
      e12EdgeBound e12B m d1 d2 W1 W2 + e12EdgeBound e12B m d1 d3 W1 W3 + e12EdgeBound e12B m d2 d3 W2 W3 +
      (Finset.univ.filter fun p : Fin (m - 1 - d1 - d2 - d3) × Fin (m - 2 - d1 - d2 - d3) =>
        R.Adj (Sum.inl p.1) (Sum.inr p.2)).card + ∑ v, (w1 v + w2 v + w3 v)) ∧
    (∀ x y, x ≠ y → ∀ k ℓ : ℕ, 3 ≤ k →
      (∀ j : ℕ, j < k → ∃ P : R.Walk x y, P.IsPath ∧ P.length = ℓ + 2 * j ∧ 2 ≤ P.length ∧
        P.length ≤ (if x.isLeft = y.isLeft then 2 * m - 4 else 2 * m - 3)) →
      w1 y ≤ tradeT m d1 k (w1 x) ∧ w2 y ≤ tradeT m d2 k (w2 x) ∧ w3 y ≤ tradeT m d3 k (w3 x)) ∧
    (∀ x y, x ≠ y → x.isLeft = y.isLeft →
      (1 ≤ w1 x → 1 ≤ w1 y → 1 ≤ w2 x → 1 ≤ w2 y →
        kappaWin m d1 (w1 x) (w1 y) + kappaWin m d2 (w2 x) (w2 y) ≤ m - 3) ∧
      (1 ≤ w1 x → 1 ≤ w1 y → 1 ≤ w3 x → 1 ≤ w3 y →
        kappaWin m d1 (w1 x) (w1 y) + kappaWin m d3 (w3 x) (w3 y) ≤ m - 3) ∧
      (1 ≤ w2 x → 1 ≤ w2 y → 1 ≤ w3 x → 1 ≤ w3 y →
        kappaWin m d2 (w2 x) (w2 y) + kappaWin m d3 (w3 x) (w3 y) ≤ m - 3))


def r3CoarseTbl : List ((ℕ × ℕ × ℕ × ℕ) × (Bool × ℕ)) := [
  ((35, 1, 1, 3), (true, 1000)),
  ((35, 1, 1, 4), (true, 1000)),
  ((35, 1, 1, 5), (true, 1000)),
  ((35, 1, 1, 6), (false, 1000)),
  ((35, 1, 2, 2), (true, 1000)),
  ((35, 1, 2, 3), (false, 1000)),
  ((35, 1, 2, 4), (false, 1000))
]

def r3CoarseWit (m d1 d2 d3 : ℕ) : Option (Bool × ℕ) :=
  if 1 < d1 ∨ 2 < d2 ∨ 6 < d3 then none else (r3CoarseTbl.find? fun e => e.1 == (m, d1, d2, d3)).map Prod.snd

def r3FineIsKnNone (m d1 d2 d3 W1 W2 W3 : ℕ) : Bool :=
  let key := W1 * 400 + W2 * 20 + W3
  if m = 35 ∧ d1 = 1 ∧ d2 = 1 ∧ d3 = 1 then [2338,2357,2358,2378,2657,2658,2676,2677,2678,2695,2696,2697,2698,2715,2716,2717,2718,2736,2737,2738,2757,2758,2778,3015,3036,3117,3136,3137,3157,3158,3178].contains key
  else if m = 35 ∧ d1 = 1 ∧ d2 = 1 ∧ d3 = 2 then [3073,3092,3093,3094,3111,3112,3113,3114,3131,3132,3133,3134,3150,3151,3152,3153,3154,3170,3171,3172,3173,3174,3469,3489,3508,3509,4303,4322,4342,4361,4702,4721,4722,4741,4742,4760,4761,5101,5120,5121,5140,5141,5142,5160,5161,5462,5481,5500,5501,5520,5521,5522,5540,5541,5542,5560,5561,5880,5881,5900,5901,5920,5921,5922,5940,5941,5942,5960,5961,5962,6300,6301,6302,6320,6321,6322,6340,6341,6342,6360,6361,6362,6720,6721,6722,6740,6741,6742,6743,6760,6761,6762,7140,7141,7142,7143,7160,7161,7162,7163,7560,7561,7562,7563].contains key
  else false

def r3FineUseKn (m d1 d2 d3 W1 W2 W3 : ℕ) : Bool :=
  let key := W1 * 400 + W2 * 20 + W3
  if m = 35 ∧ d1 = 1 ∧ d2 = 1 ∧ d3 = 1 then [3917,3918,3936,3937,3938,3957,3958,3978,4278,4297,4298,4316,4317,4318,4336,4337,4338,4357,4358,4378,4658,4677,4678,4696,4697,4698,4715,4716,4717,4718,4736,4737,4738,4757,4758,4778,5057,5058,5075,5076,5077,5078,5094,5095,5096,5097,5098,5115,5116,5117,5118,5136,5137,5138,5157,5158,5178,5473,5474,5475,5476,5477,5478,5494,5495,5496,5497,5498,5515,5516,5517,5518,5536,5537,5538,5557,5558,5578,5894,5895,5896,5897,5898,5915,5916,5917,5918,5936,5937,5938,5957,5958,5978,6315,6316,6317,6318,6336,6337,6338,6357,6358,6378,6736,6737,6738,6757,6758,6778,7157,7158,7178,7578].contains key
  else if m = 35 ∧ d1 = 1 ∧ d2 = 1 ∧ d3 = 2 then [4753,4754,4772,4773,4774,5133,5134,5152,5153,5154,5171,5172,5173,5174,5493,5512,5513,5514,5531,5532,5533,5534,5551,5552,5553,5554,5570,5571,5572,5573,5574,5892,5893,5894,5911,5912,5913,5914,5931,5932,5933,5934,5950,5951,5952,5953,5954,5970,5971,5972,5973,5974,6311,6312,6313,6314,6330,6331,6332,6333,6334,6349,6350,6351,6352,6353,6354,6369,6370,6371,6372,6373,6374,6729,6730,6731,6732,6733,6734,6749,6750,6751,6752,6753,6754,6768,6769,6770,6771,6772,6773,6774,7148,7149,7150,7151,7152,7153,7154,7168,7169,7170,7171,7172,7173,7174,7567,7568,7569,7570,7571,7572,7573,7574].contains key
  else false

def r3FineWit (m d1 d2 d3 eFixed W1 W2 W3 : ℕ) : Option (Bool × ℕ) :=
  let target := ((4 * m - 1) * (4 * m - 2) + 2) / 3
  let aR := m - 1 - d1 - d2 - d3
  let yR := m - 2 - d1 - d2 - d3
  let nR := aR + yR
  if eFixed + aR * yR + nR * (W1 + W2 + W3) < target then none
  else if r3FineIsKnNone m d1 d2 d3 W1 W2 W3 then none
  else if r3FineUseKn m d1 d2 d3 W1 W2 W3 then some (true, 1000)
  else some (false, 1000)

def r3IsFine (m d1 d2 d3 : ℕ) : Bool :=
  if m = 35 ∧ d1 = 1 ∧ d2 = 1 ∧ d3 = 1 then true
  else if m = 35 ∧ d1 = 1 ∧ d2 = 1 ∧ d3 = 2 then true
  else false

def checkR3FineW1 (m d1 d2 d3 W1 : ℕ) : Bool :=
  (List.range (dCSharp m d2 + 1)).all fun W2 =>
    if d1 = d2 ∧ W2 < W1 then true
    else
      (List.range (dCSharp m d3 + 1)).all fun W3 =>
        if d2 = d3 ∧ W3 < W2 then true
        else
          let eF := eC21_35 m d1 W1 + eC21_35 m d2 W2 + eC21_35 m d3 W3 +
            e12EdgeBound e12_21_35 m d1 d2 W1 W2 +
            e12EdgeBound e12_21_35 m d1 d3 W1 W3 +
            e12EdgeBound e12_21_35 m d2 d3 W2 W3
          verifyR3BoxFast m d1 d2 d3 eF W1 W2 W3 (r3FineWit m d1 d2 d3 eF W1 W2 W3)

def checkR3ForMD1D2 (m d1 d2 : ℕ) : Bool :=
  if m - 2 < d1 + d2 then true
  else
    (List.range (m - 2 - d1 - d2 + 1 - d2)).all fun j3 =>
      let d3 := d2 + j3
      if !r3IsFine m d1 d2 d3 then
        verifyR3BoxFast m d1 d2 d3
          (eCSharp m d1 + eCSharp m d2 + eCSharp m d3 +
            e12_21_35 m d1 d2 + e12_21_35 m d1 d3 + e12_21_35 m d2 d3)
          (dCSharp m d1) (dCSharp m d2) (dCSharp m d3) (r3CoarseWit m d1 d2 d3)
      else
        (List.range (dCSharp m d1 + 1)).all (checkR3FineW1 m d1 d2 d3)

def checkR3ForMD1 (m d1 : ℕ) : Bool :=
  (List.range (m - 2 - d1 + 1 - d1)).all fun j2 => checkR3ForMD1D2 m d1 (d1 + j2)

def checkAllR3ForM (m : ℕ) : Bool :=
  (List.range 7).all fun j1 => checkR3ForMD1 m (j1 + 1)


lemma all_range_of_forall (n : ℕ) (p : ℕ → Bool) (h : ∀ i < n, p i = true) :
    (List.range n).all p = true := by
  rw [List.all_eq_true]; intro i hi; exact h i (List.mem_range.mp hi)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w0 : checkR3FineW1 35 1 1 2 0 = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w1 : checkR3FineW1 35 1 1 2 1 = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w2 : checkR3FineW1 35 1 1 2 2 = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w3 : checkR3FineW1 35 1 1 2 3 = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w4 : checkR3FineW1 35 1 1 2 4 = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w5_5 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 5 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 5 + eC21_35 35 1 5 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 5 5 + e12EdgeBound e12_21_35 35 1 2 5 W3 + e12EdgeBound e12_21_35 35 1 2 5 W3) 5 5 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 5 + eC21_35 35 1 5 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 5 5 + e12EdgeBound e12_21_35 35 1 2 5 W3 + e12EdgeBound e12_21_35 35 1 2 5 W3) 5 5 W3)) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w5_6 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 6 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 5 + eC21_35 35 1 6 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 5 6 + e12EdgeBound e12_21_35 35 1 2 5 W3 + e12EdgeBound e12_21_35 35 1 2 6 W3) 5 6 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 5 + eC21_35 35 1 6 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 5 6 + e12EdgeBound e12_21_35 35 1 2 5 W3 + e12EdgeBound e12_21_35 35 1 2 6 W3) 5 6 W3)) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w5_7 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 7 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 5 + eC21_35 35 1 7 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 5 7 + e12EdgeBound e12_21_35 35 1 2 5 W3 + e12EdgeBound e12_21_35 35 1 2 7 W3) 5 7 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 5 + eC21_35 35 1 7 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 5 7 + e12EdgeBound e12_21_35 35 1 2 5 W3 + e12EdgeBound e12_21_35 35 1 2 7 W3) 5 7 W3)) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w5_8 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 8 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 5 + eC21_35 35 1 8 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 5 8 + e12EdgeBound e12_21_35 35 1 2 5 W3 + e12EdgeBound e12_21_35 35 1 2 8 W3) 5 8 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 5 + eC21_35 35 1 8 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 5 8 + e12EdgeBound e12_21_35 35 1 2 5 W3 + e12EdgeBound e12_21_35 35 1 2 8 W3) 5 8 W3)) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w5_9 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 9 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 5 + eC21_35 35 1 9 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 5 9 + e12EdgeBound e12_21_35 35 1 2 5 W3 + e12EdgeBound e12_21_35 35 1 2 9 W3) 5 9 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 5 + eC21_35 35 1 9 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 5 9 + e12EdgeBound e12_21_35 35 1 2 5 W3 + e12EdgeBound e12_21_35 35 1 2 9 W3) 5 9 W3)) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w5_10 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 10 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 5 + eC21_35 35 1 10 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 5 10 + e12EdgeBound e12_21_35 35 1 2 5 W3 + e12EdgeBound e12_21_35 35 1 2 10 W3) 5 10 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 5 + eC21_35 35 1 10 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 5 10 + e12EdgeBound e12_21_35 35 1 2 5 W3 + e12EdgeBound e12_21_35 35 1 2 10 W3) 5 10 W3)) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w5_11 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 11 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 5 + eC21_35 35 1 11 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 5 11 + e12EdgeBound e12_21_35 35 1 2 5 W3 + e12EdgeBound e12_21_35 35 1 2 11 W3) 5 11 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 5 + eC21_35 35 1 11 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 5 11 + e12EdgeBound e12_21_35 35 1 2 5 W3 + e12EdgeBound e12_21_35 35 1 2 11 W3) 5 11 W3)) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w5_12 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 12 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 5 + eC21_35 35 1 12 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 5 12 + e12EdgeBound e12_21_35 35 1 2 5 W3 + e12EdgeBound e12_21_35 35 1 2 12 W3) 5 12 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 5 + eC21_35 35 1 12 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 5 12 + e12EdgeBound e12_21_35 35 1 2 5 W3 + e12EdgeBound e12_21_35 35 1 2 12 W3) 5 12 W3)) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w5_13 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 13 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 5 + eC21_35 35 1 13 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 5 13 + e12EdgeBound e12_21_35 35 1 2 5 W3 + e12EdgeBound e12_21_35 35 1 2 13 W3) 5 13 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 5 + eC21_35 35 1 13 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 5 13 + e12EdgeBound e12_21_35 35 1 2 5 W3 + e12EdgeBound e12_21_35 35 1 2 13 W3) 5 13 W3)) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w5_14 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 14 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 5 + eC21_35 35 1 14 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 5 14 + e12EdgeBound e12_21_35 35 1 2 5 W3 + e12EdgeBound e12_21_35 35 1 2 14 W3) 5 14 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 5 + eC21_35 35 1 14 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 5 14 + e12EdgeBound e12_21_35 35 1 2 5 W3 + e12EdgeBound e12_21_35 35 1 2 14 W3) 5 14 W3)) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w5_15 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 15 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 5 + eC21_35 35 1 15 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 5 15 + e12EdgeBound e12_21_35 35 1 2 5 W3 + e12EdgeBound e12_21_35 35 1 2 15 W3) 5 15 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 5 + eC21_35 35 1 15 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 5 15 + e12EdgeBound e12_21_35 35 1 2 5 W3 + e12EdgeBound e12_21_35 35 1 2 15 W3) 5 15 W3)) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w5_16 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 16 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 5 + eC21_35 35 1 16 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 5 16 + e12EdgeBound e12_21_35 35 1 2 5 W3 + e12EdgeBound e12_21_35 35 1 2 16 W3) 5 16 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 5 + eC21_35 35 1 16 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 5 16 + e12EdgeBound e12_21_35 35 1 2 5 W3 + e12EdgeBound e12_21_35 35 1 2 16 W3) 5 16 W3)) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w5_17 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 17 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 5 + eC21_35 35 1 17 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 5 17 + e12EdgeBound e12_21_35 35 1 2 5 W3 + e12EdgeBound e12_21_35 35 1 2 17 W3) 5 17 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 5 + eC21_35 35 1 17 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 5 17 + e12EdgeBound e12_21_35 35 1 2 5 W3 + e12EdgeBound e12_21_35 35 1 2 17 W3) 5 17 W3)) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w5_18 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 18 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 5 + eC21_35 35 1 18 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 5 18 + e12EdgeBound e12_21_35 35 1 2 5 W3 + e12EdgeBound e12_21_35 35 1 2 18 W3) 5 18 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 5 + eC21_35 35 1 18 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 5 18 + e12EdgeBound e12_21_35 35 1 2 5 W3 + e12EdgeBound e12_21_35 35 1 2 18 W3) 5 18 W3)) = true := by decide
lemma r3f_35_1_1_2_w5 : checkR3FineW1 35 1 1 2 5 = true := by
  unfold checkR3FineW1; apply all_range_of_forall; intro W2 hW2; have hW2' : W2 < 19 := hW2; interval_cases W2
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · simp only [show ¬ (1 = 1 ∧ 5 < 5) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w5_5
  · simp only [show ¬ (1 = 1 ∧ 6 < 5) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w5_6
  · simp only [show ¬ (1 = 1 ∧ 7 < 5) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w5_7
  · simp only [show ¬ (1 = 1 ∧ 8 < 5) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w5_8
  · simp only [show ¬ (1 = 1 ∧ 9 < 5) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w5_9
  · simp only [show ¬ (1 = 1 ∧ 10 < 5) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w5_10
  · simp only [show ¬ (1 = 1 ∧ 11 < 5) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w5_11
  · simp only [show ¬ (1 = 1 ∧ 12 < 5) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w5_12
  · simp only [show ¬ (1 = 1 ∧ 13 < 5) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w5_13
  · simp only [show ¬ (1 = 1 ∧ 14 < 5) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w5_14
  · simp only [show ¬ (1 = 1 ∧ 15 < 5) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w5_15
  · simp only [show ¬ (1 = 1 ∧ 16 < 5) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w5_16
  · simp only [show ¬ (1 = 1 ∧ 17 < 5) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w5_17
  · simp only [show ¬ (1 = 1 ∧ 18 < 5) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w5_18
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w6_6 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 6 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 6 + eC21_35 35 1 6 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 6 6 + e12EdgeBound e12_21_35 35 1 2 6 W3 + e12EdgeBound e12_21_35 35 1 2 6 W3) 6 6 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 6 + eC21_35 35 1 6 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 6 6 + e12EdgeBound e12_21_35 35 1 2 6 W3 + e12EdgeBound e12_21_35 35 1 2 6 W3) 6 6 W3)) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w6_7 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 7 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 6 + eC21_35 35 1 7 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 6 7 + e12EdgeBound e12_21_35 35 1 2 6 W3 + e12EdgeBound e12_21_35 35 1 2 7 W3) 6 7 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 6 + eC21_35 35 1 7 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 6 7 + e12EdgeBound e12_21_35 35 1 2 6 W3 + e12EdgeBound e12_21_35 35 1 2 7 W3) 6 7 W3)) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w6_8 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 8 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 6 + eC21_35 35 1 8 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 6 8 + e12EdgeBound e12_21_35 35 1 2 6 W3 + e12EdgeBound e12_21_35 35 1 2 8 W3) 6 8 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 6 + eC21_35 35 1 8 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 6 8 + e12EdgeBound e12_21_35 35 1 2 6 W3 + e12EdgeBound e12_21_35 35 1 2 8 W3) 6 8 W3)) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w6_9 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 9 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 6 + eC21_35 35 1 9 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 6 9 + e12EdgeBound e12_21_35 35 1 2 6 W3 + e12EdgeBound e12_21_35 35 1 2 9 W3) 6 9 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 6 + eC21_35 35 1 9 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 6 9 + e12EdgeBound e12_21_35 35 1 2 6 W3 + e12EdgeBound e12_21_35 35 1 2 9 W3) 6 9 W3)) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w6_10 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 10 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 6 + eC21_35 35 1 10 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 6 10 + e12EdgeBound e12_21_35 35 1 2 6 W3 + e12EdgeBound e12_21_35 35 1 2 10 W3) 6 10 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 6 + eC21_35 35 1 10 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 6 10 + e12EdgeBound e12_21_35 35 1 2 6 W3 + e12EdgeBound e12_21_35 35 1 2 10 W3) 6 10 W3)) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w6_11 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 11 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 6 + eC21_35 35 1 11 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 6 11 + e12EdgeBound e12_21_35 35 1 2 6 W3 + e12EdgeBound e12_21_35 35 1 2 11 W3) 6 11 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 6 + eC21_35 35 1 11 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 6 11 + e12EdgeBound e12_21_35 35 1 2 6 W3 + e12EdgeBound e12_21_35 35 1 2 11 W3) 6 11 W3)) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w6_12 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 12 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 6 + eC21_35 35 1 12 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 6 12 + e12EdgeBound e12_21_35 35 1 2 6 W3 + e12EdgeBound e12_21_35 35 1 2 12 W3) 6 12 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 6 + eC21_35 35 1 12 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 6 12 + e12EdgeBound e12_21_35 35 1 2 6 W3 + e12EdgeBound e12_21_35 35 1 2 12 W3) 6 12 W3)) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w6_13 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 13 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 6 + eC21_35 35 1 13 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 6 13 + e12EdgeBound e12_21_35 35 1 2 6 W3 + e12EdgeBound e12_21_35 35 1 2 13 W3) 6 13 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 6 + eC21_35 35 1 13 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 6 13 + e12EdgeBound e12_21_35 35 1 2 6 W3 + e12EdgeBound e12_21_35 35 1 2 13 W3) 6 13 W3)) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w6_14 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 14 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 6 + eC21_35 35 1 14 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 6 14 + e12EdgeBound e12_21_35 35 1 2 6 W3 + e12EdgeBound e12_21_35 35 1 2 14 W3) 6 14 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 6 + eC21_35 35 1 14 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 6 14 + e12EdgeBound e12_21_35 35 1 2 6 W3 + e12EdgeBound e12_21_35 35 1 2 14 W3) 6 14 W3)) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w6_15 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 15 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 6 + eC21_35 35 1 15 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 6 15 + e12EdgeBound e12_21_35 35 1 2 6 W3 + e12EdgeBound e12_21_35 35 1 2 15 W3) 6 15 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 6 + eC21_35 35 1 15 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 6 15 + e12EdgeBound e12_21_35 35 1 2 6 W3 + e12EdgeBound e12_21_35 35 1 2 15 W3) 6 15 W3)) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w6_16 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 16 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 6 + eC21_35 35 1 16 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 6 16 + e12EdgeBound e12_21_35 35 1 2 6 W3 + e12EdgeBound e12_21_35 35 1 2 16 W3) 6 16 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 6 + eC21_35 35 1 16 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 6 16 + e12EdgeBound e12_21_35 35 1 2 6 W3 + e12EdgeBound e12_21_35 35 1 2 16 W3) 6 16 W3)) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w6_17 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 17 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 6 + eC21_35 35 1 17 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 6 17 + e12EdgeBound e12_21_35 35 1 2 6 W3 + e12EdgeBound e12_21_35 35 1 2 17 W3) 6 17 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 6 + eC21_35 35 1 17 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 6 17 + e12EdgeBound e12_21_35 35 1 2 6 W3 + e12EdgeBound e12_21_35 35 1 2 17 W3) 6 17 W3)) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w6_18 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 18 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 6 + eC21_35 35 1 18 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 6 18 + e12EdgeBound e12_21_35 35 1 2 6 W3 + e12EdgeBound e12_21_35 35 1 2 18 W3) 6 18 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 6 + eC21_35 35 1 18 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 6 18 + e12EdgeBound e12_21_35 35 1 2 6 W3 + e12EdgeBound e12_21_35 35 1 2 18 W3) 6 18 W3)) = true := by decide
lemma r3f_35_1_1_2_w6 : checkR3FineW1 35 1 1 2 6 = true := by
  unfold checkR3FineW1; apply all_range_of_forall; intro W2 hW2; have hW2' : W2 < 19 := hW2; interval_cases W2
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · simp only [show ¬ (1 = 1 ∧ 6 < 6) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w6_6
  · simp only [show ¬ (1 = 1 ∧ 7 < 6) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w6_7
  · simp only [show ¬ (1 = 1 ∧ 8 < 6) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w6_8
  · simp only [show ¬ (1 = 1 ∧ 9 < 6) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w6_9
  · simp only [show ¬ (1 = 1 ∧ 10 < 6) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w6_10
  · simp only [show ¬ (1 = 1 ∧ 11 < 6) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w6_11
  · simp only [show ¬ (1 = 1 ∧ 12 < 6) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w6_12
  · simp only [show ¬ (1 = 1 ∧ 13 < 6) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w6_13
  · simp only [show ¬ (1 = 1 ∧ 14 < 6) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w6_14
  · simp only [show ¬ (1 = 1 ∧ 15 < 6) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w6_15
  · simp only [show ¬ (1 = 1 ∧ 16 < 6) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w6_16
  · simp only [show ¬ (1 = 1 ∧ 17 < 6) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w6_17
  · simp only [show ¬ (1 = 1 ∧ 18 < 6) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w6_18
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w7_7 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 7 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 7 + eC21_35 35 1 7 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 7 7 + e12EdgeBound e12_21_35 35 1 2 7 W3 + e12EdgeBound e12_21_35 35 1 2 7 W3) 7 7 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 7 + eC21_35 35 1 7 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 7 7 + e12EdgeBound e12_21_35 35 1 2 7 W3 + e12EdgeBound e12_21_35 35 1 2 7 W3) 7 7 W3)) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w7_8 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 8 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 7 + eC21_35 35 1 8 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 7 8 + e12EdgeBound e12_21_35 35 1 2 7 W3 + e12EdgeBound e12_21_35 35 1 2 8 W3) 7 8 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 7 + eC21_35 35 1 8 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 7 8 + e12EdgeBound e12_21_35 35 1 2 7 W3 + e12EdgeBound e12_21_35 35 1 2 8 W3) 7 8 W3)) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w7_9 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 9 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 7 + eC21_35 35 1 9 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 7 9 + e12EdgeBound e12_21_35 35 1 2 7 W3 + e12EdgeBound e12_21_35 35 1 2 9 W3) 7 9 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 7 + eC21_35 35 1 9 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 7 9 + e12EdgeBound e12_21_35 35 1 2 7 W3 + e12EdgeBound e12_21_35 35 1 2 9 W3) 7 9 W3)) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w7_10 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 10 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 7 + eC21_35 35 1 10 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 7 10 + e12EdgeBound e12_21_35 35 1 2 7 W3 + e12EdgeBound e12_21_35 35 1 2 10 W3) 7 10 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 7 + eC21_35 35 1 10 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 7 10 + e12EdgeBound e12_21_35 35 1 2 7 W3 + e12EdgeBound e12_21_35 35 1 2 10 W3) 7 10 W3)) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w7_11 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 11 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 7 + eC21_35 35 1 11 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 7 11 + e12EdgeBound e12_21_35 35 1 2 7 W3 + e12EdgeBound e12_21_35 35 1 2 11 W3) 7 11 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 7 + eC21_35 35 1 11 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 7 11 + e12EdgeBound e12_21_35 35 1 2 7 W3 + e12EdgeBound e12_21_35 35 1 2 11 W3) 7 11 W3)) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w7_12 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 12 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 7 + eC21_35 35 1 12 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 7 12 + e12EdgeBound e12_21_35 35 1 2 7 W3 + e12EdgeBound e12_21_35 35 1 2 12 W3) 7 12 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 7 + eC21_35 35 1 12 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 7 12 + e12EdgeBound e12_21_35 35 1 2 7 W3 + e12EdgeBound e12_21_35 35 1 2 12 W3) 7 12 W3)) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w7_13 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 13 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 7 + eC21_35 35 1 13 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 7 13 + e12EdgeBound e12_21_35 35 1 2 7 W3 + e12EdgeBound e12_21_35 35 1 2 13 W3) 7 13 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 7 + eC21_35 35 1 13 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 7 13 + e12EdgeBound e12_21_35 35 1 2 7 W3 + e12EdgeBound e12_21_35 35 1 2 13 W3) 7 13 W3)) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w7_14 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 14 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 7 + eC21_35 35 1 14 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 7 14 + e12EdgeBound e12_21_35 35 1 2 7 W3 + e12EdgeBound e12_21_35 35 1 2 14 W3) 7 14 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 7 + eC21_35 35 1 14 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 7 14 + e12EdgeBound e12_21_35 35 1 2 7 W3 + e12EdgeBound e12_21_35 35 1 2 14 W3) 7 14 W3)) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w7_15 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 15 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 7 + eC21_35 35 1 15 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 7 15 + e12EdgeBound e12_21_35 35 1 2 7 W3 + e12EdgeBound e12_21_35 35 1 2 15 W3) 7 15 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 7 + eC21_35 35 1 15 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 7 15 + e12EdgeBound e12_21_35 35 1 2 7 W3 + e12EdgeBound e12_21_35 35 1 2 15 W3) 7 15 W3)) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w7_16 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 16 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 7 + eC21_35 35 1 16 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 7 16 + e12EdgeBound e12_21_35 35 1 2 7 W3 + e12EdgeBound e12_21_35 35 1 2 16 W3) 7 16 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 7 + eC21_35 35 1 16 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 7 16 + e12EdgeBound e12_21_35 35 1 2 7 W3 + e12EdgeBound e12_21_35 35 1 2 16 W3) 7 16 W3)) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w7_17 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 17 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 7 + eC21_35 35 1 17 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 7 17 + e12EdgeBound e12_21_35 35 1 2 7 W3 + e12EdgeBound e12_21_35 35 1 2 17 W3) 7 17 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 7 + eC21_35 35 1 17 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 7 17 + e12EdgeBound e12_21_35 35 1 2 7 W3 + e12EdgeBound e12_21_35 35 1 2 17 W3) 7 17 W3)) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w7_18 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 18 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 7 + eC21_35 35 1 18 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 7 18 + e12EdgeBound e12_21_35 35 1 2 7 W3 + e12EdgeBound e12_21_35 35 1 2 18 W3) 7 18 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 7 + eC21_35 35 1 18 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 7 18 + e12EdgeBound e12_21_35 35 1 2 7 W3 + e12EdgeBound e12_21_35 35 1 2 18 W3) 7 18 W3)) = true := by decide
lemma r3f_35_1_1_2_w7 : checkR3FineW1 35 1 1 2 7 = true := by
  unfold checkR3FineW1; apply all_range_of_forall; intro W2 hW2; have hW2' : W2 < 19 := hW2; interval_cases W2
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · simp only [show ¬ (1 = 1 ∧ 7 < 7) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w7_7
  · simp only [show ¬ (1 = 1 ∧ 8 < 7) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w7_8
  · simp only [show ¬ (1 = 1 ∧ 9 < 7) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w7_9
  · simp only [show ¬ (1 = 1 ∧ 10 < 7) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w7_10
  · simp only [show ¬ (1 = 1 ∧ 11 < 7) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w7_11
  · simp only [show ¬ (1 = 1 ∧ 12 < 7) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w7_12
  · simp only [show ¬ (1 = 1 ∧ 13 < 7) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w7_13
  · simp only [show ¬ (1 = 1 ∧ 14 < 7) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w7_14
  · simp only [show ¬ (1 = 1 ∧ 15 < 7) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w7_15
  · simp only [show ¬ (1 = 1 ∧ 16 < 7) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w7_16
  · simp only [show ¬ (1 = 1 ∧ 17 < 7) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w7_17
  · simp only [show ¬ (1 = 1 ∧ 18 < 7) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w7_18
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w8_8 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 8 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 8 + eC21_35 35 1 8 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 8 8 + e12EdgeBound e12_21_35 35 1 2 8 W3 + e12EdgeBound e12_21_35 35 1 2 8 W3) 8 8 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 8 + eC21_35 35 1 8 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 8 8 + e12EdgeBound e12_21_35 35 1 2 8 W3 + e12EdgeBound e12_21_35 35 1 2 8 W3) 8 8 W3)) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w8_9 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 9 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 8 + eC21_35 35 1 9 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 8 9 + e12EdgeBound e12_21_35 35 1 2 8 W3 + e12EdgeBound e12_21_35 35 1 2 9 W3) 8 9 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 8 + eC21_35 35 1 9 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 8 9 + e12EdgeBound e12_21_35 35 1 2 8 W3 + e12EdgeBound e12_21_35 35 1 2 9 W3) 8 9 W3)) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w8_10 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 10 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 8 + eC21_35 35 1 10 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 8 10 + e12EdgeBound e12_21_35 35 1 2 8 W3 + e12EdgeBound e12_21_35 35 1 2 10 W3) 8 10 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 8 + eC21_35 35 1 10 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 8 10 + e12EdgeBound e12_21_35 35 1 2 8 W3 + e12EdgeBound e12_21_35 35 1 2 10 W3) 8 10 W3)) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w8_11 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 11 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 8 + eC21_35 35 1 11 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 8 11 + e12EdgeBound e12_21_35 35 1 2 8 W3 + e12EdgeBound e12_21_35 35 1 2 11 W3) 8 11 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 8 + eC21_35 35 1 11 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 8 11 + e12EdgeBound e12_21_35 35 1 2 8 W3 + e12EdgeBound e12_21_35 35 1 2 11 W3) 8 11 W3)) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w8_12 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 12 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 8 + eC21_35 35 1 12 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 8 12 + e12EdgeBound e12_21_35 35 1 2 8 W3 + e12EdgeBound e12_21_35 35 1 2 12 W3) 8 12 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 8 + eC21_35 35 1 12 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 8 12 + e12EdgeBound e12_21_35 35 1 2 8 W3 + e12EdgeBound e12_21_35 35 1 2 12 W3) 8 12 W3)) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w8_13 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 13 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 8 + eC21_35 35 1 13 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 8 13 + e12EdgeBound e12_21_35 35 1 2 8 W3 + e12EdgeBound e12_21_35 35 1 2 13 W3) 8 13 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 8 + eC21_35 35 1 13 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 8 13 + e12EdgeBound e12_21_35 35 1 2 8 W3 + e12EdgeBound e12_21_35 35 1 2 13 W3) 8 13 W3)) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w8_14 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 14 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 8 + eC21_35 35 1 14 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 8 14 + e12EdgeBound e12_21_35 35 1 2 8 W3 + e12EdgeBound e12_21_35 35 1 2 14 W3) 8 14 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 8 + eC21_35 35 1 14 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 8 14 + e12EdgeBound e12_21_35 35 1 2 8 W3 + e12EdgeBound e12_21_35 35 1 2 14 W3) 8 14 W3)) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w8_15 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 15 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 8 + eC21_35 35 1 15 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 8 15 + e12EdgeBound e12_21_35 35 1 2 8 W3 + e12EdgeBound e12_21_35 35 1 2 15 W3) 8 15 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 8 + eC21_35 35 1 15 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 8 15 + e12EdgeBound e12_21_35 35 1 2 8 W3 + e12EdgeBound e12_21_35 35 1 2 15 W3) 8 15 W3)) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w8_16 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 16 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 8 + eC21_35 35 1 16 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 8 16 + e12EdgeBound e12_21_35 35 1 2 8 W3 + e12EdgeBound e12_21_35 35 1 2 16 W3) 8 16 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 8 + eC21_35 35 1 16 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 8 16 + e12EdgeBound e12_21_35 35 1 2 8 W3 + e12EdgeBound e12_21_35 35 1 2 16 W3) 8 16 W3)) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w8_17 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 17 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 8 + eC21_35 35 1 17 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 8 17 + e12EdgeBound e12_21_35 35 1 2 8 W3 + e12EdgeBound e12_21_35 35 1 2 17 W3) 8 17 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 8 + eC21_35 35 1 17 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 8 17 + e12EdgeBound e12_21_35 35 1 2 8 W3 + e12EdgeBound e12_21_35 35 1 2 17 W3) 8 17 W3)) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w8_18 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 18 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 8 + eC21_35 35 1 18 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 8 18 + e12EdgeBound e12_21_35 35 1 2 8 W3 + e12EdgeBound e12_21_35 35 1 2 18 W3) 8 18 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 8 + eC21_35 35 1 18 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 8 18 + e12EdgeBound e12_21_35 35 1 2 8 W3 + e12EdgeBound e12_21_35 35 1 2 18 W3) 8 18 W3)) = true := by decide
lemma r3f_35_1_1_2_w8 : checkR3FineW1 35 1 1 2 8 = true := by
  unfold checkR3FineW1; apply all_range_of_forall; intro W2 hW2; have hW2' : W2 < 19 := hW2; interval_cases W2
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · simp only [show ¬ (1 = 1 ∧ 8 < 8) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w8_8
  · simp only [show ¬ (1 = 1 ∧ 9 < 8) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w8_9
  · simp only [show ¬ (1 = 1 ∧ 10 < 8) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w8_10
  · simp only [show ¬ (1 = 1 ∧ 11 < 8) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w8_11
  · simp only [show ¬ (1 = 1 ∧ 12 < 8) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w8_12
  · simp only [show ¬ (1 = 1 ∧ 13 < 8) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w8_13
  · simp only [show ¬ (1 = 1 ∧ 14 < 8) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w8_14
  · simp only [show ¬ (1 = 1 ∧ 15 < 8) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w8_15
  · simp only [show ¬ (1 = 1 ∧ 16 < 8) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w8_16
  · simp only [show ¬ (1 = 1 ∧ 17 < 8) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w8_17
  · simp only [show ¬ (1 = 1 ∧ 18 < 8) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w8_18
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w9_9 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 9 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 9 + eC21_35 35 1 9 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 9 9 + e12EdgeBound e12_21_35 35 1 2 9 W3 + e12EdgeBound e12_21_35 35 1 2 9 W3) 9 9 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 9 + eC21_35 35 1 9 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 9 9 + e12EdgeBound e12_21_35 35 1 2 9 W3 + e12EdgeBound e12_21_35 35 1 2 9 W3) 9 9 W3)) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w9_10 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 10 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 9 + eC21_35 35 1 10 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 9 10 + e12EdgeBound e12_21_35 35 1 2 9 W3 + e12EdgeBound e12_21_35 35 1 2 10 W3) 9 10 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 9 + eC21_35 35 1 10 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 9 10 + e12EdgeBound e12_21_35 35 1 2 9 W3 + e12EdgeBound e12_21_35 35 1 2 10 W3) 9 10 W3)) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w9_11 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 11 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 9 + eC21_35 35 1 11 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 9 11 + e12EdgeBound e12_21_35 35 1 2 9 W3 + e12EdgeBound e12_21_35 35 1 2 11 W3) 9 11 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 9 + eC21_35 35 1 11 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 9 11 + e12EdgeBound e12_21_35 35 1 2 9 W3 + e12EdgeBound e12_21_35 35 1 2 11 W3) 9 11 W3)) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w9_12 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 12 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 9 + eC21_35 35 1 12 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 9 12 + e12EdgeBound e12_21_35 35 1 2 9 W3 + e12EdgeBound e12_21_35 35 1 2 12 W3) 9 12 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 9 + eC21_35 35 1 12 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 9 12 + e12EdgeBound e12_21_35 35 1 2 9 W3 + e12EdgeBound e12_21_35 35 1 2 12 W3) 9 12 W3)) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w9_13 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 13 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 9 + eC21_35 35 1 13 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 9 13 + e12EdgeBound e12_21_35 35 1 2 9 W3 + e12EdgeBound e12_21_35 35 1 2 13 W3) 9 13 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 9 + eC21_35 35 1 13 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 9 13 + e12EdgeBound e12_21_35 35 1 2 9 W3 + e12EdgeBound e12_21_35 35 1 2 13 W3) 9 13 W3)) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w9_14 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 14 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 9 + eC21_35 35 1 14 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 9 14 + e12EdgeBound e12_21_35 35 1 2 9 W3 + e12EdgeBound e12_21_35 35 1 2 14 W3) 9 14 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 9 + eC21_35 35 1 14 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 9 14 + e12EdgeBound e12_21_35 35 1 2 9 W3 + e12EdgeBound e12_21_35 35 1 2 14 W3) 9 14 W3)) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w9_15 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 15 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 9 + eC21_35 35 1 15 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 9 15 + e12EdgeBound e12_21_35 35 1 2 9 W3 + e12EdgeBound e12_21_35 35 1 2 15 W3) 9 15 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 9 + eC21_35 35 1 15 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 9 15 + e12EdgeBound e12_21_35 35 1 2 9 W3 + e12EdgeBound e12_21_35 35 1 2 15 W3) 9 15 W3)) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w9_16 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 16 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 9 + eC21_35 35 1 16 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 9 16 + e12EdgeBound e12_21_35 35 1 2 9 W3 + e12EdgeBound e12_21_35 35 1 2 16 W3) 9 16 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 9 + eC21_35 35 1 16 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 9 16 + e12EdgeBound e12_21_35 35 1 2 9 W3 + e12EdgeBound e12_21_35 35 1 2 16 W3) 9 16 W3)) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w9_17 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 17 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 9 + eC21_35 35 1 17 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 9 17 + e12EdgeBound e12_21_35 35 1 2 9 W3 + e12EdgeBound e12_21_35 35 1 2 17 W3) 9 17 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 9 + eC21_35 35 1 17 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 9 17 + e12EdgeBound e12_21_35 35 1 2 9 W3 + e12EdgeBound e12_21_35 35 1 2 17 W3) 9 17 W3)) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w9_18 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 18 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 9 + eC21_35 35 1 18 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 9 18 + e12EdgeBound e12_21_35 35 1 2 9 W3 + e12EdgeBound e12_21_35 35 1 2 18 W3) 9 18 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 9 + eC21_35 35 1 18 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 9 18 + e12EdgeBound e12_21_35 35 1 2 9 W3 + e12EdgeBound e12_21_35 35 1 2 18 W3) 9 18 W3)) = true := by decide
lemma r3f_35_1_1_2_w9 : checkR3FineW1 35 1 1 2 9 = true := by
  unfold checkR3FineW1; apply all_range_of_forall; intro W2 hW2; have hW2' : W2 < 19 := hW2; interval_cases W2
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · simp only [show ¬ (1 = 1 ∧ 9 < 9) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w9_9
  · simp only [show ¬ (1 = 1 ∧ 10 < 9) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w9_10
  · simp only [show ¬ (1 = 1 ∧ 11 < 9) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w9_11
  · simp only [show ¬ (1 = 1 ∧ 12 < 9) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w9_12
  · simp only [show ¬ (1 = 1 ∧ 13 < 9) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w9_13
  · simp only [show ¬ (1 = 1 ∧ 14 < 9) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w9_14
  · simp only [show ¬ (1 = 1 ∧ 15 < 9) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w9_15
  · simp only [show ¬ (1 = 1 ∧ 16 < 9) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w9_16
  · simp only [show ¬ (1 = 1 ∧ 17 < 9) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w9_17
  · simp only [show ¬ (1 = 1 ∧ 18 < 9) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w9_18
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w10_10 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 10 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 10 + eC21_35 35 1 10 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 10 10 + e12EdgeBound e12_21_35 35 1 2 10 W3 + e12EdgeBound e12_21_35 35 1 2 10 W3) 10 10 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 10 + eC21_35 35 1 10 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 10 10 + e12EdgeBound e12_21_35 35 1 2 10 W3 + e12EdgeBound e12_21_35 35 1 2 10 W3) 10 10 W3)) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w10_11 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 11 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 10 + eC21_35 35 1 11 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 10 11 + e12EdgeBound e12_21_35 35 1 2 10 W3 + e12EdgeBound e12_21_35 35 1 2 11 W3) 10 11 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 10 + eC21_35 35 1 11 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 10 11 + e12EdgeBound e12_21_35 35 1 2 10 W3 + e12EdgeBound e12_21_35 35 1 2 11 W3) 10 11 W3)) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w10_12 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 12 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 10 + eC21_35 35 1 12 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 10 12 + e12EdgeBound e12_21_35 35 1 2 10 W3 + e12EdgeBound e12_21_35 35 1 2 12 W3) 10 12 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 10 + eC21_35 35 1 12 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 10 12 + e12EdgeBound e12_21_35 35 1 2 10 W3 + e12EdgeBound e12_21_35 35 1 2 12 W3) 10 12 W3)) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w10_13 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 13 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 10 + eC21_35 35 1 13 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 10 13 + e12EdgeBound e12_21_35 35 1 2 10 W3 + e12EdgeBound e12_21_35 35 1 2 13 W3) 10 13 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 10 + eC21_35 35 1 13 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 10 13 + e12EdgeBound e12_21_35 35 1 2 10 W3 + e12EdgeBound e12_21_35 35 1 2 13 W3) 10 13 W3)) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w10_14 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 14 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 10 + eC21_35 35 1 14 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 10 14 + e12EdgeBound e12_21_35 35 1 2 10 W3 + e12EdgeBound e12_21_35 35 1 2 14 W3) 10 14 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 10 + eC21_35 35 1 14 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 10 14 + e12EdgeBound e12_21_35 35 1 2 10 W3 + e12EdgeBound e12_21_35 35 1 2 14 W3) 10 14 W3)) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w10_15 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 15 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 10 + eC21_35 35 1 15 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 10 15 + e12EdgeBound e12_21_35 35 1 2 10 W3 + e12EdgeBound e12_21_35 35 1 2 15 W3) 10 15 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 10 + eC21_35 35 1 15 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 10 15 + e12EdgeBound e12_21_35 35 1 2 10 W3 + e12EdgeBound e12_21_35 35 1 2 15 W3) 10 15 W3)) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w10_16 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 16 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 10 + eC21_35 35 1 16 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 10 16 + e12EdgeBound e12_21_35 35 1 2 10 W3 + e12EdgeBound e12_21_35 35 1 2 16 W3) 10 16 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 10 + eC21_35 35 1 16 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 10 16 + e12EdgeBound e12_21_35 35 1 2 10 W3 + e12EdgeBound e12_21_35 35 1 2 16 W3) 10 16 W3)) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w10_17 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 17 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 10 + eC21_35 35 1 17 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 10 17 + e12EdgeBound e12_21_35 35 1 2 10 W3 + e12EdgeBound e12_21_35 35 1 2 17 W3) 10 17 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 10 + eC21_35 35 1 17 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 10 17 + e12EdgeBound e12_21_35 35 1 2 10 W3 + e12EdgeBound e12_21_35 35 1 2 17 W3) 10 17 W3)) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w10_18 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 18 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 10 + eC21_35 35 1 18 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 10 18 + e12EdgeBound e12_21_35 35 1 2 10 W3 + e12EdgeBound e12_21_35 35 1 2 18 W3) 10 18 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 10 + eC21_35 35 1 18 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 10 18 + e12EdgeBound e12_21_35 35 1 2 10 W3 + e12EdgeBound e12_21_35 35 1 2 18 W3) 10 18 W3)) = true := by decide
lemma r3f_35_1_1_2_w10 : checkR3FineW1 35 1 1 2 10 = true := by
  unfold checkR3FineW1; apply all_range_of_forall; intro W2 hW2; have hW2' : W2 < 19 := hW2; interval_cases W2
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · simp only [show ¬ (1 = 1 ∧ 10 < 10) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w10_10
  · simp only [show ¬ (1 = 1 ∧ 11 < 10) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w10_11
  · simp only [show ¬ (1 = 1 ∧ 12 < 10) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w10_12
  · simp only [show ¬ (1 = 1 ∧ 13 < 10) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w10_13
  · simp only [show ¬ (1 = 1 ∧ 14 < 10) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w10_14
  · simp only [show ¬ (1 = 1 ∧ 15 < 10) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w10_15
  · simp only [show ¬ (1 = 1 ∧ 16 < 10) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w10_16
  · simp only [show ¬ (1 = 1 ∧ 17 < 10) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w10_17
  · simp only [show ¬ (1 = 1 ∧ 18 < 10) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w10_18
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w11_11 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 11 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 11 + eC21_35 35 1 11 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 11 11 + e12EdgeBound e12_21_35 35 1 2 11 W3 + e12EdgeBound e12_21_35 35 1 2 11 W3) 11 11 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 11 + eC21_35 35 1 11 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 11 11 + e12EdgeBound e12_21_35 35 1 2 11 W3 + e12EdgeBound e12_21_35 35 1 2 11 W3) 11 11 W3)) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w11_12 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 12 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 11 + eC21_35 35 1 12 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 11 12 + e12EdgeBound e12_21_35 35 1 2 11 W3 + e12EdgeBound e12_21_35 35 1 2 12 W3) 11 12 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 11 + eC21_35 35 1 12 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 11 12 + e12EdgeBound e12_21_35 35 1 2 11 W3 + e12EdgeBound e12_21_35 35 1 2 12 W3) 11 12 W3)) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w11_13 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 13 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 11 + eC21_35 35 1 13 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 11 13 + e12EdgeBound e12_21_35 35 1 2 11 W3 + e12EdgeBound e12_21_35 35 1 2 13 W3) 11 13 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 11 + eC21_35 35 1 13 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 11 13 + e12EdgeBound e12_21_35 35 1 2 11 W3 + e12EdgeBound e12_21_35 35 1 2 13 W3) 11 13 W3)) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w11_14 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 14 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 11 + eC21_35 35 1 14 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 11 14 + e12EdgeBound e12_21_35 35 1 2 11 W3 + e12EdgeBound e12_21_35 35 1 2 14 W3) 11 14 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 11 + eC21_35 35 1 14 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 11 14 + e12EdgeBound e12_21_35 35 1 2 11 W3 + e12EdgeBound e12_21_35 35 1 2 14 W3) 11 14 W3)) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w11_15 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 15 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 11 + eC21_35 35 1 15 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 11 15 + e12EdgeBound e12_21_35 35 1 2 11 W3 + e12EdgeBound e12_21_35 35 1 2 15 W3) 11 15 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 11 + eC21_35 35 1 15 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 11 15 + e12EdgeBound e12_21_35 35 1 2 11 W3 + e12EdgeBound e12_21_35 35 1 2 15 W3) 11 15 W3)) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w11_16 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 16 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 11 + eC21_35 35 1 16 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 11 16 + e12EdgeBound e12_21_35 35 1 2 11 W3 + e12EdgeBound e12_21_35 35 1 2 16 W3) 11 16 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 11 + eC21_35 35 1 16 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 11 16 + e12EdgeBound e12_21_35 35 1 2 11 W3 + e12EdgeBound e12_21_35 35 1 2 16 W3) 11 16 W3)) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w11_17 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 17 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 11 + eC21_35 35 1 17 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 11 17 + e12EdgeBound e12_21_35 35 1 2 11 W3 + e12EdgeBound e12_21_35 35 1 2 17 W3) 11 17 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 11 + eC21_35 35 1 17 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 11 17 + e12EdgeBound e12_21_35 35 1 2 11 W3 + e12EdgeBound e12_21_35 35 1 2 17 W3) 11 17 W3)) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w11_18 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 18 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 11 + eC21_35 35 1 18 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 11 18 + e12EdgeBound e12_21_35 35 1 2 11 W3 + e12EdgeBound e12_21_35 35 1 2 18 W3) 11 18 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 11 + eC21_35 35 1 18 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 11 18 + e12EdgeBound e12_21_35 35 1 2 11 W3 + e12EdgeBound e12_21_35 35 1 2 18 W3) 11 18 W3)) = true := by decide
lemma r3f_35_1_1_2_w11 : checkR3FineW1 35 1 1 2 11 = true := by
  unfold checkR3FineW1; apply all_range_of_forall; intro W2 hW2; have hW2' : W2 < 19 := hW2; interval_cases W2
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · simp only [show ¬ (1 = 1 ∧ 11 < 11) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w11_11
  · simp only [show ¬ (1 = 1 ∧ 12 < 11) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w11_12
  · simp only [show ¬ (1 = 1 ∧ 13 < 11) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w11_13
  · simp only [show ¬ (1 = 1 ∧ 14 < 11) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w11_14
  · simp only [show ¬ (1 = 1 ∧ 15 < 11) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w11_15
  · simp only [show ¬ (1 = 1 ∧ 16 < 11) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w11_16
  · simp only [show ¬ (1 = 1 ∧ 17 < 11) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w11_17
  · simp only [show ¬ (1 = 1 ∧ 18 < 11) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w11_18
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w12_12 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 12 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 12 + eC21_35 35 1 12 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 12 12 + e12EdgeBound e12_21_35 35 1 2 12 W3 + e12EdgeBound e12_21_35 35 1 2 12 W3) 12 12 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 12 + eC21_35 35 1 12 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 12 12 + e12EdgeBound e12_21_35 35 1 2 12 W3 + e12EdgeBound e12_21_35 35 1 2 12 W3) 12 12 W3)) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w12_13 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 13 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 12 + eC21_35 35 1 13 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 12 13 + e12EdgeBound e12_21_35 35 1 2 12 W3 + e12EdgeBound e12_21_35 35 1 2 13 W3) 12 13 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 12 + eC21_35 35 1 13 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 12 13 + e12EdgeBound e12_21_35 35 1 2 12 W3 + e12EdgeBound e12_21_35 35 1 2 13 W3) 12 13 W3)) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w12_14 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 14 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 12 + eC21_35 35 1 14 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 12 14 + e12EdgeBound e12_21_35 35 1 2 12 W3 + e12EdgeBound e12_21_35 35 1 2 14 W3) 12 14 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 12 + eC21_35 35 1 14 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 12 14 + e12EdgeBound e12_21_35 35 1 2 12 W3 + e12EdgeBound e12_21_35 35 1 2 14 W3) 12 14 W3)) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w12_15 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 15 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 12 + eC21_35 35 1 15 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 12 15 + e12EdgeBound e12_21_35 35 1 2 12 W3 + e12EdgeBound e12_21_35 35 1 2 15 W3) 12 15 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 12 + eC21_35 35 1 15 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 12 15 + e12EdgeBound e12_21_35 35 1 2 12 W3 + e12EdgeBound e12_21_35 35 1 2 15 W3) 12 15 W3)) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w12_16 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 16 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 12 + eC21_35 35 1 16 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 12 16 + e12EdgeBound e12_21_35 35 1 2 12 W3 + e12EdgeBound e12_21_35 35 1 2 16 W3) 12 16 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 12 + eC21_35 35 1 16 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 12 16 + e12EdgeBound e12_21_35 35 1 2 12 W3 + e12EdgeBound e12_21_35 35 1 2 16 W3) 12 16 W3)) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w12_17 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 17 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 12 + eC21_35 35 1 17 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 12 17 + e12EdgeBound e12_21_35 35 1 2 12 W3 + e12EdgeBound e12_21_35 35 1 2 17 W3) 12 17 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 12 + eC21_35 35 1 17 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 12 17 + e12EdgeBound e12_21_35 35 1 2 12 W3 + e12EdgeBound e12_21_35 35 1 2 17 W3) 12 17 W3)) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
lemma r3f_35_1_1_2_w12_18 : (List.range (dCSharp 35 2 + 1)).all (fun W3 => if 1 = 2 ∧ W3 < 18 then true else verifyR3BoxFast 35 1 1 2 (eC21_35 35 1 12 + eC21_35 35 1 18 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 12 18 + e12EdgeBound e12_21_35 35 1 2 12 W3 + e12EdgeBound e12_21_35 35 1 2 18 W3) 12 18 W3 (r3FineWit 35 1 1 2 (eC21_35 35 1 12 + eC21_35 35 1 18 + eC21_35 35 2 W3 + e12EdgeBound e12_21_35 35 1 1 12 18 + e12EdgeBound e12_21_35 35 1 2 12 W3 + e12EdgeBound e12_21_35 35 1 2 18 W3) 12 18 W3)) = true := by decide
lemma r3f_35_1_1_2_w12 : checkR3FineW1 35 1 1 2 12 = true := by
  unfold checkR3FineW1; apply all_range_of_forall; intro W2 hW2; have hW2' : W2 < 19 := hW2; interval_cases W2
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · simp only [show ¬ (1 = 1 ∧ 12 < 12) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w12_12
  · simp only [show ¬ (1 = 1 ∧ 13 < 12) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w12_13
  · simp only [show ¬ (1 = 1 ∧ 14 < 12) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w12_14
  · simp only [show ¬ (1 = 1 ∧ 15 < 12) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w12_15
  · simp only [show ¬ (1 = 1 ∧ 16 < 12) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w12_16
  · simp only [show ¬ (1 = 1 ∧ 17 < 12) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w12_17
  · simp only [show ¬ (1 = 1 ∧ 18 < 12) by omega, ↓reduceIte]; exact r3f_35_1_1_2_w12_18
lemma fine_ok (W1 : ℕ) (hlo : 0 ≤ W1) (hhi : W1 ≤ 12) : checkR3FineW1 35 1 1 2 W1 = true := by
  interval_cases W1
  · exact r3f_35_1_1_2_w0
  · exact r3f_35_1_1_2_w1
  · exact r3f_35_1_1_2_w2
  · exact r3f_35_1_1_2_w3
  · exact r3f_35_1_1_2_w4
  · exact r3f_35_1_1_2_w5
  · exact r3f_35_1_1_2_w6
  · exact r3f_35_1_1_2_w7
  · exact r3f_35_1_1_2_w8
  · exact r3f_35_1_1_2_w9
  · exact r3f_35_1_1_2_w10
  · exact r3f_35_1_1_2_w11
  · exact r3f_35_1_1_2_w12

end H9R3Certs

set_option maxRecDepth 8000 in
set_option maxHeartbeats 600000 in
theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro W1 W2 W3 hlo hhi hW1 hW2 hW3 h12 h23
  change W1 ≤ H9R3Certs.dCSharp 35 1 at hW1
  change W2 ≤ H9R3Certs.dCSharp 35 1 at hW2
  change W3 ≤ H9R3Certs.dCSharp 35 2 at hW3
  have h4 := H9R3Certs.fine_ok W1 hlo hhi
  unfold H9R3Certs.checkR3FineW1 at h4
  have h5 := List.all_eq_true.mp h4 W2 (List.mem_range.mpr (by omega))
  try dsimp only at h5
  split_ifs at h5
  · omega
  have h6 := List.all_eq_true.mp h5 W3 (List.mem_range.mpr (by omega))
  try dsimp only at h6
  split_ifs at h6
  · rename_i hc; have := h23 hc.1; omega
  exact ⟨H9R3Certs.r3FineWit 35 1 1 2 _ W1 W2 W3, (H9R3Certs.verifyR3Box_eq_fast _ _ _ _ _ _ _ _ _).trans h6⟩
