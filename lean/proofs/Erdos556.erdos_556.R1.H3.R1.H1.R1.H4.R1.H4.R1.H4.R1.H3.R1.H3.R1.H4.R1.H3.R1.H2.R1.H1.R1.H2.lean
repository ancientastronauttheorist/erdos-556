import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1

namespace H7R2Certs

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


def r2Tbl23 : List ((ℕ × ℕ) × (Bool × ℕ × List (Option ℕ × ℕ) × Option (Option ℕ))) := [
  ((1, 2), (true, 1000, ([((some 13), 16), (none, 12), (none, 8)], (some none)))),
  ((1, 3), (true, 1000, ([(none, 13), (none, 8)], (some none)))),
  ((1, 4), (false, 1000, ([((some 13), 15), (none, 11), (none, 8)], (some none)))),
  ((1, 5), (false, 1000, ([(none, 12), (none, 8)], (some none)))),
  ((1, 6), (false, 1000, ([(none, 11)], (some none)))),
  ((1, 7), (false, 1000, ([(none, 11)], (some none)))),
  ((1, 8), (false, 1000, ([(none, 8)], (some none)))),
  ((1, 9), (false, 1000, ([(none, 8)], (some none)))),
  ((1, 10), (false, 1000, ([(none, 8)], (some none)))),
  ((2, 2), (false, 1000, ([((some 14), 16), (none, 10)], (some none)))),
  ((2, 3), (false, 1000, ([(none, 12), (none, 8)], (some none)))),
  ((2, 4), (false, 1000, ([(none, 9)], (some none)))),
  ((2, 5), (false, 1000, ([(none, 9)], (some none)))),
  ((2, 6), (false, 1000, ([(none, 8)], (some none)))),
  ((3, 3), (false, 1000, ([(none, 8)], (some none))))
]

def r2CoarseWit (m d1 d2 : ℕ) : Option (Bool × ℕ × List (Option ℕ × ℕ) × Option (Option ℕ)) :=
  if 4 < d1 ∨ 10 < d2 then none
  else if m = 23 then (r2Tbl23.find? fun e => e.1 == (d1, d2)).map Prod.snd
  else none

def r2FineTbl_3 : List (ℕ × (Bool × ℕ × List (Option ℕ × ℕ) × Option (Option ℕ))) := [
  (10, (false, 1000, ([(none, 7)], (some none)))),
  (11, (false, 1000, ([(none, 7)], (some none)))),
  (12, (false, 1000, ([(none, 7)], (some none))))
]
def r2FineTbl_4 : List (ℕ × (Bool × ℕ × List (Option ℕ × ℕ) × Option (Option ℕ))) := [
  (9, (false, 1000, ([(none, 8)], (some none)))),
  (10, (false, 1000, ([(none, 8)], (some none)))),
  (11, (false, 1000, ([(none, 8)], (some none)))),
  (12, (false, 1000, ([(none, 9)], (some none))))
]
def r2FineTbl_5 : List (ℕ × (Bool × ℕ × List (Option ℕ × ℕ) × Option (Option ℕ))) := [
  (7, (false, 1000, ([(none, 8)], (some none)))),
  (8, (false, 1000, ([(none, 8)], (some none)))),
  (9, (false, 1000, ([(none, 8)], (some none)))),
  (10, (false, 1000, ([(none, 10)], (some none)))),
  (11, (false, 1000, ([(none, 10)], (some none)))),
  (12, (false, 1000, ([(none, 10)], (some none))))
]
def r2FineTbl_6 : List (ℕ × (Bool × ℕ × List (Option ℕ × ℕ) × Option (Option ℕ))) := [
  (6, (false, 1000, ([(none, 8)], (some none)))),
  (7, (false, 1000, ([(none, 8)], (some none)))),
  (8, (false, 1000, ([(none, 10)], (some none)))),
  (9, (false, 1000, ([(none, 10), (none, 8)], (some none)))),
  (10, (false, 1000, ([(none, 12), (none, 8)], (some none)))),
  (11, (false, 1000, ([(none, 12), (none, 8)], (some none)))),
  (12, (false, 1000, ([(none, 12), (none, 8)], (some none))))
]
def r2FineTbl_7 : List (ℕ × (Bool × ℕ × List (Option ℕ × ℕ) × Option (Option ℕ))) := [
  (7, (false, 1000, ([(none, 10), (none, 8)], (some none)))),
  (8, (false, 1000, ([(none, 10), (none, 8)], (some none)))),
  (9, (false, 1000, ([(none, 12), (none, 8)], (some none)))),
  (10, (false, 1000, ([(none, 12), (none, 8)], (some none)))),
  (11, (false, 1000, ([(none, 12), (none, 8)], (some none)))),
  (12, (false, 1000, ([((some 12), 15), (none, 10)], (some none))))
]
def r2FineTbl_8 : List (ℕ × (Bool × ℕ × List (Option ℕ × ℕ) × Option (Option ℕ))) := [
  (8, (false, 1000, ([(none, 12), (none, 8)], (some none)))),
  (9, (false, 1000, ([(none, 12), (none, 8)], (some none)))),
  (10, (false, 1000, ([(none, 12), (none, 8)], (some none)))),
  (11, (false, 1000, ([((some 12), 16), (none, 12), (none, 8)], (some none)))),
  (12, (false, 1000, ([((some 16), 17), (none, 12), (none, 8)], (some none))))
]
def r2FineTbl_9 : List (ℕ × (Bool × ℕ × List (Option ℕ × ℕ) × Option (Option ℕ))) := [
  (9, (false, 1000, ([(none, 12), (none, 8)], (some none)))),
  (10, (false, 1000, ([((some 12), 16), (none, 12), (none, 8)], (some none)))),
  (11, (false, 1000, ([((some 16), 18), (none, 12), (none, 8)], (some none)))),
  (12, (true, 1000, ([(none, 12), (none, 8)], (some none))))
]
def r2FineTbl_10 : List (ℕ × (Bool × ℕ × List (Option ℕ × ℕ) × Option (Option ℕ))) := [
  (10, (true, 1000, ([(none, 12), (none, 8)], (some none)))),
  (11, (true, 1000, ([(none, 12), (none, 8)], (some none)))),
  (12, (true, 1000, ([(none, 12), (none, 8)], (some none))))
]
def r2FineTbl_11 : List (ℕ × (Bool × ℕ × List (Option ℕ × ℕ) × Option (Option ℕ))) := [
  (11, (true, 1000, ([(none, 12), (none, 8)], (some none)))),
  (12, (true, 1000, ([(none, 12), (none, 8)], (some none))))
]
def r2FineTbl_12 : List (ℕ × (Bool × ℕ × List (Option ℕ × ℕ) × Option (Option ℕ))) := [
  (12, (true, 1000, ([(none, 12), (none, 8)], (some none))))
]

def r2FineWit (m d1 d2 W1 W2 : ℕ) : Option (Bool × ℕ × List (Option ℕ × ℕ) × Option (Option ℕ)) :=
  if m = 23 ∧ d1 = 1 ∧ d2 = 1 then
    if W1 = 3 then (r2FineTbl_3.find? fun e => e.1 == W2).map Prod.snd
    else if W1 = 4 then (r2FineTbl_4.find? fun e => e.1 == W2).map Prod.snd
    else if W1 = 5 then (r2FineTbl_5.find? fun e => e.1 == W2).map Prod.snd
    else if W1 = 6 then (r2FineTbl_6.find? fun e => e.1 == W2).map Prod.snd
    else if W1 = 7 then (r2FineTbl_7.find? fun e => e.1 == W2).map Prod.snd
    else if W1 = 8 then (r2FineTbl_8.find? fun e => e.1 == W2).map Prod.snd
    else if W1 = 9 then (r2FineTbl_9.find? fun e => e.1 == W2).map Prod.snd
    else if W1 = 10 then (r2FineTbl_10.find? fun e => e.1 == W2).map Prod.snd
    else if W1 = 11 then (r2FineTbl_11.find? fun e => e.1 == W2).map Prod.snd
    else if W1 = 12 then (r2FineTbl_12.find? fun e => e.1 == W2).map Prod.snd
    else none
  else none

def r2IsFine (m d1 d2 : ℕ) : Bool :=
  decide (m = 23 ∧ d1 = 1 ∧ d2 = 1)

def checkR2FineW1 (m d1 d2 W1 : ℕ) : Bool :=
  (List.range (dCSharp m d2 + 1)).all fun W2 =>
    if d1 = d2 ∧ W2 < W1 then true
    else
      verifyR2Box m d1 d2
        (eC21_35 m d1 W1 + eC21_35 m d2 W2 + e12EdgeBound e12_21_35 m d1 d2 W1 W2)
        W1 W2 (r2FineWit m d1 d2 W1 W2)

def checkR2ForMD1 (m d1 : ℕ) : Bool :=
  (List.range (2 * m - 2 - d1 + 1 - d1)).all fun j2 =>
    let d2 := d1 + j2
    if !r2IsFine m d1 d2 then
      verifyR2Box m d1 d2 (eCSharp m d1 + eCSharp m d2 + e12_21_35 m d1 d2)
        (dCSharp m d1) (dCSharp m d2) (r2CoarseWit m d1 d2)
    else
      (List.range (dCSharp m d1 + 1)).all (checkR2FineW1 m d1 d2)

def checkAllR2ForM (m : ℕ) : Bool :=
  (List.range 7).all fun j1 => checkR2ForMD1 m (j1 + 1)

lemma all_range_of_forall (n : ℕ) (p : ℕ → Bool) (h : ∀ i < n, p i = true) :
    (List.range n).all p = true := by
  rw [List.all_eq_true]; intro i hi; exact h i (List.mem_range.mp hi)

lemma all_range_chunks (n k : ℕ) (p : ℕ → Bool)
    (h1 : (List.range k).all p = true)
    (h2 : (List.range (n - k)).all (fun j => p (k + j)) = true) :
    (List.range n).all p = true := by
  apply all_range_of_forall; intro i hi
  by_cases hlt : i < k
  · exact List.all_eq_true.mp h1 i (List.mem_range.mpr hlt)
  · have h := List.all_eq_true.mp h2 (i - k) (List.mem_range.mpr (by omega))
    rw [show k + (i - k) = i by omega] at h; exact h



set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w0_0 : verifyR2Box 23 1 1 (eC21_35 23 1 0 + eC21_35 23 1 0 + e12EdgeBound e12_21_35 23 1 1 0 0) 0 0 (r2FineWit 23 1 1 0 0) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w0_1 : verifyR2Box 23 1 1 (eC21_35 23 1 0 + eC21_35 23 1 1 + e12EdgeBound e12_21_35 23 1 1 0 1) 0 1 (r2FineWit 23 1 1 0 1) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w0_2 : verifyR2Box 23 1 1 (eC21_35 23 1 0 + eC21_35 23 1 2 + e12EdgeBound e12_21_35 23 1 1 0 2) 0 2 (r2FineWit 23 1 1 0 2) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w0_3 : verifyR2Box 23 1 1 (eC21_35 23 1 0 + eC21_35 23 1 3 + e12EdgeBound e12_21_35 23 1 1 0 3) 0 3 (r2FineWit 23 1 1 0 3) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w0_4 : verifyR2Box 23 1 1 (eC21_35 23 1 0 + eC21_35 23 1 4 + e12EdgeBound e12_21_35 23 1 1 0 4) 0 4 (r2FineWit 23 1 1 0 4) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w0_5 : verifyR2Box 23 1 1 (eC21_35 23 1 0 + eC21_35 23 1 5 + e12EdgeBound e12_21_35 23 1 1 0 5) 0 5 (r2FineWit 23 1 1 0 5) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w0_6 : verifyR2Box 23 1 1 (eC21_35 23 1 0 + eC21_35 23 1 6 + e12EdgeBound e12_21_35 23 1 1 0 6) 0 6 (r2FineWit 23 1 1 0 6) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w0_7 : verifyR2Box 23 1 1 (eC21_35 23 1 0 + eC21_35 23 1 7 + e12EdgeBound e12_21_35 23 1 1 0 7) 0 7 (r2FineWit 23 1 1 0 7) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w0_8 : verifyR2Box 23 1 1 (eC21_35 23 1 0 + eC21_35 23 1 8 + e12EdgeBound e12_21_35 23 1 1 0 8) 0 8 (r2FineWit 23 1 1 0 8) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w0_9 : verifyR2Box 23 1 1 (eC21_35 23 1 0 + eC21_35 23 1 9 + e12EdgeBound e12_21_35 23 1 1 0 9) 0 9 (r2FineWit 23 1 1 0 9) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w0_10 : verifyR2Box 23 1 1 (eC21_35 23 1 0 + eC21_35 23 1 10 + e12EdgeBound e12_21_35 23 1 1 0 10) 0 10 (r2FineWit 23 1 1 0 10) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w0_11 : verifyR2Box 23 1 1 (eC21_35 23 1 0 + eC21_35 23 1 11 + e12EdgeBound e12_21_35 23 1 1 0 11) 0 11 (r2FineWit 23 1 1 0 11) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w0_12 : verifyR2Box 23 1 1 (eC21_35 23 1 0 + eC21_35 23 1 12 + e12EdgeBound e12_21_35 23 1 1 0 12) 0 12 (r2FineWit 23 1 1 0 12) = true := by decide
lemma r2_23_1_1_w0 : checkR2FineW1 23 1 1 0 = true := by
  unfold checkR2FineW1; apply all_range_of_forall; intro W2 hW2; have hW2' : W2 < 13 := hW2; interval_cases W2
  · simp only [show ¬ (1 = 1 ∧ 0 < 0) by omega, ↓reduceIte]; exact r2_23_1_1_w0_0
  · simp only [show ¬ (1 = 1 ∧ 1 < 0) by omega, ↓reduceIte]; exact r2_23_1_1_w0_1
  · simp only [show ¬ (1 = 1 ∧ 2 < 0) by omega, ↓reduceIte]; exact r2_23_1_1_w0_2
  · simp only [show ¬ (1 = 1 ∧ 3 < 0) by omega, ↓reduceIte]; exact r2_23_1_1_w0_3
  · simp only [show ¬ (1 = 1 ∧ 4 < 0) by omega, ↓reduceIte]; exact r2_23_1_1_w0_4
  · simp only [show ¬ (1 = 1 ∧ 5 < 0) by omega, ↓reduceIte]; exact r2_23_1_1_w0_5
  · simp only [show ¬ (1 = 1 ∧ 6 < 0) by omega, ↓reduceIte]; exact r2_23_1_1_w0_6
  · simp only [show ¬ (1 = 1 ∧ 7 < 0) by omega, ↓reduceIte]; exact r2_23_1_1_w0_7
  · simp only [show ¬ (1 = 1 ∧ 8 < 0) by omega, ↓reduceIte]; exact r2_23_1_1_w0_8
  · simp only [show ¬ (1 = 1 ∧ 9 < 0) by omega, ↓reduceIte]; exact r2_23_1_1_w0_9
  · simp only [show ¬ (1 = 1 ∧ 10 < 0) by omega, ↓reduceIte]; exact r2_23_1_1_w0_10
  · simp only [show ¬ (1 = 1 ∧ 11 < 0) by omega, ↓reduceIte]; exact r2_23_1_1_w0_11
  · simp only [show ¬ (1 = 1 ∧ 12 < 0) by omega, ↓reduceIte]; exact r2_23_1_1_w0_12
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w1_1 : verifyR2Box 23 1 1 (eC21_35 23 1 1 + eC21_35 23 1 1 + e12EdgeBound e12_21_35 23 1 1 1 1) 1 1 (r2FineWit 23 1 1 1 1) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w1_2 : verifyR2Box 23 1 1 (eC21_35 23 1 1 + eC21_35 23 1 2 + e12EdgeBound e12_21_35 23 1 1 1 2) 1 2 (r2FineWit 23 1 1 1 2) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w1_3 : verifyR2Box 23 1 1 (eC21_35 23 1 1 + eC21_35 23 1 3 + e12EdgeBound e12_21_35 23 1 1 1 3) 1 3 (r2FineWit 23 1 1 1 3) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w1_4 : verifyR2Box 23 1 1 (eC21_35 23 1 1 + eC21_35 23 1 4 + e12EdgeBound e12_21_35 23 1 1 1 4) 1 4 (r2FineWit 23 1 1 1 4) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w1_5 : verifyR2Box 23 1 1 (eC21_35 23 1 1 + eC21_35 23 1 5 + e12EdgeBound e12_21_35 23 1 1 1 5) 1 5 (r2FineWit 23 1 1 1 5) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w1_6 : verifyR2Box 23 1 1 (eC21_35 23 1 1 + eC21_35 23 1 6 + e12EdgeBound e12_21_35 23 1 1 1 6) 1 6 (r2FineWit 23 1 1 1 6) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w1_7 : verifyR2Box 23 1 1 (eC21_35 23 1 1 + eC21_35 23 1 7 + e12EdgeBound e12_21_35 23 1 1 1 7) 1 7 (r2FineWit 23 1 1 1 7) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w1_8 : verifyR2Box 23 1 1 (eC21_35 23 1 1 + eC21_35 23 1 8 + e12EdgeBound e12_21_35 23 1 1 1 8) 1 8 (r2FineWit 23 1 1 1 8) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w1_9 : verifyR2Box 23 1 1 (eC21_35 23 1 1 + eC21_35 23 1 9 + e12EdgeBound e12_21_35 23 1 1 1 9) 1 9 (r2FineWit 23 1 1 1 9) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w1_10 : verifyR2Box 23 1 1 (eC21_35 23 1 1 + eC21_35 23 1 10 + e12EdgeBound e12_21_35 23 1 1 1 10) 1 10 (r2FineWit 23 1 1 1 10) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w1_11 : verifyR2Box 23 1 1 (eC21_35 23 1 1 + eC21_35 23 1 11 + e12EdgeBound e12_21_35 23 1 1 1 11) 1 11 (r2FineWit 23 1 1 1 11) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w1_12 : verifyR2Box 23 1 1 (eC21_35 23 1 1 + eC21_35 23 1 12 + e12EdgeBound e12_21_35 23 1 1 1 12) 1 12 (r2FineWit 23 1 1 1 12) = true := by decide
lemma r2_23_1_1_w1 : checkR2FineW1 23 1 1 1 = true := by
  unfold checkR2FineW1; apply all_range_of_forall; intro W2 hW2; have hW2' : W2 < 13 := hW2; interval_cases W2
  · rfl
  · simp only [show ¬ (1 = 1 ∧ 1 < 1) by omega, ↓reduceIte]; exact r2_23_1_1_w1_1
  · simp only [show ¬ (1 = 1 ∧ 2 < 1) by omega, ↓reduceIte]; exact r2_23_1_1_w1_2
  · simp only [show ¬ (1 = 1 ∧ 3 < 1) by omega, ↓reduceIte]; exact r2_23_1_1_w1_3
  · simp only [show ¬ (1 = 1 ∧ 4 < 1) by omega, ↓reduceIte]; exact r2_23_1_1_w1_4
  · simp only [show ¬ (1 = 1 ∧ 5 < 1) by omega, ↓reduceIte]; exact r2_23_1_1_w1_5
  · simp only [show ¬ (1 = 1 ∧ 6 < 1) by omega, ↓reduceIte]; exact r2_23_1_1_w1_6
  · simp only [show ¬ (1 = 1 ∧ 7 < 1) by omega, ↓reduceIte]; exact r2_23_1_1_w1_7
  · simp only [show ¬ (1 = 1 ∧ 8 < 1) by omega, ↓reduceIte]; exact r2_23_1_1_w1_8
  · simp only [show ¬ (1 = 1 ∧ 9 < 1) by omega, ↓reduceIte]; exact r2_23_1_1_w1_9
  · simp only [show ¬ (1 = 1 ∧ 10 < 1) by omega, ↓reduceIte]; exact r2_23_1_1_w1_10
  · simp only [show ¬ (1 = 1 ∧ 11 < 1) by omega, ↓reduceIte]; exact r2_23_1_1_w1_11
  · simp only [show ¬ (1 = 1 ∧ 12 < 1) by omega, ↓reduceIte]; exact r2_23_1_1_w1_12
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w2_2 : verifyR2Box 23 1 1 (eC21_35 23 1 2 + eC21_35 23 1 2 + e12EdgeBound e12_21_35 23 1 1 2 2) 2 2 (r2FineWit 23 1 1 2 2) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w2_3 : verifyR2Box 23 1 1 (eC21_35 23 1 2 + eC21_35 23 1 3 + e12EdgeBound e12_21_35 23 1 1 2 3) 2 3 (r2FineWit 23 1 1 2 3) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w2_4 : verifyR2Box 23 1 1 (eC21_35 23 1 2 + eC21_35 23 1 4 + e12EdgeBound e12_21_35 23 1 1 2 4) 2 4 (r2FineWit 23 1 1 2 4) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w2_5 : verifyR2Box 23 1 1 (eC21_35 23 1 2 + eC21_35 23 1 5 + e12EdgeBound e12_21_35 23 1 1 2 5) 2 5 (r2FineWit 23 1 1 2 5) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w2_6 : verifyR2Box 23 1 1 (eC21_35 23 1 2 + eC21_35 23 1 6 + e12EdgeBound e12_21_35 23 1 1 2 6) 2 6 (r2FineWit 23 1 1 2 6) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w2_7 : verifyR2Box 23 1 1 (eC21_35 23 1 2 + eC21_35 23 1 7 + e12EdgeBound e12_21_35 23 1 1 2 7) 2 7 (r2FineWit 23 1 1 2 7) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w2_8 : verifyR2Box 23 1 1 (eC21_35 23 1 2 + eC21_35 23 1 8 + e12EdgeBound e12_21_35 23 1 1 2 8) 2 8 (r2FineWit 23 1 1 2 8) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w2_9 : verifyR2Box 23 1 1 (eC21_35 23 1 2 + eC21_35 23 1 9 + e12EdgeBound e12_21_35 23 1 1 2 9) 2 9 (r2FineWit 23 1 1 2 9) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w2_10 : verifyR2Box 23 1 1 (eC21_35 23 1 2 + eC21_35 23 1 10 + e12EdgeBound e12_21_35 23 1 1 2 10) 2 10 (r2FineWit 23 1 1 2 10) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w2_11 : verifyR2Box 23 1 1 (eC21_35 23 1 2 + eC21_35 23 1 11 + e12EdgeBound e12_21_35 23 1 1 2 11) 2 11 (r2FineWit 23 1 1 2 11) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w2_12 : verifyR2Box 23 1 1 (eC21_35 23 1 2 + eC21_35 23 1 12 + e12EdgeBound e12_21_35 23 1 1 2 12) 2 12 (r2FineWit 23 1 1 2 12) = true := by decide
lemma r2_23_1_1_w2 : checkR2FineW1 23 1 1 2 = true := by
  unfold checkR2FineW1; apply all_range_of_forall; intro W2 hW2; have hW2' : W2 < 13 := hW2; interval_cases W2
  · rfl
  · rfl
  · simp only [show ¬ (1 = 1 ∧ 2 < 2) by omega, ↓reduceIte]; exact r2_23_1_1_w2_2
  · simp only [show ¬ (1 = 1 ∧ 3 < 2) by omega, ↓reduceIte]; exact r2_23_1_1_w2_3
  · simp only [show ¬ (1 = 1 ∧ 4 < 2) by omega, ↓reduceIte]; exact r2_23_1_1_w2_4
  · simp only [show ¬ (1 = 1 ∧ 5 < 2) by omega, ↓reduceIte]; exact r2_23_1_1_w2_5
  · simp only [show ¬ (1 = 1 ∧ 6 < 2) by omega, ↓reduceIte]; exact r2_23_1_1_w2_6
  · simp only [show ¬ (1 = 1 ∧ 7 < 2) by omega, ↓reduceIte]; exact r2_23_1_1_w2_7
  · simp only [show ¬ (1 = 1 ∧ 8 < 2) by omega, ↓reduceIte]; exact r2_23_1_1_w2_8
  · simp only [show ¬ (1 = 1 ∧ 9 < 2) by omega, ↓reduceIte]; exact r2_23_1_1_w2_9
  · simp only [show ¬ (1 = 1 ∧ 10 < 2) by omega, ↓reduceIte]; exact r2_23_1_1_w2_10
  · simp only [show ¬ (1 = 1 ∧ 11 < 2) by omega, ↓reduceIte]; exact r2_23_1_1_w2_11
  · simp only [show ¬ (1 = 1 ∧ 12 < 2) by omega, ↓reduceIte]; exact r2_23_1_1_w2_12
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w3_3 : verifyR2Box 23 1 1 (eC21_35 23 1 3 + eC21_35 23 1 3 + e12EdgeBound e12_21_35 23 1 1 3 3) 3 3 (r2FineWit 23 1 1 3 3) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w3_4 : verifyR2Box 23 1 1 (eC21_35 23 1 3 + eC21_35 23 1 4 + e12EdgeBound e12_21_35 23 1 1 3 4) 3 4 (r2FineWit 23 1 1 3 4) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w3_5 : verifyR2Box 23 1 1 (eC21_35 23 1 3 + eC21_35 23 1 5 + e12EdgeBound e12_21_35 23 1 1 3 5) 3 5 (r2FineWit 23 1 1 3 5) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w3_6 : verifyR2Box 23 1 1 (eC21_35 23 1 3 + eC21_35 23 1 6 + e12EdgeBound e12_21_35 23 1 1 3 6) 3 6 (r2FineWit 23 1 1 3 6) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w3_7 : verifyR2Box 23 1 1 (eC21_35 23 1 3 + eC21_35 23 1 7 + e12EdgeBound e12_21_35 23 1 1 3 7) 3 7 (r2FineWit 23 1 1 3 7) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w3_8 : verifyR2Box 23 1 1 (eC21_35 23 1 3 + eC21_35 23 1 8 + e12EdgeBound e12_21_35 23 1 1 3 8) 3 8 (r2FineWit 23 1 1 3 8) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w3_9 : verifyR2Box 23 1 1 (eC21_35 23 1 3 + eC21_35 23 1 9 + e12EdgeBound e12_21_35 23 1 1 3 9) 3 9 (r2FineWit 23 1 1 3 9) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w3_10 : verifyR2Box 23 1 1 (eC21_35 23 1 3 + eC21_35 23 1 10 + e12EdgeBound e12_21_35 23 1 1 3 10) 3 10 (r2FineWit 23 1 1 3 10) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w3_11 : verifyR2Box 23 1 1 (eC21_35 23 1 3 + eC21_35 23 1 11 + e12EdgeBound e12_21_35 23 1 1 3 11) 3 11 (r2FineWit 23 1 1 3 11) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w3_12 : verifyR2Box 23 1 1 (eC21_35 23 1 3 + eC21_35 23 1 12 + e12EdgeBound e12_21_35 23 1 1 3 12) 3 12 (r2FineWit 23 1 1 3 12) = true := by decide
lemma r2_23_1_1_w3 : checkR2FineW1 23 1 1 3 = true := by
  unfold checkR2FineW1; apply all_range_of_forall; intro W2 hW2; have hW2' : W2 < 13 := hW2; interval_cases W2
  · rfl
  · rfl
  · rfl
  · simp only [show ¬ (1 = 1 ∧ 3 < 3) by omega, ↓reduceIte]; exact r2_23_1_1_w3_3
  · simp only [show ¬ (1 = 1 ∧ 4 < 3) by omega, ↓reduceIte]; exact r2_23_1_1_w3_4
  · simp only [show ¬ (1 = 1 ∧ 5 < 3) by omega, ↓reduceIte]; exact r2_23_1_1_w3_5
  · simp only [show ¬ (1 = 1 ∧ 6 < 3) by omega, ↓reduceIte]; exact r2_23_1_1_w3_6
  · simp only [show ¬ (1 = 1 ∧ 7 < 3) by omega, ↓reduceIte]; exact r2_23_1_1_w3_7
  · simp only [show ¬ (1 = 1 ∧ 8 < 3) by omega, ↓reduceIte]; exact r2_23_1_1_w3_8
  · simp only [show ¬ (1 = 1 ∧ 9 < 3) by omega, ↓reduceIte]; exact r2_23_1_1_w3_9
  · simp only [show ¬ (1 = 1 ∧ 10 < 3) by omega, ↓reduceIte]; exact r2_23_1_1_w3_10
  · simp only [show ¬ (1 = 1 ∧ 11 < 3) by omega, ↓reduceIte]; exact r2_23_1_1_w3_11
  · simp only [show ¬ (1 = 1 ∧ 12 < 3) by omega, ↓reduceIte]; exact r2_23_1_1_w3_12
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w4_4 : verifyR2Box 23 1 1 (eC21_35 23 1 4 + eC21_35 23 1 4 + e12EdgeBound e12_21_35 23 1 1 4 4) 4 4 (r2FineWit 23 1 1 4 4) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w4_5 : verifyR2Box 23 1 1 (eC21_35 23 1 4 + eC21_35 23 1 5 + e12EdgeBound e12_21_35 23 1 1 4 5) 4 5 (r2FineWit 23 1 1 4 5) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w4_6 : verifyR2Box 23 1 1 (eC21_35 23 1 4 + eC21_35 23 1 6 + e12EdgeBound e12_21_35 23 1 1 4 6) 4 6 (r2FineWit 23 1 1 4 6) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w4_7 : verifyR2Box 23 1 1 (eC21_35 23 1 4 + eC21_35 23 1 7 + e12EdgeBound e12_21_35 23 1 1 4 7) 4 7 (r2FineWit 23 1 1 4 7) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w4_8 : verifyR2Box 23 1 1 (eC21_35 23 1 4 + eC21_35 23 1 8 + e12EdgeBound e12_21_35 23 1 1 4 8) 4 8 (r2FineWit 23 1 1 4 8) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w4_9 : verifyR2Box 23 1 1 (eC21_35 23 1 4 + eC21_35 23 1 9 + e12EdgeBound e12_21_35 23 1 1 4 9) 4 9 (r2FineWit 23 1 1 4 9) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w4_10 : verifyR2Box 23 1 1 (eC21_35 23 1 4 + eC21_35 23 1 10 + e12EdgeBound e12_21_35 23 1 1 4 10) 4 10 (r2FineWit 23 1 1 4 10) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w4_11 : verifyR2Box 23 1 1 (eC21_35 23 1 4 + eC21_35 23 1 11 + e12EdgeBound e12_21_35 23 1 1 4 11) 4 11 (r2FineWit 23 1 1 4 11) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w4_12 : verifyR2Box 23 1 1 (eC21_35 23 1 4 + eC21_35 23 1 12 + e12EdgeBound e12_21_35 23 1 1 4 12) 4 12 (r2FineWit 23 1 1 4 12) = true := by decide
lemma r2_23_1_1_w4 : checkR2FineW1 23 1 1 4 = true := by
  unfold checkR2FineW1; apply all_range_of_forall; intro W2 hW2; have hW2' : W2 < 13 := hW2; interval_cases W2
  · rfl
  · rfl
  · rfl
  · rfl
  · simp only [show ¬ (1 = 1 ∧ 4 < 4) by omega, ↓reduceIte]; exact r2_23_1_1_w4_4
  · simp only [show ¬ (1 = 1 ∧ 5 < 4) by omega, ↓reduceIte]; exact r2_23_1_1_w4_5
  · simp only [show ¬ (1 = 1 ∧ 6 < 4) by omega, ↓reduceIte]; exact r2_23_1_1_w4_6
  · simp only [show ¬ (1 = 1 ∧ 7 < 4) by omega, ↓reduceIte]; exact r2_23_1_1_w4_7
  · simp only [show ¬ (1 = 1 ∧ 8 < 4) by omega, ↓reduceIte]; exact r2_23_1_1_w4_8
  · simp only [show ¬ (1 = 1 ∧ 9 < 4) by omega, ↓reduceIte]; exact r2_23_1_1_w4_9
  · simp only [show ¬ (1 = 1 ∧ 10 < 4) by omega, ↓reduceIte]; exact r2_23_1_1_w4_10
  · simp only [show ¬ (1 = 1 ∧ 11 < 4) by omega, ↓reduceIte]; exact r2_23_1_1_w4_11
  · simp only [show ¬ (1 = 1 ∧ 12 < 4) by omega, ↓reduceIte]; exact r2_23_1_1_w4_12
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w5_5 : verifyR2Box 23 1 1 (eC21_35 23 1 5 + eC21_35 23 1 5 + e12EdgeBound e12_21_35 23 1 1 5 5) 5 5 (r2FineWit 23 1 1 5 5) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w5_6 : verifyR2Box 23 1 1 (eC21_35 23 1 5 + eC21_35 23 1 6 + e12EdgeBound e12_21_35 23 1 1 5 6) 5 6 (r2FineWit 23 1 1 5 6) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w5_7 : verifyR2Box 23 1 1 (eC21_35 23 1 5 + eC21_35 23 1 7 + e12EdgeBound e12_21_35 23 1 1 5 7) 5 7 (r2FineWit 23 1 1 5 7) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w5_8 : verifyR2Box 23 1 1 (eC21_35 23 1 5 + eC21_35 23 1 8 + e12EdgeBound e12_21_35 23 1 1 5 8) 5 8 (r2FineWit 23 1 1 5 8) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w5_9 : verifyR2Box 23 1 1 (eC21_35 23 1 5 + eC21_35 23 1 9 + e12EdgeBound e12_21_35 23 1 1 5 9) 5 9 (r2FineWit 23 1 1 5 9) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w5_10 : verifyR2Box 23 1 1 (eC21_35 23 1 5 + eC21_35 23 1 10 + e12EdgeBound e12_21_35 23 1 1 5 10) 5 10 (r2FineWit 23 1 1 5 10) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w5_11 : verifyR2Box 23 1 1 (eC21_35 23 1 5 + eC21_35 23 1 11 + e12EdgeBound e12_21_35 23 1 1 5 11) 5 11 (r2FineWit 23 1 1 5 11) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w5_12 : verifyR2Box 23 1 1 (eC21_35 23 1 5 + eC21_35 23 1 12 + e12EdgeBound e12_21_35 23 1 1 5 12) 5 12 (r2FineWit 23 1 1 5 12) = true := by decide
lemma r2_23_1_1_w5 : checkR2FineW1 23 1 1 5 = true := by
  unfold checkR2FineW1; apply all_range_of_forall; intro W2 hW2; have hW2' : W2 < 13 := hW2; interval_cases W2
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · simp only [show ¬ (1 = 1 ∧ 5 < 5) by omega, ↓reduceIte]; exact r2_23_1_1_w5_5
  · simp only [show ¬ (1 = 1 ∧ 6 < 5) by omega, ↓reduceIte]; exact r2_23_1_1_w5_6
  · simp only [show ¬ (1 = 1 ∧ 7 < 5) by omega, ↓reduceIte]; exact r2_23_1_1_w5_7
  · simp only [show ¬ (1 = 1 ∧ 8 < 5) by omega, ↓reduceIte]; exact r2_23_1_1_w5_8
  · simp only [show ¬ (1 = 1 ∧ 9 < 5) by omega, ↓reduceIte]; exact r2_23_1_1_w5_9
  · simp only [show ¬ (1 = 1 ∧ 10 < 5) by omega, ↓reduceIte]; exact r2_23_1_1_w5_10
  · simp only [show ¬ (1 = 1 ∧ 11 < 5) by omega, ↓reduceIte]; exact r2_23_1_1_w5_11
  · simp only [show ¬ (1 = 1 ∧ 12 < 5) by omega, ↓reduceIte]; exact r2_23_1_1_w5_12
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w6_6 : verifyR2Box 23 1 1 (eC21_35 23 1 6 + eC21_35 23 1 6 + e12EdgeBound e12_21_35 23 1 1 6 6) 6 6 (r2FineWit 23 1 1 6 6) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w6_7 : verifyR2Box 23 1 1 (eC21_35 23 1 6 + eC21_35 23 1 7 + e12EdgeBound e12_21_35 23 1 1 6 7) 6 7 (r2FineWit 23 1 1 6 7) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w6_8 : verifyR2Box 23 1 1 (eC21_35 23 1 6 + eC21_35 23 1 8 + e12EdgeBound e12_21_35 23 1 1 6 8) 6 8 (r2FineWit 23 1 1 6 8) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w6_9 : verifyR2Box 23 1 1 (eC21_35 23 1 6 + eC21_35 23 1 9 + e12EdgeBound e12_21_35 23 1 1 6 9) 6 9 (r2FineWit 23 1 1 6 9) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w6_10 : verifyR2Box 23 1 1 (eC21_35 23 1 6 + eC21_35 23 1 10 + e12EdgeBound e12_21_35 23 1 1 6 10) 6 10 (r2FineWit 23 1 1 6 10) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w6_11 : verifyR2Box 23 1 1 (eC21_35 23 1 6 + eC21_35 23 1 11 + e12EdgeBound e12_21_35 23 1 1 6 11) 6 11 (r2FineWit 23 1 1 6 11) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w6_12 : verifyR2Box 23 1 1 (eC21_35 23 1 6 + eC21_35 23 1 12 + e12EdgeBound e12_21_35 23 1 1 6 12) 6 12 (r2FineWit 23 1 1 6 12) = true := by decide
lemma r2_23_1_1_w6 : checkR2FineW1 23 1 1 6 = true := by
  unfold checkR2FineW1; apply all_range_of_forall; intro W2 hW2; have hW2' : W2 < 13 := hW2; interval_cases W2
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · simp only [show ¬ (1 = 1 ∧ 6 < 6) by omega, ↓reduceIte]; exact r2_23_1_1_w6_6
  · simp only [show ¬ (1 = 1 ∧ 7 < 6) by omega, ↓reduceIte]; exact r2_23_1_1_w6_7
  · simp only [show ¬ (1 = 1 ∧ 8 < 6) by omega, ↓reduceIte]; exact r2_23_1_1_w6_8
  · simp only [show ¬ (1 = 1 ∧ 9 < 6) by omega, ↓reduceIte]; exact r2_23_1_1_w6_9
  · simp only [show ¬ (1 = 1 ∧ 10 < 6) by omega, ↓reduceIte]; exact r2_23_1_1_w6_10
  · simp only [show ¬ (1 = 1 ∧ 11 < 6) by omega, ↓reduceIte]; exact r2_23_1_1_w6_11
  · simp only [show ¬ (1 = 1 ∧ 12 < 6) by omega, ↓reduceIte]; exact r2_23_1_1_w6_12
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w7_7 : verifyR2Box 23 1 1 (eC21_35 23 1 7 + eC21_35 23 1 7 + e12EdgeBound e12_21_35 23 1 1 7 7) 7 7 (r2FineWit 23 1 1 7 7) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w7_8 : verifyR2Box 23 1 1 (eC21_35 23 1 7 + eC21_35 23 1 8 + e12EdgeBound e12_21_35 23 1 1 7 8) 7 8 (r2FineWit 23 1 1 7 8) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w7_9 : verifyR2Box 23 1 1 (eC21_35 23 1 7 + eC21_35 23 1 9 + e12EdgeBound e12_21_35 23 1 1 7 9) 7 9 (r2FineWit 23 1 1 7 9) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w7_10 : verifyR2Box 23 1 1 (eC21_35 23 1 7 + eC21_35 23 1 10 + e12EdgeBound e12_21_35 23 1 1 7 10) 7 10 (r2FineWit 23 1 1 7 10) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w7_11 : verifyR2Box 23 1 1 (eC21_35 23 1 7 + eC21_35 23 1 11 + e12EdgeBound e12_21_35 23 1 1 7 11) 7 11 (r2FineWit 23 1 1 7 11) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w7_12 : verifyR2Box 23 1 1 (eC21_35 23 1 7 + eC21_35 23 1 12 + e12EdgeBound e12_21_35 23 1 1 7 12) 7 12 (r2FineWit 23 1 1 7 12) = true := by decide
lemma r2_23_1_1_w7 : checkR2FineW1 23 1 1 7 = true := by
  unfold checkR2FineW1; apply all_range_of_forall; intro W2 hW2; have hW2' : W2 < 13 := hW2; interval_cases W2
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · simp only [show ¬ (1 = 1 ∧ 7 < 7) by omega, ↓reduceIte]; exact r2_23_1_1_w7_7
  · simp only [show ¬ (1 = 1 ∧ 8 < 7) by omega, ↓reduceIte]; exact r2_23_1_1_w7_8
  · simp only [show ¬ (1 = 1 ∧ 9 < 7) by omega, ↓reduceIte]; exact r2_23_1_1_w7_9
  · simp only [show ¬ (1 = 1 ∧ 10 < 7) by omega, ↓reduceIte]; exact r2_23_1_1_w7_10
  · simp only [show ¬ (1 = 1 ∧ 11 < 7) by omega, ↓reduceIte]; exact r2_23_1_1_w7_11
  · simp only [show ¬ (1 = 1 ∧ 12 < 7) by omega, ↓reduceIte]; exact r2_23_1_1_w7_12
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w8_8 : verifyR2Box 23 1 1 (eC21_35 23 1 8 + eC21_35 23 1 8 + e12EdgeBound e12_21_35 23 1 1 8 8) 8 8 (r2FineWit 23 1 1 8 8) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w8_9 : verifyR2Box 23 1 1 (eC21_35 23 1 8 + eC21_35 23 1 9 + e12EdgeBound e12_21_35 23 1 1 8 9) 8 9 (r2FineWit 23 1 1 8 9) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w8_10 : verifyR2Box 23 1 1 (eC21_35 23 1 8 + eC21_35 23 1 10 + e12EdgeBound e12_21_35 23 1 1 8 10) 8 10 (r2FineWit 23 1 1 8 10) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w8_11 : verifyR2Box 23 1 1 (eC21_35 23 1 8 + eC21_35 23 1 11 + e12EdgeBound e12_21_35 23 1 1 8 11) 8 11 (r2FineWit 23 1 1 8 11) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w8_12 : verifyR2Box 23 1 1 (eC21_35 23 1 8 + eC21_35 23 1 12 + e12EdgeBound e12_21_35 23 1 1 8 12) 8 12 (r2FineWit 23 1 1 8 12) = true := by decide
lemma r2_23_1_1_w8 : checkR2FineW1 23 1 1 8 = true := by
  unfold checkR2FineW1; apply all_range_of_forall; intro W2 hW2; have hW2' : W2 < 13 := hW2; interval_cases W2
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · simp only [show ¬ (1 = 1 ∧ 8 < 8) by omega, ↓reduceIte]; exact r2_23_1_1_w8_8
  · simp only [show ¬ (1 = 1 ∧ 9 < 8) by omega, ↓reduceIte]; exact r2_23_1_1_w8_9
  · simp only [show ¬ (1 = 1 ∧ 10 < 8) by omega, ↓reduceIte]; exact r2_23_1_1_w8_10
  · simp only [show ¬ (1 = 1 ∧ 11 < 8) by omega, ↓reduceIte]; exact r2_23_1_1_w8_11
  · simp only [show ¬ (1 = 1 ∧ 12 < 8) by omega, ↓reduceIte]; exact r2_23_1_1_w8_12
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w9_9 : verifyR2Box 23 1 1 (eC21_35 23 1 9 + eC21_35 23 1 9 + e12EdgeBound e12_21_35 23 1 1 9 9) 9 9 (r2FineWit 23 1 1 9 9) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w9_10 : verifyR2Box 23 1 1 (eC21_35 23 1 9 + eC21_35 23 1 10 + e12EdgeBound e12_21_35 23 1 1 9 10) 9 10 (r2FineWit 23 1 1 9 10) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w9_11 : verifyR2Box 23 1 1 (eC21_35 23 1 9 + eC21_35 23 1 11 + e12EdgeBound e12_21_35 23 1 1 9 11) 9 11 (r2FineWit 23 1 1 9 11) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w9_12 : verifyR2Box 23 1 1 (eC21_35 23 1 9 + eC21_35 23 1 12 + e12EdgeBound e12_21_35 23 1 1 9 12) 9 12 (r2FineWit 23 1 1 9 12) = true := by decide
lemma r2_23_1_1_w9 : checkR2FineW1 23 1 1 9 = true := by
  unfold checkR2FineW1; apply all_range_of_forall; intro W2 hW2; have hW2' : W2 < 13 := hW2; interval_cases W2
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · simp only [show ¬ (1 = 1 ∧ 9 < 9) by omega, ↓reduceIte]; exact r2_23_1_1_w9_9
  · simp only [show ¬ (1 = 1 ∧ 10 < 9) by omega, ↓reduceIte]; exact r2_23_1_1_w9_10
  · simp only [show ¬ (1 = 1 ∧ 11 < 9) by omega, ↓reduceIte]; exact r2_23_1_1_w9_11
  · simp only [show ¬ (1 = 1 ∧ 12 < 9) by omega, ↓reduceIte]; exact r2_23_1_1_w9_12
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w10_10 : verifyR2Box 23 1 1 (eC21_35 23 1 10 + eC21_35 23 1 10 + e12EdgeBound e12_21_35 23 1 1 10 10) 10 10 (r2FineWit 23 1 1 10 10) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w10_11 : verifyR2Box 23 1 1 (eC21_35 23 1 10 + eC21_35 23 1 11 + e12EdgeBound e12_21_35 23 1 1 10 11) 10 11 (r2FineWit 23 1 1 10 11) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w10_12 : verifyR2Box 23 1 1 (eC21_35 23 1 10 + eC21_35 23 1 12 + e12EdgeBound e12_21_35 23 1 1 10 12) 10 12 (r2FineWit 23 1 1 10 12) = true := by decide
lemma r2_23_1_1_w10 : checkR2FineW1 23 1 1 10 = true := by
  unfold checkR2FineW1; apply all_range_of_forall; intro W2 hW2; have hW2' : W2 < 13 := hW2; interval_cases W2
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
  · simp only [show ¬ (1 = 1 ∧ 10 < 10) by omega, ↓reduceIte]; exact r2_23_1_1_w10_10
  · simp only [show ¬ (1 = 1 ∧ 11 < 10) by omega, ↓reduceIte]; exact r2_23_1_1_w10_11
  · simp only [show ¬ (1 = 1 ∧ 12 < 10) by omega, ↓reduceIte]; exact r2_23_1_1_w10_12
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w11_11 : verifyR2Box 23 1 1 (eC21_35 23 1 11 + eC21_35 23 1 11 + e12EdgeBound e12_21_35 23 1 1 11 11) 11 11 (r2FineWit 23 1 1 11 11) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w11_12 : verifyR2Box 23 1 1 (eC21_35 23 1 11 + eC21_35 23 1 12 + e12EdgeBound e12_21_35 23 1 1 11 12) 11 12 (r2FineWit 23 1 1 11 12) = true := by decide
lemma r2_23_1_1_w11 : checkR2FineW1 23 1 1 11 = true := by
  unfold checkR2FineW1; apply all_range_of_forall; intro W2 hW2; have hW2' : W2 < 13 := hW2; interval_cases W2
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
  · simp only [show ¬ (1 = 1 ∧ 11 < 11) by omega, ↓reduceIte]; exact r2_23_1_1_w11_11
  · simp only [show ¬ (1 = 1 ∧ 12 < 11) by omega, ↓reduceIte]; exact r2_23_1_1_w11_12
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_1_w12_12 : verifyR2Box 23 1 1 (eC21_35 23 1 12 + eC21_35 23 1 12 + e12EdgeBound e12_21_35 23 1 1 12 12) 12 12 (r2FineWit 23 1 1 12 12) = true := by decide
lemma r2_23_1_1_w12 : checkR2FineW1 23 1 1 12 = true := by
  unfold checkR2FineW1; apply all_range_of_forall; intro W2 hW2; have hW2' : W2 < 13 := hW2; interval_cases W2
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
  · simp only [show ¬ (1 = 1 ∧ 12 < 12) by omega, ↓reduceIte]; exact r2_23_1_1_w12_12
lemma r2_23_1_fine : (List.range (dCSharp 23 1 + 1)).all (checkR2FineW1 23 1 1) = true := by
  apply all_range_of_forall; intro W1 hW1; have hW1' : W1 < 13 := hW1; interval_cases W1
  · exact r2_23_1_1_w0
  · exact r2_23_1_1_w1
  · exact r2_23_1_1_w2
  · exact r2_23_1_1_w3
  · exact r2_23_1_1_w4
  · exact r2_23_1_1_w5
  · exact r2_23_1_1_w6
  · exact r2_23_1_1_w7
  · exact r2_23_1_1_w8
  · exact r2_23_1_1_w9
  · exact r2_23_1_1_w10
  · exact r2_23_1_1_w11
  · exact r2_23_1_1_w12
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_rest_j1 : verifyR2Box 23 1 (1 + 1) (eCSharp 23 1 + eCSharp 23 (1 + 1) + e12_21_35 23 1 (1 + 1)) (dCSharp 23 1) (dCSharp 23 (1 + 1)) (r2CoarseWit 23 1 (1 + 1)) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_rest_j2 : verifyR2Box 23 1 (1 + 2) (eCSharp 23 1 + eCSharp 23 (1 + 2) + e12_21_35 23 1 (1 + 2)) (dCSharp 23 1) (dCSharp 23 (1 + 2)) (r2CoarseWit 23 1 (1 + 2)) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_rest_j3 : verifyR2Box 23 1 (1 + 3) (eCSharp 23 1 + eCSharp 23 (1 + 3) + e12_21_35 23 1 (1 + 3)) (dCSharp 23 1) (dCSharp 23 (1 + 3)) (r2CoarseWit 23 1 (1 + 3)) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_rest_j4 : verifyR2Box 23 1 (1 + 4) (eCSharp 23 1 + eCSharp 23 (1 + 4) + e12_21_35 23 1 (1 + 4)) (dCSharp 23 1) (dCSharp 23 (1 + 4)) (r2CoarseWit 23 1 (1 + 4)) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_rest_j5 : verifyR2Box 23 1 (1 + 5) (eCSharp 23 1 + eCSharp 23 (1 + 5) + e12_21_35 23 1 (1 + 5)) (dCSharp 23 1) (dCSharp 23 (1 + 5)) (r2CoarseWit 23 1 (1 + 5)) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_rest_j6 : verifyR2Box 23 1 (1 + 6) (eCSharp 23 1 + eCSharp 23 (1 + 6) + e12_21_35 23 1 (1 + 6)) (dCSharp 23 1) (dCSharp 23 (1 + 6)) (r2CoarseWit 23 1 (1 + 6)) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_rest_j7 : verifyR2Box 23 1 (1 + 7) (eCSharp 23 1 + eCSharp 23 (1 + 7) + e12_21_35 23 1 (1 + 7)) (dCSharp 23 1) (dCSharp 23 (1 + 7)) (r2CoarseWit 23 1 (1 + 7)) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_rest_j8 : verifyR2Box 23 1 (1 + 8) (eCSharp 23 1 + eCSharp 23 (1 + 8) + e12_21_35 23 1 (1 + 8)) (dCSharp 23 1) (dCSharp 23 (1 + 8)) (r2CoarseWit 23 1 (1 + 8)) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_rest_j9 : verifyR2Box 23 1 (1 + 9) (eCSharp 23 1 + eCSharp 23 (1 + 9) + e12_21_35 23 1 (1 + 9)) (dCSharp 23 1) (dCSharp 23 (1 + 9)) (r2CoarseWit 23 1 (1 + 9)) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_rest_t0 : (List.range 24).all (fun j => verifyR2Box 23 1 (1 + (10 + j)) (eCSharp 23 1 + eCSharp 23 (1 + (10 + j)) + e12_21_35 23 1 (1 + (10 + j))) (dCSharp 23 1) (dCSharp 23 (1 + (10 + j))) (r2CoarseWit 23 1 (1 + (10 + j)))) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_1_rest_t1 : (List.range 9).all (fun j => verifyR2Box 23 1 (1 + (34 + j)) (eCSharp 23 1 + eCSharp 23 (1 + (34 + j)) + e12_21_35 23 1 (1 + (34 + j))) (dCSharp 23 1) (dCSharp 23 (1 + (34 + j))) (r2CoarseWit 23 1 (1 + (34 + j)))) = true := by decide
lemma r2_23_1_rest : (List.range (2 * 23 - 2 - 1 + 1 - 1)).all (fun j2 => if j2 = 0 then true else verifyR2Box 23 1 (1 + j2) (eCSharp 23 1 + eCSharp 23 (1 + j2) + e12_21_35 23 1 (1 + j2)) (dCSharp 23 1) (dCSharp 23 (1 + j2)) (r2CoarseWit 23 1 (1 + j2))) = true := by
  apply all_range_of_forall; intro j2 hj2
  by_cases h0 : j2 = 0
  · simp [h0]
  simp only [h0, ↓reduceIte]
  by_cases h1 : j2 = 1
  · subst h1; exact r2_23_1_rest_j1
  by_cases h2 : j2 = 2
  · subst h2; exact r2_23_1_rest_j2
  by_cases h3 : j2 = 3
  · subst h3; exact r2_23_1_rest_j3
  by_cases h4 : j2 = 4
  · subst h4; exact r2_23_1_rest_j4
  by_cases h5 : j2 = 5
  · subst h5; exact r2_23_1_rest_j5
  by_cases h6 : j2 = 6
  · subst h6; exact r2_23_1_rest_j6
  by_cases h7 : j2 = 7
  · subst h7; exact r2_23_1_rest_j7
  by_cases h8 : j2 = 8
  · subst h8; exact r2_23_1_rest_j8
  by_cases h9 : j2 = 9
  · subst h9; exact r2_23_1_rest_j9
  by_cases ht0 : j2 < 34
  · have h := List.all_eq_true.mp r2_23_1_rest_t0 (j2 - 10) (List.mem_range.mpr (by omega))
    rw [show 10 + (j2 - 10) = j2 by omega] at h; exact h
  have h := List.all_eq_true.mp r2_23_1_rest_t1 (j2 - 34) (List.mem_range.mpr (by omega))
  rw [show 34 + (j2 - 34) = j2 by omega] at h; exact h
lemma r2_23_1 : checkR2ForMD1 23 1 = true := by
  apply all_range_of_forall; intro j2 hj2
  by_cases h0 : j2 = 0
  · subst h0; simpa [r2IsFine] using r2_23_1_fine
  · have h := List.all_eq_true.mp r2_23_1_rest j2 (List.mem_range.mpr hj2)
    have hnf : r2IsFine 23 1 (1 + j2) = false := by simp [r2IsFine, h0]
    simpa [h0, hnf] using h
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_2_c0 : (let d2 := 2 + 0; if !r2IsFine 23 2 d2 then verifyR2Box 23 2 d2 (eCSharp 23 2 + eCSharp 23 d2 + e12_21_35 23 2 d2) (dCSharp 23 2) (dCSharp 23 d2) (r2CoarseWit 23 2 d2) else (List.range (dCSharp 23 2 + 1)).all (checkR2FineW1 23 2 d2)) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_2_c1 : (let d2 := 2 + 1; if !r2IsFine 23 2 d2 then verifyR2Box 23 2 d2 (eCSharp 23 2 + eCSharp 23 d2 + e12_21_35 23 2 d2) (dCSharp 23 2) (dCSharp 23 d2) (r2CoarseWit 23 2 d2) else (List.range (dCSharp 23 2 + 1)).all (checkR2FineW1 23 2 d2)) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_2_c2 : (let d2 := 2 + 2; if !r2IsFine 23 2 d2 then verifyR2Box 23 2 d2 (eCSharp 23 2 + eCSharp 23 d2 + e12_21_35 23 2 d2) (dCSharp 23 2) (dCSharp 23 d2) (r2CoarseWit 23 2 d2) else (List.range (dCSharp 23 2 + 1)).all (checkR2FineW1 23 2 d2)) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_2_c3 : (let d2 := 2 + 3; if !r2IsFine 23 2 d2 then verifyR2Box 23 2 d2 (eCSharp 23 2 + eCSharp 23 d2 + e12_21_35 23 2 d2) (dCSharp 23 2) (dCSharp 23 d2) (r2CoarseWit 23 2 d2) else (List.range (dCSharp 23 2 + 1)).all (checkR2FineW1 23 2 d2)) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_2_c4 : (let d2 := 2 + 4; if !r2IsFine 23 2 d2 then verifyR2Box 23 2 d2 (eCSharp 23 2 + eCSharp 23 d2 + e12_21_35 23 2 d2) (dCSharp 23 2) (dCSharp 23 d2) (r2CoarseWit 23 2 d2) else (List.range (dCSharp 23 2 + 1)).all (checkR2FineW1 23 2 d2)) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_2_c5 : (List.range 24).all (fun j => let d2 := 2 + (5 + j); if !r2IsFine 23 2 d2 then verifyR2Box 23 2 d2 (eCSharp 23 2 + eCSharp 23 d2 + e12_21_35 23 2 d2) (dCSharp 23 2) (dCSharp 23 d2) (r2CoarseWit 23 2 d2) else (List.range (dCSharp 23 2 + 1)).all (checkR2FineW1 23 2 d2)) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_2_c6 : (List.range 12).all (fun j => let d2 := 2 + (29 + j); if !r2IsFine 23 2 d2 then verifyR2Box 23 2 d2 (eCSharp 23 2 + eCSharp 23 d2 + e12_21_35 23 2 d2) (dCSharp 23 2) (dCSharp 23 d2) (r2CoarseWit 23 2 d2) else (List.range (dCSharp 23 2 + 1)).all (checkR2FineW1 23 2 d2)) = true := by decide
lemma r2_23_2 : checkR2ForMD1 23 2 = true := by
  unfold checkR2ForMD1; apply all_range_of_forall; intro j2 hj2
  by_cases h0 : j2 = 0
  · subst h0; exact r2_23_2_c0
  by_cases h1 : j2 = 1
  · subst h1; exact r2_23_2_c1
  by_cases h2 : j2 = 2
  · subst h2; exact r2_23_2_c2
  by_cases h3 : j2 = 3
  · subst h3; exact r2_23_2_c3
  by_cases h4 : j2 = 4
  · subst h4; exact r2_23_2_c4
  by_cases h5 : j2 < 29
  · have h := List.all_eq_true.mp r2_23_2_c5 (j2 - 5) (List.mem_range.mpr (by omega))
    rw [show 5 + (j2 - 5) = j2 by omega] at h; exact h
  have h := List.all_eq_true.mp r2_23_2_c6 (j2 - 29) (List.mem_range.mpr (by omega))
  rw [show 29 + (j2 - 29) = j2 by omega] at h; exact h
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_3_c0 : (let d2 := 3 + 0; if !r2IsFine 23 3 d2 then verifyR2Box 23 3 d2 (eCSharp 23 3 + eCSharp 23 d2 + e12_21_35 23 3 d2) (dCSharp 23 3) (dCSharp 23 d2) (r2CoarseWit 23 3 d2) else (List.range (dCSharp 23 3 + 1)).all (checkR2FineW1 23 3 d2)) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_3_c1 : (List.range 24).all (fun j => let d2 := 3 + (1 + j); if !r2IsFine 23 3 d2 then verifyR2Box 23 3 d2 (eCSharp 23 3 + eCSharp 23 d2 + e12_21_35 23 3 d2) (dCSharp 23 3) (dCSharp 23 d2) (r2CoarseWit 23 3 d2) else (List.range (dCSharp 23 3 + 1)).all (checkR2FineW1 23 3 d2)) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_3_c2 : (List.range 14).all (fun j => let d2 := 3 + (25 + j); if !r2IsFine 23 3 d2 then verifyR2Box 23 3 d2 (eCSharp 23 3 + eCSharp 23 d2 + e12_21_35 23 3 d2) (dCSharp 23 3) (dCSharp 23 d2) (r2CoarseWit 23 3 d2) else (List.range (dCSharp 23 3 + 1)).all (checkR2FineW1 23 3 d2)) = true := by decide
lemma r2_23_3 : checkR2ForMD1 23 3 = true := by
  unfold checkR2ForMD1; apply all_range_of_forall; intro j2 hj2
  by_cases h0 : j2 = 0
  · subst h0; exact r2_23_3_c0
  by_cases h1 : j2 < 25
  · have h := List.all_eq_true.mp r2_23_3_c1 (j2 - 1) (List.mem_range.mpr (by omega))
    rw [show 1 + (j2 - 1) = j2 by omega] at h; exact h
  have h := List.all_eq_true.mp r2_23_3_c2 (j2 - 25) (List.mem_range.mpr (by omega))
  rw [show 25 + (j2 - 25) = j2 by omega] at h; exact h
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_4_c0 : (List.range 24).all (fun j => let d2 := 4 + (0 + j); if !r2IsFine 23 4 d2 then verifyR2Box 23 4 d2 (eCSharp 23 4 + eCSharp 23 d2 + e12_21_35 23 4 d2) (dCSharp 23 4) (dCSharp 23 d2) (r2CoarseWit 23 4 d2) else (List.range (dCSharp 23 4 + 1)).all (checkR2FineW1 23 4 d2)) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_4_c1 : (List.range 13).all (fun j => let d2 := 4 + (24 + j); if !r2IsFine 23 4 d2 then verifyR2Box 23 4 d2 (eCSharp 23 4 + eCSharp 23 d2 + e12_21_35 23 4 d2) (dCSharp 23 4) (dCSharp 23 d2) (r2CoarseWit 23 4 d2) else (List.range (dCSharp 23 4 + 1)).all (checkR2FineW1 23 4 d2)) = true := by decide
lemma r2_23_4 : checkR2ForMD1 23 4 = true := by
  unfold checkR2ForMD1; apply all_range_of_forall; intro j2 hj2
  by_cases h0 : j2 < 24
  · have h := List.all_eq_true.mp r2_23_4_c0 (j2 - 0) (List.mem_range.mpr (by omega))
    rw [show 0 + (j2 - 0) = j2 by omega] at h; exact h
  have h := List.all_eq_true.mp r2_23_4_c1 (j2 - 24) (List.mem_range.mpr (by omega))
  rw [show 24 + (j2 - 24) = j2 by omega] at h; exact h
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_5_c0 : (List.range 24).all (fun j => let d2 := 5 + (0 + j); if !r2IsFine 23 5 d2 then verifyR2Box 23 5 d2 (eCSharp 23 5 + eCSharp 23 d2 + e12_21_35 23 5 d2) (dCSharp 23 5) (dCSharp 23 d2) (r2CoarseWit 23 5 d2) else (List.range (dCSharp 23 5 + 1)).all (checkR2FineW1 23 5 d2)) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_5_c1 : (List.range 11).all (fun j => let d2 := 5 + (24 + j); if !r2IsFine 23 5 d2 then verifyR2Box 23 5 d2 (eCSharp 23 5 + eCSharp 23 d2 + e12_21_35 23 5 d2) (dCSharp 23 5) (dCSharp 23 d2) (r2CoarseWit 23 5 d2) else (List.range (dCSharp 23 5 + 1)).all (checkR2FineW1 23 5 d2)) = true := by decide
lemma r2_23_5 : checkR2ForMD1 23 5 = true := by
  unfold checkR2ForMD1; apply all_range_of_forall; intro j2 hj2
  by_cases h0 : j2 < 24
  · have h := List.all_eq_true.mp r2_23_5_c0 (j2 - 0) (List.mem_range.mpr (by omega))
    rw [show 0 + (j2 - 0) = j2 by omega] at h; exact h
  have h := List.all_eq_true.mp r2_23_5_c1 (j2 - 24) (List.mem_range.mpr (by omega))
  rw [show 24 + (j2 - 24) = j2 by omega] at h; exact h
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_6_c0 : (List.range 24).all (fun j => let d2 := 6 + (0 + j); if !r2IsFine 23 6 d2 then verifyR2Box 23 6 d2 (eCSharp 23 6 + eCSharp 23 d2 + e12_21_35 23 6 d2) (dCSharp 23 6) (dCSharp 23 d2) (r2CoarseWit 23 6 d2) else (List.range (dCSharp 23 6 + 1)).all (checkR2FineW1 23 6 d2)) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_6_c1 : (List.range 9).all (fun j => let d2 := 6 + (24 + j); if !r2IsFine 23 6 d2 then verifyR2Box 23 6 d2 (eCSharp 23 6 + eCSharp 23 d2 + e12_21_35 23 6 d2) (dCSharp 23 6) (dCSharp 23 d2) (r2CoarseWit 23 6 d2) else (List.range (dCSharp 23 6 + 1)).all (checkR2FineW1 23 6 d2)) = true := by decide
lemma r2_23_6 : checkR2ForMD1 23 6 = true := by
  unfold checkR2ForMD1; apply all_range_of_forall; intro j2 hj2
  by_cases h0 : j2 < 24
  · have h := List.all_eq_true.mp r2_23_6_c0 (j2 - 0) (List.mem_range.mpr (by omega))
    rw [show 0 + (j2 - 0) = j2 by omega] at h; exact h
  have h := List.all_eq_true.mp r2_23_6_c1 (j2 - 24) (List.mem_range.mpr (by omega))
  rw [show 24 + (j2 - 24) = j2 by omega] at h; exact h
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_7_c0 : (List.range 24).all (fun j => let d2 := 7 + (0 + j); if !r2IsFine 23 7 d2 then verifyR2Box 23 7 d2 (eCSharp 23 7 + eCSharp 23 d2 + e12_21_35 23 7 d2) (dCSharp 23 7) (dCSharp 23 d2) (r2CoarseWit 23 7 d2) else (List.range (dCSharp 23 7 + 1)).all (checkR2FineW1 23 7 d2)) = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma r2_23_7_c1 : (List.range 7).all (fun j => let d2 := 7 + (24 + j); if !r2IsFine 23 7 d2 then verifyR2Box 23 7 d2 (eCSharp 23 7 + eCSharp 23 d2 + e12_21_35 23 7 d2) (dCSharp 23 7) (dCSharp 23 d2) (r2CoarseWit 23 7 d2) else (List.range (dCSharp 23 7 + 1)).all (checkR2FineW1 23 7 d2)) = true := by decide
lemma r2_23_7 : checkR2ForMD1 23 7 = true := by
  unfold checkR2ForMD1; apply all_range_of_forall; intro j2 hj2
  by_cases h0 : j2 < 24
  · have h := List.all_eq_true.mp r2_23_7_c0 (j2 - 0) (List.mem_range.mpr (by omega))
    rw [show 0 + (j2 - 0) = j2 by omega] at h; exact h
  have h := List.all_eq_true.mp r2_23_7_c1 (j2 - 24) (List.mem_range.mpr (by omega))
  rw [show 24 + (j2 - 24) = j2 by omega] at h; exact h
lemma ok_r2_23 : checkAllR2ForM 23 = true := by
  apply all_range_of_forall; intro j1 hj1; interval_cases j1
  · exact r2_23_1
  · exact r2_23_2
  · exact r2_23_3
  · exact r2_23_4
  · exact r2_23_5
  · exact r2_23_6
  · exact r2_23_7

lemma all_r2_ok (m : ℕ) (hm1 : 23 ≤ m) (hm2 : m ≤ 23) : checkAllR2ForM m = true := by
  interval_cases m
  · exact ok_r2_23


end H7R2Certs

set_option maxHeartbeats 600000 in
theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro m hm1 hm2 d1 d2 hd1 hd7 hd12 hdhi
  have h := H7R2Certs.all_r2_ok m hm1 hm2
  unfold H7R2Certs.checkAllR2ForM H7R2Certs.checkR2ForMD1 H7R2Certs.checkR2FineW1 at h
  have h1 := List.all_eq_true.mp h (d1 - 1) (List.mem_range.mpr (by omega))
  rw [show d1 - 1 + 1 = d1 by omega] at h1
  have h2 := List.all_eq_true.mp h1 (d2 - d1) (List.mem_range.mpr (by omega))
  rw [show d1 + (d2 - d1) = d2 by omega] at h2
  refine ⟨H7R2Certs.r2IsFine m d1 d2, fun W1 W2 hW1 hW2 hord => ?_⟩
  by_cases hf : H7R2Certs.r2IsFine m d1 d2 = true
  · simp only [hf, ↓reduceIte]
    simp only [hf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h2
    change W1 ≤ H7R2Certs.dCSharp m d1 at hW1
    change W2 ≤ H7R2Certs.dCSharp m d2 at hW2
    have h3 := List.all_eq_true.mp h2 W1 (List.mem_range.mpr (by omega))
    have h4 := List.all_eq_true.mp h3 W2 (List.mem_range.mpr (by omega))
    have hno : ¬ (d1 = d2 ∧ W2 < W1) := by intro ⟨heq, hlt⟩; have := hord heq; omega
    simp only [hno, ↓reduceIte] at h4
    exact ⟨H7R2Certs.r2FineWit m d1 d2 W1 W2, h4⟩
  · have hf0 : H7R2Certs.r2IsFine m d1 d2 = false := by cases h' : H7R2Certs.r2IsFine m d1 d2 <;> simp_all
    simp only [hf0, Bool.false_eq_true, ↓reduceIte]
    simp only [hf0, Bool.not_false, ↓reduceIte] at h2
    exact ⟨H7R2Certs.r2CoarseWit m d1 d2, h2⟩
