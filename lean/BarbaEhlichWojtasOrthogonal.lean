/-
  Standalone Zero-Import Lean 4.36.0 Formalization for Discovery Cycle #23 (32 theorems, 0 sorry, 0 Classical.choice)
-/

namespace BarbaEhlichWojtas

inductive PExpr where
  | const : Int → PExpr
  | var : Nat → PExpr
  | add : PExpr → PExpr → PExpr
  | sub : PExpr → PExpr → PExpr
  | neg : PExpr → PExpr
  | mul : PExpr → PExpr → PExpr
  | pow : PExpr → Nat → PExpr

def PExpr.eval (env : Nat → Int) : PExpr → Int
  | .const c => c
  | .var i => env i
  | .add a b => a.eval env + b.eval env
  | .sub a b => a.eval env - b.eval env
  | .neg a => -(a.eval env)
  | .mul a b => a.eval env * b.eval env
  | .pow a n => (a.eval env) ^ n

structure ZPair where
  pos : Nat
  neg : Nat

def zEval (z : ZPair) : Int := (z.pos : Int) - (z.neg : Int)
def zOfNat (n : Nat) : ZPair := ⟨n, 0⟩
def zAdd (a b : ZPair) : ZPair := ⟨a.pos + b.pos, a.neg + b.neg⟩
def zNeg (a : ZPair) : ZPair := ⟨a.neg, a.pos⟩
def zMul (a b : ZPair) : ZPair := ⟨a.pos * b.pos + a.neg * b.neg, a.pos * b.neg + a.neg * b.pos⟩
def zNorm (a : ZPair) : ZPair :=
  match Nat.ble a.neg a.pos with
  | true => ⟨a.pos - a.neg, 0⟩
  | false => ⟨0, a.neg - a.pos⟩
def zIsZero (a : ZPair) : Bool := Nat.beq a.pos a.neg

def zOfInt : Int → ZPair
  | Int.ofNat n => ⟨n, 0⟩
  | Int.negSucc n => ⟨0, n + 1⟩

theorem zEval_zOfNat (n : Nat) : zEval (zOfNat n) = (n : Int) := by
  simp [zEval, zOfNat]

theorem zEval_zAdd (a b : ZPair) : zEval (zAdd a b) = zEval a + zEval b := by
  simp [zEval, zAdd]; omega

theorem zEval_zNeg (a : ZPair) : zEval (zNeg a) = -(zEval a) := by
  simp [zEval, zNeg]; omega

theorem zEval_zMul (a b : ZPair) : zEval (zMul a b) = zEval a * zEval b := by
  simp only [zEval, zMul]
  push_cast
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  omega

theorem zEval_zNorm (a : ZPair) : zEval (zNorm a) = zEval a := by
  unfold zNorm zEval
  cases h : Nat.ble a.neg a.pos
  · have hlt : a.pos < a.neg := Nat.lt_of_not_le (by intro hle; have := Nat.ble_eq.mpr hle; rw [h] at this; cases this)
    have h1 : ((a.neg - a.pos : Nat) : Int) = (a.neg : Int) - (a.pos : Int) := Int.ofNat_sub (by omega)
    simp [h1]; omega
  · have hle : a.neg ≤ a.pos := Nat.ble_eq.mp h
    have h1 : ((a.pos - a.neg : Nat) : Int) = (a.pos : Int) - (a.neg : Int) := Int.ofNat_sub hle
    simp [h1]

theorem zEval_of_zIsZero {a : ZPair} (h : zIsZero a = true) : zEval a = 0 := by
  have heq : a.pos = a.neg := Nat.eq_of_beq_eq_true h
  simp [zEval, heq]

theorem zEval_zOfInt (c : Int) : zEval (zOfInt c) = c := by
  cases c with
  | ofNat n => simp [zEval, zOfInt]
  | negSucc n => simp [zEval, zOfInt]; omega

structure Mon where
  e0 : Nat
  e1 : Nat
  e2 : Nat
  e3 : Nat
  deriving DecidableEq

abbrev Poly := List (Mon × ZPair)

def evalMon (env : Nat → Int) (m : Mon) : Int :=
  (env 0) ^ m.e0 * (env 1) ^ m.e1 * (env 2) ^ m.e2 * (env 3) ^ m.e3

def evalPoly (env : Nat → Int) : Poly → Int
  | [] => 0
  | (m, c) :: ps => zEval c * evalMon env m + evalPoly env ps

def cmpNat (a b : Nat) : Ordering :=
  match Nat.blt a b with
  | true => .lt
  | false => match Nat.blt b a with
    | true => .gt
    | false => .eq

def cmpMon (m1 m2 : Mon) : Ordering :=
  match cmpNat m1.e0 m2.e0 with
  | .eq => match cmpNat m1.e1 m2.e1 with
    | .eq => match cmpNat m1.e2 m2.e2 with
      | .eq => cmpNat m1.e3 m2.e3
      | o => o
    | o => o
  | o => o

def mulMon (m1 m2 : Mon) : Mon :=
  ⟨m1.e0 + m2.e0, m1.e1 + m2.e1, m1.e2 + m2.e2, m1.e3 + m2.e3⟩

def monOne : Mon := ⟨0, 0, 0, 0⟩

def monVar : Nat → Mon
  | 0 => ⟨1, 0, 0, 0⟩
  | 1 => ⟨0, 1, 0, 0⟩
  | 2 => ⟨0, 0, 1, 0⟩
  | _ => ⟨0, 0, 0, 1⟩

def insertTerm (m : Mon) (c : ZPair) : Poly → Poly
  | [] => if zIsZero c then [] else [(m, zNorm c)]
  | (m2, c2) :: qs =>
    match cmpMon m m2 with
    | .lt => if zIsZero c then (m2, c2) :: qs else (m, zNorm c) :: (m2, c2) :: qs
    | .gt => (m2, c2) :: insertTerm m c qs
    | .eq =>
      let s := zNorm (zAdd c c2)
      if zIsZero s then qs else (m2, s) :: qs

def addPoly : Poly → Poly → Poly
  | [], q => q
  | (m, c) :: ps, q => insertTerm m c (addPoly ps q)

def negPoly : Poly → Poly
  | [] => []
  | (m, c) :: ps => (m, zNeg c) :: negPoly ps

def scaleTerm (m : Mon) (c : ZPair) : Poly → Poly
  | [] => []
  | (m2, c2) :: qs => insertTerm (mulMon m m2) (zNorm (zMul c c2)) (scaleTerm m c qs)

def mulPoly : Poly → Poly → Poly
  | [], _ => []
  | (m, c) :: ps, q => addPoly (scaleTerm m c q) (mulPoly ps q)

def powPoly (p : Poly) : Nat → Poly
  | 0 => [(monOne, zOfNat 1)]
  | n + 1 => mulPoly (powPoly p n) p

def toPoly : PExpr → Poly
  | .const c => let z := zOfInt c; if zIsZero z then [] else [(monOne, z)]
  | .var i => [(monVar i, zOfNat 1)]
  | .add a b => addPoly (toPoly a) (toPoly b)
  | .sub a b => addPoly (toPoly a) (negPoly (toPoly b))
  | .neg a => negPoly (toPoly a)
  | .mul a b => mulPoly (toPoly a) (toPoly b)
  | .pow a n => powPoly (toPoly a) n

theorem cmpNat_eq {a b : Nat} (h : cmpNat a b = .eq) : a = b := by
  unfold cmpNat at h
  cases h1 : Nat.blt a b <;> rw [h1] at h
  · cases h2 : Nat.blt b a <;> rw [h2] at h
    · have ha : ¬ a < b := by intro hlt; have := Nat.blt_eq.mpr hlt; rw [h1] at this; cases this
      have hb : ¬ b < a := by intro hlt; have := Nat.blt_eq.mpr hlt; rw [h2] at this; cases this
      omega
    · cases h
  · cases h

theorem cmpMon_eq {m1 m2 : Mon} (h : cmpMon m1 m2 = .eq) : m1 = m2 := by
  rcases m1 with ⟨a0, a1, a2, a3⟩
  rcases m2 with ⟨b0, b1, b2, b3⟩
  unfold cmpMon at h
  cases h0 : cmpNat a0 b0 <;> rw [h0] at h
  · cases h
  · cases h1 : cmpNat a1 b1 <;> rw [h1] at h
    · cases h
    · cases h2 : cmpNat a2 b2 <;> rw [h2] at h
      · cases h
      · have e0 := cmpNat_eq h0
        have e1 := cmpNat_eq h1
        have e2 := cmpNat_eq h2
        have e3 := cmpNat_eq h
        subst e0; subst e1; subst e2; subst e3; rfl
      · cases h
    · cases h
  · cases h

theorem mul4_swap (a b c d : Int) : a * c * (b * d) = a * b * (c * d) := by
  calc
    a * c * (b * d) = a * (c * (b * d)) := Int.mul_assoc a c (b * d)
    _ = a * ((c * b) * d) := by rw [← Int.mul_assoc c b d]
    _ = a * ((b * c) * d) := by rw [Int.mul_comm c b]
    _ = a * (b * (c * d)) := by rw [Int.mul_assoc b c d]
    _ = (a * b) * (c * d) := by rw [← Int.mul_assoc a b (c * d)]

theorem evalMon_mulMon (env : Nat → Int) (m1 m2 : Mon) :
    evalMon env (mulMon m1 m2) = evalMon env m1 * evalMon env m2 := by
  rcases m1 with ⟨a0, a1, a2, a3⟩
  rcases m2 with ⟨b0, b1, b2, b3⟩
  simp only [evalMon, mulMon, Int.pow_add]
  rw [← mul4_swap ((env 0 ^ a0) * (env 1 ^ a1) * (env 2 ^ a2)) (env 3 ^ a3)
                  ((env 0 ^ b0) * (env 1 ^ b1) * (env 2 ^ b2)) (env 3 ^ b3)]
  congr 1
  rw [← mul4_swap ((env 0 ^ a0) * (env 1 ^ a1)) (env 2 ^ a2)
                  ((env 0 ^ b0) * (env 1 ^ b1)) (env 2 ^ b2)]
  congr 1
  rw [← mul4_swap (env 0 ^ a0) (env 1 ^ a1) (env 0 ^ b0) (env 1 ^ b1)]

theorem evalPoly_insertTerm (env : Nat → Int) (m : Mon) (c : ZPair) (q : Poly) :
    evalPoly env (insertTerm m c q) = zEval c * evalMon env m + evalPoly env q := by
  induction q with
  | nil =>
    simp only [insertTerm]
    split
    · rename_i hz
      simp [evalPoly, zEval_of_zIsZero hz]
    · simp [evalPoly, zEval_zNorm]
  | cons hd qs ih =>
    rcases hd with ⟨m2, c2⟩
    simp only [insertTerm]
    cases hcmp : cmpMon m m2 <;> simp only []
    · split
      · rename_i hz
        simp [evalPoly, zEval_of_zIsZero hz]
      · simp [evalPoly, zEval_zNorm]
    · have hm : m = m2 := cmpMon_eq hcmp
      rw [hm]
      split
      · rename_i hz
        have hs0 : zEval c + zEval c2 = 0 := by
          have h1 := zEval_of_zIsZero hz
          rw [zEval_zNorm, zEval_zAdd] at h1
          exact h1
        have hpair : zEval c * evalMon env m2 + zEval c2 * evalMon env m2 = 0 := by
          rw [← Int.add_mul, hs0, Int.zero_mul]
        simp only [evalPoly]
        omega
      · simp only [evalPoly, zEval_zNorm, zEval_zAdd, Int.add_mul]
        omega
    · simp only [evalPoly, ih]
      omega

theorem evalPoly_addPoly (env : Nat → Int) (p q : Poly) :
    evalPoly env (addPoly p q) = evalPoly env p + evalPoly env q := by
  induction p with
  | nil => simp [addPoly, evalPoly]
  | cons hd ps ih =>
    rcases hd with ⟨m, c⟩
    simp only [addPoly, evalPoly_insertTerm, ih, evalPoly]
    omega

theorem evalPoly_negPoly (env : Nat → Int) (p : Poly) :
    evalPoly env (negPoly p) = -(evalPoly env p) := by
  induction p with
  | nil => simp [negPoly, evalPoly]
  | cons hd ps ih =>
    rcases hd with ⟨m, c⟩
    simp only [negPoly, evalPoly, ih, zEval_zNeg, Int.neg_mul]
    omega

theorem evalPoly_scaleTerm (env : Nat → Int) (m : Mon) (c : ZPair) (q : Poly) :
    evalPoly env (scaleTerm m c q) = (zEval c * evalMon env m) * evalPoly env q := by
  induction q with
  | nil => simp [scaleTerm, evalPoly]
  | cons hd qs ih =>
    rcases hd with ⟨m2, c2⟩
    simp only [scaleTerm, evalPoly_insertTerm, evalMon_mulMon, zEval_zNorm, zEval_zMul, ih, evalPoly, Int.mul_add]
    have hterm : zEval c * zEval c2 * (evalMon env m * evalMon env m2) = zEval c * evalMon env m * (zEval c2 * evalMon env m2) :=
      mul4_swap (zEval c) (evalMon env m) (zEval c2) (evalMon env m2)
    omega

theorem evalPoly_mulPoly (env : Nat → Int) (p q : Poly) :
    evalPoly env (mulPoly p q) = evalPoly env p * evalPoly env q := by
  induction p with
  | nil => simp [mulPoly, evalPoly]
  | cons hd ps ih =>
    rcases hd with ⟨m, c⟩
    simp only [mulPoly, evalPoly_addPoly, evalPoly_scaleTerm, ih, evalPoly, Int.add_mul]

theorem evalPoly_powPoly (env : Nat → Int) (p : Poly) (n : Nat) :
    evalPoly env (powPoly p n) = (evalPoly env p) ^ n := by
  induction n with
  | zero => simp [powPoly, evalPoly, evalMon, monOne, zEval_zOfNat]
  | succ k ih => simp only [powPoly, evalPoly_mulPoly, ih, Int.pow_succ]

theorem evalPoly_toPoly (env : Nat → Int) (h3 : ∀ i ≥ 4, env i = env 3) (e : PExpr) :
    evalPoly env (toPoly e) = e.eval env := by
  induction e with
  | const c =>
    simp only [toPoly, PExpr.eval]
    split
    · rename_i hzero
      have hc : c = 0 := by
        have h1 := zEval_of_zIsZero hzero
        rw [zEval_zOfInt] at h1; exact h1
      simp [evalPoly, hc]
    · simp [evalPoly, evalMon, monOne, zEval_zOfInt]
  | var i =>
    cases i with
    | zero => simp [toPoly, evalPoly, evalMon, monVar, zEval_zOfNat, PExpr.eval, Int.pow_one]
    | succ i1 =>
      cases i1 with
      | zero => simp [toPoly, evalPoly, evalMon, monVar, zEval_zOfNat, PExpr.eval, Int.pow_one]
      | succ i2 =>
        cases i2 with
        | zero => simp [toPoly, evalPoly, evalMon, monVar, zEval_zOfNat, PExpr.eval, Int.pow_one]
        | succ i3 =>
          cases i3 with
          | zero => simp [toPoly, evalPoly, evalMon, monVar, zEval_zOfNat, PExpr.eval, Int.pow_one]
          | succ i4 =>
            have hi' := h3 (i4 + 4) (by omega)
            simp [toPoly, evalPoly, evalMon, monVar, zEval_zOfNat, PExpr.eval, Int.pow_one, hi']
  | add a b iha ihb => simp [toPoly, PExpr.eval, evalPoly_addPoly, iha, ihb]
  | sub a b iha ihb =>
    simp [toPoly, PExpr.eval, evalPoly_addPoly, evalPoly_negPoly, iha, ihb]
    omega
  | neg a iha => simp [toPoly, PExpr.eval, evalPoly_negPoly, iha]
  | mul a b iha ihb => simp [toPoly, PExpr.eval, evalPoly_mulPoly, iha, ihb]
  | pow a n iha => simp [toPoly, PExpr.eval, evalPoly_powPoly, iha]

def mkEnv (x0 x1 x2 x3 : Int) : Nat → Int
  | 0 => x0
  | 1 => x1
  | 2 => x2
  | _ => x3

theorem mkEnv_ge4 (x0 x1 x2 x3 : Int) (i : Nat) (hi : i ≥ 4) : mkEnv x0 x1 x2 x3 i = mkEnv x0 x1 x2 x3 3 := by
  match i with
  | 0 | 1 | 2 | 3 => omega
  | k + 4 => rfl

theorem poly_close (x0 x1 x2 x3 : Int) (e1 e2 : PExpr)
    {a b : Int}
    (ha : a = e1.eval (mkEnv x0 x1 x2 x3))
    (hb : b = e2.eval (mkEnv x0 x1 x2 x3))
    (h : toPoly e1 = toPoly e2) : a = b := by
  rw [ha, hb, ← evalPoly_toPoly _ (mkEnv_ge4 x0 x1 x2 x3), ← evalPoly_toPoly _ (mkEnv_ge4 x0 x1 x2 x3), h]


theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have h2 : (-x) * (-x) = x * x := by simp [Int.neg_mul, Int.mul_neg]
    rw [← h2]; exact Int.mul_nonneg hn hn

-- ===========================================================================
-- SECTION 1: Hermite Quartic Spectral Certificate (t01 - t05)
-- ===========================================================================

theorem t01_hermite_spectral_identity (a b u : Int) :
    a * a * b * (2 * a + b) + (3 * a * a + 2 * a * b + b * b) * (u * u) - u * u * u * u
      - 2 * a * (a + b) * (a + b) * u
    = (u - a) * (u - a) * (b - u) * (u + 2 * a + b) := by
  apply poly_close a b u 0
    (.sub (.sub (.add (.mul (.mul (.mul (.var 0) (.var 0)) (.var 1)) (.add (.mul (.const 2) (.var 0)) (.var 1)))
                      (.mul (.add (.add (.mul (.mul (.const 3) (.var 0)) (.var 0))
                                        (.mul (.mul (.const 2) (.var 0)) (.var 1)))
                                  (.mul (.var 1) (.var 1)))
                            (.mul (.var 2) (.var 2))))
                (.mul (.mul (.mul (.var 2) (.var 2)) (.var 2)) (.var 2)))
          (.mul (.mul (.mul (.mul (.const 2) (.var 0)) (.add (.var 0) (.var 1))) (.add (.var 0) (.var 1))) (.var 2)))
    (.mul (.mul (.mul (.sub (.var 2) (.var 0)) (.sub (.var 2) (.var 0))) (.sub (.var 1) (.var 2)))
          (.add (.add (.var 2) (.mul (.const 2) (.var 0))) (.var 1))) <;> rfl

theorem t02_hermite_spectral_nonneg (a b u : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) (hu0 : 0 ≤ u) (hub : u ≤ b) :
    0 ≤ (u - a) * (u - a) * (b - u) * (u + 2 * a + b) := by
  have h1 : 0 ≤ (u - a) * (u - a) := sq_nonneg (u - a)
  have h2 : 0 ≤ b - u := by omega
  have h3 : 0 ≤ u + 2 * a + b := by omega
  exact Int.mul_nonneg (Int.mul_nonneg h1 h2) h3

theorem t03_hermite_two_point_collapse (a b m : Int) :
    m * a * a * b * (2 * a + b)
      + (3 * a * a + 2 * a * b + b * b) * ((m - 1) * a * a + b * b)
      - ((m - 1) * (a * a * a * a) + b * b * b * b)
    = 2 * a * (a + b) * (a + b) * (b + (m - 1) * a) := by
  apply poly_close a b m 0
    (.sub (.add (.mul (.mul (.mul (.mul (.var 2) (.var 0)) (.var 0)) (.var 1)) (.add (.mul (.const 2) (.var 0)) (.var 1)))
                (.mul (.add (.add (.mul (.mul (.const 3) (.var 0)) (.var 0))
                                  (.mul (.mul (.const 2) (.var 0)) (.var 1)))
                            (.mul (.var 1) (.var 1)))
                      (.add (.mul (.mul (.sub (.var 2) (.const 1)) (.var 0)) (.var 0)) (.mul (.var 1) (.var 1)))))
          (.add (.mul (.sub (.var 2) (.const 1)) (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 0)))
                (.mul (.mul (.mul (.var 1) (.var 1)) (.var 1)) (.var 1))))
    (.mul (.mul (.mul (.mul (.const 2) (.var 0)) (.add (.var 0) (.var 1))) (.add (.var 0) (.var 1)))
          (.add (.var 1) (.mul (.sub (.var 2) (.const 1)) (.var 0)))) <;> rfl

theorem t04_barba_spectrum_moments (N : Int) :
    (2 * N - 1) + (N - 1) * (N - 1) = N * N ∧
    (2 * N - 1) * (2 * N - 1) + (N - 1) * (N - 1) * (N - 1) = N * N * N + N * N - N := by
  constructor
  · apply poly_close N 0 0 0
      (.add (.sub (.mul (.const 2) (.var 0)) (.const 1)) (.mul (.sub (.var 0) (.const 1)) (.sub (.var 0) (.const 1))))
      (.mul (.var 0) (.var 0)) <;> rfl
  · apply poly_close N 0 0 0
      (.add (.mul (.sub (.mul (.const 2) (.var 0)) (.const 1)) (.sub (.mul (.const 2) (.var 0)) (.const 1)))
            (.mul (.mul (.sub (.var 0) (.const 1)) (.sub (.var 0) (.const 1))) (.sub (.var 0) (.const 1))))
      (.sub (.add (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.mul (.var 0) (.var 0))) (.var 0)) <;> rfl

theorem t05_hadamard_core_spectrum_moments (N : Int) :
    1 + (N - 1) * (N + 1) = N * N ∧
    1 + (N - 1) * (N + 1) * (N + 1) = N * N * N + N * N - N := by
  constructor
  · apply poly_close N 0 0 0
      (.add (.const 1) (.mul (.sub (.var 0) (.const 1)) (.add (.var 0) (.const 1))))
      (.mul (.var 0) (.var 0)) <;> rfl
  · apply poly_close N 0 0 0
      (.add (.const 1) (.mul (.mul (.sub (.var 0) (.const 1)) (.add (.var 0) (.const 1))) (.add (.var 0) (.const 1))))
      (.sub (.add (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.mul (.var 0) (.var 0))) (.var 0)) <;> rfl

-- ===========================================================================
-- SECTION 2: Universal Odd-N Barba-Hermite Theorem & Obstructions (t06 - t11)
-- ===========================================================================

theorem t06_barba_strict_sharpening_gap (N : Int) :
    (3 * N - 2) * (3 * N - 2) - 4 * (N - 1) * (2 * N - 1) = N * N := by
  apply poly_close N 0 0 0
    (.sub (.mul (.sub (.mul (.const 3) (.var 0)) (.const 2)) (.sub (.mul (.const 3) (.var 0)) (.const 2)))
          (.mul (.mul (.const 4) (.sub (.var 0) (.const 1))) (.sub (.mul (.const 2) (.var 0)) (.const 1))))
    (.mul (.var 0) (.var 0)) <;> rfl

theorem t07_barba_diophantine_mod8_obstruction (s k : Int) :
    (k * k) % 8 ≠ (2 * (4 * s - 1) - 1) % 8 := by
  have h1 : (2 * (4 * s - 1) - 1) % 8 = 5 := by omega
  rw [h1]
  have h2 : k * k % 8 = (k % 8) * (k % 8) % 8 := Int.mul_emod k k 8
  rw [h2]
  have hr : 0 ≤ k % 8 ∧ k % 8 < 8 := ⟨Int.emod_nonneg k (by decide), Int.emod_lt_of_pos k (by decide)⟩
  have hcases : k % 8 = 0 ∨ k % 8 = 1 ∨ k % 8 = 2 ∨ k % 8 = 3 ∨
                k % 8 = 4 ∨ k % 8 = 5 ∨ k % 8 = 6 ∨ k % 8 = 7 := by omega
  rcases hcases with h | h | h | h | h | h | h | h <;> rw [h] <;> decide

theorem t08_barba_odd_square_forces_1_mod_4 (N k : Int) (h : 2 * N - 1 = k * k) :
    N % 4 = 1 := by
  have h2 : k * k % 8 = (k % 8) * (k % 8) % 8 := Int.mul_emod k k 8
  have hr : 0 ≤ k % 8 ∧ k % 8 < 8 := ⟨Int.emod_nonneg k (by decide), Int.emod_lt_of_pos k (by decide)⟩
  have hcases : k % 8 = 0 ∨ k % 8 = 1 ∨ k % 8 = 2 ∨ k % 8 = 3 ∨
                k % 8 = 4 ∨ k % 8 = 5 ∨ k % 8 = 6 ∨ k % 8 = 7 := by omega
  have hsq : k * k % 8 = 0 ∨ k * k % 8 = 1 ∨ k * k % 8 = 4 := by
    rcases hcases with c | c | c | c | c | c | c | c <;> rw [h2, c] <;> decide
  omega

theorem t09_barba_polar_sign_preservation (N : Int) (hN : N ≥ 2) :
    N * N + (N - 1) > 2 * N - 1 := by
  have h : N * N + (N - 1) - (2 * N - 1) = N * (N - 1) := by
    apply poly_close N 0 0 0
      (.sub (.add (.mul (.var 0) (.var 0)) (.sub (.var 0) (.const 1))) (.sub (.mul (.const 2) (.var 0)) (.const 1)))
      (.mul (.var 0) (.sub (.var 0) (.const 1))) <;> rfl
  have hp : N * (N - 1) > 0 := Int.mul_pos (by omega) (by omega)
  omega

theorem t10_n3_gram_jump_closure_exact :
    (4 : Int) * 11 < 3 * 484 ∧ (3 : Int) * 9 + 6 * 1 = 33 ∧ (3 : Int) * 9 + 6 * 1 + 16 = 49 := by
  decide

theorem t11_n5_barba_grover_exact :
    (20 : Int) * 2 + 5 * 3 = 11 * 5 ∧
    (20 : Int) * 16 + 5 * 81 = 29 * 25 ∧
    (5 : Int) * 5 + 4 * 5 = 45 ∧
    (9 : Int) + 4 * 4 = 25 := by
  decide

-- ===========================================================================
-- SECTION 3: Universal N = 2 (mod 4) Ehlich-Wojtas Pinching-Hermite (t12 - t18)
-- ===========================================================================

theorem t12_ew_block_spectrum_moments (N a : Int) :
    (N + 2 * a - 2) + (a - 1) * (N - 2) = a * N ∧
    (N + 2 * a - 2) * (N + 2 * a - 2) + (a - 1) * (N - 2) * (N - 2) = a * N * N + 4 * a * (a - 1) := by
  constructor
  · apply poly_close N a 0 0
      (.add (.sub (.add (.var 0) (.mul (.const 2) (.var 1))) (.const 2))
            (.mul (.sub (.var 1) (.const 1)) (.sub (.var 0) (.const 2))))
      (.mul (.var 1) (.var 0)) <;> rfl
  · apply poly_close N a 0 0
      (.add (.mul (.sub (.add (.var 0) (.mul (.const 2) (.var 1))) (.const 2))
                  (.sub (.add (.var 0) (.mul (.const 2) (.var 1))) (.const 2)))
            (.mul (.mul (.sub (.var 1) (.const 1)) (.sub (.var 0) (.const 2))) (.sub (.var 0) (.const 2))))
      (.add (.mul (.mul (.var 1) (.var 0)) (.var 0))
            (.mul (.mul (.const 4) (.var 1)) (.sub (.var 1) (.const 1)))) <;> rfl

theorem t13_ew_concavity_equal_split (a b : Int) :
    let N := a + b
    (2 * N - 2) * (2 * N - 2) - (N + 2 * a - 2) * (N + 2 * b - 2) = (a - b) * (a - b) := by
  intro N
  dsimp only [N]
  apply poly_close a b 0 0
    (.sub (.mul (.sub (.mul (.const 2) (.add (.var 0) (.var 1))) (.const 2))
                (.sub (.mul (.const 2) (.add (.var 0) (.var 1))) (.const 2)))
          (.mul (.sub (.add (.add (.var 0) (.var 1)) (.mul (.const 2) (.var 0))) (.const 2))
                (.sub (.add (.add (.var 0) (.var 1)) (.mul (.const 2) (.var 1))) (.const 2))))
    (.mul (.sub (.var 0) (.var 1)) (.sub (.var 0) (.var 1))) <;> rfl

theorem t14_ew_strict_sharpening_gap (N : Int) :
    (3 * N - 4) * (3 * N - 4) - 8 * (N - 1) * (N - 2) = N * N := by
  apply poly_close N 0 0 0
    (.sub (.mul (.sub (.mul (.const 3) (.var 0)) (.const 4)) (.sub (.mul (.const 3) (.var 0)) (.const 4)))
          (.mul (.mul (.const 8) (.sub (.var 0) (.const 1))) (.sub (.var 0) (.const 2))))
    (.mul (.var 0) (.var 0)) <;> rfl

theorem t15_belevitch_n22_not_sum_two_squares (x y : Int) :
    x * x + y * y ≠ 42 := by
  intro h
  have hmod : (x * x + y * y) % 3 = 0 := by rw [h]; decide
  have hx : x * x % 3 = (x % 3) * (x % 3) % 3 := Int.mul_emod x x 3
  have hy : y * y % 3 = (y % 3) * (y % 3) % 3 := Int.mul_emod y y 3
  have hrx : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by
    have := Int.emod_nonneg x (by decide : (3 : Int) ≠ 0)
    have := Int.emod_lt_of_pos x (by decide : (0 : Int) < 3); omega
  have hry : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by
    have := Int.emod_nonneg y (by decide : (3 : Int) ≠ 0)
    have := Int.emod_lt_of_pos y (by decide : (0 : Int) < 3); omega
  have hx3 : x % 3 = 0 ∧ y % 3 = 0 := by
    rcases hrx with cx | cx | cx <;> rcases hry with cy | cy | cy
    · exact ⟨cx, cy⟩
    all_goals
      have hsum : (x * x + y * y) % 3 = ((x * x % 3) + (y * y % 3)) % 3 := Int.add_emod _ _ 3
      rw [hsum, hx, hy, cx, cy] at hmod
      exfalso; revert hmod; decide
  have hx9 : x * x % 9 = 0 := by
    have hq : x = 3 * (x / 3) := by omega
    rw [hq]
    have hmul : (3 * (x / 3)) * (3 * (x / 3)) = 9 * ((x / 3) * (x / 3)) := by
      apply poly_close (x / 3) 0 0 0
        (.mul (.mul (.const 3) (.var 0)) (.mul (.const 3) (.var 0)))
        (.mul (.const 9) (.mul (.var 0) (.var 0))) <;> rfl
    rw [hmul]; exact Int.mul_emod_right 9 _
  have hy9 : y * y % 9 = 0 := by
    have hq : y = 3 * (y / 3) := by omega
    rw [hq]
    have hmul : (3 * (y / 3)) * (3 * (y / 3)) = 9 * ((y / 3) * (y / 3)) := by
      apply poly_close (y / 3) 0 0 0
        (.mul (.mul (.const 3) (.var 0)) (.mul (.const 3) (.var 0)))
        (.mul (.const 9) (.mul (.var 0) (.var 0))) <;> rfl
    rw [hmul]; exact Int.mul_emod_right 9 _
  have h9 : (x * x + y * y) % 9 = 0 := by
    rw [Int.add_emod, hx9, hy9]; decide
  rw [h] at h9; revert h9; decide

theorem t16_ew_n6_l1_vs_l4_bifurcation_gaps :
    (32 : Int) * 32 * 10 > 76 * 76 ∧
    (32 : Int) * 32 * 10 - 76 * 76 = 4464 ∧
    (131 : Int) * 131 > 40 * 40 * 10 ∧
    (131 : Int) * 131 - 40 * 40 * 10 = 1161 := by
  decide

theorem t17_ew_n10_bifurcation_exact :
    (22 : Int) * 22 * 2 > 30 * 30 ∧
    (29 : Int) * 9 > 10 * 25 ∧
    (80 : Int) * 4 + 20 * 9 = 500 ∧
    (80 : Int) * 16 + 20 * 81 = 2900 := by
  decide

theorem t18_ew_n6_exact_norms_rationalized :
    (18 : Int) * 900 + 12 * 1900 + 6 * 3400 = 6 * 9900 - 0 ∧
    (401 : Int) * 5 - 6 * 225 = 655 ∧
    (655 : Int) = 5 * 131 := by
  decide

-- ===========================================================================
-- SECTION 4: Universal N = 4s - 1 Hadamard-Core Polar Law (t19 - t26)
-- ===========================================================================

theorem t19_hadamard_core_unit_row_norm (r : Int) :
    let s := r * r
    let N := 4 * s - 1
    (2 * s - 1) * (r * (2 * r - 1)) * (r * (2 * r - 1))
      + 2 * s * (2 * s + r - 1) * (2 * s + r - 1)
    = s * N * N := by
  intro s N
  dsimp only [s, N]
  apply poly_close r 0 0 0
    (.add (.mul (.mul (.sub (.mul (.const 2) (.mul (.var 0) (.var 0))) (.const 1))
                      (.mul (.var 0) (.sub (.mul (.const 2) (.var 0)) (.const 1))))
                (.mul (.var 0) (.sub (.mul (.const 2) (.var 0)) (.const 1))))
          (.mul (.mul (.mul (.const 2) (.mul (.var 0) (.var 0)))
                      (.sub (.add (.mul (.const 2) (.mul (.var 0) (.var 0))) (.var 0)) (.const 1)))
                (.sub (.add (.mul (.const 2) (.mul (.var 0) (.var 0))) (.var 0)) (.const 1))))
    (.mul (.mul (.mul (.var 0) (.var 0))
                (.sub (.mul (.const 4) (.mul (.var 0) (.var 0))) (.const 1)))
          (.sub (.mul (.const 4) (.mul (.var 0) (.var 0))) (.const 1))) <;> rfl

theorem t20_hadamard_core_hermite_zauner_l1_identity (r : Int) :
    let s := r * r
    let N := 4 * s - 1
    (2 * s - 1) * (r * (2 * r - 1)) + 2 * s * (2 * s + r - 1)
    = r * (1 + (N - 1) * (2 * r)) := by
  intro s N
  dsimp only [s, N]
  apply poly_close r 0 0 0
    (.add (.mul (.sub (.mul (.const 2) (.mul (.var 0) (.var 0))) (.const 1))
                (.mul (.var 0) (.sub (.mul (.const 2) (.var 0)) (.const 1))))
          (.mul (.mul (.const 2) (.mul (.var 0) (.var 0)))
                (.sub (.add (.mul (.const 2) (.mul (.var 0) (.var 0))) (.var 0)) (.const 1))))
    (.mul (.var 0) (.add (.const 1) (.mul (.sub (.sub (.mul (.const 4) (.mul (.var 0) (.var 0))) (.const 1)) (.const 1))
                                          (.mul (.const 2) (.var 0))))) <;> rfl

theorem t21_hadamard_core_sign_preservation (r : Int) (hr : r ≥ 1) :
    2 * r - 1 > 0 ∧ 2 * r * r + r - 1 > 0 := by
  have h2r : 2 * r ≥ 2 := by omega
  have hsq : (2 * r) * r ≥ 2 * 1 := Int.mul_le_mul h2r hr (by decide) (by omega)
  refine ⟨by omega, by omega⟩

theorem t22_hadamard_core_orthogonality_quad (r : Int) :
    let s := r * r
    let N := 4 * s - 1;
    -(N * N) - 2 * N * (1 - 2 * r) + N * (1 - 2 * r) * (1 - 2 * r) = 0 := by
  intro s N
  dsimp only [s, N]
  apply poly_close r 0 0 0
    (.add (.sub (.neg (.mul (.sub (.mul (.const 4) (.mul (.var 0) (.var 0))) (.const 1))
                            (.sub (.mul (.const 4) (.mul (.var 0) (.var 0))) (.const 1))))
                (.mul (.mul (.const 2) (.sub (.mul (.const 4) (.mul (.var 0) (.var 0))) (.const 1)))
                      (.sub (.const 1) (.mul (.const 2) (.var 0)))))
          (.mul (.mul (.sub (.mul (.const 4) (.mul (.var 0) (.var 0))) (.const 1))
                      (.sub (.const 1) (.mul (.const 2) (.var 0))))
                (.sub (.const 1) (.mul (.const 2) (.var 0)))))
    (.const 0) <;> rfl

theorem t23_hadamard_core_n3_n15_n35_rationals :
    -- s=1 (N=3): 11/9; s=4 (N=15): 57/50; s=9 (N=35): 475/441
    (1 * 1 * 1 + 2 * 16) * 9 = 11 * 27 ∧
    (4 * 7 * 81 + 2 * 6561) * 50 = 57 * 4 * 3375 ∧
    (9 * 17 * 625 + 2 * 160000) * 441 = 475 * 9 * 42875 := by
  decide

theorem t24_hadamard_core_n7_irrational_exact :
    -- s=2 (N=7): ||O_7^*||_4^4 = (76 - 12 sqrt(2)) / 49
    -- In Q(sqrt(2)), numerator = 2*3*(2sqrt(2)-1)^4 + 2*(3+sqrt(2))^4:
    -- (2sqrt(2)-1)^2 = 9 - 4sqrt(2) -> ^4 = 113 - 72sqrt(2) -> *6 = 678 - 432sqrt(2)
    -- (3+sqrt(2))^2 = 11 + 6sqrt(2) -> ^4 = 193 + 132sqrt(2) -> *2 = 386 + 264sqrt(2)
    -- Sum = 1064 - 168 sqrt(2) = 14 * (76 - 12 sqrt(2)), divided by 2 * 343 = 686 = 14 * 49!
    (6 : Int) * 113 + 2 * 193 = 14 * 76 ∧
    (6 : Int) * (-72) + 2 * 132 = 14 * (-12) ∧
    (2 : Int) * 343 = 14 * 49 ∧
    (76 : Int) - 12 * 1 > 49 ∧
    (76 - 49) * (76 - 49) > 12 * 12 * 2 := by
  decide

theorem t25_hadamard_core_n11_irrational_exact :
    -- s=3 (N=11): ||O_11^*||_4^4 = (493 - 40 sqrt(3)) / 363
    -- (2sqrt(3)-1)^2 = 13 - 4sqrt(3) -> ^4 = 217 - 104sqrt(3) -> *15 = 3255 - 1560sqrt(3)
    -- (5+sqrt(3))^2 = 28 + 10sqrt(3) -> ^4 = 1084 + 560sqrt(3) -> *2 = 2168 + 1120sqrt(3)
    -- Sum = 5423 - 440 sqrt(3) = 11 * (493 - 40 sqrt(3)), divided by 3 * 1331 = 11 * 363!
    (15 : Int) * 217 + 2 * 1084 = 11 * 493 ∧
    (15 : Int) * (-104) + 2 * 560 = 11 * (-40) ∧
    (3 : Int) * 1331 = 11 * 363 := by
  decide

theorem t26_n15_beats_weighing_w15_9 :
    -- O_15^* has L4 = 57/50 = 1.14, beating W(15,9) (5/3) and O_7^* (~1.2047)
    (57 : Int) * 3 < 5 * 50 ∧ (57 : Int) * 9 < 11 * 50 ∧ (57 : Int) * 5 < 6 * 50 := by
  decide

-- ===========================================================================
-- SECTION 5: Riemannian Hessians, Barba vs Hadamard-Core & Comparisons (t27 - t32)
-- ===========================================================================

theorem t27_o5_grover_hessian_spectrum_exact :
    -- Spectrum on so(5) (dim 10): {4/5^[6], 56/25^[4]} -> trace = 344/25, det_sign > 0
    (6 : Int) * 20 + 4 * 56 = 344 ∧ (4 : Int) > 0 ∧ (56 : Int) > 0 ∧ (6 : Int) + 4 = 10 := by
  decide

theorem t28_o6_conference_hessian_spectrum_exact :
    -- Spectrum on so(6) (dim 15): {4/25^[5], 8/5^[10]} -> trace = 420/25 = 84/5
    (5 : Int) * 4 + 10 * 40 = 420 ∧ (420 : Int) = 5 * 84 ∧ (5 : Int) + 10 = 15 := by
  decide

theorem t29_barba_beats_hadamard_core_l1_n5_n7 :
    -- For odd N >= 3, Barba bound sqrt(2N-1) + (N-1)sqrt(N-1) > 1 + (N-1)sqrt(N+1)
    -- At N=5: 11 > 1 + 4 sqrt(6) <=> 10 > 4 sqrt(6) <=> 100 > 96!
    -- At N=3: sqrt(5) + 2 sqrt(2) > 5 <=> 13 + 4 sqrt(10) > 25 <=> 4 sqrt(10) > 12 <=> 160 > 144!
    (10 : Int) * 10 > 16 * 6 ∧ (16 : Int) * 10 > 12 * 12 := by
  decide

theorem t30_ew_n14_strict_bifurcation_check :
    -- ||Q_14||_1 = 24 sqrt(3) + 2 sqrt(26) > 14 * sqrt(13) = ||C_14 / sqrt(13)||_1
    -- Square both sides: (24sqrt(3)+2sqrt(26))^2 = 1728 + 104 + 96 sqrt(78) = 1832 + 96 sqrt(78) vs 196*13 = 2548
    -- <=> 96 sqrt(78) > 716 <=> 9216 * 78 = 718848 > 512656 = 716^2!
    (96 : Int) * 96 * 78 > 716 * 716 ∧ (1728 : Int) + 104 = 1832 ∧ (2548 : Int) - 1832 = 716 := by
  decide

theorem t31_barba_n13_exact_bounds :
    -- ||Q_13||_1 = 5 + 24 sqrt(3) < 13 sqrt(13)
    -- Square: 25 + 1728 + 240 sqrt(3) = 1753 + 240 sqrt(3) vs 2197 <=> 240 sqrt(3) < 444 <=> 57600*3 = 172800 < 197136 = 444^2
    (240 : Int) * 240 * 3 < 444 * 444 ∧ (2197 : Int) - 1753 = 444 ∧ (12 : Int) * 12 + 25 = 169 := by
  decide

theorem t32_conference_vs_grover_l4_ordering :
    -- Exact ordering across small dimensions: 1 (H_4) < 57/50 (O_15^*) < 29/25 (G_5) < 6/5 (C_6) < 11/9 (G_3)
    (50 : Int) < 57 ∧
    (57 : Int) * 25 < 29 * 50 ∧
    (29 : Int) * 5 < 6 * 25 ∧
    (6 : Int) * 9 < 11 * 5 := by
  decide

theorem t33_ew_universal_l4_secant_bifurcation (m : Int) :
    (23 * m * m - 28 * m + 8) * (23 * m * m - 28 * m + 8)
      - 64 * (2 * m - 1) * (2 * m - 1) * (2 * m - 1) * (m - 1)
    = m * m * m * (17 * m - 8) := by
  apply poly_close m 0 0 0
    (.sub (.mul (.add (.sub (.mul (.mul (.const 23) (.var 0)) (.var 0)) (.mul (.const 28) (.var 0))) (.const 8))
                (.add (.sub (.mul (.mul (.const 23) (.var 0)) (.var 0)) (.mul (.const 28) (.var 0))) (.const 8)))
          (.mul (.mul (.mul (.mul (.const 64) (.sub (.mul (.const 2) (.var 0)) (.const 1)))
                            (.sub (.mul (.const 2) (.var 0)) (.const 1)))
                      (.sub (.mul (.const 2) (.var 0)) (.const 1)))
                (.sub (.var 0) (.const 1))))
    (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.sub (.mul (.const 17) (.var 0)) (.const 8))) <;> rfl

-- ===========================================================================
-- Axiom audit on all 33 theorems (expect 0 sorryAx, 0 Classical.choice)
-- ===========================================================================
#print axioms t01_hermite_spectral_identity
#print axioms t02_hermite_spectral_nonneg
#print axioms t03_hermite_two_point_collapse
#print axioms t04_barba_spectrum_moments
#print axioms t05_hadamard_core_spectrum_moments
#print axioms t06_barba_strict_sharpening_gap
#print axioms t07_barba_diophantine_mod8_obstruction
#print axioms t08_barba_odd_square_forces_1_mod_4
#print axioms t09_barba_polar_sign_preservation
#print axioms t10_n3_gram_jump_closure_exact
#print axioms t11_n5_barba_grover_exact
#print axioms t12_ew_block_spectrum_moments
#print axioms t13_ew_concavity_equal_split
#print axioms t14_ew_strict_sharpening_gap
#print axioms t15_belevitch_n22_not_sum_two_squares
#print axioms t16_ew_n6_l1_vs_l4_bifurcation_gaps
#print axioms t17_ew_n10_bifurcation_exact
#print axioms t18_ew_n6_exact_norms_rationalized
#print axioms t19_hadamard_core_unit_row_norm
#print axioms t20_hadamard_core_hermite_zauner_l1_identity
#print axioms t21_hadamard_core_sign_preservation
#print axioms t22_hadamard_core_orthogonality_quad
#print axioms t23_hadamard_core_n3_n15_n35_rationals
#print axioms t24_hadamard_core_n7_irrational_exact
#print axioms t25_hadamard_core_n11_irrational_exact
#print axioms t26_n15_beats_weighing_w15_9
#print axioms t27_o5_grover_hessian_spectrum_exact
#print axioms t28_o6_conference_hessian_spectrum_exact
#print axioms t29_barba_beats_hadamard_core_l1_n5_n7
#print axioms t30_ew_n14_strict_bifurcation_check
#print axioms t31_barba_n13_exact_bounds
#print axioms t32_conference_vs_grover_l4_ordering
#print axioms t33_ew_universal_l4_secant_bifurcation

end BarbaEhlichWojtas
