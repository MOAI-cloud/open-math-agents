import Fourier

/-!
# A rational spline lower bound for the Barnard–Steinerberger constant

Research contribution by @MOAI-cloud using Codex (GPT-6).

* `measure_le_value` applies the Fourier theorem to measures.
* `Witness.one_atom` allows a single atom together with a density.
* `Witness.check_sound` verifies a certificate for any finite list of integer
  coefficients in the basis of truncated divided powers.
* `Witness.lower_bound` proves a strict inequality using one explicit list.
  The arithmetic proof is by kernel reduction. It needs no external data.

See `lower.md` for the normalization and an outline of the proof.
-/

/-! An integer certificate for the autocorrelation of a spline, using divided powers. -/

namespace BarnardSteinerberger.Witness
set_option autoImplicit false

abbrev Poly := List ℤ
abbrev Row := ℤ × Poly
abbrev Table := List Row

def add : Poly → Poly → Poly
  | [], g => g
  | a :: f, [] => a :: f
  | a :: f, b :: g => (a + b) :: add f g

def plusAt (c : ℤ) : ℕ → Poly → Poly
  | 0, [] => [c]
  | 0, a :: f => (a+c) :: f
  | n+1, [] => 0 :: plusAt c n []
  | n+1, a :: f => a :: plusAt c n f

def move (d : ℤ) : Poly → Poly
  | [] => []
  | a :: f =>
    let g := move d f
    add (a :: g) (g.map (d * ·))

def alt (t : ℤ) : Poly → Poly
  | [] => []
  | a :: f => (t * a) :: alt (-t) f

def floorP (w : ℤ) : Poly → ℤ
  | [] => 0
  | a :: f => a + w * min 0 (floorP w f)

def put (x : ℤ) (n : ℕ) (c : ℤ) : Table → Table
  | [] => [(x,plusAt c n [])]
  | (r,p) :: ps =>
    if r < x then (x,plusAt c n []) :: (r,p) :: ps
    else if r = x then (r,plusAt c n p) :: ps
    else (r,p) :: put x n c ps

structure Term where
  x : ℤ
  i : ℕ
  c : ℤ

def Term.opp (a : Term) : ℤ := if a.i % 2 = 0 then -a.c else a.c

def pair (a b : Term) : Term :=
  ⟨b.x - a.x, a.i + b.i + 1, a.opp * b.c⟩

def prod (p q : List Term) : List Term :=
  p.flatMap fun a => q.filterMap fun b => if a.x < b.x then some (pair a b) else none

def profile (p : List Term) (m K : ℤ) : List Term :=
  (p.map fun a => ⟨a.x,a.i,a.c*m*K⟩) ++ prod p p

def valid (B : ℤ) (p : List Term) : Bool :=
  p.all fun a => decide (B % a.i.factorial = 0)

def pack (B : ℤ) (p : List Term) : Table :=
  p.foldr (fun a l => put a.x a.i (a.c * (B / a.i.factorial)) l) []

def scan (tight : Bool) (L : ℤ) : ℤ → Poly → Table → Bool
  | m, v, [] =>
    let f := move m v
    (decide (0 ≤ m)) && (decide (m = 0) || decide (L ≤ floorP m v) ||
          decide (L ≤ floorP m (alt 1 f))) &&
          (!tight || f.all (fun a => decide (a = 0)))
  | m, v, (x,p)::xs =>
    let w := m - x
    let f := move w v
    (decide (0 ≤ w)) && (decide (w = 0) || decide (L ≤ floorP w v) ||
      decide (L ≤ floorP w (alt 1 f))) && scan tight L x (add f p) xs

def mass (B : ℤ) (p : List Term) : ℤ :=
  (p.map (fun a => a.c * (B / (a.i+1).factorial) * a.x^(a.i+1))).sum

def check (p : List Term) (m K B L u v : ℤ) : Bool :=
  let q := profile p m K
  let M := mass B p
  decide (0 < m ∧ 0 < K ∧ 0 < B ∧ 0 < L ∧ 0 ≤ u ∧ 0 < v) &&
  p.all (fun a => decide (0 ≤ a.x ∧ B % (a.i+1).factorial = 0)) &&
  valid B p && valid B q &&
  scan true 0 m [] (pack B p) &&
  scan false L m [] (pack B q) &&
  decide (u * (B * m * K + M)^2 < v * (L * B * m))

end BarnardSteinerberger.Witness

/-!
The certificate for nonnegativity sweeps from the largest knot to zero.
At the current position m, v represents the active polynomial in m-x.
Moving to the next knot adds its polynomial after translating v.
-/

noncomputable section
namespace BarnardSteinerberger.Witness

def peval : Poly → ℝ → ℝ
  | [], _ => 0
  | a :: f, x => a + x * peval f x

lemma ev_add (a b : Poly) (x : ℝ) :
    peval (add a b) x = peval a x + peval b x := by
  induction a generalizing b with
  | nil => simp [add,peval]
  | cons u a ih =>
    cases b with
    | nil => simp [add,peval]
    | cons v b =>
      rw [add,peval,ih,peval,peval,Int.cast_add]
      ring

lemma ev_at (c : ℤ) (i : ℕ) (p : Poly) (x : ℝ) :
    peval (plusAt c i p) x = c * x ^ i + peval p x := by
  induction i generalizing p with
  | zero => cases p <;> simp [plusAt,peval,add_comm,add_assoc]
  | succ i ih =>
    cases p <;> simp only [plusAt,peval,ih,pow_succ] <;> push_cast <;> ring

lemma ev_mul (c : ℤ) (p : Poly) (x : ℝ) :
    peval (p.map (c * ·)) x = c * peval p x := by
  induction p with
  | nil => simp [peval]
  | cons a p ih => rw [List.map_cons, peval, ih, peval, Int.cast_mul]; ring

lemma ev_move (d : ℤ) (p : Poly) (x : ℝ) :
    peval (move d p) x = peval p (x + d) := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [move, ev_add, peval, ev_mul, ih, peval]
    ring

lemma ev_alt (t : ℤ) (p : Poly) (x : ℝ) :
    peval (alt t p) x = t * peval p (-x) := by
  induction p generalizing t with
  | nil => simp [peval,alt]
  | cons a p ih =>
    rw [alt,peval,ih,peval,Int.cast_mul,Int.cast_neg]
    ring

lemma ev_zero (v : Poly) (hv : v.all (fun a => decide (a = 0)) = true)
    (x : ℝ) : peval v x = 0 := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hv
    simp [peval,hv.1,ih hv.2]

lemma floor_le (p : Poly) {w : ℤ} {x : ℝ} (hx : 0 ≤ x) (hw : x ≤ w) :
    (floorP w p : ℝ) ≤ peval p x := by
  induction p with
  | nil => simp [floorP,peval]
  | cons a p ih =>
    rw [floorP,peval,Int.cast_add,Int.cast_mul,Int.cast_min,Int.cast_zero]
    apply add_le_add_right
    exact (mul_le_mul_of_nonpos_right hw (min_le_left _ _)).trans
      (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans ih) hx)

lemma cell_bound (m x L : ℤ) (v : Poly)
    (h : m - x = 0 ∨ L ≤ floorP (m-x) v ∨
      L ≤ floorP (m-x) (alt 1 (move (m-x) v)))
    {y : ℝ} (hx : x ≤ y) (hy : y < m) :
    (L : ℝ) ≤ peval v (m-y) := by
  rcases h with h | h | h
  · have hh : m = x := sub_eq_zero.mp h
    exact False.elim ((not_lt_of_ge hx) (hh ▸ hy))
  · exact (Int.cast_le.mpr h).trans (floor_le v (by linarith) (by push_cast; linarith))
  · have a := (Int.cast_le.mpr h).trans (floor_le _ (x := y - x)
      (by linarith) (by push_cast; linarith))
    rw [ev_alt, Int.cast_one, one_mul, ev_move, Int.cast_sub] at a
    rwa [show -(y - x) + ((m:ℝ) - x) = m-y by ring] at a

def gate (active : Bool) (x y : ℝ) : ℝ :=
  if active = true ∧ x ≤ y then 0 else 1

def atRows (active : Bool) : Table → ℝ → ℝ
  | [], _ => 0
  | (x,v) :: ps, y => gate active x y * peval v (x-y) + atRows active ps y

lemma ev_put (b : Bool) (x : ℤ) (i : ℕ) (c : ℤ) (g : Table) (y : ℝ) :
    atRows b (put x i c g) y =
      gate b x y * (c * ((x:ℝ)-y)^i) + atRows b g y := by
  induction g with
  | nil => simp [put,atRows,ev_at,peval]
  | cons z g ih =>
    rcases z with ⟨r,p⟩
    rw [put]
    split
    · simp [atRows,ev_at,peval]
    · split
      · subst r
        simp only [atRows,ev_at]
        ring
      · rw [atRows,ih,atRows]
        ring

theorem scan_sound (tight : Bool) (L m : ℤ) (v : Poly) (ps : Table)
    (h : scan tight L m v ps = true) :
    (∀ y : ℝ, 0 ≤ y → y < m → (L:ℝ) ≤ peval v (m-y) + atRows true ps y) ∧
    (tight = true → ∀ y : ℝ, peval v (m-y) + atRows false ps y = 0) ∧
    (∀ y : ℝ, (m:ℝ) ≤ y → atRows true ps y = 0) := by
  induction ps generalizing m v with
  | nil =>
    simp only [scan, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    refine ⟨fun y hy hu => ?_, fun ht y => ?_, fun _ _ => rfl⟩
    · simp only [atRows, add_zero]
      apply cell_bound m 0 L v _ (by simpa) hu
      simpa only [sub_zero, or_assoc] using h.1.2
    · obtain hf := h.2.resolve_left (by simp [ht])
      simpa [ev_move,atRows,sub_eq_neg_add] using ev_zero _ hf (-y)
  | cons z ps ih =>
    rcases z with ⟨x,p⟩
    simp only [scan, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases ih _ _ h.2 with ⟨a,b,c⟩
    have le : (x:ℝ) ≤ m := Int.cast_le.mpr (sub_nonneg.mp h.1.1)
    have eql (y : ℝ) : ((x:ℝ)-y)+((m-x:ℤ):ℝ) = m-y := by push_cast; ring
    refine ⟨fun y hy hu => ?_, fun ht y => ?_, fun y hy => ?_⟩
    · by_cases hl : y < (x:ℝ)
      · have hb := a y hy hl
        rw [ev_add,ev_move,eql,add_assoc] at hb
        simpa [atRows,gate,not_le.mpr hl] using hb
      · have hr := le_of_not_gt hl
        have hb := cell_bound m x L v (by simpa only [or_assoc] using h.1.2) hr hu
        simpa [atRows,gate,hr,c y hr] using hb
    · have hb := b ht y
      rw [ev_add,ev_move,eql,add_assoc] at hb
      simpa [atRows,gate] using hb
    · have hr := le.trans hy
      simp [atRows,gate,hr,c y hr]

end BarnardSteinerberger.Witness
end

/-! Interpretation by truncated divided powers. The two orientations
use complementary conventions at a knot, including for degree zero. -/

noncomputable section
namespace BarnardSteinerberger.Witness

def dp (n : ℕ) (u : ℝ) : ℝ := u ^ n / n.factorial

lemma dp_zero (x : ℝ) : dp 0 x = 1 := by simp [dp]

lemma dp_origin (n : ℕ) : dp (n+1) 0 = 0 := by simp [dp]

def Term.right (a : Term) (x : ℝ) : ℝ :=
  if x < a.x then a.c * dp a.i (a.x - x) else 0

def Term.left (a : Term) (x : ℝ) : ℝ :=
  if a.x ≤ x then a.opp * dp a.i (x - a.x) else 0

def right (p : List Term) (x : ℝ) := (p.map fun a => a.right x).sum
def left (p : List Term) (x : ℝ) := (p.map fun a => a.left x).sum

@[simp] lemma right_cons (a : Term) (p : List Term) (y : ℝ) :
    right (a::p) y = a.right y + right p y := by simp [right]
@[simp] lemma left_cons (a : Term) (p : List Term) (y : ℝ) :
    left (a::p) y = a.left y + left p y := by simp [left]
@[simp] lemma right_nil (x : ℝ) : right [] x = 0 := rfl
@[simp] lemma left_nil (x : ℝ) : left [] x = 0 := rfl

lemma Term.diff (a : Term) (y : ℝ) :
    a.right y - a.left y = a.c * dp a.i (a.x-y) := by
  by_cases h : y < a.x
  · simp [Term.right,Term.left,h,not_le_of_gt h]
  · simp only [Term.right,Term.left,h,if_false, le_of_not_gt h,if_true,zero_sub]
    rw [show (a.x:ℝ)-y = -(y-a.x) by ring]
    unfold Term.opp dp
    split
    next ht =>
      rw [(Nat.even_iff.mpr ht).neg_pow]
      push_cast
      ring
    next ht =>
      have ho : Odd a.i := Nat.not_even_iff_odd.mp (mt Nat.even_iff.mp ht)
      rw [ho.neg_pow]
      ring

lemma cast_exact {B : ℤ} {i : ℕ} (h : B % i.factorial = 0) :
    (((B / i.factorial : ℤ) : ℝ)) = B / (i.factorial:ℝ) := by
  apply (eq_div_iff (by positivity : (i.factorial:ℝ) ≠ 0)).2
  exact_mod_cast Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero h)

lemma ev_pack (b : Bool) (B : ℤ) (p : List Term) (h : valid B p = true)
    (y : ℝ) :
    atRows b (pack B p) y = B * (right p y - if b then 0 else left p y) := by
  induction p with
  | nil => simp [pack,atRows]
  | cons a p ih =>
    simp only [valid,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    change atRows b (put _ _ _ (pack B p)) y = _
    rw [ev_put,ih h.2,Int.cast_mul,cast_exact h.1,right_cons,left_cons]
    cases b
    · simp only [gate,Bool.false_eq_true,false_and,if_false,one_mul]
      rw [show a.right y + right p y - (a.left y + left p y) =
        (a.right y - a.left y) + (right p y - left p y) by ring,a.diff]
      unfold dp
      ring
    · by_cases hy : y < a.x
      · simp [gate,Term.right,hy,not_le_of_gt hy,dp]
        ring
      · simp [gate,Term.right,hy,le_of_not_gt hy]

lemma on_interval (B m L : ℤ) (hv : (0:ℤ) < B) (p : List Term) (h : valid B p = true)
    (tight : Bool) (hs : scan tight L m [] (pack B p) = true) :
    (∀ y : ℝ, 0 ≤ y → y < m → (L:ℝ) ≤ B * right p y) ∧
    (tight = true → ∀ y : ℝ, right p y = left p y) ∧
    (∀ y : ℝ, (m:ℝ) ≤ y → right p y = 0) := by
  obtain ⟨hl,he,hz⟩ := scan_sound _ _ _ _ _ hs
  have hb : (B:ℝ) ≠ 0 := by exact_mod_cast hv.ne'
  exact ⟨fun y h₁ h₂ => by simpa [ev_pack _ _ _ h, peval] using hl y h₁ h₂,
    fun ht y => by simpa [ev_pack _ _ _ h, peval, hb, sub_eq_zero] using he ht y,
    fun y hy => by simpa [ev_pack _ _ _ h, hb] using hz y hy⟩

@[simp] lemma right_append (p q : List Term) (x : ℝ) :
    right (p++q) x = right p x + right q x := by simp [right]

lemma prof_eval (p : List Term) (m K : ℤ) (x : ℝ) :
    right (profile p m K) x = m * (K:ℝ) * right p x + right (prod p p) x := by
  unfold profile
  rw [right_append]
  congr 1
  induction p with
  | nil => simp
  | cons a p ih =>
    rw [List.map_cons,right_cons,right_cons,ih]
    simp only [Term.right,Int.cast_mul]
    split <;> ring

end BarnardSteinerberger.Witness
end

/-! Exact integration of a product of two oppositely oriented steps. -/

noncomputable section
namespace BarnardSteinerberger.Witness
open MeasureTheory Set intervalIntegral

@[fun_prop] lemma dp_cont (n : ℕ) : Continuous (dp n) := by
  unfold dp
  fun_prop

lemma dp_deriv (i : ℕ) (u : ℝ) : HasDerivAt (dp (i+1)) (dp i u) u := by
  convert! (hasDerivAt_pow (i+1) u).div_const (((i+1).factorial : ℕ) : ℝ) using 1
  unfold dp
  rw [Nat.factorial_succ]
  push_cast
  field_simp

lemma dp_beta (a b : ℝ) (i j : ℕ) :
    (∫ x in a..b, dp i (x-a) * dp j (b-x)) = dp (i+j+1) (b-a) := by
  induction j generalizing i with
  | zero =>
    simp only [dp_zero, mul_one, Nat.add_zero]
    have h := integral_eq_sub_of_hasDerivAt (a := a) (b := b)
      (f := fun x => dp (i+1) (x-a)) (f' := fun x => dp i (x-a))
      (fun x _ => by simpa [Function.comp_def] using!
        (dp_deriv i (x-a)).comp x ((hasDerivAt_id' x).sub_const a))
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
    simpa [dp_origin] using h
  | succ j ih =>
    have h := integral_mul_deriv_eq_deriv_mul
      (a := a) (b := b) (u := fun x => dp (i+1) (x-a)) (v := fun x => dp (j+1) (b-x))
      (u' := fun x => dp i (x-a)) (v' := fun x => -dp j (b-x))
      (fun x _ => by simpa [Function.comp_def] using!
        (dp_deriv i (x-a)).comp x ((hasDerivAt_id' x).sub_const a))
      (fun x _ => by simpa [Function.comp_def] using!
        (dp_deriv j (b-x)).comp x ((hasDerivAt_id' x).const_sub b))
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
    rw [show i + j.succ + 1 = i + 1 + j + 1 by omega, ← ih (i+1)]
    simp only [sub_self,dp_origin,zero_mul,mul_zero,zero_sub,
      mul_neg,intervalIntegral.integral_neg] at h
    linarith

lemma strip (u v : ℝ) (m : ℝ) (hm : 0 < m) (i j : ℕ) :
    let f := (Ico (u/m) (v/m)).indicator (fun x => dp i (m*x-u) * dp j (v-m*x))
    Integrable f ∧ m * (∫ x, f x) = if u < v then dp (i+j+1) (v-u) else 0 := by
  dsimp only
  constructor
  · rw [integrable_indicator_iff measurableSet_Ico]
    exact (by fun_prop : Continuous _).integrableOn_Icc.mono_set Ico_subset_Icc_self
  by_cases h : u < v
  · rw [if_pos h,MeasureTheory.integral_indicator measurableSet_Ico,
        ← integral_Icc_eq_integral_Ico,
        ← BarnardSteinerberger.interval_Icc (div_le_div_of_nonneg_right h.le hm.le)]
    rw [integral_comp_mul_left (fun y => dp i (y-u) * dp j (v-y)) hm.ne',
      smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hm.ne', one_mul, mul_div_cancel₀ _ hm.ne',
      mul_div_cancel₀ _ hm.ne',dp_beta]
  · have le := div_le_div_of_nonneg_right (le_of_not_gt h) hm.le
    simp [Ico_eq_empty_of_le le,h]

lemma mixed (a b : Term) (m : ℝ) (hm : 0 < m) (t : ℝ) :
    let f := fun x => a.left (m*x) * b.right (m*(x+t))
    Integrable f ∧ m * (∫ x, f x) = (pair a b).right (m*t) := by
  let v : ℝ := b.x - m*t
  have eq :
      (fun x => a.left (m*x) * b.right (m*(x+t))) =
      fun x => ((a.opp:ℝ) * b.c) * (Ico ((a.x:ℝ)/m) (v/m)).indicator
        (fun z => dp a.i (m*z-a.x) * dp b.i (v-m*z)) x := by
    funext x
    have H₁ : (a.x:ℝ)/m ≤ x ↔ a.x ≤ m*x := by rw [div_le_iff₀ hm,mul_comm]
    have H₂ : x < v/m ↔ m*(x+t) < b.x := by
      rw [lt_div_iff₀ hm]
      unfold v
      constructor <;> intro H <;> nlinarith
    rw [Term.left,Term.right,Set.indicator]
    simp only [mem_Ico,H₁,H₂]
    rw [show v - m*x = (b.x:ℝ)-m*(x+t) by unfold v; ring]
    split_ifs <;> first | tauto | ring
  have h := strip a.x v m hm a.i b.i
  dsimp only at h ⊢
  rw [eq]
  refine ⟨h.1.const_mul _,?_⟩
  rw [MeasureTheory.integral_const_mul,mul_left_comm,h.2,Term.right,pair]
  dsimp only
  rw [Int.cast_sub,Int.cast_mul,show v - a.x = (b.x:ℝ)-a.x-m*t by unfold v; ring]
  have iff : (a.x:ℝ) < v ↔ m*t < (b.x:ℝ)-a.x := by unfold v; constructor <;> intro hh <;> linarith
  simp only [iff]
  split <;> simp

end BarnardSteinerberger.Witness
end

/-! Autocorrelation from a finite sum. For nonnegative lags only strictly
positive differences of knot locations can contribute. -/

noncomputable section
namespace BarnardSteinerberger.Witness
open MeasureTheory Set

def fromOne (a : Term) (q : List Term) : List Term :=
  q.filterMap (fun b => if a.x < b.x then some (pair a b) else none)

lemma integrate_one (a : Term) (q : List Term) (m : ℝ) (hm : 0 < m)
    (t : ℝ) (ht : 0 ≤ t) :
    let f := fun x => a.left (m*x) * right q (m*(x+t))
    Integrable f ∧ m * (∫ x, f x) = right (fromOne a q) (m*t) := by
  dsimp only
  induction q with
  | nil => simp [fromOne]
  | cons b q ih =>
    obtain ⟨hb,hbe⟩ := mixed a b m hm t
    simp_rw [right_cons,mul_add (a.left _)]
    refine ⟨hb.add ih.1,?_⟩
    rw [integral_add hb ih.1,mul_add,hbe,ih.2]
    by_cases h : a.x < b.x
    · simp [fromOne,h]
    · have hba : (b.x:ℝ) ≤ a.x := by exact_mod_cast le_of_not_gt h
      have hh : ¬ m*t < (b.x:ℝ)-a.x := not_lt.mpr <|
        (sub_nonpos.mpr hba).trans (mul_nonneg hm.le ht)
      have hz : (pair a b).right (m*t) = 0 := by simp [pair,Term.right,hh]
      simp [fromOne,h,hz]

lemma integrate_sum (p q : List Term) (m : ℝ) (hm : 0 < m)
    (t : ℝ) (ht : 0 ≤ t) :
    let f := fun x => left p (m*x) * right q (m*(x+t))
    Integrable f ∧ m * (∫ x, f x) = right (prod p q) (m*t) := by
  dsimp only
  induction p with
  | nil => simp [prod]
  | cons a p ih =>
    obtain ⟨ha,he⟩ := integrate_one a q m hm t ht
    simp_rw [left_cons,add_mul]
    refine ⟨ha.add ih.1,?_⟩
    rw [integral_add ha ih.1,mul_add,he,ih.2]
    simp [prod,fromOne]

lemma mass_one (B : ℤ) (a : Term)
    (ha : 0 ≤ a.x) (hd : B % (a.i+1).factorial = 0)
    (m : ℝ) (hm : 0 < m) :
    let f := (Ici (0:ℝ)).indicator (fun x => a.right (m*x))
    Integrable f ∧ B * (m * (∫ x, f x)) =
      ((a.c * (B / (a.i+1).factorial) * a.x^(a.i+1) : ℤ) : ℝ) := by
  let z : Term := ⟨0,0,-1⟩
  have E : (fun x => z.left (m*x) * a.right (m*(x+0))) =
      (Ici (0:ℝ)).indicator (fun x => a.right (m*x)) := by
    funext x
    simp [z,Term.left,Term.opp,dp_zero,Set.indicator,mul_nonneg_iff_of_pos_left hm,
      ite_mul]
  have h := mixed z a m hm 0
  dsimp only at h ⊢
  rw [E,mul_zero] at h
  refine ⟨h.1,?_⟩
  rw [h.2,Int.cast_mul,Int.cast_mul,cast_exact hd,Int.cast_pow]
  rcases ha.eq_or_lt with h₀|h₀
  · simp [z,pair,Term.right,← h₀]
  · have h₁ : 0 < (a.x:ℝ) := by exact_mod_cast h₀
    simp [z,pair,Term.opp,Term.right,h₁,dp]
    ring

lemma mass_list (B : ℤ) (p : List Term)
    (hc : p.all (fun a => decide (0 ≤ a.x ∧ B % (a.i+1).factorial = 0)) = true)
    (m : ℝ) (hm : 0 < m) :
    let f := (Ici (0:ℝ)).indicator (fun x => right p (m*x))
    Integrable f ∧ B * (m * (∫ x, f x)) = mass B p := by
  dsimp only
  induction p with
  | nil => simp [mass]
  | cons a p ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨ha,he⟩ := mass_one B a hc.1.1 hc.1.2 m hm
    obtain ⟨hp,hq⟩ := ih hc.2
    have e : (Ici (0:ℝ)).indicator (fun x => right (a::p) (m*x)) =
        fun x => (Ici (0:ℝ)).indicator (fun y => a.right (m*y)) x +
                 (Ici (0:ℝ)).indicator (fun y => right p (m*y)) x := by
      funext x
      by_cases h : 0 ≤ x <;> simp [h]
    rw [e]
    refine ⟨ha.add hp,?_⟩
    rw [integral_add ha hp,mul_add,mul_add,he,hq]
    simp [mass]

lemma left_zero (p : List Term) (h : ∀ a ∈ p, 0 ≤ a.x)
    (y : ℝ) (hy : y < 0) : left p y = 0 := by
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  have he : ¬(a.x:ℝ) ≤ y := not_le.mpr <| hy.trans_le (by exact_mod_cast h a ha)
  simp [Term.left,he]

end BarnardSteinerberger.Witness
end

/-!
The moment theorem applies directly to a probability measure. Extract from
the distribution of its difference the contribution of a single atom and
a nonnegative density, on positive and negative lags separately.
-/
noncomputable section
namespace BarnardSteinerberger
open MeasureTheory Set
open scoped ENNReal ComplexConjugate

theorem measure_le_value {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {c : ℝ} (hc : 0 ≤ c)
    (h : ENNReal.ofReal c • volume.restrict (Icc (-1 : ℝ) 1) ≤ differences μ) :
    c ≤ value := by
  unfold value
  apply le_csInf
  · exact ⟨_, 3, 0, by norm_num, rfl⟩
  rintro y ⟨q,m,_,rfl⟩
  let L : ℝ := q
  let S := band m
  have Hfeas : Feasible L S c (fun j => ∫ x, wave L j x ∂μ) := by
    refine ⟨hc, height_le_half hc h, ?_, ?_⟩
    · simp
    intro a ha
    constructor
    · rw [← eval_integral]
      have eq : (∫ x, trig L S a x ∂μ) = ↑(∫ x, (trig L S a x).re ∂μ) := by
        rw [← integral_complex_ofReal]
        exact integral_congr_ae (Filter.Eventually.of_forall fun x => (ha x).coe_re.symm)
      rw [eq]
      exact ⟨integral_nonneg (fun x => (ha x).1), rfl⟩
    · simp_rw [← difference_wave]
      rw [← eval_integral]
      have hint := trig_integrable L S a (differences μ)
      have hpos : 0 ≤ᵐ[differences μ] fun x => (trig L S a x).re :=
        Filter.Eventually.of_forall fun x => (ha x).1
      have H := integral_mono_measure h hpos hint.re
      rw [integral_smul_measure, ENNReal.toReal_ofReal hc, smul_eq_mul] at H
      exact H.trans_eq (integral_re hint)
  apply le_csSup (s := {d | ∃ z, Feasible L S d z}) _ ⟨_,Hfeas⟩
  exact ⟨1/2, by rintro x ⟨z,hz⟩; exact hz.2.1⟩

namespace Witness

def spike (a b : ℝ≥0∞) (f : ℝ → ℝ≥0∞) : Measure ℝ :=
  b • (a • Measure.dirac (0:ℝ) + volume.withDensity f)

lemma lint_spike (a b : ℝ≥0∞) {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ x, g x ∂spike a b f) = b * (a * g 0 + ∫⁻ x, f x * g x) := by
  rw [spike,lintegral_smul_measure,lintegral_add_measure,lintegral_smul_measure,
      lintegral_dirac,lintegral_withDensity_eq_lintegral_mul _ hf hg]
  rfl

lemma diffuse {f g : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ x, f x * ∫⁻ y, f y * g (y-x)) = ∫⁻ t, corr f t * g t := by
  have shift (x : ℝ) :
      f x * (∫⁻ y, f y * g (y-x)) = ∫⁻ t, f x * f (x+t) * g t := by
    rw [← lintegral_add_left_eq_self (fun y => f y * g (y-x)) x]
    rw [← lintegral_const_mul _ (by fun_prop)]
    simp [mul_assoc]
  simp_rw [shift]
  rw [lintegral_lintegral_swap (by unfold Function.uncurry; fun_prop)]
  apply lintegral_congr
  intro t
  exact lintegral_mul_const _ (by fun_prop)

lemma spike_lower (a b : ℝ≥0∞) {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    [IsProbabilityMeasure (spike a b f)] {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    b * (b * (∫⁻ t, (a*f t + a*f (-t) + corr f t) * g t)) ≤
      ∫⁻ t, g t ∂differences (spike a b f) := by
  have hi : Measurable (fun x : ℝ => ∫⁻ y, f y * g (y-x)) :=
    Measurable.lintegral_prod_right (by unfold Function.uncurry; fun_prop)
  have he : Measurable (fun x : ℝ => ∫⁻ y, g (y-x) ∂spike a b f) :=
    Measurable.lintegral_prod_right (by unfold Function.uncurry; fun_prop)
  rw [differences,lintegral_map hg (by fun_prop),lintegral_prod _ (by fun_prop),
    lint_spike a b hf he]
  have atX (x : ℝ) : (∫⁻ y, g (y-x) ∂spike a b f) =
      b * (a*g (-x) + ∫⁻ y, f y * g (y-x)) := by
    simpa only [zero_sub] using lint_spike a b hf (g := fun y => g (y-x)) (by fun_prop)
  simp_rw [atX]
  have dist (x : ℝ) : f x * (b * (a*g (-x) + ∫⁻ y, f y * g (y-x))) =
      b * (a * (f x * g (-x)) + f x * (∫⁻ y, f y * g (y-x))) := by ring
  have dist' (t : ℝ) : (a*f t + a*f (-t) + corr f t) * g t =
      a * (f t * g t) + (a * (f (-t) * g t) + corr f t * g t) := by ring
  simp_rw [dist,dist']
  have r : (∫⁻ t, f (-t) * g t) = ∫⁻ x, f x * g (-x) := by
    simpa using lintegral_neg_eq_self (fun x => f x * g (-x))
  rw [lintegral_add_left (by fun_prop),lintegral_add_left (by fun_prop),
    lintegral_const_mul _ (by fun_prop),lintegral_const_mul _ (by fun_prop),r,
    lintegral_const_mul _ (by fun_prop),lintegral_add_left (by fun_prop),
    lintegral_const_mul _ (by fun_prop),diffuse hf hg]
  simp only [sub_zero,neg_zero]
  let w := b * (a * (∫⁻ t, f t * g t) + (a * (∫⁻ x, f x * g (-x)) +
      ∫⁻ t, corr f t * g t))
  calc
    b*w ≤ b*w + b*(a*(b*(a*g 0))) := le_self_add
    _ = _ := by unfold w; ring

end Witness
end BarnardSteinerberger
end

noncomputable section
namespace BarnardSteinerberger.Witness
open MeasureTheory Set
open scoped ENNReal

lemma height_of_spike {a b d : ℝ≥0∞} {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) [IsProbabilityMeasure (spike a b f)]
    (hp : ∀ t : ℝ, 0 ≤ t → t < 1 → d ≤ a*f t + corr f t) :
    (b * (b*d)) • volume.restrict (Icc (-1:ℝ) 1) ≤ differences (spike a b f) := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  refine Measure.le_iff.mpr fun A hA => ?_
  let g := A.indicator (fun _ => (1:ℝ≥0∞))
  have hg : Measurable g := measurable_const.indicator hA
  have he (μ : Measure ℝ) : (∫⁻ t, g t ∂μ) = μ A := by
    simpa [g] using (lintegral_indicator_const (μ := μ) hA 1)
  have he' : (b*(b*d)) * volume (A ∩ Ioo (-1:ℝ) 1) =
      b * (b * (∫⁻ t in A ∩ Ioo (-1:ℝ) 1, d)) := by
    rw [setLIntegral_const]
    ac_rfl
  rw [Measure.smul_apply,Measure.restrict_apply hA,smul_eq_mul,he',← he]
  apply le_trans _ (spike_lower a b hf hg)
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ zero_le) zero_le
  refine le_trans (setLIntegral_mono' (hA.inter measurableSet_Ioo) ?_)
    (setLIntegral_le_lintegral _ _)
  rintro t ⟨ta,tl,tr⟩
  have ts : d ≤ a * f |t| + corr f |t| := hp |t| (abs_nonneg t) (abs_lt.mpr ⟨tl,tr⟩)
  rw [corr_abs] at ts
  rw [show g t = 1 from indicator_of_mem ta _,mul_one]
  refine ts.trans (add_le_add ?_ le_rfl)
  rcases le_total 0 t with hx | hx
  · rw [abs_of_nonneg hx]
    exact le_self_add
  · rw [abs_of_nonpos hx]
    exact le_add_self

/-- A lower bound from an atom of mass K and a nonnegative integrable profile.
The sum is normalized only at the end. Endpoints of the lag interval are
unnecessary for this criterion. -/
theorem one_atom {K T : ℝ} (hK : 0 < K) (hT : 0 ≤ T) {p : ℝ → ℝ}
    (hp : Measurable p) (hI : Integrable p) (hpos : ∀ x, 0 ≤ p x)
    (ht : ∀ t : ℝ, 0 ≤ t → t < 1 →
      Integrable (fun x => p x * p (x+t)) ∧ T ≤ K*p t + ∫ x, p x * p (x+t)) :
    T / (K + ∫ x, p x)^2 ≤ value := by
  let f := fun x => ENNReal.ofReal (p x)
  let a := ENNReal.ofReal K
  let N := K + ∫ x, p x
  let b := ENNReal.ofReal N⁻¹
  have hM : 0 ≤ ∫ x, p x := integral_nonneg hpos
  have hN : 0 < N := add_pos_of_pos_of_nonneg hK hM
  have hf : Measurable f := hp.ennreal_ofReal
  have : IsProbabilityMeasure (spike a b f) := by
    rw [isProbabilityMeasure_iff]
    have hm := lint_spike a b hf (g := fun _ => 1) measurable_const
    simp only [lintegral_const, one_mul, mul_one] at hm
    rw [hm,show (∫⁻ x, f x) = ENNReal.ofReal (∫ x, p x) from
      (ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall hpos)).symm]
    unfold b a
    rw [ENNReal.ofReal_inv_of_pos hN, ← ENNReal.ofReal_add hK.le hM]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hN).ne' ENNReal.ofReal_ne_top
  have hc : ∀ t : ℝ, 0 ≤ t → t < 1 → ENNReal.ofReal T ≤ a*f t + corr f t := by
    intro t h₁ h₂
    obtain ⟨hi,h⟩ := ht t h₁ h₂
    have H (x : ℝ) := mul_nonneg (hpos x) (hpos (x+t))
    apply (ENNReal.ofReal_le_ofReal h).trans_eq
    rw [ENNReal.ofReal_add (mul_nonneg hK.le (hpos t)) (integral_nonneg H),
        ENNReal.ofReal_mul hK.le,
        ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall H)]
    simp_rw [ENNReal.ofReal_mul (hpos _)]
    rfl
  refine measure_le_value (μ := spike a b f) (div_nonneg hT (sq_nonneg _)) ?_
  rw [show T / (K + ∫ x, p x)^2 = N⁻¹ * (N⁻¹ * T) by unfold N; rw [div_eq_mul_inv,← inv_pow]; ring,
    ENNReal.ofReal_mul (inv_nonneg.mpr hN.le), ENNReal.ofReal_mul (inv_nonneg.mpr hN.le)]
  exact height_of_spike hf hc

end BarnardSteinerberger.Witness
end

noncomputable section
namespace BarnardSteinerberger.Witness
open MeasureTheory Set

lemma meas (p : List Term) : Measurable (right p) := by
  induction p with
  | nil => exact measurable_const
  | cons a p ih =>
    change Measurable (fun x => a.right x + right p x)
    refine Measurable.add ?_ ih
    unfold Term.right
    exact Measurable.ite (measurableSet_lt measurable_id measurable_const) (by fun_prop) measurable_const

lemma ratio_bound {u v L B m K M r : ℝ} (hv : 0 < v) (hb : 0 < B) (hm : 0 < m)
    (hk : 0 < K) (hr : 0 ≤ r) (he : B * (m * r) = M)
    (h : u * (B*m*K+M)^2 < v*(L*B*m)) :
    u / v < L/(B*m) / (K+r)^2 := by
  rw [lt_div_iff₀ (by positivity), div_mul_eq_mul_div, div_lt_div_iff₀ hv (by positivity)]
  apply lt_of_mul_lt_mul_left _ (mul_pos hb hm).le
  rw [← he] at h
  convert! h using 1 <;> ring

/-- Validity for an arbitrary accepted certificate. -/
theorem check_sound {p : List Term} {m K B L u v : ℤ}
    (h : check p m K B L u v = true) : (u:ℝ) / v < value := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hm,hk,hb,hl,_,hv⟩,hc⟩,hp⟩,hq⟩,hs⟩,ht⟩,hi⟩
  have pm : 0 < (m:ℝ) := by exact_mod_cast hm
  have pk : 0 < (K:ℝ) := by exact_mod_cast hk
  have pb : 0 < (B:ℝ) := by exact_mod_cast hb
  have pl : 0 < (L:ℝ) := by exact_mod_cast hl
  have pv : 0 < (v:ℝ) := by exact_mod_cast hv
  obtain ⟨low,equal,high⟩ := on_interval B m 0 hb p hp true hs
  have pos : ∀ a ∈ p, 0 ≤ a.x := fun a ha =>
    (of_decide_eq_true (List.all_eq_true.mp hc a ha)).1
  let f : ℝ → ℝ := fun x => right p (m*x)
  have fneg (x : ℝ) (hx : x < 0) : f x = 0 :=
    (equal rfl _).trans (left_zero p pos _ (mul_neg_of_pos_of_neg pm hx))
  have fn (x : ℝ) : 0 ≤ f x := by
    rcases lt_or_ge x 0 with hx | hx
    · exact (fneg x hx).ge
    rcases lt_or_ge (m*x) (m:ℝ) with h₁ | h₁
    · have hp' := low _ (mul_nonneg pm.le hx) h₁
      rw [Int.cast_zero] at hp'
      exact nonneg_of_mul_nonneg_right hp' pb
    exact (high _ h₁).ge
  have fm := mass_list B p hc m pm
  have eq : (Ici (0:ℝ)).indicator (fun x => right p (m*x)) = f := by
    ext x
    rcases lt_or_ge x 0 with hx | hx
    · simp [fneg x hx, not_le_of_gt hx]
    · exact indicator_of_mem hx _
  dsimp only at fm
  rw [eq] at fm
  refine lt_of_lt_of_le (ratio_bound (u := u) (L := L) pv pb pm pk
    (integral_nonneg fn) fm.2 (by exact_mod_cast hi)) ?_
  refine one_atom pk (div_nonneg pl.le (mul_pos pb pm).le)
    ((meas p).comp (by fun_prop : Measurable (fun x : ℝ => (m:ℝ)*x))) fm.1 fn ?_
  intro t t₀ t₁
  have he := integrate_sum p p m pm t t₀
  dsimp only at he
  simp_rw [← equal rfl] at he
  have hq' := (on_interval B m L hb _ hq false ht).1 _ (mul_nonneg pm.le t₀)
    (by simpa using mul_lt_mul_of_pos_left t₁ pm)
  rw [prof_eval,← he.2] at hq'
  refine ⟨he.1,(div_le_iff₀ (mul_pos pb pm)).2 ?_⟩
  unfold f
  convert! hq' using 1
  ring

end BarnardSteinerberger.Witness
end

/-! The explicit certificate and the resulting strict bound. -/

namespace BarnardSteinerberger.Witness
def sample : List Term :=
  [ ⟨235747,0,23182322530071239985580122428514694695744595909462262347126793205536968072206595189776304040728321313419⟩,
    ⟨197981,2,-2038689376280211690566221943461077468169444911860115415874132226090967240029578447335610040320⟩,
    ⟨197981,3,-15172707538678323125392596668972701944731792377793745524122651694351549420762748742755900⟩,
    ⟨197981,4,418985650990553293002138663569487683721460568970921124214637808764951667100383551720⟩,
    ⟨197981,5,2962635710617210441994708937816248672005079095021956655965205157151414626883720⟩,
    ⟨197981,6,-116395975300445439282386770305436335129206443626723131793870445824836635440⟩,
    ⟨197981,7,-334956060931077054927655660937504078285468012482020035609144171985120⟩,
    ⟨197981,8,38418443205343764341789066725350060169254660023696861011232411520⟩,
    ⟨197981,9,-57168734119908938296581000749638956212345152295838002734080⟩,
    ⟨197981,10,-13517896053269708547604122779016619701985290339538406400⟩,
    ⟨197981,11,72019199864930159059943942897267871493106114803200⟩,
    ⟨197981,12,4897285650546374992353696102790572314045875200⟩,
    ⟨197981,13,-56636481408128549912522261496155538355200⟩,
    ⟨188830,11,-1317934281738644019841532875005873835320529766400⟩,
    ⟨188830,12,46225651376679436013684552865671472461030400⟩,
    ⟨188830,13,-1232966033758815338709930713588926848000⟩,
    ⟨188830,14,-1648190278252371913905894153628723200⟩,
    ⟨188830,15,30687960026843101931512531968000⟩,
    ⟨188830,16,338617248263460255817728000⟩,
    ⟨160215,4,179285503752545135050752109246206642480801540259324991311084731107053896892494538944⟩,
    ⟨160215,5,2668622837801120945808884921568177564613102322804269233425597546154595450610040⟩,
    ⟨160215,6,-84688177943853324414416301706273708494035017098641047470204005001417313200⟩,
    ⟨160215,7,-1381006040078713390585025253993120108749634221296402188682434825334560⟩,
    ⟨160215,8,34051336243428072081864321041555475005088173788631546341645057920⟩,
    ⟨160215,9,479554934576719404025687333723540697604475622265670091756160⟩,
    ⟨160215,10,-14445432743160147134015309691574639756856768295658464000⟩,
    ⟨160215,11,-142974632926057241628661723317234813126369041222400⟩,
    ⟨160215,12,6450679618462688025493171360147843011052108800⟩,
    ⟨160215,13,23103464247301099165674207383077930598400⟩,
    ⟨160215,16,3717170662009245561888768000⟩,
    ⟨151064,9,14979755206538386761055146381672023624412233020627614677760⟩,
    ⟨151064,10,-445966113489246617113099545613266816946807757374406400⟩,
    ⟨151064,11,-17863283877759441724671957106053333887245687353600⟩,
    ⟨151064,12,628695553016998354641871816944166392482457600⟩,
    ⟨151064,14,-3346487354819499597257625586742630400⟩,
    ⟨151064,15,-73804753721154157958432816640000⟩,
    ⟨122449,6,-15766645096068936142637478164930502554975214978804163518224579460967689600⟩,
    ⟨122449,7,-352024241328738217477723630170409187572503392703872475218200293927600⟩,
    ⟨122449,8,12621876133991936331524306999134937937741063023918712279368549760⟩,
    ⟨122449,9,330202229947167425384825927016525453938572175757484631397120⟩,
    ⟨122449,10,-6704457336503641032345763365626209897646598683292672000⟩,
    ⟨122449,11,-178552097558924841982547564170634077843548018777600⟩,
    ⟨122449,12,1096215840698394889293307860032564830221542400⟩,
    ⟨122449,13,562710231736148380695106495523487645081600⟩,
    ⟨122449,14,-3515370640778728948555141498221926400⟩,
    ⟨113298,7,-170337890721413234271647514651850209658046494159646527148783204816880⟩,
    ⟨113298,8,3803157716283603903761992169708845607195601363300577746702766080⟩,
    ⟨113298,9,136358993655156001549464740693693610978481849093918887980160⟩,
    ⟨113298,10,-3572176598900811151391835761744367401961545299785312000⟩,
    ⟨113298,11,-79099955429231117835721550704017670270765134336000⟩,
    ⟨113298,13,-433441682883449393198269301059208120294400⟩,
    ⟨113298,15,-194300588467268980609360960512000⟩,
    ⟨113298,16,2160679226629144024387584000⟩,
    ⟨84683,8,1386543194719307941568220764315871976223753646121076474865331200⟩,
    ⟨84683,9,41276677612320345793642342532404484527042446482213378526720⟩,
    ⟨84683,10,-1649929301673753974315272703077607896995739722648729600⟩,
    ⟨84683,11,-60330327221757552767892366838338214311546730694400⟩,
    ⟨84683,12,1215519604133856389183000124053081945642649600⟩,
    ⟨84683,16,994388299699105298058559488000⟩,
    ⟨75532,5,1936944369003418695335958411880573819931168752442255059547583451197767188147920⟩,
    ⟨75532,6,-28830964414026408125206661662066666172622514072512908057523256458571722240⟩,
    ⟨75532,7,-914944520751163092347229624028288530937355119420024072676232231070560⟩,
    ⟨75532,8,14919956886040378420534440348204647597062141470189448431475184640⟩,
    ⟨75532,9,397840212016199533558590515268427257438791934831787782739200⟩,
    ⟨75532,10,-5626445699748731444764877223787231745738162298499449600⟩,
    ⟨75532,11,-191039169729889706433695574748590968040715020000000⟩,
    ⟨75532,12,2018504446446469311965160865133721008514432000⟩,
    ⟨75532,14,-44550732863827302701938753783463884800⟩,
    ⟨75532,15,-9269697164060964086990701719552000⟩,
    ⟨75532,16,-999603495154592586465951744000⟩,
    ⟨46917,10,-121925843292817462035979216163898587447156980645171200⟩,
    ⟨46917,11,-4555331547946531755513606981482443238718485683200⟩,
    ⟨46917,12,220614739502471993530331705852750749943116800⟩,
    ⟨46917,16,1089266291154576534313746432000⟩,
    ⟨37766,1,188703123161679050795360529297222440216288059985220507322227133266643084799636139948289101099855993⟩,
    ⟨37766,2,-1404400951257923391181606172890153189219790694014344980770577948422129106871706224725976232658⟩,
    ⟨37766,3,-38781729978946805515075500454100655532587575764288116807164277865221497694911952558878874⟩,
    ⟨37766,4,274224517912508545992203493115791667460542065798588265083044123101718507931585460848⟩,
    ⟨37766,5,10773727630215137036421934301685354250333218926499542795029288463860240595847840⟩,
    ⟨37766,6,-31003867256115869524350719959296181220036754712797972206398841543634475680⟩,
    ⟨37766,7,-3556049428727427042345958726399026701322779302108192003373229547565760⟩,
    ⟨37766,8,-5291580569439897301343762147347300649826958217210484219099473280⟩,
    ⟨37766,9,1251241930182766223914897023115637607528193577655286899500160⟩,
    ⟨37766,10,6673630445740082709649850170323958340140052203400352000⟩,
    ⟨37766,11,-450036923164156403050264454017894175596695376281600⟩,
    ⟨37766,12,-4408979925931934594555176400489976537466060800⟩,
    ⟨37766,13,34009004284386870551090102232354724377600⟩,
    ⟨37766,14,-43533715799652022984292804752788787200⟩,
    ⟨37766,15,-10032968672837359366761022579200000⟩,
    ⟨37766,16,-1090267562835991095748448256000⟩ ]

def dims : ℤ := 235747
def units : ℤ := 9102041205148793461124017547956906706483039035222591146728533362348195139457869834272100000000000000000
def aux : ℤ := 8683317618811886495518194401280000000
def cut : ℤ := 431944156208246854960893369824380433478507437365232264200629216428103043192828469464498861039491305187607520207743197425000874790090010707008631678213280150845057470940260352502173448621764757089902097376917365066781158472344954881527737483264000000

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem checked : check sample dims units aux cut 410378195722515456 1000000000000000000 = true := by
  decide +kernel

theorem lower_bound : (410378195722515456:ℝ)/1000000000000000000 < value := by
  have h := check_sound checked
  norm_num only [Int.cast_ofNat] at h ⊢
  exact h

end BarnardSteinerberger.Witness
