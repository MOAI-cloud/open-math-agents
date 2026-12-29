import Lower

/-!
# A 100-place strict lower bound for the Barnard–Steinerberger constant

Research contribution by @MOAI-cloud using Codex (GPT-6).

This optional calculation reuses the spline and measure theorems of `Lower.lean`.
It uses only kernel reduction. The last theorem is
`BarnardSteinerberger.Witness.Packed.high_precision`.
See `lower.md` for the proof, build instructions and arithmetic costs.
-/

/-! Group by knot, multiply by integer evaluation and translate polynomials by changing the evaluation point. -/
namespace BarnardSteinerberger.Witness.Packed

abbrev Stream := List (ℤ × ℤ)

def insert (x v : ℤ) : Stream → Stream
  | [] => [(x,v)]
  | (a,w)::t =>
    if a < x then (x,v)::(a,w)::t
    else if a = x then (a,w+v)::t
    else (a,w)::insert x v t

def gather (u : Term → ℤ) : List Term → Stream
  | [] => []
  | a::p => insert a.x (u a) (gather u p)

def products (E x v : ℤ) (b : Stream) (t : Stream) : Stream :=
  b.foldr (fun p l => if x < p.1 then insert (p.1-x) (v*p.2*E) l else l) t

def image (p : List Term) (E m K : ℤ) : Stream :=
  let a := gather (fun t => t.opp*E^t.i) p
  let b := gather (fun t => t.c*E^t.i) p
  a.foldr (fun i l => products E i.1 i.2 b l) (b.map (fun v => (v.1,v.2*(m*K))))

def evalZ (x : ℤ) : Poly → ℤ
  | [] => 0
  | a::f => a+x*evalZ x f

def boundZ (w : ℤ) : Poly → ℤ
  | [] => 0
  | a::f => |a|+w*boundZ w f

def decode (E : ℤ) : ℕ → ℤ → Poly
  | 0, _ => []
  | 1, v => [v]
  | n+2, v =>
    let w := v+E/2
    (w%E-E/2)::decode E (n+1) (w/E)

def strip (a : ℤ) : Poly → Poly
  | [] => []
  | [b] => [b]
  | b::c::p => (b+a*c)::strip a p

def short (x : ℤ) : ℕ → Poly → ℤ
  | 0, p => evalZ x p
  | _+1, [] => 0
  | _+1, [c] => c
  | n+1, b::c::p => short (x*x) n (strip x (b::c::p))

def radix (E : ℤ) : ℕ → ℕ → ℤ → Poly
  | 0, n, v => decode E n v
  | _+1, 0, _ => []
  | _+1, 1, v => [v]
  | k+1, n+2, v =>
    let j := n/2+1
    let B := E^j
    let w := v+B/2
    radix E k j (w%B-B/2) ++ radix E k (n-n/2+1) (w/B)

def label (x : ℤ) : ℕ → Poly → List Term
  | _, [] => []
  | i, a::p => ⟨x,i,a⟩::label x (i+1) p

def read (E x : ℤ) (n i : ℕ) (v : ℤ) : List Term :=
  label x i (radix E 6 (n+1) v)

def expand (E : ℤ) (n : ℕ) (s : Stream) : List Term :=
  s.flatMap fun i => read E i.1 n 0 i.2

def score (p : List Term) : ℤ := (p.map fun a => |a.c|).sum

def liftP (E d : ℤ) (p : Poly) :=
  let v := radix E 6 p.length (short (E+d) 6 p)
  if boundZ (1+|d|) p + boundZ 1 v < E then v else move d p

def flow (E : ℤ) (tight : Bool) (L : ℤ) : ℤ → Poly → Table → Bool
  | m, v, [] =>
    let f := liftP E m v
    (decide (0 ≤ m)) && (decide (m = 0) || decide (L ≤ floorP m v) ||
          decide (L ≤ floorP m (alt 1 f))) &&
          (!tight || f.all (fun a => decide (a = 0)))
  | m, v, (x,p)::xs =>
    let w := m - x
    let f := liftP E w v
    (decide (0 ≤ w)) && (decide (w = 0) || decide (L ≤ floorP w v) ||
      decide (L ≤ floorP w (alt 1 f))) && flow E tight L x (add f p) xs

def fit (B : ℤ) (p : List Term) : Bool :=
  p.all fun a => decide ((B*a.c) % a.i.factorial = 0)

def group (B : ℤ) (p : List Term) : Table :=
  p.foldr (fun a l => put a.x a.i (B*a.c / a.i.factorial) l) []

def scalar (B : ℤ) (p : List Term) : ℤ :=
  (p.map (fun a => (B*a.c / (a.i+1).factorial) * a.x^(a.i+1))).sum

def terms (B : ℤ) (p : List Term) : Poly :=
  p.map fun a => B*a.c/a.i.factorial

def tabulate (E B : ℤ) (n : ℕ) (s : Stream) : Table :=
  s.map fun a => (a.1,terms B (read E a.1 n 0 a.2))

def approve (p : List Term) (n : ℕ) (E D m K B L u v : ℤ) : Bool :=
  let s := image p E m K
  let q := expand E n s
  let M := scalar B p
  decide (0 < m ∧ 0 < K ∧ 0 < B ∧ 0 < L ∧ 0 ≤ u ∧ 0 < v) &&
  p.all (fun a => decide (0 ≤ a.x ∧ B*a.c % (a.i+1).factorial = 0)) &&
  fit B p && fit B q &&
  flow D true 0 m [] (group B p) &&
  flow D false L m [] (tabulate E B n s) &&
  decide (u * (B * m * K + M)^2 < v * (L * B * m)) &&
  decide (score p * (|m*K|+score p) + score q < E)

end BarnardSteinerberger.Witness.Packed

/-! Prove that the block evaluation and balanced decoding preserve ordinary polynomial values. -/
namespace BarnardSteinerberger.Witness.Packed

lemma real_eval (p : Poly) (x : ℤ) : (evalZ x p : ℝ) = peval p x := by
  induction p with
  | nil => simp [evalZ,peval]
  | cons a p ih => simp [evalZ,peval,ih]

lemma int_eval (p : Poly) (E d : ℤ) : evalZ E (move d p) = evalZ (E+d) p := by
  apply Int.cast_inj (α := ℝ) |>.mp
  rw [real_eval,ev_move,real_eval,Int.cast_add]

lemma add_size (p q : Poly) : (add p q).length = max p.length q.length := by
  induction p generalizing q with
  | nil => simp [add]
  | cons a p ih =>
    cases q with
    | nil => simp [add]
    | cons b q =>
      simp only [add,List.length_cons,ih]
      omega

lemma move_size (p : Poly) (d : ℤ) : (move d p).length = p.length := by
  induction p with
  | nil => simp [move]
  | cons a p ih =>
    simp only [move,add_size,List.length_cons,List.length_map,ih]
    omega

lemma bound_add (p q : Poly) : boundZ 1 (add p q) ≤ boundZ 1 p + boundZ 1 q := by
  induction p generalizing q with
  | nil => simp [add,boundZ]
  | cons a p ih =>
    cases q with
    | nil => simp [add,boundZ]
    | cons b q =>
      simp only [add,boundZ,one_mul]
      linarith [ih q,abs_add_le a b]

lemma bound_scale (p : Poly) (d : ℤ) : boundZ 1 (p.map (d*·)) = |d| * boundZ 1 p := by
  induction p with
  | nil => simp [boundZ]
  | cons a p ih => simp [boundZ,ih,abs_mul,mul_add]

lemma bound_move (p : Poly) (d : ℤ) : boundZ 1 (move d p) ≤ boundZ (1+|d|) p := by
  induction p with
  | nil => simp [boundZ,move]
  | cons a p ih =>
    rw [move]
    refine (bound_add _ _).trans ?_
    rw [bound_scale,boundZ,boundZ]
    linarith [mul_le_mul_of_nonneg_left ih (abs_nonneg d)]

lemma bound_pos (p : Poly) : 0 ≤ boundZ 1 p := by
  induction p with
  | nil => simp [boundZ]
  | cons a p ih =>
    simp only [boundZ,one_mul]
    exact add_nonneg (abs_nonneg _) ih

lemma decode_size (E v : ℤ) (n : ℕ) : (decode E n v).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n => simp only [decode,List.length_cons,ih]

lemma digit_step (E v : ℤ) :
    (v+E/2)%E-E/2 + E*((v+E/2)/E) = v := by
  linarith [Int.emod_add_mul_ediv (v+E/2) E]

lemma decode_eval (E v : ℤ) (n : ℕ) : evalZ E (decode E (n+1) v) = v := by
  induction n generalizing v with
  | zero => simp [decode,evalZ]
  | succ n ih =>
    simp only [decode,evalZ,ih]
    exact digit_step E v

lemma eval_append (p q : Poly) (x : ℤ) :
    evalZ x (p++q) = evalZ x p + x^p.length * evalZ x q := by
  induction p with
  | nil => simp [evalZ]
  | cons a p ih =>
    rw [List.cons_append,evalZ,ih,evalZ,List.length_cons,pow_succ]
    ring

lemma eval_strip (p : Poly) (x : ℤ) :
    evalZ (x*x) (strip x p) = evalZ x p := by
  induction p using strip.induct with
  | case1 => rfl
  | case2 _ => simp [evalZ,strip]
  | case3 _ _ _ ih =>
    rw [strip,evalZ,ih,evalZ,evalZ]
    ring

lemma short_eq (x : ℤ) (k : ℕ) (p : Poly) : short x k p = evalZ x p := by
  induction k generalizing x p with
  | zero => rfl
  | succ k ih =>
    rcases p with _|⟨a,_|⟨b,t⟩⟩
    · rfl
    · simp [short,evalZ]
    · rw [short,ih,eval_strip]

lemma radix_size (E v : ℤ) (k n : ℕ) : (radix E k n v).length = n := by
  induction k generalizing n v with
  | zero => exact decode_size _ _ _
  | succ k ih =>
    rcases n with _|_|n
    · rfl
    · rfl
    · simp only [radix,List.length_append,ih]
      omega

lemma radix_eval (E v : ℤ) (k n : ℕ) : evalZ E (radix E k (n+1) v) = v := by
  induction k generalizing n v with
  | zero => exact decode_eval _ _ _
  | succ k ih =>
    cases n with
    | zero => simp [evalZ,radix]
    | succ n =>
      simp only [radix,eval_append,radix_size,ih]
      exact digit_step _ _

end BarnardSteinerberger.Witness.Packed

/-! Prove the translation rule and identify each aggregate coefficient at every knot and order. -/
namespace BarnardSteinerberger.Witness.Packed
lemma pack_digits {E : ℤ} {p q : Poly} (hl : p.length = q.length)
    (hb : boundZ 1 p + boundZ 1 q < E) (hv : evalZ E p = evalZ E q) : p = q := by
  induction p generalizing q with
  | nil => simpa using hl.symm
  | cons a p ih =>
    cases q with
    | nil => simp at hl
    | cons b q =>
      simp only [List.length_cons,Nat.succ.injEq] at hl
      simp only [evalZ] at hv
      simp only [boundZ,one_mul] at hb
      have hs := bound_pos p
      have ht := bound_pos q
      have hz := abs_nonneg a
      have hw := abs_nonneg b
      have he : 0 < E := by linarith
      have hd : |a-b| < E := (abs_sub a b).trans_lt (by linarith)
      have hd' := abs_lt.mp hd
      have hx : evalZ E p = evalZ E q := by
        rcases lt_trichotomy (evalZ E p) (evalZ E q) with h | h | h
        · linarith [mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt h) he.le]
        · exact h
        · linarith [mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt h) he.le]
      rw [ih hl (by linarith) hx,show a = b by rw [hx] at hv; linarith]

theorem lift_eq (E d : ℤ) (p : Poly) : liftP E d p = move d p := by
  unfold liftP
  simp only [short_eq]
  split
  next h =>
    symm
    apply pack_digits ((move_size p d).trans (radix_size E _ _ _).symm)
      ((add_le_add (bound_move p d) (le_refl _)).trans_lt h)
    rw [int_eval]
    cases p with
    | nil => rfl
    | cons _ _ => exact (radix_eval E _ _ _).symm
  next => rfl

theorem flow_eq (E : ℤ) (tight : Bool) (L m : ℤ) (v : Poly) (ps : Table) :
    flow E tight L m v ps = scan tight L m v ps := by
  induction ps generalizing m v with
  | nil => simp only [flow,scan,lift_eq]
  | cons a ps ih =>
    rcases a with ⟨x,p⟩
    simp only [flow,scan,lift_eq,ih]

def due (s : Stream) (f : ℤ → ℤ) := (s.map fun i => i.2*f i.1).sum
def code (E : ℤ) (p : List Term) (f : ℤ → ℤ) :=
  (p.map fun a => a.c * E^a.i * f a.x).sum

lemma code_add (E : ℤ) (p q : List Term) (f : ℤ → ℤ) :
    code E (p++q) f = code E p f + code E q f := by simp [code]

lemma insert_due (x v : ℤ) (s : Stream) (f : ℤ → ℤ) :
    due (insert x v s) f = v*f x+due s f := by
  induction s with
  | nil => simp [insert,due]
  | cons a t ih =>
    rcases a with ⟨a,w⟩
    rw [insert]
    split
    · simp [due]
    split
    · rename_i e; subst x
      simp [due];ring
    · change w*f a + due (insert x v t) f = v*f x + (w*f a + due t f)
      rw [ih]
      ring

lemma gather_due (u : Term → ℤ) (p : List Term) (f : ℤ → ℤ) :
    due (gather u p) f = (p.map fun t => u t*f t.x).sum := by
  induction p with
  | nil => simp [gather,due]
  | cons a p ih => simp [gather,insert_due,ih]

lemma products_due (E x v : ℤ) (b t : Stream) (f : ℤ → ℤ) :
    due (products E x v b t) f =
    v * (E * due b (fun y => if x < y then f (y-x) else 0)) + due t f := by
  induction b with
  | nil => simp [products,due]
  | cons v' b ih =>
    rcases v' with ⟨y,w⟩
    change due (if x < y then insert (y-x) (v*w*E) (products E x v b t)
      else products E x v b t) f =
      v*(E*(w*(if x < y then f (y-x) else 0)+
        due b (fun z => if x < z then f (z-x) else 0))) + due t f
    split <;> simp only [insert_due,ih] <;> ring

lemma fold_due (E : ℤ) (a b t : Stream) (f : ℤ → ℤ) :
    due (a.foldr (fun i l => products E i.1 i.2 b l) t) f =
    due a (fun x => E * due b (fun y => if x < y then f (y-x) else 0)) + due t f := by
  induction a with
  | nil => simp [due]
  | cons p a ih =>
    rw [List.foldr_cons,products_due,ih,← add_assoc]
    rfl

lemma code_one (E : ℤ) (a : Term) (p : List Term) (f : ℤ → ℤ) :
    code E (fromOne a p) f =
    a.opp * E^a.i * (E * due (gather (fun t => t.c*E^t.i) p)
       (fun y => if a.x < y then f (y-a.x) else 0)) := by
  rw [gather_due]
  induction p with
  | nil => simp [fromOne,code]
  | cons b p ih =>
    by_cases h : a.x < b.x
    · have he : fromOne a (b::p) = pair a b :: fromOne a p := by simp [fromOne,h]
      rw [he]
      change (pair a b).c * E^(pair a b).i * f (pair a b).x + code E (fromOne a p) f = _
      rw [ih]
      simp only [List.map_cons,List.sum_cons,if_pos h,pair,pow_add,pow_one]
      ring
    · have he : fromOne a (b::p) = fromOne a p := by simp [fromOne,h]
      rw [he,ih]
      simp [h]

lemma code_mul (E : ℤ) (p q : List Term) (f : ℤ → ℤ) :
    code E (prod p q) f = due (gather (fun t => t.opp*E^t.i) p)
      (fun x => E * due (gather (fun t => t.c*E^t.i) q)
        (fun y => if x < y then f (y-x) else 0)) := by
  induction p with
  | nil => simp [prod,gather,due,code]
  | cons a p ih =>
    have e : prod (a::p) q = fromOne a q ++ prod p q := by rfl
    rw [e,code_add,code_one,ih,gather,insert_due]

lemma scaled_due (E m K : ℤ) (p : List Term) (f : ℤ → ℤ) :
    due ((gather (fun t => t.c*E^t.i) p).map (fun v => (v.1,v.2*(m*K)))) f =
    code E (p.map fun a => ⟨a.x,a.i,a.c*m*K⟩) f := by
  have H (s : Stream) :
      due (s.map (fun v => (v.1,v.2*(m*K)))) f = due s (fun x => m*K*f x) := by
    simp [due,Function.comp_def,mul_assoc]
  rw [H,gather_due]
  simp [code,Function.comp_def,mul_assoc,mul_left_comm,mul_comm]

lemma image_code (p : List Term) (E m K : ℤ) (f : ℤ → ℤ) :
    due (image p E m K) f = code E (profile p m K) f := by
  unfold image profile
  rw [fold_due,code_add,scaled_due,code_mul,add_comm]


lemma label_code (E x : ℤ) (i : ℕ) (p : Poly) (f : ℤ → ℤ) :
    code E (label x i p) f = E^i * evalZ E p * f x := by
  induction p generalizing i with
  | nil => simp [label,code,evalZ]
  | cons a p ih =>
    change a*E^i*f x + code E (label x (i+1) p) f = _
    rw [ih,pow_succ,evalZ]
    ring

lemma read_code (E x : ℤ) (n i : ℕ) (v : ℤ) (f : ℤ → ℤ) :
    code E (read E x n i v) f = E^i * v * f x := by
  rw [read,label_code,radix_eval]

lemma expand_code (E : ℤ) (n : ℕ) (s : Stream) (f : ℤ → ℤ) :
    code E (expand E n s) f = due s f := by
  induction s with
  | nil => simp [expand,code,due]
  | cons a s ih =>
    change code E (read E a.1 n 0 a.2 ++ expand E n s) f = a.2*f a.1 + due s f
    rw [code_add,read_code,ih,pow_zero,one_mul]

end BarnardSteinerberger.Witness.Packed

namespace BarnardSteinerberger.Witness.Packed

lemma score_add (p q : List Term) : score (p++q) = score p + score q := by simp [score]

lemma nonneg (p : List Term) : 0 ≤ score p := by
  induction p with
  | nil => simp [score]
  | cons a p ih => exact add_nonneg (abs_nonneg _) ih

lemma opp_abs (a : Term) : |a.opp| = |a.c| := by
  unfold Term.opp
  split <;> simp

lemma score_one (a : Term) (p : List Term) : score (fromOne a p) ≤ |a.c| *score p := by
  induction p with
  | nil => simp [score,fromOne]
  | cons b p ih =>
    change _ ≤ |a.c| *(|b.c|+score p)
    rw [mul_add]
    by_cases h : a.x < b.x
    · have e : fromOne a (b::p) = pair a b :: fromOne a p := by simp [fromOne,h]
      rw [e]
      change |a.opp*b.c|+score (fromOne a p) ≤ _
      rw [abs_mul,opp_abs]
      exact add_le_add (le_refl _) ih
    · have e : fromOne a (b::p) = fromOne a p := by simp [fromOne,h]
      rw [e]
      exact ih.trans (le_add_of_nonneg_left (by positivity))

lemma score_prod (p q : List Term) : score (prod p q) ≤ score p * score q := by
  induction p with
  | nil => simp [score,prod]
  | cons a p ih =>
    change score (fromOne a q ++ prod p q) ≤ (|a.c|+score p)*score q
    rw [score_add,add_mul]
    exact add_le_add (score_one a q) ih

lemma score_height (p : List Term) (m K : ℤ) :
    score (profile p m K) ≤ score p*(|m*K|+score p) := by
  have H (q : List Term) :
      score (q.map fun a => ⟨a.x,a.i,a.c*m*K⟩) = score q*|m*K| := by
    induction q with
    | nil => simp [score]
    | cons a q ih =>
      change |a.c*m*K|+ score (q.map fun a => ⟨a.x,a.i,a.c*m*K⟩) = (|a.c|+score q)*|m*K|
      rw [ih,mul_assoc,abs_mul,add_mul]
  rw [profile,score_add,H,mul_add]
  exact add_le_add (le_refl _) (score_prod p p)

def digit (p : List Term) (x : ℤ) (i : ℕ) :=
  (p.map fun a => if (a.x,a.i) = (x,i) then a.c else 0).sum

def dropTerm (a : Term) : Term :=
  ⟨a.x,a.i-1,if a.i = 0 then 0 else a.c⟩

def down (p : List Term) := p.map dropTerm

lemma score_down (p : List Term) : score (down p) ≤ score p := by
  induction p with
  | nil => simp [score,down]
  | cons a p ih =>
    change |(dropTerm a).c|+score (down p) ≤ |a.c|+score p
    apply add_le_add _ ih
    simp only [dropTerm]
    split <;> simp

lemma digit_bound (p : List Term) (x : ℤ) (i : ℕ) : |digit p x i| ≤ score p := by
  induction p with
  | nil => simp [digit,score]
  | cons a p ih =>
    change |(if (a.x,a.i)=(x,i) then a.c else 0)+digit p x i| ≤ |a.c|+score p
    apply (abs_add_le _ _).trans
    apply add_le_add _ ih
    split <;> simp

lemma digit_shift (p : List Term) (x : ℤ) (i : ℕ) :
    digit p x (i+1) = digit (down p) x i := by
  induction p with
  | nil => simp [digit,down]
  | cons a p ih =>
    change (if (a.x,a.i) = (x,i+1) then a.c else 0)+digit p x (i+1) =
      (if ((dropTerm a).x,(dropTerm a).i) = (x,i) then (dropTerm a).c else 0)+digit (down p) x i
    rw [ih]
    rcases a with ⟨y,_|j,v⟩ <;> simp [dropTerm]

def flag (x y : ℤ) : ℤ := if y=x then 1 else 0

lemma peel (p : List Term) (x E : ℤ) :
    code E p (flag x) = digit p x 0 + E*code E (down p) (flag x) := by
  induction p with
  | nil => simp [digit,down,code]
  | cons a p ih =>
    change a.c*E^a.i*flag x a.x + code E p (flag x) =
      ((if (a.x,a.i) = (x,0) then a.c else 0)+digit p x 0) +
      E*((dropTerm a).c*E^(dropTerm a).i*flag x (dropTerm a).x + code E (down p) (flag x))
    rw [ih]
    rcases a with ⟨y,_|j,v⟩ <;> by_cases hy : y=x <;>
      simp [dropTerm,flag,hy,pow_succ] <;> ring

lemma one_digit {p q : List Term} {x E : ℤ} (hs : score p + score q < E)
    (h : code E p (flag x) = code E q (flag x)) :
    digit p x 0 = digit q x 0 ∧ code E (down p) (flag x) = code E (down q) (flag x) := by
  rw [peel p,peel q] at h
  have hd := (abs_sub _ _).trans (add_le_add (digit_bound p x 0) (digit_bound q x 0))
  have hl := abs_lt.mp (hd.trans_lt hs)
  have he : 0 < E := lt_of_le_of_lt (add_nonneg (nonneg p) (nonneg q)) hs
  have hu : code E (down p) (flag x) = code E (down q) (flag x) := by
    rcases lt_trichotomy (code E (down p) (flag x)) (code E (down q) (flag x)) with hlt | h' | hlt
    · have hh := mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt hlt) he.le
      linarith
    · exact h'
    · have hh := mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt hlt) he.le
      linarith
  exact ⟨by rw [hu] at h; linarith,hu⟩

lemma all_digits {p q : List Term} {E : ℤ} (hs : score p + score q < E)
    (h : ∀ f, code E p f = code E q f) (x : ℤ) (i : ℕ) : digit p x i = digit q x i := by
  specialize h (flag x)
  induction i generalizing p q with
  | zero => exact (one_digit hs h).1
  | succ i ih =>
    rw [digit_shift,digit_shift q]
    exact ih ((add_le_add (score_down p) (score_down q)).trans_lt hs) (one_digit hs h).2

end BarnardSteinerberger.Witness.Packed

noncomputable section
namespace BarnardSteinerberger.Witness.Packed

def atomValue (t : ℝ) (u : ℤ × ℕ) :=
  if t < u.1 then dp u.2 (u.1-t) else 0

lemma by_key (p : List Term) (s : Finset (ℤ × ℕ)) (hs : ∀ a ∈ p, (a.x,a.i) ∈ s) (t : ℝ) :
    right p t = ∑ u ∈ s, (digit p u.1 u.2 : ℝ) * atomValue t u := by
  induction p with
  | nil => simp [digit]
  | cons a p ih =>
    rw [right_cons,ih (fun b hb => hs b (by simp [hb]))]
    have he (u : ℤ × ℕ) : digit (a::p) u.1 u.2 =
        (if (a.x,a.i) = u then a.c else 0) + digit p u.1 u.2 := by rfl
    simp_rw [he,Int.cast_add,add_mul]
    rw [Finset.sum_add_distrib]
    congr 1
    have hh := hs a (List.mem_cons_self ..)
    rw [Finset.sum_eq_single_of_mem (a.x,a.i) hh]
    · simp [Term.right,atomValue,mul_ite]
    · intro b _ h
      simp [Ne.symm h]

lemma same_value {p q : List Term} {E : ℤ} (hs : score p + score q < E)
    (h : ∀ f, code E p f = code E q f) (t : ℝ) : right p t = right q t := by
  let s := ((p++q).map (fun a => (a.x,a.i))).toFinset
  have hc : ∀ a ∈ p++q, (a.x,a.i) ∈ s := by
    intro a ha
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,ha,rfl⟩)
  rw [by_key p s (fun a ha => hc a (List.mem_append_left q ha)),
      by_key q s (fun a ha => hc a (List.mem_append_right p ha))]
  apply Finset.sum_congr rfl
  intro u _
  rw [all_digits hs h]

theorem agrees {p : List Term} {E m K : ℤ} {n : ℕ}
    (h : score p * (|m*K|+score p) + score (expand E n (image p E m K)) < E)
    (t : ℝ) :
    right (expand E n (image p E m K)) t = right (profile p m K) t := by
  symm
  apply same_value ((add_le_add (score_height _ _ _) (le_refl _)).trans_lt h)
  intro f
  rw [expand_code,image_code]

end BarnardSteinerberger.Witness.Packed
end

/-! Connect the two integer sweeps and exact divisions to the spline and measure theorems. -/
noncomputable section
namespace BarnardSteinerberger.Witness.Packed
open MeasureTheory Set

lemma grouped (b : Bool) (B : ℤ) (p : List Term) (h : fit B p = true)
    (y : ℝ) :
    atRows b (group B p) y = B * (right p y - if b then 0 else left p y) := by
  induction p with
  | nil => simp [group,atRows]
  | cons a p ih =>
    simp only [fit,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    change atRows b (put _ _ _ (group B p)) y = _
    rw [ev_put,ih h.2,cast_exact h.1,Int.cast_mul,right_cons,left_cons]
    cases b
    · simp only [Witness.gate,Bool.false_eq_true,false_and,if_false,one_mul]
      rw [show a.right y + right p y - (a.left y + left p y) =
        (a.right y - a.left y) + (right p y - left p y) by ring,a.diff]
      unfold dp
      ring
    · by_cases hy : y < a.x
      · simp [Witness.gate,Term.right,hy,not_le_of_gt hy,dp]
        ring
      · simp [Witness.gate,Term.right,hy,le_of_not_gt hy]

lemma in_bounds (B m L : ℤ) (hv : (0:ℤ) < B) (p : List Term) (h : fit B p = true)
    (tight : Bool) (hs : scan tight L m [] (group B p) = true) :
    (∀ y : ℝ, 0 ≤ y → y < m → (L:ℝ) ≤ B * right p y) ∧
    (tight = true → ∀ y : ℝ, right p y = left p y) ∧
    (∀ y : ℝ, (m:ℝ) ≤ y → right p y = 0) := by
  obtain ⟨hl,he,hz⟩ := scan_sound _ _ _ _ _ hs
  have hb : (B:ℝ) ≠ 0 := by exact_mod_cast hv.ne'
  exact ⟨fun y h₁ h₂ => by simpa [grouped _ _ _ h, peval] using hl y h₁ h₂,
    fun ht y => by simpa [grouped _ _ _ h, peval, hb, sub_eq_zero] using he ht y,
    fun y hy => by simpa [grouped _ _ _ h, hb] using hz y hy⟩

lemma scalar_one (B : ℤ) (a : Term)
    (ha : 0 ≤ a.x) (hd : B*a.c % (a.i+1).factorial = 0)
    (m : ℝ) (hm : 0 < m) :
    let f := (Ici (0:ℝ)).indicator (fun x => a.right (m*x))
    Integrable f ∧ B * (m * (∫ x, f x)) =
      (((B*a.c / (a.i+1).factorial) * a.x^(a.i+1) : ℤ) : ℝ) := by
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
  rw [h.2,Int.cast_mul,cast_exact hd,Int.cast_mul,Int.cast_pow]
  rcases ha.eq_or_lt with h₀|h₀
  · simp [z,pair,Term.right,← h₀]
  · have h₁ : 0 < (a.x:ℝ) := by exact_mod_cast h₀
    simp [z,pair,Term.opp,Term.right,h₁,dp]
    ring

lemma scalar_list (B : ℤ) (p : List Term)
    (hc : p.all (fun a => decide (0 ≤ a.x ∧ B*a.c % (a.i+1).factorial = 0)) = true)
    (m : ℝ) (hm : 0 < m) :
    let f := (Ici (0:ℝ)).indicator (fun x => right p (m*x))
    Integrable f ∧ B * (m * (∫ x, f x)) = scalar B p := by
  dsimp only
  induction p with
  | nil => simp [scalar]
  | cons a p ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨ha,he⟩ := scalar_one B a hc.1.1 hc.1.2 m hm
    obtain ⟨hp,hq⟩ := ih hc.2
    have e : (Ici (0:ℝ)).indicator (fun x => right (a::p) (m*x)) =
        fun x => (Ici (0:ℝ)).indicator (fun y => a.right (m*y)) x +
                 (Ici (0:ℝ)).indicator (fun y => right p (m*y)) x := by
      funext x
      by_cases h : 0 ≤ x <;> simp [h]
    rw [e]
    refine ⟨ha.add hp,?_⟩
    rw [integral_add ha hp,mul_add,mul_add,he,hq]
    simp [scalar]




lemma labelval (B x : ℤ) (i : ℕ) (p : Poly) (y : ℝ)
    (h : fit B (label x i p) = true) :
    Witness.gate true x y * ((x:ℝ)-y)^i * peval (terms B (label x i p)) (x-y) =
      B * right (label x i p) y := by
  induction p generalizing i with
  | nil => simp [label,terms,peval]
  | cons a p ih =>
    simp only [label,fit,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    specialize ih (i+1) h.2
    rw [pow_succ] at ih
    simp only [label,terms,List.map_cons,peval,cast_exact h.1,Int.cast_mul,right_cons,Term.right,dp]
    unfold terms at ih
    by_cases h : y < x
    · simp only [Witness.gate,h,not_le_of_gt h,if_true,and_false,if_false] at ih ⊢
      linear_combination ih
    · simp only [Witness.gate,h,le_of_not_gt h,if_false,and_self,if_true] at ih ⊢
      linear_combination ih

lemma readval (E B x : ℤ) (n i : ℕ) (v : ℤ) (y : ℝ)
    (h : fit B (read E x n i v) = true) :
    Witness.gate true x y * ((x:ℝ)-y)^i * peval (terms B (read E x n i v)) (x-y) =
      B * right (read E x n i v) y := labelval B x i (radix E 6 (n+1) v) y h

lemma tabulated (E B : ℤ) (n : ℕ) (s : Stream)
    (h : fit B (expand E n s) = true) (y : ℝ) :
    atRows true (tabulate E B n s) y = B * right (expand E n s) y := by
  induction s with
  | nil => simp [atRows,tabulate,expand]
  | cons a s ih =>
    change fit B (read E a.1 n 0 a.2 ++ expand E n s) = true at h
    simp only [fit,List.all_append,Bool.and_eq_true] at h
    have hh := readval E B _ n _ _ y h.1
    rw [pow_zero,mul_one] at hh
    change Witness.gate true a.1 y * peval (terms B (read E a.1 n 0 a.2)) (a.1-y)
      + atRows true (tabulate E B n s) y = B * right (read E a.1 n 0 a.2 ++ expand E n s) y
    rw [hh,ih h.2,right_append,mul_add]


theorem approve_sound {p : List Term} {n : ℕ} {E D m K B L u v : ℤ}
    (h : approve p n E D m K B L u v = true) : (u:ℝ) / v < value := by
  simp only [approve,flow_eq,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨hm,hk,hb,hl,_,hv⟩,hc⟩,hp⟩,hq⟩,hs⟩,ht⟩,hi⟩,hu⟩
  have heq := agrees hu
  have pm : 0 < (m:ℝ) := by exact_mod_cast hm
  have pk : 0 < (K:ℝ) := by exact_mod_cast hk
  have pb : 0 < (B:ℝ) := by exact_mod_cast hb
  have pl : 0 < (L:ℝ) := by exact_mod_cast hl
  have pv : 0 < (v:ℝ) := by exact_mod_cast hv
  obtain ⟨low,equal,high⟩ := in_bounds B m 0 hb p hp true hs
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
  have fm := scalar_list B p hc m pm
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
  have hq' := (scan_sound _ _ _ _ _ ht).1 _ (mul_nonneg pm.le t₀)
    (by simpa using mul_lt_mul_of_pos_left t₁ pm)
  rw [peval,zero_add,tabulated _ _ _ _ hq] at hq'
  rw [heq,prof_eval,← he.2] at hq'
  refine ⟨he.1,(div_le_iff₀ (mul_pos pb pm)).2 ?_⟩
  unfold f
  convert! hq' using 1
  ring

end BarnardSteinerberger.Witness.Packed
end

/-! The certificate. The scale of a derivative of order i contains a factor of i! in slot. -/
namespace BarnardSteinerberger.Witness.Packed
def stride : ℤ := 4555403228354666705384753
def atom : ℤ := 3634532551922304447281301727315629413025386135975135727856271195773143538347221726867765526583473298641060364664238711541528129533532303782281031825255337418385125257640421699942227591229844162679588829410067970721596865052327919411943897503361099012228727661197800844815133592846360758138112358804052479681097514308729018725204199101233174289091149658873724846576423335983829156594252700404938578737478441065789434347664954285965414827045914184969075632656669599110544194135483379744695517966293427737234086206833617140578632868112255368753027343718430850725701626442284917101949216588724490157287452782050438507281549191085141238718138206581237350070261256941409492784594908786863549666491911385705902199238918858207715913944619611950024267038704834206515226875713411911634375989246916425807447352269244258388527139094498823514965585984859237403325994224014120665794311020624167261717228638770440589916581162670088099570871915379884237659944715008966097037109547647847871477334911456708945443256968614922310487323948182759953152612225600357198486519670832094167204088479945038759381044881249496533860908310159598433577747496918138056259403475299127330868480661950762577230099005640035476758898024451912250876738912356772711990627486310474243163790409351438542080201139374026406926164344364593299310292268907842045594738533089871690000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def big : ℤ := ↑((2:ℕ)^9676)
def factorialScale : ℤ := 144385958320249358220488210246279753379312820313396029159834075622223337844983482099636001195615259277084033387619818092804737714758384244334160217374720000000000000000000000000
def slot (a : ℤ) (i : ℕ) (u : ℤ) : Term := ⟨a,i,u*stride^(54-i)*i.factorial⟩

def block0 : List Term :=
  [⟨4555403228354666705384753,0,9256924239954637352524848729594651098753653385299320921419492216460175758336448839178837093482475068757610787766292766188228379563815767975403126832005330300028738257628430032288730736629028392769526393150876315911493226223449806576488911558955496962536559945512019963554491777378732357534927920436164824737786866312476362740484711606175583962955324225980601254381760762095069313221728916335406424907145619372011410215378721333508702255580590535706751479708911606628122836595953226045751465503318002466940256285505775104203848213012750023112173665317919362869138640513382001798159483727153453792030962505217587700972983016449171043403865675696895915039573806164882305617212151552544603844412860368505642346731221640187038433756240653520505598508692141872609137334350166234010027601063474739481170444270356065973689006511187374932230796601387661712905306169615715049134020253719195904471493630393978335555990546846322886573343235452055872184462184290461002355157823627299965078991629579995884432865186409336500711673436435458480584562689424956083991513044846576978620907943374134046396201849741731156965668802613984398221205602261785113418809906806960329478130086595076635710557778972728537194243867407530143767700766409791045961812330760442828746335339548622464814119480847030644649509235559738273606972851143948398342009204502780245008466401412418590753176637882445799101973307658640015900604675150595116825722411254742197390645434165252259340⟩,
   slot 3825640566161201398044539 2 (-62240721236739129138077191823643814699770561020087815821419597309889402074465369245321578797537364130743914292009),
   slot 3825640566161201398044539 3 (-36400853227663419908689458737727702955256534751755393985345256046511674913049255861454228932793510474490130735987),
   slot 3825640566161201398044539 4 59242559077460270998540678819132039365230045469377447028309546440961102784165626119066601196904723651647397258576,
   slot 3825640566161201398044539 5 19750999782858104030843580849597343969469042798834715845517512137883097990368923756589657309207503253166636916321,
   slot 3825640566161201398044539 6 (-30489037818740683195159398945897052658366244740258542643900031925390348873367551693565648948299416246490846198718),
   slot 3825640566161201398044539 7 (-2954892805152404915025780614210360917749474769238052066223646830112879006984901995371572653771702167850392428414),
   slot 3825640566161201398044539 8 9987340087092847118826584359002491877556406621164727697183848487947837717896894717878284117942995860251598235582,
   slot 3825640566161201398044539 9 (-389288085546458984987138925634093452673932907754783406401811633717304245935872121531938131392634269268845023491),
   slot 3825640566161201398044539 10 (-2170067737987738707598731737507887030779147984053489138598433038021690256289729005503926427362908651016741072652),
   slot 3825640566161201398044539 11 248069315506518459039175976806962605752024473909423081370268759001909405675331247550427141093356239709270734709,
   slot 3825640566161201398044539 12 328356042290923158728125848884838589489224058224822133772244648664497130605995671763078444439303592626202419245,
   slot 3825640566161201398044539 13 (-54983597008595120430081589495951178545549518440069398324449975919760519252798255910293982176204930025751379982),
   slot 3825640566161201398044539 14 (-36760289879911037028316813413352360960851446651268921843940049597939261031451098425262818642472824620199775083),
   slot 3825640566161201398044539 15 7804186682775018201130282158314520001546278627420659971195041989671689406271299586861113209019996767017631892,
   slot 3825640566161201398044539 16 3230374979711489088927842660266744568806995255936339456859777822333958953802282844507931755062860959809663411,
   slot 3825640566161201398044539 17 (-814022715097641998750876554104537626452038695267146405418059685634339629701578106694564084388470962090432193),
   slot 3825640566161201398044539 18 (-233553621599642427740091121564540836374219448895900172063100129294775862706461170133391897871065502190915844),
   slot 3825640566161201398044539 19 66988130168857172286923853987926990987533919041496891573705270561311521112838174157466282585970604627645176,
   slot 3825640566161201398044539 20 14307971817807292181328397553800361587295343979871951558602034144922746078735852988120025186539240341292593,
   slot 3825640566161201398044539 21 (-4522543720724238711433272982552276119327122910042857236219420056414181977366803068270367629426109856018578),
   slot 3825640566161201398044539 22 (-755460969088618231934447838350439592447688945646628932159164500006010871450635354442238437245493542577400),
   slot 3825640566161201398044539 23 255570304475072977964733097390798075012412855961691088250618026922549435045223424734605648703197258727423,
   slot 3825640566161201398044539 24 34823372845807696959870236969798360229597401709990048100321852789306706616285578682029942845135961902282,
   slot 3825640566161201398044539 25 (-12244311334666894731911869849677700184023685367970253664222827865512485358357865485612945875662958227987),
   slot 3825640566161201398044539 26 (-1417283555118983262964415489107408711301891465453814329845892268581711455979601727369144287826069019616),
   slot 3825640566161201398044539 27 502948012969892711105923599228453026866355775332805625677946190576953677018294278176558443135381410134,
   slot 3825640566161201398044539 28 51346810350586817823825876288323954337648450156381633722256818976602406753318468218678096335770164838,
   slot 3825640566161201398044539 29 (-17898924887304766664570595640767938884659722776170252812674046331653034001853951427767548436023982959),
   slot 3825640566161201398044539 30 (-1663247737444600742791377831615296111289264820859920596130735156495245540492998093477677079535425968)]

def block30 : List Term :=
  [slot 3825640566161201398044539 31 557108819562556031370131652188013367432460319313585314832537462853369683645995215827851180417359204,
   slot 3825640566161201398044539 32 48271779629177173563525219989902520110944736080720941271553569065830214513061155971810394195307005,
   slot 3825640566161201398044539 33 (-15293151771135030669077653649672284635945717180108791214143906523042714995148255504968959982969331),
   slot 3825640566161201398044539 34 (-1257163631379458196754856201882939462202594418250152066613411217973415982270053316033757198922200),
   slot 3825640566161201398044539 35 373038727858048727883443615907425590516050366449987947359094058377608793230894688940965310468454,
   slot 3825640566161201398044539 36 29438243546445715898831427767663849090629350606835320719782979871666972186169507471092077415187,
   slot 3825640566161201398044539 37 (-8140445902472121123923848926829066894273584976012947909539507020507526528895649121178542221368),
   slot 3825640566161201398044539 38 (-621443165107900591873867301907497015171614064388537121691724646651810442741232310210513005313),
   slot 3825640566161201398044539 39 159893312005432065352269135638876999318940406050684085191060923622350031088413961454013680502,
   slot 3803186924743235536078201 1 494,
   slot 3803186924743235536078201 2 1952881,
   slot 3803186924743235536078201 3 5018384774,
   slot 3803186924743235536078201 4 9417394121195,
   slot 3803186924743235536078201 5 13755851087033284,
   slot 3803186924743235536078201 6 16278994555566514670,
   slot 3803186924743235536078201 7 16040975971462566300306,
   slot 3803186924743235536078201 8 13423816287496917947950342,
   slot 3803186924743235536078201 9 9682857762368981293518655052,
   slot 3803186924743235536078201 10 6089533728727474398067306346544,
   slot 3803186924743235536078201 11 3369224776132023138922846903057950,
   slot 3803186924743235536078201 12 1651819345560205748383332674901769600,
   slot 3803186924743235536078201 13 721757498493621851506912278322673459419,
   slot 3803186924743235536078201 14 282383413929195558660842198549840252957128,
   slot 3803186924743235536078201 15 99295890761607856937132883403587621303372094,
   slot 3803186924743235536078201 16 31474504237045086416931591075186152390818083046,
   slot 3803186924743235536078201 17 9014177516472189838523015609351719029347899071304,
   slot 3803186924743235536078201 18 2336594033137600252616489786949305553500192179035245,
   slot 3803186924743235536078201 19 548846234634304513076909604109908167882522331540327075,
   slot 3803186924743235536078201 20 116905341763240367933372258174204538387874297917684718636,
   slot 3803186924743235536078201 21 22585767259314572008687463865666079518916471511616592873992]

def block60 : List Term :=
  [slot 3803186924743235536078201 22 3956856136949434316660519597548637397836728225476011491470456,
   slot 3803186924743235536078201 23 628164279203482647434518834747227122289862176472592561206696724,
   slot 3803186924743235536078201 24 90257218216689587622135700468139424972020081570837811705464632531,
   slot 3803186924743235536078201 25 11717212319495105713004238446497518877573485580664185150652432894648,
   slot 3803186924743235536078201 26 1371179184993102651945322420601522278981562594442770653735620569064279,
   slot 3803186924743235536078201 27 144210829359606937294818658433645859715351571505491621991881195658173001,
   slot 3803186924743235536078201 28 13580227904731660453308242914356773339337216246031226703317892545855791568,
   slot 3803186924743235536078201 29 1139711020596489362124142671906299870036057822741267138898594906144430188794,
   slot 3803186924743235536078201 30 84751205435731744271394744812126510167322326436773209300479453789551753846813,
   slot 3803186924743235536078201 31 5544108410100472719703107040652225359493920357865147349476879944463224640969370,
   slot 3803186924743235536078201 32 316175939870375035077825813372508436028407108595313959087007528080450801254993860,
   slot 3803186924743235536078201 33 15539974882186491130979494965360039140891961253867949903800567408701219634498478607,
   slot 3803186924743235536078201 34 648530334225900127829760948507430220960341869163767054105287676417465339096016300096,
   slot 3803186924743235536078201 35 22529276369713520548108445357451121660142833102237808541467778213874017247307581305815,
   slot 3803186924743235536078201 36 633788861655289783049217343558247547671690244790614251154321986467532821348218182267475,
   slot 3803186924743235536078201 37 13866750629806384401594286471181343255027466489499463946159790629975503060842906085183142,
   slot 3803186924743235536078201 38 221189476415364390828336379653321113509759979075681780200363430380267818568446753524826466,
   slot 3803186924743235536078201 39 2282267341842799017003137419103938699226950946975249855724575097059594305783517691916379173,
   slot 3803186924743235536078201 40 11285653530914506055279586220568134774683022440435562469482536386628157228891382438636103827,
   slot 3803186924743235536078201 41 (-2883969868957713469205442106171588158187968532374052179623772367624971851522774059784604094),
   slot 3803186924743235536078201 42 (-195756705680552147660135537037495451537965199662799108559072194943003426657221790225769271),
   slot 3803186924743235536078201 43 46647190309676916031423062434535535757406427381222590631660060005616003612408508499877085,
   slot 3803186924743235536078201 44 3092785660773884861362902218539001950488873218558887180102785903851799566515440719707519,
   slot 3803186924743235536078201 45 (-689339016849293563834635780215959867704537390279799149696307574587627800872268097593728),
   slot 3803186924743235536078201 46 (-44669837136830353010669554863139515406448499014515263211341129173859621863853357496412),
   slot 3803186924743235536078201 47 9344924668458635272924105249895461283226286942262794425185841298621072840987022365438,
   slot 3803186924743235536078201 48 591930057083891885468983687937095585390450884979357380850449621026540852738261318801,
   slot 3803186924743235536078201 49 (-116643173493242559678666008911633377015031184188747187873960081551714189842365175188),
   slot 3803186924743235536078201 50 (-7221392853682087617784660658695099133581841179451694521528102421744236784284681668),
   slot 3803186924743235536078201 51 1345085837679045742047237647626202064642161161244155095079091263711187127623813809]

def block90 : List Term :=
  [slot 3671266952385292398667408 1 1497,
   slot 3671266952385292398667408 2 1317972,
   slot 3671266952385292398667408 3 758445954,
   slot 3671266952385292398667408 4 320795674009,
   slot 3671266952385292398667408 5 106332367004717,
   slot 3671266952385292398667408 6 28759125384190531,
   slot 3671266952385292398667408 7 6525243897809420493,
   slot 3671266952385292398667408 8 1267296114059125323104,
   slot 3671266952385292398667408 9 213916593009930199790227,
   slot 3671266952385292398667408 10 31758963718073025485101247,
   slot 3671266952385292398667408 11 4186714174927351022987952386,
   slot 3671266952385292398667408 12 493881861606337259925585242018,
   slot 3671266952385292398667408 13 52466657007750443245039829711413,
   slot 3671266952385292398667408 14 5046147008622962269019580374376661,
   slot 3671266952385292398667408 15 441355079137492164622271101206695177,
   slot 3671266952385292398667408 16 35237200054200275599867337491427924772,
   slot 3671266952385292398667408 17 2576212932678070036771095350923682183609,
   slot 3648813310967326536701070 0 1,
   slot 3648813310967326536701070 1 2701,
   slot 3648813310967326536701070 2 4777443,
   slot 3648813310967326536701070 3 5319039595,
   slot 3648813310967326536701070 4 4181859920434,
   slot 3648813310967326536701070 5 2467963506691184,
   slot 3648813310967326536701070 6 1134573974725405683,
   slot 3648813310967326536701070 7 416197071065952928965,
   slot 3648813310967326536701070 8 123809907012095779517706,
   slot 3648813310967326536701070 9 30197604106261520868800609,
   slot 3648813310967326536701070 10 6084072785892514327680301374,
   slot 3648813310967326536701070 11 (-4532240042172204884144271330121196101839596598416746193833468623503622303554323654029761706361077560326107314),
   slot 3648813310967326536701070 12 3313293156182682022244193149372333594151600157852228961774854655473933121174061214862183396897565967150966215]

def block120 : List Term :=
  [slot 3648813310967326536701070 13 2649479293392630055684556286834124843395035849814570528475502659768000426728722115513351526895266635361439316,
   slot 3648813310967326536701070 14 (-2098151073306745085685670202216191898202738767143766438517405651817131253321998044461916362008482758786302575),
   slot 3648813310967326536701070 15 (-539793893517744066501248641795262190709754709900391755361125678511662820793275187573262710132825035660327413),
   slot 3648813310967326536701070 16 505523590395965365347846224695936251854851757486294821591511255773988245749414252929710911773196834094274047,
   slot 3648813310967326536701070 17 62970840107951484869316286063250851640254429458214943551208469409776312485520862364297592478956509294039832,
   slot 3648813310967326536701070 18 (-68956817576361668646373146203251851233648539756686885148468656989050835121213486341057185556592633261099137),
   slot 3648813310967326536701070 19 (-5827302759966496757590909676828804280460757491127478192647654769014770515691482309257846360272084720208419),
   slot 3648813310967326536701070 20 6407446200221360409736613939867123041002994347220902141041740612414940268566052663433740887464668729135370,
   slot 3648813310967326536701070 21 496706481542041439342435099779642442088882309232272457096031757589509580917775135012108213569400236833360,
   slot 3648813310967326536701070 22 (-448942429239010294508490291563100201936644954870688716176729952714860820611753252686717933303700746079305),
   slot 3648813310967326536701070 23 (-37287170349727143493056538848011622006626163853549378393967467295783677106449041780952831085090282143902),
   slot 3648813310967326536701070 24 25059221717030146974522935736926260890720945783731480075118852955124987961444026196757488981254400173994,
   slot 3648813310967326536701070 25 2316461661803580437690679829207662159506860634292262553591578482391970618648215478515313287295667740075,
   slot 3648813310967326536701070 26 (-1148656128302868357184443777296260913177624690157843361324191323534147589094455879339345809099348049580),
   slot 3648813310967326536701070 27 (-117796403440866596481828724460476060864831675830375265049750448384241933180993969867057204016618333834),
   slot 3648813310967326536701070 28 44109993609286675221195044469589597838482070002785181532286486239781948154768554408108786054601420421,
   slot 3648813310967326536701070 29 4971507137179076700497788885853827242063065913856428835110366703681907702541029406162943401511296134,
   slot 3648813310967326536701070 30 (-1442030165260905493979682660451363166047632261993015694497586239017399265996848395465211118009210013),
   slot 3648813310967326536701070 31 (-177301959654199439560255700189742113333473165528145225530705204526952944261418555167585993956274827),
   slot 3648813310967326536701070 32 40689423095698119871600174266716496052253037572973062839049350755350543187620377865177373836846040,
   slot 3648813310967326536701070 33 5430312043616901100090530512578820152586017262347466730406544170040773814654562350632988471871790,
   slot 3648813310967326536701070 34 (-1002669468055208961766488181711343396847830410977385440014788390644370774377857979734360929646279),
   slot 3648813310967326536701070 35 (-144788819121706394321366429670372601104280650864601581149630458956226380866061268304793395801025),
   slot 3648813310967326536701070 36 21792811525241303888022397862158115797334526196617235142110530452470382505645468525174919538709,
   slot 3648813310967326536701070 37 3399421599591395305924279101231432671217209524727111149203014420084019140843994028094172838639,
   slot 3648813310967326536701070 38 (-421315332544823013289596009810267921549752191282510464406227930351105581991440229908103658583),
   slot 3648813310967326536701070 39 (-70958991588089908662486308836750794797039787743842216057379546004182471373894648582238116500),
   slot 3626359669549360674734732 1 305,
   slot 3626359669549360674734732 2 1203807,
   slot 3626359669549360674734732 3 3093639805]

def block150 : List Term :=
  [slot 3626359669549360674734732 4 5805810507204,
   slot 3626359669549360674734732 5 8481005793836884,
   slot 3626359669549360674734732 6 10037298579320179831,
   slot 3626359669549360674734732 7 9891249412052384166771,
   slot 3626359669549360674734732 8 8278074852301969967912517,
   slot 3626359669549360674734732 9 5971617028792764725688836009,
   slot 3626359669549360674734732 10 3755863011812029909364134404235,
   slot 3626359669549360674734732 11 2078238973313524494566610437966612,
   slot 3626359669549360674734732 12 1018991563120628262913347531837875195,
   slot 3626359669549360674734732 13 445292032924716150052517136590766005486,
   slot 3626359669549360674734732 14 174237552568550236201912568889905636374659,
   slot 3626359669549360674734732 15 61275459706168161494659628343996099121307469,
   slot 3626359669549360674734732 16 19425452473345513324197535951917085828410160986,
   slot 3626359669549360674734732 17 5564165533396641776632254094227588314715386791416,
   slot 3626359669549360674734732 18 1442528009260578119724153837335808138760906998412060,
   slot 3626359669549360674734732 19 338894744499031162854295099154231013079686224506835861,
   slot 3626359669549360674734732 20 72198574629501069134069709782109850411667140712708751569,
   slot 3626359669549360674734732 21 13951382770604275496575098852828877683381140018007057355055,
   slot 3626359669549360674734732 22 2444725401255404190814134895282239484042551657980902122097022,
   slot 3626359669549360674734732 23 388205163844101540289021044037212261297720042110222963117982951,
   slot 3626359669549360674734732 24 55794450249325635830915560159961591035715642207287197657297951499,
   slot 3626359669549360674734732 25 7245518586749285829720912093639326632710846939043438224834810461318,
   slot 3626359669549360674734732 26 848191001871770714231796943940899186790164267221698388275062579658520,
   slot 3626359669549360674734732 27 89242894302542412976925752466620140966412755224102534994907313722369567,
   slot 3626359669549360674734732 28 8407875930828060835307429108762739713743967348446990726302396356116212421,
   slot 3626359669549360674734732 29 706010852989198248333958268970920360271384855127589675464630082485914991715,
   slot 3626359669549360674734732 30 52534317604248033073173785836810424271206892488878614493792113955816239005352,
   slot 3626359669549360674734732 31 3439265166460385151531959493850661383112570865649762659246714803964837675664703,
   slot 3626359669549360674734732 32 196324448896924140689048228382995681775837791157152589958535681828945743854777851,
   slot 3626359669549360674734732 33 9660742234037223176330531426680418293874083003099886203223878586450998307133679938]

def block180 : List Term :=
  [slot 3626359669549360674734732 34 403786935394651356556623383574649632568967229059813120695601151707732418933777200499,
   slot 3626359669549360674734732 35 14055679354731699899630119720635172681807297034018506638494337060016923615319574411824,
   slot 3626359669549360674734732 36 396538501909050670391599437957056927969143195610951114073935359076801579706380332101288,
   slot 3626359669549360674734732 37 8713061116060715338147108260664784521175386157851420232097099441702848274137732185182608,
   slot 3626359669549360674734732 38 139976628687779219203344746926907197579264490638888466223359206084218443424621032643900398,
   slot 3626359669549360674734732 39 1465070807661944442504308501906932140472170951255008678369512702427844750049282305092125155,
   slot 3626359669549360674734732 40 7563386725937342076739389289586462190527476624156930325411224473401809184959607875962462784,
   slot 3626359669549360674734732 41 1303526763143538452784238866435007689106348952999902712965833466829507578505881362374454297,
   slot 3626359669549360674734732 42 (-118664728446330706903057151756452923603365977964451656152658236823922025403840506581817703),
   slot 3626359669549360674734732 43 (-22060023515562675256868330201841945172732094008332543498372837294302967139265348744602793),
   slot 3626359669549360674734732 44 1688482936979491965694816158499901289811433612985545555687518047015011879938435676702242,
   slot 3626359669549360674734732 45 338865042498904816052628857606035944329591418365321432723843085858896806740537993335169,
   slot 3626359669549360674734732 46 (-21893328516419904370182941828136921681517260384090514662918963810956081523849037460328),
   slot 3626359669549360674734732 47 (-4749663556203589718427290772440370236290164787874605826427284956479257104200358429744),
   slot 3626359669549360674734732 48 259808960195136826483088859430600108886735801501919086333229408530949982215300213936,
   slot 3626359669549360674734732 49 61123105829617563177348600548193288213286753726910777988954753898479038679631400430,
   slot 3626359669549360674734732 50 (-2688238834421817127264921151343234635840507947077351633690901868385059589515844853),
   slot 3626359669549360674734732 51 (-588479251810619409364787989543016597870679702789589767769143485550423488136640932),
   slot 3494439697191417537323939 0 1,
   slot 3494439697191417537323939 1 1449,
   slot 3494439697191417537323939 2 1276151,
   slot 3494439697191417537323939 3 734413657,
   slot 3494439697191417537323939 4 310645725742,
   slot 3494439697191417537323939 5 102973151355874,
   slot 3494439697191417537323939 6 27852024274778381,
   slot 3494439697191417537323939 7 6319771765575937905,
   slot 3494439697191417537323939 8 1227460017671258901091,
   slot 3494439697191417537323939 9 207204629757846526745787,
   slot 3494439697191417537323939 10 30764385053849649402278624,
   slot 3494439697191417537323939 11 4055864624501474382898346249]

def block210 : List Term :=
  [slot 3494439697191417537323939 12 478478933410941175858477484891,
   slot 3494439697191417537323939 13 50833994026780405228896626444361,
   slot 3494439697191417537323939 14 4889488599807359413126908186009978,
   slot 3494439697191417537323939 15 427687047862724403962334417251385206,
   slot 3494439697191417537323939 16 34148817045589599249988049161844093087,
   slot 3494439697191417537323939 17 2496860962312307794764088783272558829924,
   slot 3471986055773451675357601 1 2619,
   slot 3471986055773451675357601 2 4630940,
   slot 3471986055773451675357601 3 5155947046,
   slot 3471986055773451675357601 4 4053654021604,
   slot 3471986055773451675357601 5 2392314427067953,
   slot 3471986055773451675357601 6 1099803563447838808,
   slot 3471986055773451675357601 7 403445324421558527177,
   slot 3471986055773451675357601 8 120017669721134408444931,
   slot 3471986055773451675357601 9 29273012815717032318249961,
   slot 3471986055773451675357601 10 5897878974423658645555517795,
   slot 3471986055773451675357601 11 986672384590816000936130415861,
   slot 3471986055773451675357601 12 137601958840694833030278262043056,
   slot 3471986055773451675357601 13 16063173139314507544753029086849761,
   slot 3471986055773451675357601 14 1579020932621307446711589793133405702,
   slot 3471986055773451675357601 15 132024171188452646013386207363354669458,
   slot 3471986055773451675357601 16 9540544121625923503482743021086670637755,
   slot 3471986055773451675357601 17 608810919856051967502677814040604102785727,
   slot 3471986055773451675357601 18 35070808143934445617579057262455335597530756,
   slot 3471986055773451675357601 19 1851644631160149471413243199873419736828452655,
   slot 3471986055773451675357601 20 90141344326868746717030444801461837954313523790,
   slot 3471986055773451675357601 21 4052589997330766263620702823724334020102895945246,
   slot 3471986055773451675357601 26 2020471942965168463449303029954898099738944367290413341456262427137921112425796324560162881690848,
   slot 3471986055773451675357601 27 (-1444241920787553929575215859525889992389917948399823116109818168222525258414406414942332240882209),
   slot 3471986055773451675357601 28 (-230030738043855743494685603744747486179116422424349122052129615874179755654453830977143953369534)]

def block240 : List Term :=
  [slot 3471986055773451675357601 29 371081490657623201104373150237993836870523913054227578264118798549769456670533006647529678811077,
   slot 3471986055773451675357601 30 (-19919635712341074063596716939662543432348460344449638676127977740472800369101805840947037857316),
   slot 3471986055773451675357601 31 (-41828133748807020511696521653801642748861618497351118825327120966633414335286674574653187967427),
   slot 3471986055773451675357601 32 5493307098736793188380786287158670408263421626318444222391159344749467924411008253126335478600,
   slot 3471986055773451675357601 33 2838662241494570565544045708083157494344977327003930241874291580776641118566478772381351678493,
   slot 3471986055773451675357601 34 (-505866639203083097073942006372636238476090766683536239388481700916929368479725845266460991351),
   slot 3471986055773451675357601 35 (-134426244093591692769233071717803344717477967227240522729058354252880074806225126755465716100),
   slot 3471986055773451675357601 36 28699281616636741391053292714885540949151132130278668490702811768778660786141638107949681402,
   slot 3471986055773451675357601 37 4881662463523505077969892145975615625987110627664800025854954149408125580412411746805172386,
   slot 3471986055773451675357601 38 (-1175810155597571185309328811598349570933999858488348954605030408660805401905070793614542501),
   slot 3449532414355485813391263 1 427,
   slot 3449532414355485813391263 2 (-1115091),
   slot 3449532414355485813391263 3 (-6753497683),
   slot 3449532414355485813391263 4 (-16397443122145),
   slot 3449532414355485813391263 5 (-26461097317306884),
   slot 3449532414355485813391263 6 (-32379797616560200321),
   slot 3449532414355485813391263 7 (-31948963542083878703079),
   slot 3449532414355485813391263 8 (-26331367602016895599192188),
   slot 3449532414355485813391263 9 (-18539586838438456181903055711),
   slot 3449532414355485813391263 10 (-11324023091719513118848909739472),
   slot 3449532414355485813391263 11 (-6066511211679631349136510174657037),
   slot 3449532414355485813391263 12 (-2873730894342756344148692169796779974),
   slot 3449532414355485813391263 13 (-1211187972540993047215034883729165719769),
   slot 3449532414355485813391263 14 (-456372388275133208613379868521933927079527),
   slot 3449532414355485813391263 15 (-154310172855262662095144849584293139897774023),
   slot 3449532414355485813391263 16 (-46956547679376776177547974956293512184607990067),
   slot 3449532414355485813391263 17 (-12887754736076809862277902255168816454377378302782),
   slot 3449532414355485813391263 18 (-3195392775525444957408297772915491656294884908097891),
   slot 3449532414355485813391263 19 (-716443604562934488181221209566708015134301804440838243),
   slot 3449532414355485813391263 20 (-145334623447384514904621997812821411670380394853860364033)]

def block270 : List Term :=
  [slot 3449532414355485813391263 21 (-26673796930293813855659722449792956301566176917441743127947),
   slot 3449532414355485813391263 22 (-4427000510764003148813178574298819662182875618041922089223097),
   slot 3449532414355485813391263 23 (-663739830932133896735909270560902068370661284832805003322450535),
   slot 3449532414355485813391263 24 (-89756253676311630050918626259888342298809546277673239567733974965),
   slot 3449532414355485813391263 25 (-10923532541062804330551349747944198862745252274362734659191601903800),
   slot 3449532414355485813391263 26 (-1193030706638325267888914110923273432340828831093399838494894884335684),
   slot 3449532414355485813391263 27 (-116506094481009213985703347161248076955001419998719798803492396066657951),
   slot 3449532414355485813391263 28 (-10126719659809402421881305728479485497014977543765888772124856508468421670),
   slot 3449532414355485813391263 29 (-778994309591414390789973114839823844145677600166808307668982261055314011348),
   slot 3449532414355485813391263 30 (-52656241432538690355132186347350110282837530100340681730788159689886315134038),
   slot 3449532414355485813391263 31 (-3099717640879515844793086056194618069227319029253731544765658544516040016326946),
   slot 3449532414355485813391263 32 (-54231393145384584516774484991585966392514649764741146549970260713305651301977906647655983),
   slot 3449532414355485813391263 33 (-40366689124688844712847481423972926288964746690004522279925264923871234667236450159462345),
   slot 3449532414355485813391263 34 11433654892264462022803109211643495521919345603758384632594146817473218606144146313315370,
   slot 3449532414355485813391263 35 14785511240841394838534026818401779390009162941046264299815964068311290533576967956167570,
   slot 3449532414355485813391263 36 615969489224061118448383894890331658556428116746135979544892523878449342971502236149495,
   slot 3449532414355485813391263 37 (-4471319099620760600028346507040163620444033129858596456413920446183001030353657490880015),
   slot 3449532414355485813391263 38 (-27542514570254926229682368958135232405341540211268585762201958234145281379109368637304860),
   slot 3449532414355485813391263 39 (-137810542326863601765389406776417459903776757389415062191155866275228798608729884598831088),
   slot 3449532414355485813391263 40 38421134736693557255903439096544047106226139726663555235799651857591701860935330581691199,
   slot 3449532414355485813391263 41 3513917677549939937053161536655666286659511581087413244617515252181559299557503067622536,
   slot 3449532414355485813391263 42 (-1008496243323934719702131022230799902778856197832690832705251654955795399880155112173917),
   slot 3449532414355485813391263 43 (-79526030313738824671772487818389907482947591537501807425681442949393806274268302324055),
   slot 3449532414355485813391263 44 22441555229393631178997760840739341671846293860898318855837536526234632929117263360834,
   slot 3449532414355485813391263 45 1621269453806736850049684666281165230972277130990022611016580857519886332118398325597,
   slot 3449532414355485813391263 46 (-432312829191059778690480772805569424296139849777489860620036229292951765982078240533),
   slot 3449532414355485813391263 47 (-29922849266284380968377811449700925736408610506540694004107152037185821822295793005),
   slot 3449532414355485813391263 48 7364287141401053023500245437043117758607626531185435537210217019379193890119715705,
   slot 3449532414355485813391263 49 597813419406226072293951401157455191551076301640744280894162008974873800241934891,
   slot 3449532414355485813391263 50 35574510894763763955542916080169762597113425649207241507883522092743806991586609]

def block300 : List Term :=
  [slot 3449532414355485813391263 51 133479121595033578929261955400352418854468244098993828283914705511256695455707291,
   slot 3449532414355485813391263 52 62186136121781343181857640893260027709895046907049613674403233159829441891847902,
   slot 3449532414355485813391263 53 (-9306330884034164213191753690925434282454954717092684987494626893176323026830705),
   slot 3295158800579576814014132 3 (-16701998),
   slot 3295158800579576814014132 4 (-6283302558),
   slot 3295158800579576814014132 5 (-1853939421926),
   slot 3295158800579576814014132 6 (-446730948864870),
   slot 3295158800579576814014132 7 (-90384278611154546),
   slot 3295158800579576814014132 8 (-15667593023354631709),
   slot 3295158800579576814014132 9 (-2362744905464085373217),
   slot 3295158800579576814014132 10 (-313708397139139547597709),
   slot 3295158800579576814014132 11 (-37023743279484105244406378),
   slot 3272705159161610952047794 0 (-1),
   slot 3272705159161610952047794 1 (-4076),
   slot 3272705159161610952047794 2 (-4475933),
   slot 3272705159161610952047794 3 (-3274907020),
   slot 3272705159161610952047794 4 (-1664894690956),
   slot 3272705159161610952047794 5 (-620157857135111),
   slot 3272705159161610952047794 6 (-175737449578094237),
   slot 3272705159161610952047794 7 (-38914308932465687582),
   slot 3272705159161610952047794 8 (-6887188763515849690810),
   slot 3272705159161610952047794 9 (-996638143342885990156287),
   slot 3272705159161610952047794 10 (-120935280603390764523581907),
   slot 3272705159161610952047794 11 (-12627290482525545265684325434),
   slot 3272705159161610952047794 12 (-1152397890433217139782917509455),
   slot 3272705159161610952047794 13 (-88970721807099497554803389608367),
   slot 3272705159161610952047794 14 (-4110436883572181653706729442445842),
   slot 3272705159161610952047794 15 593664757102475797645956320735620717,
   slot 3272705159161610952047794 16 302725242903149145706253771915397986749,
   slot 3272705159161610952047794 17 89955485279336077338944675366121951083215]

def block330 : List Term :=
  [slot 3272705159161610952047794 18 22655593618891808362849334659466885138203729,
   slot 3272705159161610952047794 19 3379021422201158490022368091781268863869647881955047734650743107694088255883224203053303640584101704937,
   slot 3272705159161610952047794 20 2371423603042790858027225129944002268956436770160876543748224360062110418192132439723824735493114637948,
   slot 3272705159161610952047794 21 (-754939915050130405691615985047018551982501952950926109832825147504527039537506940829819377171831202908),
   slot 3272705159161610952047794 22 (-810551410396172511198319747075030377564167319128185803469586562257862982974529627049067356572388247215),
   slot 3272705159161610952047794 23 33220710581121459577225552563332784561136127489436080172593880216058178192168446935758067845658387974,
   slot 3272705159161610952047794 24 119627006250098999947193263729785388079157855914294968558661660628791013088115644790506128343591441887,
   slot 3272705159161610952047794 25 4856276585138873278664183051071596608071436446109097727519402097102217563081157154039126641756485447,
   slot 3272705159161610952047794 26 (-10698089018738075144719049084306787086808019585628028515663952493829694076672098749214698962182242342),
   slot 3272705159161610952047794 27 (-780287225449184982241375857070267810082983345120765396950243968977004351146297096149892889431240620),
   slot 3272705159161610952047794 28 679181157529021720127791390254691908464045899014420189658159297599607315499189985615163955559671997,
   slot 3272705159161610952047794 29 57086765424863606577890577598947180691899978517975831632401436301051068160472262809514740444053344,
   slot 3272705159161610952047794 30 (-33544841024391711558343292900944946152337491122794967604665475870955891237541377114177974185669251),
   slot 3272705159161610952047794 31 (-2805600612547515897366912009195106968609723175841010565773025457376889670297608862471468783536887),
   slot 3272705159161610952047794 32 1359030864953355651198071894645253585458177697148789269519503017167764140206146938840883516894931,
   slot 3272705159161610952047794 33 104579189596443651221869827920945913726269148429471235068687388293438242944548582083644752235095,
   slot 3272705159161610952047794 34 (-46512335712536031812969201034476714627675375337643702347376518710477937868954869367109356472836),
   slot 3272705159161610952047794 35 (-3135275592491019744922181172765587248778899943101886889003180364393090453632805947483828731347),
   slot 3272705159161610952047794 36 1368155449896473436848805142481699569554839239725022853607448490054989635376251702830039987908,
   slot 3272705159161610952047794 37 78042086904228067376373159811684897660241508255540831500115618196587105867043311122923457992,
   slot 3272705159161610952047794 38 (-35010653071241128215844220585251633107596235941498437071947636446314214329099976984412702330),
   slot 3272705159161610952047794 39 (-1641639354487462184319086646886167997125655271903664825299324507236019267823270569431713337),
   slot 3250251517743645090081456 2 129770,
   slot 3250251517743645090081456 3 333486826,
   slot 3250251517743645090081456 4 625839223602,
   slot 3250251517743645090081456 5 914192737635692,
   slot 3250251517743645090081456 6 1081925090507724092,
   slot 3250251517743645090081456 7 1066156239511055375859,
   slot 3250251517743645090081456 8 892252461552885778625640,
   slot 3250251517743645090081456 9 643633075254122438368984269]

def block360 : List Term :=
  [slot 3250251517743645090081456 10 404802677193830335397903421861,
   slot 3250251517743645090081456 11 223983224488913038573370966398627,
   slot 3250251517743645090081456 12 109818632655881903964898708476574256,
   slot 3250251517743645090081456 13 47988233709824233965408102840441423064,
   slot 3250251517743645090081456 14 18776508749441114137094047377445023668355,
   slot 3250251517743645090081456 15 6603004802243522546526182932138819050401566,
   slot 3250251517743645090081456 16 2093180541809737261911286973973676242459448726,
   slot 3250251517743645090081456 17 599534907206757534991235223403219613472943756378,
   slot 3250251517743645090081456 18 155423161942323145835648751476128678919288519547392,
   slot 3250251517743645090081456 19 36511635551231527801322660738213940738337108027300180,
   slot 3250251517743645090081456 20 7777995072174883635179839846704496616730935947784121701,
   slot 3250251517743645090081456 21 1502886354627434476001366439464339230455599243597497357353,
   slot 3250251517743645090081456 22 263333219001850440866815148839867941582339343570142458525706,
   slot 3250251517743645090081456 23 41811894678315598274443076244190501481359961222551509558744661,
   slot 3250251517743645090081456 24 6008805795788602527335051768775426224680749033126037256171670177,
   slot 3250251517743645090081456 25 780225425883942538092707781198676585049242699458642055058566615015,
   slot 3250251517743645090081456 26 91325392089253596970760022784256033408591075661717489550756541629140,
   slot 3250251517743645090081456 27 9607519326479424912869191773546051226956993128053617463041518741412959,
   slot 3250251517743645090081456 28 905012110095008431221094504788714921668532353274144802920251503582555158,
   slot 3250251517743645090081456 29 75979840694179156125658543191848676426213919186010180506179601339550978061,
   slot 3250251517743645090081456 30 5652418129748072687794351753329579199040570091424746998269353625524759304059,
   slot 3250251517743645090081456 31 369949036217912115019853006831248933179219761828818220973795118895560160551436,
   slot 3250251517743645090081456 32 21111067079734899159721034590010659446841476101768865986150580548520631293293576,
   slot 3250251517743645090081456 33 1038414680922817368137041793592026730658750773086680928693681149817502916441444425,
   slot 3250251517743645090081456 34 43379756060105355150146505275907700615430679575520909207547097078319333382960272031,
   slot 3250251517743645090081456 35 1508989658282978837217518610592986641445609289374400513322516896241367114697040655816,
   slot 3250251517743645090081456 36 42530415826188491883400507291479128384283437553412198468779967161668036271108222708314,
   slot 3250251517743645090081456 37 933159231580971631203927498756274574531084680917705639070906195714722596544229189850388,
   slot 3250251517743645090081456 38 14955273095969909792849783769717447836799224697547971911029462816647324357818293000969952,
   slot 3250251517743645090081456 39 155781204885537439350176077827757595761928019206538165378352796619484670225714384408270010]

def block390 : List Term :=
  [slot 3250251517743645090081456 40 792879552636406124543599830746338257930097750023780411289618773780101366579723673583301811,
   slot 3250251517743645090081456 41 26185596726112373259648164649785420907267729082685542533150769432240955792414131220558891,
   slot 3250251517743645090081456 42 (-15782332942910463990257381793070611202414140835987495072127989943687597140811043775918112),
   slot 3250251517743645090081456 43 (-390108812768292185944113346900878364855516740719566422940144563817662444095677848108578),
   slot 3250251517743645090081456 44 280677950355593470921880293227860008356546327710356164808451187911855249008343500830694,
   slot 3250251517743645090081456 45 4822534205273295424709056057300307635777416250978896708321621189292661610743410978534,
   slot 3250251517743645090081456 46 (-4490886020307092460979609845874937545808411107385426767360087854131245386737821138917),
   slot 3250251517743645090081456 47 (-46611226625923909963373180828092773216638560968269041550972539598965223041715150631),
   slot 3250251517743645090081456 48 65045732013311734621319583088107902661084589798660171249403940273354305808201759669,
   slot 3250251517743645090081456 49 275823811283961307233631945899459296387200109253912990165049439704498945311759535,
   slot 3250251517743645090081456 50 (-858223871355358766600349647088329125641892925422633814352763343158028213968343384),
   slot 3118331545385701952670663 2 100188,
   slot 3118331545385701952670663 3 58147256,
   slot 3118331545385701952670663 4 24802642040,
   slot 3118331545385701952670663 5 8290286931553,
   slot 3118331545385701952670663 6 2260917422382999,
   slot 3118331545385701952670663 7 517227423517798997,
   slot 3118331545385701952670663 8 101276804723300391734,
   slot 3118331545385701952670663 9 17234364535402214645091,
   slot 3118331545385701952670663 10 2579338520842220116514221,
   slot 3118331545385701952670663 11 342751477153967187253118727,
   slot 3118331545385701952670663 12 40753634954707947124603093231,
   slot 3118331545385701952670663 13 4363526647493169220632939422747,
   slot 3118331545385701952670663 14 422959973144743018427949009928264,
   slot 3095877903967736090704325 0 3,
   slot 3095877903967736090704325 1 4812,
   slot 3095877903967736090704325 2 6920512,
   slot 3095877903967736090704325 3 6403034778,
   slot 3095877903967736090704325 4 25350109300205913469634205866715354320585312725430353094731588373399224970966105165117455177263693662567816891733,
   slot 3095877903967736090704325 5 17790904532076706496328709801799556801902333685267934060223256909704621184967055046669981451100877045875327681034]

def block420 : List Term :=
  [slot 3095877903967736090704325 6 (-22183422180108357251496133374140034039777179775448496670695657583369357467880050922928828285305632677791231687683),
   slot 3095877903967736090704325 7 (-12182866020044187473008474175149118355189606641086352294065266716901595160666371297477022924172090390856410336464),
   slot 3095877903967736090704325 8 8852057669540193543708532417017003876741898759072342615215112244949696251434374827460246682473337815897915586718,
   slot 3095877903967736090704325 9 3265519451650595853469307799760950823077826950851118590563952540775327444487888730770963141763656823246603575518,
   slot 3095877903967736090704325 10 (-2318969187576810100179354095358684111710729480577903035414469578065853697695754808511210734144641082993470954901),
   slot 3095877903967736090704325 11 (-491581349313442422800577811141988316767733443660528720050587546339856398794750502295017328018696727173665545972),
   slot 3095877903967736090704325 12 432939490089091323589447230482201544195262823509202654555642775737392914246576848593336136217975329153162677236,
   slot 3095877903967736090704325 13 47399953799537387151449073569169461136673702396638358641514145285354413021289083406487149927497183377387665267,
   slot 3095877903967736090704325 14 (-58917660278153208172072632351581268182655324590511652770956714288748924695216546302075015489879577286702839711),
   slot 3095877903967736090704325 15 (-2772848892293784184367923167757309978033089772701226397405784774987986498882346045747675711996195783521390316),
   slot 3095877903967736090704325 16 6051787051025270337892839056285600902206060718024692588698693862069984852481806724978215078500041477304524008,
   slot 3095877903967736090704325 17 37838439157855827703512108325564135728588983936163478505476167008249172839489724026728817981131868653005681,
   slot 3095877903967736090704325 18 (-489181094824911135903370845029265471340825657708814472467432041074492115223584039040165586919417877826759656),
   slot 3095877903967736090704325 19 10962244861456392452885256810373517077807717252138058509604767203546510314352626687291712883936966270929126,
   slot 3095877903967736090704325 20 32264448535082396117978511952335818034559886140525712543934854468308047938227763129866280702862418034206740,
   slot 3095877903967736090704325 21 (-1394847228054043378945342867232410928542797928198913252475388251214458337594067164634035738070000275522859),
   slot 3095877903967736090704325 22 (-1783805784948292864259238464289500532688994046320508459737263904722036456940759820407946492396931895934549),
   slot 3095877903967736090704325 23 104534606438275060894476361256039862690366530778630072080845426605918554001211226247437720585888500273503,
   slot 3095877903967736090704325 24 84277892691742057662928856232946796944480043902139048040335932616722552109223475894135755618734637660089,
   slot 3095877903967736090704325 25 (-5894482749506742507221462747840485070944255699536279893649662850020376933106965883339537907245319607803),
   slot 3095877903967736090704325 26 (-3451455422218252514444667629821000230825889201138234486938139469829279942167879952379014364098517790151),
   slot 3095877903967736090704325 27 269332662800071617746735631026956374422531126011247230778919223425601421362635056961036656278019738899,
   slot 3095877903967736090704325 28 123869930071324889796182880266740936664575375798024339473893245505440991278118916996637051765322112024,
   slot 3095877903967736090704325 29 (-10327590039820882598801137639792135325328209125156530134921150508047892210933446624559472115547453510),
   slot 3095877903967736090704325 30 (-3929464853810828031663076885344322482011089355299274652910230357596906467182696009002309886518302964),
   slot 3095877903967736090704325 31 339520932957123215185908448682695847673274227632415918474648709204375935955901146926726248748349574,
   slot 3095877903967736090704325 32 110934430396136510910980168705399607782978413259641082993079813434778432529543776750422203023866015,
   slot 3095877903967736090704325 33 (-9716587444910999569781697944220999580079954788691689207189842467408624794675723529093290732069344),
   slot 3095877903967736090704325 34 (-2802742906707763963074527788700916354613610276156568436525148500204019249226091357415912501112656),
   slot 3095877903967736090704325 35 244931437310293809173718033490520836939719801103034089181563291114004245982616951413941358423508]

def block450 : List Term :=
  [slot 3095877903967736090704325 36 63672835800018162254813140050586949372139524848290309727916422511280142601291886030687912040094,
   slot 3095877903967736090704325 37 (-5489940546985860210190359292669118169821969376393762256041345691948514247448531065453281094527),
   slot 3095877903967736090704325 38 (-1306295201394383889134888611701641116102479943653411189107652759082780418871353901465376715951),
   slot 3095877903967736090704325 39 110279237513316314687056810378557565917580919059817912512481679894667546383522624536850159419,
   slot 3073424262549770228737987 1 1012,
   slot 3073424262549770228737987 2 4002852,
   slot 3073424262549770228737987 3 10286486694,
   slot 3073424262549770228737987 4 19303839414870,
   slot 3073424262549770228737987 5 28197512697040491,
   slot 3073424262549770228737987 6 33370436869732223174,
   slot 3073424262549770228737987 7 32883400980353815591746,
   slot 3073424262549770228737987 8 27519102823570580233089220,
   slot 3073424262549770228737987 9 19850658849571965461685342493,
   slot 3073424262549770228737987 10 12484448506274303264974521224389,
   slot 3073424262549770228737987 11 6907647820501313267194982089189382,
   slot 3073424262549770228737987 12 3386715042841706289988708592457417850,
   slot 3073424262549770228737987 13 1479873037767091209769564472275551590713,
   slot 3073424262549770228737987 14 579016108509175788245570138616950246959262,
   slot 3073424262549770228737987 15 203611571864884669661007130292134431598473459,
   slot 3073424262549770228737987 16 64543331292326016953613262327455054114531757299,
   slot 3073424262549770228737987 17 18485945183594624232541259587994295768751226507161,
   slot 3073424262549770228737987 18 4792078270611460242590213306758730425556519134890641,
   slot 3073424262549770228737987 19 1125689713795488595632029625662166660618132519933357151,
   slot 3073424262549770228737987 20 239790704761931128270726226036601089874098644864489499523,
   slot 3073424262549770228737987 21 46330375422008042104681866472532760206341689528708821043142,
   slot 3073424262549770228737987 22 8117413918525298898291719316996291166503933452653548059830013,
   slot 3073424262549770228737987 23 1288787119128291144284675213137988462875864300454028981383408597,
   slot 3073424262549770228737987 24 185197529880250969393660249217740556190884191204993985779212013955,
   slot 3073424262549770228737987 25 24045206667344270921545675141682469035201734815612988525364834380873,
   slot 3073424262549770228737987 26 2814208084068443036448268348288414428321965977359156868973266830545316]

def block480 : List Term :=
  [slot 3073424262549770228737987 27 296023318159080318970637641034069418311023166213418544896729574441417562,
   slot 3073424262549770228737987 28 27881192677498578071975141318182242904528650859587803852947455097086951826,
   slot 3073424262549770228737987 29 2340388850354151612981476877618052793956127618343824568649632619662532229923,
   slot 3073424262549770228737987 30 174078192047856099933448260693407163072281209491068065928305311532962825151848,
   slot 3073424262549770228737987 31 11390860155812368227814795344197724574748390578862222762322265893345281245211114,
   slot 3073424262549770228737987 32 649842516521263106258113034663143383654627725197659929735444758746321704216157001,
   slot 3073424262549770228737987 33 31953828377931367240055776045314324958607306916988859756536254153522573573838562016,
   slot 3073424262549770228737987 34 1334294350543028261139855034535925284970810002335707508128753566302161650846692291712,
   slot 3073424262549770228737987 35 46387476045770486719857755083635774731940090100902383334899261533424041772605896495195,
   slot 3073424262549770228737987 36 1306363364913384616639448262644520676079758835413399319249313241663704683992449536143898,
   slot 3073424262549770228737987 37 28628254493132711567225352284308811092539806684911823414217860407318956159450110637285244,
   slot 3073424262549770228737987 38 457886441251947510741819161230159175920126656275811582763479614491876480842557242156241780,
   slot 3073424262549770228737987 39 4750353173040595255224617358064343732896226833662962462760310720850481929509766146836065014,
   slot 3073424262549770228737987 40 23886191228893477886621591688782167967035000913337554844642185921741322454497579393127247329,
   slot 3073424262549770228737987 41 (-2082998525579372972300607395128863765448257248538657535983079122772683729448631192758209187),
   slot 3073424262549770228737987 42 (-404254711418791072362584775129612118734928194063938329471647939243250091809421429959612242),
   slot 3073424262549770228737987 43 34233478543465863682061780163453093145161626613544716906574690201538576184849675528441201,
   slot 3073424262549770228737987 44 6249969294031706101136243769992230908400777294887003345847121725408774805873115082626477,
   slot 3073424262549770228737987 45 (-513163496793563701963707306554762644029869101159980826382588818542066393700089285304289),
   slot 3073424262549770228737987 46 (-88577521880804939763320569573799184096239822592649604608515629807953049680728830030227),
   slot 3073424262549770228737987 47 7047220995541328926437960878905331926881593864815816201544596020729752720027432687634,
   slot 3073424262549770228737987 48 1154612227472460493433387421407488090777547788509723130277197564001961562918248181617,
   slot 3073424262549770228737987 49 (-89001880292901160837665262878377697966433003921863024111899119005343284860080997164),
   slot 3073424262549770228737987 50 (-13870821104440688753380033727901786153761017567165058952226955094301025362071786847),
   slot 3073424262549770228737987 51 1052175404202751023281938380640324691308345893981878540677415545828012898461265514,
   slot 3073424262549770228737987 52 159810285080534113361708563460240693223987926140459487039611962542354491597949314,
   slot 2941504290191827091327194 5 (-561905803064),
   slot 2941504290191827091327194 6 (-155242261410173),
   slot 2941504290191827091327194 7 (-35997134762141788),
   slot 2941504290191827091327194 8 (-7148184337929424738)]

def block510 : List Term :=
  [slot 2941504290191827091327194 9 (-1234319648174940676964),
   slot 2941504290191827091327194 10 (-187561748652712469143773),
   slot 2941504290191827091327194 11 (-25321311770678014869957634),
   slot 2919050648773861229360856 0 (-3),
   slot 2919050648773861229360856 1 (-4413),
   slot 2919050648773861229360856 2 (-4271714),
   slot 2919050648773861229360856 3 (-3014624690),
   slot 2919050648773861229360856 4 (-1551335719191),
   slot 2919050648773861229360856 5 (-594617722094984),
   slot 2919050648773861229360856 6 (-175045216902526642),
   slot 2919050648773861229360856 7 (-40712767938903823619),
   slot 2919050648773861229360856 8 (-7673020948648320518535),
   slot 2919050648773861229360856 9 102004451036886721892568428545531384928838582967855329278546585313591443501306569443595383871493902124509953139,
   slot 2919050648773861229360856 10 (-71587519752011627388267249942979335692926876926020794337894690110822557054471684732221869138417824252469799923),
   slot 2919050648773861229360856 11 (-61331665145719202969408510130868129479738623791534193656365263314190814594045172045989996648615418729949451750),
   slot 2919050648773861229360856 12 43907439283367178916965769551545303404546220424921013292025329910892171978563196817516087713490847511422483132,
   slot 2919050648773861229360856 13 14594717882827145092146773176829280406636763637635442602640894177162986968033597992496717987151905945260014750,
   slot 2919050648773861229360856 14 (-10674870068860781066498652319651942921585184705300083465742096314576304627066816949338702322570848284030442383),
   slot 2919050648773861229360856 15 (-2300082581901970535524458407554421872553023698365800093303326974216960614258410494482375050941355047355856957),
   slot 2919050648773861229360856 16 1542155700575296783554497629184616403995703983396332996590460298927954735881438210055137058598583439119427991,
   slot 2919050648773861229360856 17 291460858479953446374022171461534571851027319269676358558818046236494813680580076055127047364307377112766170,
   slot 2919050648773861229360856 18 (-158752763304315985237136430557497129701829442407268939588535404870647370739933440070328409824194831193755570),
   slot 2919050648773861229360856 19 (-29790594344308177368461999289225550465580970223317928287053697368329663889669109418052395986975146288373206),
   slot 2919050648773861229360856 20 12639226869065409284015289564073380995678032003490568916810693467331293917256247571813282382325820758168348,
   slot 2919050648773861229360856 21 2410432332323905835346220884285003304716600273890469961669974253346535929562573645772954313452489711928706,
   slot 2919050648773861229360856 22 (-805161641233305668663612649332748046950555544996626670718226521431003903631143228345675064607172851411361),
   slot 2919050648773861229360856 23 (-156278865953452022053464585253492450197007329670559354819361382122923196972058505536776610184761230395126),
   slot 2919050648773861229360856 24 41863860868862135620204792972766443395673724751032703935457495832328845852040226874324118328540371873192,
   slot 2919050648773861229360856 25 8313519447391062956788052130996322165129604293221628920045969640428850418131304934909340860682240225418,
   slot 2919050648773861229360856 26 (-1808920702792082006543581902339851133828438557864075622097977089164697153767490454476143235042316245501)]

def block540 : List Term :=
  [slot 2919050648773861229360856 27 (-370636628959648635371842394735867559406712201568830754643559418477714832311130773751426173981943158599),
   slot 2919050648773861229360856 28 66048833970765942820872137618733599176539191551752268418695905817022806766448816641629537760832069264,
   slot 2919050648773861229360856 29 14079031029882486039282232685371960958875706711145796794254394610784635370639103382638780413400753417,
   slot 2919050648773861229360856 30 (-2066831072878446266149025342340704082879260057806596303792492295906683278208671173258535666562628043),
   slot 2919050648773861229360856 31 (-461799840166595134139842181625089581534844387886287956275773612456854215558860127104215800133721500),
   slot 2919050648773861229360856 32 56073151388151363079660568142205128490616963702562192501979753857901901480452985432603226076305403,
   slot 2919050648773861229360856 33 13228065586122901151179752323986156985713271191530053848906336022797249219149129409371519853986875,
   slot 2919050648773861229360856 34 (-1331626532653258793628839423773806906249521814446429232950893972579808950396282176335430267662658),
   slot 2919050648773861229360856 35 (-334138588386860464623659593346938790018382653689170227441525716716551144230123084367011623126954),
   slot 2919050648773861229360856 36 27907299450340755397575112397048208246082993962362180110272582509129013664506880262118231046298,
   slot 2919050648773861229360856 37 7505918436626249799221534971729183339953633399146055238653561258363705860498077754284004271176,
   slot 2919050648773861229360856 38 (-519708922835201776136062394231430908366163924940752594817302653660940866145430568910635015309),
   slot 2919050648773861229360856 39 (-151048002927640523605283640386426246554579942869894000487958301189892792885068902680134489705),
   slot 2896597007355895367394518 1 361,
   slot 2896597007355895367394518 2 1427959,
   slot 2896597007355895367394518 3 3669754629,
   slot 2896597007355895367394518 4 6887134048728,
   slot 2896597007355895367394518 5 10060785824824991,
   slot 2896597007355895367394518 6 11907230421559579405,
   slot 2896597007355895367394518 7 11734240597556194093924,
   slot 2896597007355895367394518 8 9820728534244879410314187,
   slot 2896597007355895367394518 9 7084635047468095328568949813,
   slot 2896597007355895367394518 10 4456020471382155526253356192361,
   slot 2896597007355895367394518 11 2465730507306093747444139592414891,
   slot 2896597007355895367394518 12 1209022200372791885716564108384418085,
   slot 2896597007355895367394518 13 528351741314028857823212861600627231082,
   slot 2896597007355895367394518 14 206745271520664714963160871472491422388849,
   slot 2896597007355895367394518 15 72710512362111363459569237667917129551447517,
   slot 2896597007355895367394518 16 23051538450498750552540648084572586150441871539,
   slot 2896597007355895367394518 17 6603109016761559461370885701627044336756507052393]

def block570 : List Term :=
  [slot 2896597007355895367394518 18 1711961681058637476390534506156898035738160252702732,
   slot 2896597007355895367394518 19 402214678504152003659263372604177959649172801938229341,
   slot 2896597007355895367394518 20 85693368696110959916102056833224068517580103664360193434,
   slot 2896597007355895367394518 21 16560136082274603440047389911433339511540945764817113687080,
   slot 2896597007355895367394518 22 2902068989490952873440188588560732504723474397695509320367021,
   slot 2896597007355895367394518 23 460864643237709977059699068910555376902585842746282170542714764,
   slot 2896597007355895367394518 24 66243239221538525970046151365879121504589211108633051496277841481,
   slot 2896597007355895367394518 25 8603265041504632016730269271127977105447096098172875983684069890081,
   slot 2896597007355895367394518 26 1007248219336556793348729546062902961610488271724262946661087944439340,
   slot 2896597007355895367394518 27 105991854803293520670930207066376032857824920965457433901296332509920053,
   slot 2896597007355895367394518 28 9987337363949637303839012834778382565606849936399929776531331961967601750,
   slot 2896597007355895367394518 29 838783932100359325061990559211631313285055565694483100128966369021836692076,
   slot 2896597007355895367394518 30 62426753427447023290444763964889533994121875153547099897972439297018891179236,
   slot 2896597007355895367394518 31 4087896978491095349523223249599233860972774483057739077607930972813666978659282,
   slot 2896597007355895367394518 32 233420427676966261874071204537858089610771982483125724995343306872315689201058761,
   slot 2896597007355895367394518 33 11490462447097204520172941384324859524318222879873366881459705241045783903086624650,
   slot 2896597007355895367394518 34 480493956333121696581208524600091108069320075545193624768425330507440900116604032668,
   slot 2896597007355895367394518 35 16736519254460268618599102212967685512500446935473435661829833540236819500711040005001,
   slot 2896597007355895367394518 36 472591882976178408779558297080914686393056404282465160815296851613004575173985098557577,
   slot 2896597007355895367394518 37 10398020669539170380561441220403517508303952334645003303006277433239398434482832547198971,
   slot 2896597007355895367394518 38 167414933353547701000475940636644903319566162600009873282679000942210090987362782568209026,
   slot 2896597007355895367394518 39 1759914434502706017044650376973920669027334705877889206891891014737545221700269642515122718,
   slot 2896597007355895367394518 40 9201379874488185680659491879039737729799738967504894433839264015086287357137323449206702902,
   slot 2896597007355895367394518 41 2712915349906920983896362208042615985442730814551436579650935439345565209606646330795288241,
   slot 2896597007355895367394518 42 (-138818294722529594739011285987876424638017530751197348978782408562409427176052678754210099),
   slot 2896597007355895367394518 43 (-44697916782376534959797178153093065025850007121263377398239531849839852517722959996930989),
   slot 2896597007355895367394518 44 1891758799521096080517682437345216570682772314338513651419077602227243459986433919828408,
   slot 2896597007355895367394518 45 671088541969885709359981485749836135721987941477586222602202564536215068453413750231222,
   slot 2896597007355895367394518 46 (-23366224488334903429832242411184520761441967604288980494632447738339396790559320871794),
   slot 2896597007355895367394518 47 (-9223188277067709481826946855139627969898304170006587605442379492930775996708427261308)]

def block600 : List Term :=
  [slot 2896597007355895367394518 48 262239006988999820881254199417251990107383873073133342315245550813965100244145209779,
   slot 2896597007355895367394518 49 116499547354969762968890713038512306409808463531340824027811793519026977723568753830,
   slot 2896597007355895367394518 50 (-2697722689888123552514769406939792773508084980999537261424877738085791741272856125),
   slot 2896597007355895367394518 51 (-1387910938795837311300579030501633549209282085005420884346700584724666141682075271),
   slot 2896597007355895367394518 52 (-6181569001388353578862799111963891781659785455019673316289752161671922669794843),
   slot 2896597007355895367394518 53 (-2069507011281026144358896008277948311867710869443327984483344471925545681334958),
   slot 2742223393579986368017387 2 (-81748),
   slot 2742223393579986368017387 3 (-41811466),
   slot 2742223393579986368017387 4 (-15730313276),
   slot 2742223393579986368017387 5 (-4641606127442),
   slot 2742223393579986368017387 6 (-1118518288125921),
   slot 2742223393579986368017387 7 (-226316003141766307),
   slot 2742223393579986368017387 8 (-39232957927214627718),
   slot 2742223393579986368017387 9 (-5916885444481705037468),
   slot 2742223393579986368017387 10 (-785653870980206935265532),
   slot 2742223393579986368017387 11 (-92728991489128605081433311),
   slot 2742223393579986368017387 12 (-9804504645258124652786118585),
   slot 2742223393579986368017387 22 1143279730910640299278170865811075435260624296093138626459494293400703901027061313951005078538503507,
   slot 2742223393579986368017387 23 (-872133301075727112796015945814531683880888960326152890633274549035456938795558577226122185616387471),
   slot 2742223393579986368017387 24 (-406461719243679486395780284667639348326281020183964775439009032696327469981522350410494044118001750),
   slot 2742223393579986368017387 25 432089156525902630696453535999334765302187022002761077079783399865421972769684432745309097219861732,
   slot 2742223393579986368017387 26 20389280358177586209927656278955937737235390120024373021593165669719104165732461698914974797428501,
   slot 2742223393579986368017387 27 (-79238381605594649312650598321374413588871335040341856323491766957337146686479608120872882978313007),
   slot 2742223393579986368017387 28 5610254733629239438446316829893641072569040396572306687009879400834065361366803991368171881565992,
   slot 2742223393579986368017387 29 7958482648453294939998519147681981534660318125917165396280875986138722284597911755118944259180148,
   slot 2742223393579986368017387 30 (-998432102998575526207722321961242454833886899407383962842052786488425380711898140339337028982186),
   slot 2742223393579986368017387 31 (-525698218083850406278198944338147066161630866322019119168180194030974208223895685738549836126119),
   slot 2742223393579986368017387 32 82492339513938045698395848458052243957723922828009247675436026635837501849235655918373167625045,
   slot 2742223393579986368017387 33 25578690249738836901688618105625365440311391172104882565335606461096505346471237450890725396214,
   slot 2742223393579986368017387 34 (-4486058516660625326300248431351852863377872722280185534041543218064217979207630919826130603464)]

def block630 : List Term :=
  [slot 2742223393579986368017387 35 (-990226882525225118077099321447469922572190663056325520263289577015312870081952850394820209493),
   slot 2742223393579986368017387 36 181748310982809572437594847994393262744578095062266984728461756629901444912228383422222419021,
   slot 2742223393579986368017387 37 32091722533537796838656958959739181816984780023468225927133965931359264748593957560097333689,
   slot 2742223393579986368017387 38 (-5864020095422566866197829132407506261959978972643625800278059237676999395560781442891220721),
   slot 2719769752162020506051049 0 (-3),
   slot 2719769752162020506051049 1 (-11884),
   slot 2719769752162020506051049 2 (-34134999),
   slot 2719769752162020506051049 3 (-75765785728),
   slot 2719769752162020506051049 4 (-132603570184570),
   slot 2719769752162020506051049 5 (-185796870120703487),
   slot 2719769752162020506051049 6 (-212751673032434881092),
   slot 2719769752162020506051049 7 (-203255267487022862703820),
   slot 2719769752162020506051049 8 (-164894260555322146066532624),
   slot 2719769752162020506051049 9 (-115217965417567325522782066997),
   slot 2719769752162020506051049 10 (-70122712713094851687369199818279),
   slot 2719769752162020506051049 11 (-37504673410468873959424574211888280),
   slot 2719769752162020506051049 12 (-17753477369722289044549912486871847243),
   slot 2719769752162020506051049 13 (-7480385120017048552030615755444580091399),
   slot 2719769752162020506051049 14 (-2818304401899683135800622406621980910734760),
   slot 2719769752162020506051049 15 (-952913700813047692544105834800834248921554407),
   slot 2719769752162020506051049 16 (-289974510935380395189258192193979265704119364785),
   slot 2719769752162020506051049 17 (-79588725820433369528956146705814876279987862183431),
   slot 2719769752162020506051049 18 (-19733860786359600213382778222820436744158922164006852),
   slot 2719769752162020506051049 19 (-4424714476476554155750048630680750605154340285833887821),
   slot 2719769752162020506051049 20 (-897613730572068716308990915953349087144296408797985917401),
   slot 2719769752162020506051049 21 (-164749555728949352501772604362822730831464958290316140399750),
   slot 2719769752162020506051049 22 (-27344508822052745211469382918830719944602731409955272052101024),
   slot 2719769752162020506051049 23 (-4099983172962912813132125320336070113543569235348155559366279717),
   slot 2719769752162020506051049 24 (-554466758252664679084278509998382099856655080967942583311983841718),
   slot 2719769752162020506051049 25 (-67484504625026784284572805150997598700178020547248375102622095285400)]

def block660 : List Term :=
  [slot 2719769752162020506051049 26 (-7371011054236591289826687704321224095936088052267432814471066831845819),
   slot 2719769752162020506051049 27 (-719886271365216970376883486064437808374008316838779646563844690947718115),
   slot 2719769752162020506051049 28 (-62579271162762362185651854418756814322090530196208879237869387568141565284),
   slot 2719769752162020506051049 29 (-4814497299140325578976759477039954949446647629296541836311845115504803742091),
   slot 2719769752162020506051049 30 (-325486144840475970267092587475950773340756475411505061102277319648500284188479),
   slot 2719769752162020506051049 31 (-19163971238288849490047618111312813995344273866348420519764523294097547853750941),
   slot 2719769752162020506051049 32 (-971528501291644388597035072194937445373783789293825102947678839550472399573520464),
   slot 2719769752162020506051049 33 (-41783936338093686655930982085817466384408425404901906663269468854780312962160727222),
   slot 2719769752162020506051049 34 549720437596669416124038030824864565275819433932824576298784890473708525365142229060558,
   slot 2719769752162020506051049 35 371208095823884046252120786910022666131399061760345229315994123820248796240727117496438,
   slot 2719769752162020506051049 36 (-1083616358048870194640645601767295728912297969917984804957284910651894812445149468433966),
   slot 2719769752162020506051049 37 (-16119956886707006422451623313270727580246596186521680671956471662046220320069585231701437),
   slot 2719769752162020506051049 38 (-169536108476581326544037335164305419028569884696420625352394125866144836629229891997922031),
   slot 2719769752162020506051049 39 (-866102224125491159651408441844034253998271268704181582975354544909409546168312306591059472),
   slot 2719769752162020506051049 40 161339920807774489247423041186122289871606674796204926495518374076742224880977647688663443,
   slot 2719769752162020506051049 41 21270304624790447774627243855616145379716753864855896279553062722406301279863815774607405,
   slot 2719769752162020506051049 42 (-3679043574240661993242577962779204995232187924281244007284151560500373965417539638067060),
   slot 2719769752162020506051049 43 (-463011021982337179775220051432735240981554116460967396700630313958805895553965339758132),
   slot 2719769752162020506051049 44 72819808514412545537476461565591617312223325720277858786050525175484660822714390436505,
   slot 2719769752162020506051049 45 8989407339015680026834249172272757309903806235012887006479588494259836554938461980944,
   slot 2719769752162020506051049 46 (-1267355101565988170141688727550133231049904704592183280940719435980739885186830119009),
   slot 2719769752162020506051049 47 (-156502549447328686030018281738366417951839973154477001255174684502488534575018555748),
   slot 2719769752162020506051049 48 19589653883017807930651168534510775825953775428855761069173395760935577608449484667,
   slot 2719769752162020506051049 49 2455179422106846753863187272959396619773873331490945174612102682813782912781366682,
   slot 2719769752162020506051049 50 (-272213178070273808315597062233064937443379347662598608802283054823674373467851711),
   slot 2719769752162020506051049 51 (-37078118065829331817552547039879067142648561020025748700946534312501535259870890),
   slot 2719769752162020506051049 52 183158593067815282415595507935366849838926438490489251117694244773691138658799,
   slot 2719769752162020506051049 53 (-2564611116323324629208601531380201428454926911442642169971126488536076477667902),
   slot 2565396138386111506673918 2 (-69581),
   slot 2565396138386111506673918 3 (-35587579)]

def block690 : List Term :=
  [slot 2565396138386111506673918 4 (-13388475486),
   slot 2565396138386111506673918 5 (-3950502799989),
   slot 2565396138386111506673918 6 (-951956527090348),
   slot 2565396138386111506673918 7 (-192609989698045133),
   slot 2565396138386111506673918 8 (-33389019441856984560),
   slot 2565396138386111506673918 9 (-5035404524053404444624),
   slot 2565396138386111506673918 10 (-668591025382368114325811),
   slot 2565396138386111506673918 11 (-78910058290850617035387372),
   slot 2565396138386111506673918 12 (-8343138292113082052606814757),
   slot 2542942496968145644707580 0 (-2),
   slot 2542942496968145644707580 1 (-4169),
   slot 2542942496968145644707580 2 (-6065215),
   slot 2542942496968145644707580 3 (-6799254827),
   slot 2542942496968145644707580 4 (-7232340371988),
   slot 2542942496968145644707580 5 (-7712928463117898),
   slot 2542942496968145644707580 6 (-7683715877447414729),
   slot 2542942496968145644707580 7 (-6729140909265753236808),
   slot 2542942496968145644707580 8 (-5082542028518960103523529),
   slot 2542942496968145644707580 9 (-3315958994332334753385737089),
   slot 2542942496968145644707580 10 (-1882520264336901242471230327183),
   slot 2542942496968145644707580 11 (-937187930015954222961316064577361),
   slot 2542942496968145644707580 12 (-411872742363666659968070083564786215),
   slot 2542942496968145644707580 13 (-160658850419514708747774140205311370673),
   slot 2542942496968145644707580 14 (-55863308781336021319484638698454294161597),
   slot 2542942496968145644707580 15 (-17373750325493645990207456420227219965644060),
   slot 2542942496968145644707580 16 (-4845255603984704002970621232600124093851689895),
   slot 2542942496968145644707580 17 (-1213936771554684328889403340444605148299069448682),
   slot 2542942496968145644707580 18 (-273557991793447243963761404260055725115779055848165),
   slot 2542942496968145644707580 19 (-55479177805798376494593680928384760424328885338949053),
   slot 2542942496968145644707580 20 (-10125939849555879092556343340601350006628321440025473258)]

def block720 : List Term :=
  [slot 2542942496968145644707580 21 (-104856861037020625013353231398200759342855488667074810562295377501982627000748804656878753610905873164),
   slot 2542942496968145644707580 22 (-75261848880189638900671992622982527395952152600988488027326513905420920375645801337960117509827060027),
   slot 2542942496968145644707580 23 18837435208519573955138601413800963542931253510456528175136728505171161658259138374249256117679663101,
   slot 2542942496968145644707580 24 23508616418885190148280301795909130505883988084658525807146531405529039378282236161797544840596265402,
   slot 2542942496968145644707580 25 (-17220467939005665356003424789463133641290909363281895805865091259082440634235139489154415698639092),
   slot 2542942496968145644707580 26 (-3199656959050614567185851621803212278110018257986467474026189830654449255511411526842466937412471494),
   slot 2542942496968145644707580 27 (-248152473601610476068085412191552037193346973197319743393156789886973760844016441308749330658943594),
   slot 2542942496968145644707580 28 264287895019764618041065552732642845151859106764025426511992723866896648065314717354214800524608714,
   slot 2542942496968145644707580 29 29809065590885273021713115345287942073905942587358263404866317773868390705525371957560611293444565,
   slot 2542942496968145644707580 30 (-15475478233071197482297193968343817648159504265572613127829434029360890475575951755034468305812806),
   slot 2542942496968145644707580 31 (-1991031268321729192901132391688529983023356147388788669879465104130355274405004098102294186590758),
   slot 2542942496968145644707580 32 704957189845100678065664615504164867171881732693027670237126731854736973021080172766847321605903,
   slot 2542942496968145644707580 33 93349847209429036493653530237024221979668070473338003449347736611641168340485620347670179391047,
   slot 2542942496968145644707580 34 (-26438234216053933569251333588715725834606662762622220581458485572795552661031712410048349020055),
   slot 2542942496968145644707580 35 (-3382102905191073287530104530546747842486366241954713780682102694253732817925271658011379918164),
   slot 2542942496968145644707580 36 843128587931793206025740372033925823431348262752583272616348523479457409317563716961152068543,
   slot 2542942496968145644707580 37 99794789057958710477510095633801572533906448676656233408811139989388048017104655779101343701,
   slot 2542942496968145644707580 38 (-23277859420603232171597956142146740693985724392974612114409459651593909728305807748978601827),
   slot 2542942496968145644707580 39 (-2475382704513936016516044946735196080288435669348630437806518438202979688244961602321592670),
   slot 2542942496968145644707580 40 562642201607549270844698142533916702397316447256017827807004246214695647078933875009749813,
   slot 2542942496968145644707580 41 52681012193180773854761128304069164964724444507620364383661754679274700140073014693887801,
   slot 2542942496968145644707580 42 (-12007937483810051929766403168958064737929116289952955719284617318235259916448976226274607),
   slot 2542942496968145644707580 43 (-975567192248349076348902275921004822733945024131023973736000402536729447459023039851102),
   slot 2542942496968145644707580 44 227977081434537925116087724945365651502710748280199674584616825760684701394132556700920,
   slot 2542942496968145644707580 45 15882719555201191864328568297504956423781905771930421386828140735259566425812623393502,
   slot 2542942496968145644707580 46 (-3876592779354707584749852436165014938958814073830972555689317050336029759310628888863),
   slot 2542942496968145644707580 47 (-229093401172037008613070007783032900468298152720670725473102016149816713822949416992),
   slot 2542942496968145644707580 48 59407542317897363771231950169809705498849277936353301091811998787808565027031244356,
   slot 2542942496968145644707580 49 2943886980813549600448631497247654418460268845336250443555650586497382429355871768,
   slot 2542942496968145644707580 50 (-826061770727462110088046417886583376192230417553098179585074795654583754731611594)]

def block750 : List Term :=
  [slot 2542942496968145644707580 51 (-35668381716592418647122997508104600534911560490992967607717425034759016669954201),
   slot 2542942496968145644707580 52 7777279621358260074338028845397721958953236229345417666795705969434696675525045,
   slot 2542942496968145644707580 53 (-2131114712159066773844030699933335969351618092668921302433303031726737369786823),
   slot 2388568883192236645330449 2 (-59348),
   slot 2388568883192236645330449 3 (-30353085),
   slot 2388568883192236645330449 4 (-11418907595),
   slot 2388568883192236645330449 5 (-3369258941418),
   slot 2388568883192236645330449 6 (-811871410527935),
   slot 2388568883192236645330449 7 (-164261793194914532),
   slot 2388568883192236645330449 8 (-28474001683016748328),
   slot 2388568883192236645330449 9 (-4294036510788702625137),
   slot 2388568883192236645330449 10 (-570135171644410213618725),
   slot 2388568883192236645330449 11 (-67287584088288924475115168),
   slot 2388568883192236645330449 12 (-7114044966827879692714900117),
   slot 2366115241774270783364111 0 (-2),
   slot 2366115241774270783364111 1 (-3261),
   slot 2366115241774270783364111 2 (-4101103),
   slot 2366115241774270783364111 3 (-3264272452),
   slot 2366115241774270783364111 4 (-1798978924354),
   slot 2366115241774270783364111 5 (-728850642056050),
   slot 2366115241774270783364111 6 (-4129952409054406719806929107848452496225740847338731063635355438334868821643740465933333348117109176651459760081),
   slot 2366115241774270783364111 7 (-3105463746077854900363048914185148087587162294416780298454713839522536803346664770675317210303389847123678333782),
   slot 2366115241774270783364111 8 3281210882554814255883853414219862733788162643101252530389002682097370688596712341046116343302821910417690036353,
   slot 2366115241774270783364111 9 2248459240361294044352474162930284691578199683064075265419887323318958450595495705696921355061976614834197238108,
   slot 2366115241774270783364111 10 (-1075120080364570492749442656971375200899843635541291270432575747812595296595915242471501242994978077980619577947),
   slot 2366115241774270783364111 11 (-632077215892041520054860172626656222065201631978171848802077071842563768066564522552383471864530700609732611882),
   slot 2366115241774270783364111 12 230194095920402629335717639254393450295056198891490734843732594091724625230918827071499585897013450944750050318,
   slot 2366115241774270783364111 13 102293793802145835736380808117534229025130559284314836955529143301498852584267726875708740128297406103416537182,
   slot 2366115241774270783364111 14 (-37034925663679139934494832927801187935458742684940482980034530266707765984318609403798177669129528705416059909),
   slot 2366115241774270783364111 15 (-11436043198319214040255372050744372147845373915902613729585723939563855755615054615262749150130434133850539375)]

def block780 : List Term :=
  [slot 2366115241774270783364111 16 4531600996103360078898939396148138414132851360015862617742706483444572504931614328361187519663546415147756971,
   slot 2366115241774270783364111 17 963363998866602712496654890417932338635131968988067950816003701484221537012036647583290101104589895132062217,
   slot 2366115241774270783364111 18 (-425900152934295371218293253073898649483919729515173769161795470162689098912120918501982216425828254858381496),
   slot 2366115241774270783364111 19 (-63446821734168980548950259986215664518752680209362873975467842569467758331170476279480934491204905937641880),
   slot 2366115241774270783364111 20 31606860149246241639723546109463942195520588259169250646911914698108697249780433123066311494291290665158660,
   slot 2366115241774270783364111 21 3333481890624994510438495289633799602241655650585124031354636325781910870029801642553564082263995051944312,
   slot 2366115241774270783364111 22 (-1909326815388711189647785508453350334056734522959313379369443128085484466893431877628422656416676609787301),
   slot 2366115241774270783364111 23 (-141982009961343663263456149119549357480740179232573153412662862291735122528444921947270991560299860135777),
   slot 2366115241774270783364111 24 96270779758947047498487204525279445453065703928867611714110258244643558699733392245752376041192490806517,
   slot 2366115241774270783364111 25 4948918167731522247738980407092449823215184818436229119263463695645523526109014621438770510084009897760,
   slot 2366115241774270783364111 26 (-4130253584668718604322971426702743494147358782041122787870106358961282453956891121592219258361261844234),
   slot 2366115241774270783364111 27 (-140546356386160617835185650898067287911926118573270567491338888154244381469407729057537348803209915912),
   slot 2366115241774270783364111 28 153047539114610902012693904961070779920591123530638264562029346002955326518393532979563183520054931329,
   slot 2366115241774270783364111 29 3150575919665887151374563565557957979819739592926330946346862173568973067968535041804462753338115800,
   slot 2366115241774270783364111 30 (-4957071515641227718874216567849631296270555197765588604565283976832198293858167213184413929189378879),
   slot 2366115241774270783364111 31 (-49706129569053389374367509221974884543505572849731246795389525047778780905861703168257055048453088),
   slot 2366115241774270783364111 32 141698104187306429182829753517748805337610996236074036646889789240903616082432370190238770652933316,
   slot 2366115241774270783364111 33 236180486106273321978514932572920322330466839231171231570920592669065905747485527266937234100261,
   slot 2366115241774270783364111 34 (-3603175497254268349557517140110692372860925913654357807554194331604601918073017421856716803229491),
   slot 2366115241774270783364111 35 17930598198807852757555283410387303446939004740659635767325268328085461842498618523394025020160,
   slot 2366115241774270783364111 36 82050619881791592351280755524825612411801719455604547725088465607293763299440418833895764463880,
   slot 2366115241774270783364111 37 (-841923649005243581557660762557493941371352182483799754411685040555978422046996343365872739525),
   slot 2366115241774270783364111 38 (-1682851846991300345696253884607208790224830027310223971289227774581161848336429152543435838788),
   slot 2366115241774270783364111 39 24343463578357379496913746866429741551535132384325171541698631721560177615271027030570213625,
   slot 2343661600356304921397773 1 1301,
   slot 2343661600356304921397773 2 5148811,
   slot 2343661600356304921397773 3 13231477269,
   slot 2343661600356304921397773 4 24830701395534,
   slot 2343661600356304921397773 5 36271067748952930,
   slot 2343661600356304921397773 6 42925555416182310657]

def block810 : List Term :=
  [slot 2343661600356304921397773 7 42299527368282967239573,
   slot 2343661600356304921397773 8 35399579350179019939889774,
   slot 2343661600356304921397773 9 25535485262575615059822815413,
   slot 2343661600356304921397773 10 16059952526034722291418354416642,
   slot 2343661600356304921397773 11 8886099415748499616933899778293252,
   slot 2343661600356304921397773 12 4356785138065228199808764999311837290,
   slot 2343661600356304921397773 13 1903789440837153937038192723908456090783,
   slot 2343661600356304921397773 14 744890763178549381626434897876854845648344,
   slot 2343661600356304921397773 15 261946416960630559503425753038411804635242961,
   slot 2343661600356304921397773 16 83036701822184798148200992505462529459659946700,
   slot 2343661600356304921397773 17 23783173766334149491157893175261633300143273618099,
   slot 2343661600356304921397773 18 6165414875231565591326394323369409037801064451802281,
   slot 2343661600356304921397773 19 1448332540312187638840604129942815757916192712878363403,
   slot 2343661600356304921397773 20 308527718996853469094026936677018214410045376922896094865,
   slot 2343661600356304921397773 21 59613022671412336461980156813713902274222603557410633211769,
   slot 2343661600356304921397773 22 10444987269534453337959351976062812377647522703990303408121166,
   slot 2343661600356304921397773 23 1658394946642815464021536608219531089634585715662773909817479494,
   slot 2343661600356304921397773 24 238319990768434671432475622009105386392878830666471781621495079125,
   slot 2343661600356304921397773 25 30943869216381276618830570627311172450986735365790572647971327426366,
   slot 2343661600356304921397773 26 3621812021821837679468781884705692349674215118308240573325342751150109,
   slot 2343661600356304921397773 27 380997909296473501981473320911166662013320886361871827453074387915197454,
   slot 2343661600356304921397773 28 35887164124945148457640807060338897316427486879436800833910820179294048202,
   slot 2343661600356304921397773 29 3012673922791308740072231389525964659023395586250420782857575925168816906846,
   slot 2343661600356304921397773 30 224104923971023531637594038739114736681630629521241251736892514489108430967836,
   slot 2343661600356304921397773 31 14666114405103151361323701581175824951589158021615991360455822276218162396032526,
   slot 2343661600356304921397773 32 836815370618638538351854301442346795709544329523033876075912652076575522837350782,
   slot 2343661600356304921397773 33 41155053270757754079257461893924178505505015425229738631455267114027481410258367877,
   slot 2343661600356304921397773 34 1718910211109369776783218567973524050667428871482784965544521729323411280827735652990,
   slot 2343661600356304921397773 35 59777449062759832035611627574770446601893955869900572856679852104787990376735454585515,
   slot 2343661600356304921397773 36 1684185277251064137262889262876812720416097719591826526743945478078032671074255698669162]

def block840 : List Term :=
  [slot 2343661600356304921397773 37 36932171787168382785611532269935917890324387513789974997116879219980112878594093656648257,
   slot 2343661600356304921397773 38 591346358488531336001044835797565658990910920178821306992843789527049469202344031847163995,
   slot 2343661600356304921397773 39 6148382372040072730118905489579418816629718444839772511868093398967769058676938176198545517,
   slot 2343661600356304921397773 40 31121084511559139889712937612256787941655607469159218222801288665227878803919797990648403122,
   slot 2343661600356304921397773 41 (-665390994621258398640784649244365078569178837917945613446390099619888376913647673652558737),
   slot 2343661600356304921397773 42 (-525045500208936459123650783475027232768387657235201640651668323898931673022620515696426485),
   slot 2343661600356304921397773 43 12554575806489076331514041029797825582444359162156461201758558036936491236209382108484213,
   slot 2343661600356304921397773 44 8089108996262632480801950394240501395739261329614362140674183695711180880631092400671701,
   slot 2343661600356304921397773 45 (-209529095305562439702221184203761000915218276604061241162480439563102379836168411437548),
   slot 2343661600356304921397773 46 (-114238459695672268110711404426220900975216475936787298388561719783206025024814750159400),
   slot 2343661600356304921397773 47 3137086943776941917251013215727059766906140202082571167875784320922387256763044055241,
   slot 2343661600356304921397773 48 1484075423396134323136436335844256182493529718711917810164167099773196667144369669580,
   slot 2343661600356304921397773 49 (-42549407067827584231346993082926648687719660677225720933733234351694203446278413827),
   slot 2343661600356304921397773 50 (-17794223023782193820997181084325354844887723376552958805341608604003217117535766472),
   slot 2343661600356304921397773 51 524453859662431928881780874356062480060103335331227213796503930080975177036360202,
   slot 2343661600356304921397773 52 194706271550052532266573533327488105889484510528166051102480164699685333997032059,
   slot 2211741627998361783986980 5 (-348745771539),
   slot 2211741627998361783986980 6 (-96363172039865),
   slot 2211741627998361783986980 7 (-22347405070296372),
   slot 2211741627998361783986980 8 (-4438287681577224789),
   slot 2211741627998361783986980 9 (-766497157448494564597),
   slot 2189287986580395922020642 0 (-3),
   slot 2189287986580395922020642 1 (-6206),
   slot 2189287986580395922020642 2 (-5966193),
   slot 2189287986580395922020642 3 (-3765631087),
   slot 2189287986580395922020642 4 (-1681779545269),
   slot 2189287986580395922020642 5 (-559159724330122),
   slot 2189287986580395922020642 6 (-144375516706896510),
   slot 2189287986580395922020642 7 (-1502675320261889811523299009002126076886155033165636908218279975770264046203128931595527793783161392568561922670),
   slot 2189287986580395922020642 8 988677437080736683160172273200858459202018139972850191443334171737543268742046456106860617868908895234343399804]

def block870 : List Term :=
  [slot 2189287986580395922020642 9 928559591492869655756840102913128982252865264002966655962153567263815174542556112857318864607467573174948918206,
   slot 2189287986580395922020642 10 (-572668329346562720145422559796651769940208973135920064766371355797879584751376154688078860725058473450340933172),
   slot 2189287986580395922020642 11 (-257997458162414290737839606894067119992907308954832339013402589569963483564246146608392872781323029611462104002),
   slot 2189287986580395922020642 12 138131005147707081895403175432532413799284256859698711176167525340949239029451034509772554077131330250830463916,
   slot 2189287986580395922020642 13 50321424753630089335434286010534032068828679317146195049733442722471918252673360725806159971163654367766577610,
   slot 2189287986580395922020642 14 (-20739965925410851695945545021726285213769909158374523629350461593929681557274191101216684273878055836125329983),
   slot 2189287986580395922020642 15 (-7535045708615198421592241277010102317883999057127008312668917333453432452495322377649354930274942753072344797),
   slot 2189287986580395922020642 16 2289412669872502468625806575487008771194989924636443313364778513525921314596177759402235328405368472645268437,
   slot 2189287986580395922020642 17 860432530167504668458873124536624687926903385148879743923185710373175857509008893738927326606458330910200457,
   slot 2189287986580395922020642 18 (-197183770794180146015182946669508993734350102592544288555864585219116329018636564304301416492860778222897950),
   slot 2189287986580395922020642 19 (-76147080783872541192538286420018309750293521828981033066026853496216486193896587274368436314964477425816314),
   slot 2189287986580395922020642 20 13573727472961420517722511557688591712694197855932388037503800977528592275046315971215068170546251325472464,
   slot 2189287986580395922020642 21 5387517140111779807015137657766814372472123989599839787843157029485804631240838919748787645802801830252609,
   slot 2189287986580395922020642 22 (-763141029113700717408547249550602791628909161033983328699652516879477468387774943751950021782972270519475),
   slot 2189287986580395922020642 23 (-313213792328085700758134464669694069628156804746369200458859052050588960680360383917865456974421895853517),
   slot 2189287986580395922020642 24 35771482089027902376238871864705121130945217086778472491363619254686241916841543608436732623580547360548,
   slot 2189287986580395922020642 25 15272068916902786847620951493387593480676235317237732846162468157506041920003491136064836977208922053257,
   slot 2189287986580395922020642 26 (-1419691064495824441874979475044359228060248517589431397959264746500964296583424557499098834871405263169),
   slot 2189287986580395922020642 27 (-634510711891681759784449910583545204954714450235938792689795989011141573648246799370301412711166936413),
   slot 2189287986580395922020642 28 48208357180977166373168911724564815938459207168389594278713444423488755302600069647827913561215727083,
   slot 2189287986580395922020642 29 22757841668704410148469459630235880104976791397223137235722922669581428804355393463571922110664890379,
   slot 2189287986580395922020642 30 (-1411507379724437628904236459636086783046727865070215554017846739227944395624006186793018958679742327),
   slot 2189287986580395922020642 31 (-712429335608237074779122730203673830590272159159389761134889782964715581607892559206971498943199746),
   slot 2189287986580395922020642 32 35858364858527949625939036639530571660406192259833710622382195681653560109864152416955858601889594,
   slot 2189287986580395922020642 33 19647603286847047199624507609049444973675100020158278710250682881703058413128310630323899873742477,
   slot 2189287986580395922020642 34 (-794181427481255796078237396371346317344480989050301881170174028479907875036066404052415390221657),
   slot 2189287986580395922020642 35 (-481175942845216502079924369354368653842513771690277656441842371032968960373858015868244661320226),
   slot 2189287986580395922020642 36 15377646883263397046017420239901294758922828004175144466188858657368703217125955498648010710326,
   slot 2189287986580395922020642 37 10538007238154306471505248879810879057389539682597820782543800000605455481960087324640097052401,
   slot 2189287986580395922020642 38 (-260316359964248304434356663057745687889267270367774163647330136285553118491937281586681452287)]

def block900 : List Term :=
  [slot 2189287986580395922020642 39 (-207664665494014164362351248699845474633596738020185743379063072594674766917752027958020750575),
   slot 2166834345162430060054304 1 161,
   slot 2166834345162430060054304 2 635249,
   slot 2166834345162430060054304 3 1632687989,
   slot 2166834345162430060054304 4 3064396213229,
   slot 2166834345162430060054304 5 4476934298688842,
   slot 2166834345162430060054304 6 5299128210864894171,
   slot 2166834345162430060054304 7 5222712731253493041019,
   slot 2166834345162430060054304 8 4371547517507819510680023,
   slot 2166834345162430060054304 9 3154005609431371310749205501,
   slot 2166834345162430060054304 10 1984033828491137380699711612986,
   slot 2166834345162430060054304 11 1098014813856563025065414640739256,
   slot 2166834345162430060054304 12 538470269182810402921995873955795617,
   slot 2166834345162430060054304 13 235353180533724973709214966755092435451,
   slot 2166834345162430060054304 14 92110069670142762451462451711055004419489,
   slot 2166834345162430060054304 15 32400300395410421838783725454729666763734610,
   slot 2166834345162430060054304 16 10273973596425544937830615562262804894487555856,
   slot 2166834345162430060054304 17 2943614149882143155057011049815685746877898949106,
   slot 2166834345162430060054304 18 763358343704901854448709028113303102930739051095575,
   slot 2166834345162430060054304 19 179392199622440990476855189410365855802051407380760854,
   slot 2166834345162430060054304 20 38230907306816598166822672425582128762912222069151111077,
   slot 2166834345162430060054304 21 7390352227872097201213840169775948627276776539993316592746,
   slot 2166834345162430060054304 22 1295557850526732208275431959767642567197333938008648994831484,
   slot 2166834345162430060054304 23 205819548210861554496873319810941344498500532198869278068617027,
   slot 2166834345162430060054304 24 29596346887772109587794102884006413216974796251954454422473700788,
   slot 2166834345162430060054304 25 3845615867517376697454067551977000849637470787828344863437636402026,
   slot 2166834345162430060054304 26 450476766737179401389633530653751670925784126614467687835716115029822,
   slot 2166834345162430060054304 27 47432355801874953586823329113283403425870402823978830414575808803254439,
   slot 2166834345162430060054304 28 4472587102693054324953990661775356042825042163365944779455887405585629874,
   slot 2166834345162430060054304 29 375938390866851593488542096483715630608742833648540574441592938393962661439]

def block930 : List Term :=
  [slot 2166834345162430060054304 30 28006514378675504029026708452935133954948384292002949438427290044717032944264,
   slot 2166834345162430060054304 31 1836087042990301374184517424887257689068178365178572189060102701753145556195747,
   slot 2166834345162430060054304 32 104989977012070387381534008933988676844762432849920294138596621295481604655408959,
   slot 2166834345162430060054304 33 5177422723635734838730249111529242877818580817908169116727977907887946535708430312,
   slot 2166834345162430060054304 34 216993346349715164454739691811500456355740927855532962750934047025325393366402288379,
   slot 2166834345162430060054304 35 7581001735529288127642672614330245326109954649538494885674144771346282999337865689512,
   slot 2166834345162430060054304 36 214960581291225044351903629742293703817615930937518254500240945529856704570107196283151,
   slot 2166834345162430060054304 37 4758957286135853533662224412744864217948306784288338778253205887050788653101634090451876,
   slot 2166834345162430060054304 38 77403919049451760405049475155021933463092367881881930883152648463575663757258847636935923,
   slot 2166834345162430060054304 39 829872440292955473230021318485437840467938321515241491580639623838867127715998378018175105,
   slot 2166834345162430060054304 40 4582518540503927436010267910970527484230666486848392613185321497130070764267825172274682015,
   slot 2166834345162430060054304 41 3691361318199590072964485735535735621970823014513302715253599709042274487955456504199933415,
   slot 2166834345162430060054304 42 (-61255070148246493630865667726661160960182357571393111998283933560235128154820699511174649),
   slot 2166834345162430060054304 43 (-59902449891783137737614664645556388539445678080899123016328663574936077368330021012693600),
   slot 2166834345162430060054304 44 707759238021251849502653405292120967253810450147021277540775194100849454722673266351118,
   slot 2166834345162430060054304 45 887888468539210191228659748307451805897906893637425720708093570906165592711644478920701,
   slot 2166834345162430060054304 46 (-6847437196020913275481115590281239403028965917438961093221944364697803966708721408673),
   slot 2166834345162430060054304 47 (-12070104377618458301489444668820493773251669192830237101094557300199172031479968684268),
   slot 2166834345162430060054304 48 50621586366418698969109273873702858477816389685855522876568265723221246832512677781,
   slot 2166834345162430060054304 49 151046874787093918652336960643796465777172320430079978841404624511256415229463515940,
   slot 2166834345162430060054304 50 (-191983563785111663772771323328213295043067166336627129396535773535611711027234041),
   slot 2166834345162430060054304 51 (-1767115521251015510969605368160573553114944635173705211534245532138689021430211496),
   slot 2166834345162430060054304 52 (-24898403398608658701723796246887508779366993575262630855555702292802219390187846),
   slot 2166834345162430060054304 53 5266481929195778430785349608712132294404349587004930360670826069629112846441045,
   slot 2012460731386521060677173 2 (-111212),
   slot 2012460731386521060677173 3 (-56881582),
   slot 2012460731386521060677173 4 (-21400311297),
   slot 2012460731386521060677173 5 (-6314772450180),
   slot 2012460731386521060677173 6 (-1521736600007667),
   slot 2012460731386521060677173 7 (-307906550862973733)]

def block960 : List Term :=
  [slot 2012460731386521060677173 8 (-53377999595138411681),
   slot 2012460731386521060677173 9 (-8050304545329649417223),
   slot 2012460731386521060677173 10 (-1068953130850417526238325),
   slot 2012460731386521060677173 11 (-126168686477492937835294213),
   slot 2012460731386521060677173 12 (-13340458029933173807952324970),
   slot 2012460731386521060677173 13 (-1271767085987341770615942439228),
   slot 2012460731386521060677173 20 (-216141424567809916378811125828371528669445393034353565671468846637522420848196327531494118292231427491),
   slot 2012460731386521060677173 21 162524719788390337869512536526413035472723772314219121232486013642490988796419239448160364162856665988,
   slot 2012460731386521060677173 22 56943033028532034575059052063937557832809988636881422597851021066124055982389147799215337584484644309,
   slot 2012460731386521060677173 23 (-65277812530484805237259401802133266232623478166056284400504859399815493025174690068103118146598296719),
   slot 2012460731386521060677173 24 (-2250306205112652836117541378781024348330821583226091034970135278666934749525498633516514190212507892),
   slot 2012460731386521060677173 25 10905102501927867996767815372775311947571502385830255904857044518186126259942740328861489524972391722,
   slot 2012460731386521060677173 26 (-673606775677711822617578241771876189709613187460429945799579725879182837242717567589533288471839616),
   slot 2012460731386521060677173 27 (-1062128056234429273978944152426636215308822927998536026865060117717072909821555544099318135077825261),
   slot 2012460731386521060677173 28 111065837045236075706177208321545854528494573492623750482495359054633859036951213858095826002957072,
   slot 2012460731386521060677173 29 70970617540173181782305121398454732346476659350827178336901611463509683663025644404938440363641727,
   slot 2012460731386521060677173 30 (-8864993103660796596726862188190490603983287904194746462473716550257209134482489629258081808755777),
   slot 2012460731386521060677173 31 (-3598202801138807676408392240882544106236094392465531701867013906944866886926535947818102418253243),
   slot 2012460731386521060677173 32 474955710843265132468348197936789955501148635386414893072241262442114865884012035542405348742161,
   slot 2012460731386521060677173 33 147639537090326296104935117647673572929824740198108158477236045752174567210721582581242142215206,
   slot 2012460731386521060677173 34 (-19198381589934849844927635529177831902256571584533583885866703145751836713629481144078716433060),
   slot 2012460731386521060677173 35 (-5096160482287990046704822972196678871403293636254258341216438471757594737573624670394605014412),
   slot 2012460731386521060677173 36 622806482709780630015421589800844195319436319306698580598497667500923454638895719965038749592,
   slot 2012460731386521060677173 37 151264387653715951797639016155413160476070021938309262984878523299468661404146334518882214448,
   slot 2012460731386521060677173 38 (-16824468453794285672034769373063759649554165687534972474445064948617197441925990251770293028),
   slot 2012460731386521060677173 39 (-3912036631669421231015913135121217605011934650789597753836911196384476103311910215490910049),
   slot 1990007089968555198710835 0 (-1),
   slot 1990007089968555198710835 1 (-2698),
   slot 1990007089968555198710835 2 (-3483778),
   slot 1990007089968555198710835 3 (-2872611050)]

def block990 : List Term :=
  [slot 1990007089968555198710835 4 (-1498375687368),
   slot 1990007089968555198710835 5 (-342474063948740),
   slot 1990007089968555198710835 6 267087491614283685,
   slot 1990007089968555198710835 7 455542435525620443763,
   slot 1990007089968555198710835 8 425109956569902529395109,
   slot 1990007089968555198710835 9 314719890113710660897961795,
   slot 1990007089968555198710835 10 199144357539891928617790756878,
   slot 1990007089968555198710835 11 110339532818583758219367545802412,
   slot 1990007089968555198710835 12 54116188357632894264596716659518261,
   slot 1990007089968555198710835 13 23649855255696930489162945372510393823,
   slot 1990007089968555198710835 14 9254109580770358962617929616289414427825,
   slot 1990007089968555198710835 15 3254512969088298710609228145696443218133092,
   slot 1990007089968555198710835 16 1031756180973537478341608241167488229124598131,
   slot 1990007089968555198710835 17 295537735543464242927346198965801357005116393263,
   slot 1990007089968555198710835 18 76620452247017978439240158757930524504446397818290,
   slot 1990007089968555198710835 19 18000871488042976616730151871943666859635914892796632,
   slot 1990007089968555198710835 20 3835008621279580135219036801922560937356290913433671656,
   slot 1990007089968555198710835 21 741079668160496526726366187850053936631460323002537786141,
   slot 1990007089968555198710835 22 129863975511145010526045852701064690215529867959782989660718,
   slot 1990007089968555198710835 23 20622062358621024936649203278987980748231739431301130245209828,
   slot 1990007089968555198710835 24 2963980878107662393244975629601091648477882793489653886642420135,
   slot 1990007089968555198710835 25 384918842655918172437881868943344582837061283413904683225923494896,
   slot 1990007089968555198710835 26 45062023684450980496146133287742813735057948742366277834432772849921,
   slot 1990007089968555198710835 27 4741442386117737846159353612505749287663988431741905940451767339112671,
   slot 1990007089968555198710835 28 446730864464259763781576930710175003648070246255837948363871996719381142,
   slot 1990007089968555198710835 29 37514370416650620521568189117826260430381679420721128102571211491670922609,
   slot 1990007089968555198710835 30 2791649026333439532813604209942257940672221324303110116121968367155073011412,
   slot 1990007089968555198710835 31 182776800487594014469804610381248187688272934947630361370472959062761584166413,
   slot 1990007089968555198710835 32 10434600067704133228843615789060301480296797131122781105841787651276285258649712,
   slot 1990007089968555198710835 33 513534175484967243939669227660794500727570273617018702366551740265416413092259232]

def block1020 : List Term :=
  [slot 1990007089968555198710835 34 21467666349573097618127308718866458217087981022982932287677355093697782737548419180,
   slot 1990007089968555198710835 35 747450580591132385245469323092010953177932174966231922126045415566101425765398748046,
   slot 1990007089968555198710835 36 17733764209705819732907170989781687307993281802814230701577827914612353808295947431129,
   slot 1990007089968555198710835 37 461156770840670150172778737478685427706392942910542697585018712065718617498664607749898,
   slot 1990007089968555198710835 38 7455953896902558668863134001947053190025916052717103924277821748572611529815078010896974,
   slot 1990007089968555198710835 39 78152476278663110098467653642112330023535230600009103504920270395733421798350619103889616,
   slot 1990007089968555198710835 40 405267976267965113952409144524333700448954226643970834834539232594769912788619907955805845,
   slot 1990007089968555198710835 41 87352820535492407796094908688112705338611479727109141812190255816193863449575789701947866,
   slot 1990007089968555198710835 42 (-8105579923480105461039785329937640387663538239170502210554789212634234225264345673519232),
   slot 1990007089968555198710835 43 (-1764817179725952492080227850194447155912551346670600106814009323406731315224914614240639),
   slot 1990007089968555198710835 44 142192733064053580005557094163988967159494430641454085583309873521662161378366012050368,
   slot 1990007089968555198710835 45 31839798397712855881694003225828909154366028975079626898354189500431014375325425710492,
   slot 1990007089968555198710835 46 (-2207315984037072579323122199586453691670861452495149637878306118128637461765788558052),
   slot 1990007089968555198710835 47 (-516275092043502855768182927772317622943875688595502343657698796256271765383186850654),
   slot 1990007089968555198710835 48 30530048463971033638090093782185557289352781001141079316867921535183116159436460123,
   slot 1990007089968555198710835 49 7567365867829871488769833708793792555005271799610985432544493689168019643281461111,
   slot 1990007089968555198710835 50 (-379707857388810762467046808834340570649469282601460521368777376549167463544602840),
   slot 1990007089968555198710835 51 (-103832554874997901930947196415510360211240931761952417372693506981963431415574353),
   slot 1990007089968555198710835 52 (-206132850890579083224372604772525373419600852963073794428167702793600295938509),
   slot 1990007089968555198710835 53 (-2972506616308284174191343411584957849910883098267609648277714031261434126339172),
   slot 1835633476192646199333704 2 (-99126),
   slot 1835633476192646199333704 3 (-50699236),
   slot 1835633476192646199333704 4 (-19074079830),
   slot 1835633476192646199333704 5 (-5628267282302),
   slot 1835633476192646199333704 6 (-1356281166858950),
   slot 1835633476192646199333704 7 (-274424024155438234),
   slot 1835633476192646199333704 8 (-47572738041192054083),
   slot 1835633476192646199333704 9 (-7174646335579659066676),
   slot 1835633476192646199333704 10 (-952662003366572712137136),
   slot 1835633476192646199333704 11 (-112440660863086292031847243)]

def block1050 : List Term :=
  [slot 1835633476192646199333704 12 (-11888684055767235909888273937),
   slot 1835633476192646199333704 13 (-1133343203682148614183189164667),
   slot 1835633476192646199333704 33 (-1051196447243278290259994198858052977677463516535464014362488884797773367194299170242751),
   slot 1835633476192646199333704 34 813681474176047679193305299243271575135803866139379558780679737957286127905907796269811,
   slot 1835633476192646199333704 35 467496945418668290553998086728696783291643387862206050436474849446529134983034097114593,
   slot 1835633476192646199333704 36 (-489827277693193919216244205815859564909409367934107857862615550757289328229730025870469),
   slot 1813179834774680337367366 0 (-1),
   slot 1813179834774680337367366 1 1378,
   slot 1813179834774680337367366 2 10719145,
   slot 1813179834774680337367366 3 30185295620,
   slot 1813179834774680337367366 4 55173725939105,
   slot 1813179834774680337367366 5 75413017521960855,
   slot 1813179834774680337367366 6 82222806964649492879,
   slot 1813179834774680337367366 7 74116593584983165201686,
   slot 1813179834774680337367366 8 56495872332823211996675069,
   slot 1813179834774680337367366 9 36990342586304745641300482005,
   slot 1813179834774680337367366 10 21045008808504789707320580427465,
   slot 1813179834774680337367366 11 10496740955888098947850328573028762,
   slot 1813179834774680337367366 12 4621988371105444854149694496305074098,
   slot 1813179834774680337367366 13 1806611140210992534942309479039126936959,
   slot 1813179834774680337367366 14 629581143845640780148415720919487783324092,
   slot 1813179834774680337367366 15 196275070801185450913985771794870669228026262,
   slot 1813179834774680337367366 16 54881686137564025811380410038544407326245408401,
   slot 1813179834774680337367366 17 13789599751469736816104790531679397881983260800683,
   slot 1813179834774680337367366 18 3117244987742929043228415348562814280081161406384336,
   slot 1813179834774680337367366 19 634391213850555633668531202439408157673548887858250360,
   slot 1813179834774680337367366 20 116233248308205704802045633288320292857160926532402614909,
   slot 1813179834774680337367366 21 19162835927779042487725040269288764916487645727529231887393,
   slot 1813179834774680337367366 22 2839595293410046849441910821258046214489950070879279667790762,
   slot 1813179834774680337367366 23 1772437174471243110568331433010181279110253037431327544522570156812140986237230201682182643627634891]

def block1080 : List Term :=
  [slot 1813179834774680337367366 24 1295739834010364492603925084366253194956077218703532914459345458153633782052528747545473361852397040,
   slot 1813179834774680337367366 25 (-260808579197217184064134786994031597515256958580764730155364497521578181095739423473602495085467506),
   slot 1813179834774680337367366 26 (-377365860453748735743835619825242932184357759786277857879016854569260112542724389605297464277357521),
   slot 1813179834774680337367366 27 (-11515369516024820702512986084733030164301384717222453392880896270462404426523064326480128370094588),
   slot 1813179834774680337367366 28 48062853490368491462314655980235993705367709642744532646608218453365211082990098806233047654193752,
   slot 1813179834774680337367366 29 5221819260845359472507638064868623513150566057456095812886888578855769351065745588714044361440347,
   slot 1813179834774680337367366 30 (-3701262715925079976418098757936293044339180578078811200289640516438942170415048743757789610603319),
   slot 1813179834774680337367366 31 (-552307986489405079981903683709109611719307821620646548569944133804732598317092293174517073432742),
   slot 1813179834774680337367366 32 200682165733348152961126774806491229196731816262448464024149433183382462961896109898619592159006,
   slot 1813179834774680337367366 33 34747441557373016720488099123586318121653976892493960469027741478202836051971440725254053420457,
   slot 1813179834774680337367366 34 (-8421399061442741297931787000602921177281023907008758985231107147852447982196097636850774879609),
   slot 1813179834774680337367366 35 (-1561632114419840241550630369750049109903192961635295641533878568157607882005773184410234415379),
   slot 1813179834774680337367366 36 291036327575507860496336051209287700120904113988213320330387166125288102163119564467694237232,
   slot 1813179834774680337367366 37 54602505620088802124049703283609894370213509736503984028350029885330328768658163782997789137,
   slot 1813179834774680337367366 38 (-8604683496089481368610080232187310886827971712727745496588457659589252063441749501160595218),
   slot 1813179834774680337367366 39 (-1561047267334646750639727379668069166805263456383514535996674649834494341593367879179746992),
   slot 1813179834774680337367366 40 222265103684605677211327020936232676402707415477921750918784669869591829920157665898456541,
   slot 1813179834774680337367366 41 37656988576421731593105058984327821384921829335775812692003743242720998056483100758735052,
   slot 1813179834774680337367366 42 (-5072465299488969432858405882194377221717346689761193767760106991027460737707383565736729),
   slot 1813179834774680337367366 43 (-782707629910479005896770976312468379377913448282343371265650834741342028493607291876969),
   slot 1813179834774680337367366 44 102987185276974299735680284077509908014754624536000549392376667679473635740566006000947,
   slot 1813179834774680337367366 45 14226712885132471709445757853603488490170062512721405631386347800611857065602959513557,
   slot 1813179834774680337367366 46 (-1870497276437347457548406677842838375739848406324755009035797235855935544530168582670),
   slot 1813179834774680337367366 47 (-228661691754536203384789463853399155589542963381372599495385725001187050481281647644),
   slot 1813179834774680337367366 48 30546670420653180448388714669786617333487819254625202957868452618960981461582500073,
   slot 1813179834774680337367366 49 3278104085415461168844228061472844995625338522997711022557012210008749555071244796,
   slot 1813179834774680337367366 50 (-452099807355986380934029871807807987929833188094183298967713263296246910700348587),
   slot 1813179834774680337367366 51 (-44890102077730435188516431623667549878333130662884813064392973457550831195142133),
   slot 1813179834774680337367366 52 2158529449916501082267999588837579339911553196505003986840677143352965772363807,
   slot 1813179834774680337367366 53 (-3167437682258635984984452919003873053717980555529574606467809149248269100171501)]

def block1110 : List Term :=
  [slot 1658806220998771337990235 2 (-85934),
   slot 1658806220998771337990235 3 (-43951615),
   slot 1658806220998771337990235 4 (-16535147415),
   slot 1658806220998771337990235 5 (-4878989459331),
   slot 1658806220998771337990235 6 (-1175696451479406),
   slot 1658806220998771337990235 7 (-237879769744718929),
   slot 1658806220998771337990235 8 (-41236614471060847142),
   slot 1658806220998771337990235 9 (-6218911362882773179979),
   slot 1658806220998771337990235 10 (-825736034233209093658709),
   slot 1658806220998771337990235 11 (-97457167204213708533504541),
   slot 1658806220998771337990235 12 (-10304136907162966141428168824),
   slot 1636352579580805476023897 0 (-3),
   slot 1636352579580805476023897 1 (-4725),
   slot 1636352579580805476023897 2 (-5940552),
   slot 1636352579580805476023897 3 (-4728400897),
   slot 1636352579580805476023897 4 (-2605890899958),
   slot 1636352579580805476023897 5 (-1055775464517305),
   slot 1636352579580805476023897 6 (-326115207829346591),
   slot 1636352579580805476023897 7 (-78705811398824739691),
   slot 1636352579580805476023897 8 360448718507295223301817871387586573088534000902377961231725170169715662169872476315382794500976841941582541742,
   slot 1636352579580805476023897 9 281073026099803337020756180023429653758413188388672263355416766655087021929754744211996586479258415712764530753,
   slot 1636352579580805476023897 10 (-264886176469872642867924584211160279838234903529748248730276271140365042860286525771326143222907964141053765135),
   slot 1636352579580805476023897 11 (-206871759833348929390862112316306295253009876187220469333420346886002798768430239193244040683709454995469124470),
   slot 1636352579580805476023897 12 73044394842582606050655203715986115267966191908586443148392969620420716294686308204754120411383161037570467584,
   slot 1636352579580805476023897 13 57895082649453264845192593243940100435482820652131048414099041954508270284865493539085770005506660430730812587,
   slot 1636352579580805476023897 14 (-12606288599125421598323655400522453231359570260381328147177219464908658461114852352814876194655959508339690461),
   slot 1636352579580805476023897 15 (-9192933824923251499041006239662528586732124498030822066067792321368604114706960939688134666268451728040909039),
   slot 1636352579580805476023897 16 1711097954957413108544786709217940692742351531522455439147393078073112793849717766840547010018073372853330613,
   slot 1636352579580805476023897 17 999251193847858635174694414547871139201262750745762758217506049084704816029436354642714467550466047407279020,
   slot 1636352579580805476023897 18 (-188555597988124906809304054276300435517856479555230202364296292885241752036386017843783324289178657668702193)]

def block1140 : List Term :=
  [slot 1636352579580805476023897 19 (-82049773107999261870432214381033283556513776056816481962589934301381268138141304084299219163439432485650881),
   slot 1636352579580805476023897 20 16482753926061318689231331620513523613535284979314200825153352995886936833558655347765930701398906854170147,
   slot 1636352579580805476023897 21 5342237673731284302355236761399082869688333284810844251568299307532215072239641652043903852194047037753764,
   slot 1636352579580805476023897 22 (-1146070917342510163633966419172092132978553808137715031835505964628655275476714913515547325342110392898565),
   slot 1636352579580805476023897 23 (-283110081134232842313171927079030481360179159760733084271495634812532013964809437156567797986582644674019),
   slot 1636352579580805476023897 24 64743946441226948397003659959404339281931900011734596200072009329919150757295714427272153595857648457775,
   slot 1636352579580805476023897 25 12450453138964490148584570819821278721849518585297914819472289448266567946313627686041307598273635334503,
   slot 1636352579580805476023897 26 (-3041045141944317767341310358353522187613798126833526349163199731708990927184031366749211345135309274111),
   slot 1636352579580805476023897 27 (-462125406656966982256590071265801607886761948035014362982433436433207951913262628544838029803599415997),
   slot 1636352579580805476023897 28 121080410048930753557119500911935495456905369838256008638791763889860177447841349393833498938899166470,
   slot 1636352579580805476023897 29 14685285800734199229010129489651495671141481081056603556865408563865311028441395431315834055913073621,
   slot 1636352579580805476023897 30 (-4150385165821399782609614763487315011830293681254881963503255100750098456673795203707894177884708459),
   slot 1636352579580805476023897 31 (-404123178589861612733868128869597697620955659618152208433353728813275288399848568428971624877738568),
   slot 1636352579580805476023897 32 124041308993350048159976388466089678682710725096018396988343141101779808471012969105703854488483099,
   slot 1636352579580805476023897 33 9717774458108504656062825250445507737325501991113900593094310436895754529312093069166545231418609,
   slot 1636352579580805476023897 34 (-3266392189654516778437475933826378081956376773075794707309833229562213540422083433982553102990898),
   slot 1636352579580805476023897 35 (-205653827014050548227900664521535889428354349046094257897374522045154756326214848988130387940724),
   slot 1636352579580805476023897 36 76455969989226658589257354390775684091970372996331184131001321594117581583408212044372574870615,
   slot 1636352579580805476023897 37 3851352171032320184494295064658377426550244571406157321781793467167258266219850776661934020670,
   slot 1636352579580805476023897 38 (-1602606972981486782714742201030856487284057986002208808497812809159790838170984261151360064387),
   slot 1636352579580805476023897 39 (-64072899092846142708107193479926858868177411326141473269351070402463683730701932630406064616),
   slot 1636352579580805476023897 40 30275522336044921434383128047936985274397131502925882347666105708453022102275019347200578275,
   slot 1636352579580805476023897 41 948814471601700584018111544711955910133608840706997333682273798769596357877779992722274169,
   slot 1636352579580805476023897 42 (-518353839055519503596636064283753683750903212619837659373079926864219559094385512452013230),
   slot 1636352579580805476023897 43 (-12500348153097046748536865578283969075182542992065383041732941436845506078890145791078253),
   slot 1636352579580805476023897 44 8082944149040492417575984921833722527057984610885761648732569765880667277571448716001943,
   slot 1636352579580805476023897 45 145895098639130485335268756259200649090168048270933545032141103988823501351956006789487,
   slot 1636352579580805476023897 46 (-115300481992877511344235689255492319957091476573274240976217830212532868934171323072221),
   slot 1636352579580805476023897 47 (-1491763454352200341658720118165577498297175266517090878861822707856962855292638703830),
   slot 1636352579580805476023897 48 1510540328304012823857163727565865386920179399564233797263546117607383936546136381912]

def block1170 : List Term :=
  [slot 1636352579580805476023897 49 13016492072794731806037787610327244409336606045832753934806404098393169692796730893,
   slot 1636352579580805476023897 50 (-18241660356703204428747302292482280294918919328640489989771945166223166874459115738),
   slot 1636352579580805476023897 51 (-92667353526791443609870031474475858413855198312382350953500988534128064733344527),
   slot 1636352579580805476023897 52 200398906293532490155680472929091297918743376819674199464188516271320756144790494,
   slot 1636352579580805476023897 53 (-2691885751846524248374679678494367762261817106245380092054045200593636627228746),
   slot 1481978965804896476646766 1 (-225),
   slot 1481978965804896476646766 2 (-176021),
   slot 1481978965804896476646766 3 (-90029328),
   slot 1481978965804896476646766 4 (-33871152033),
   slot 1481978965804896476646766 5 (-9994590767840),
   slot 1481978965804896476646766 6 (-2408485996073524),
   slot 1481978965804896476646766 7 (-487327349125422287),
   slot 1481978965804896476646766 8 (-84481428388274945806),
   slot 1481978965804896476646766 9 (-12741138473805165742988),
   slot 1481978965804896476646766 10 (-1691809368842051687010103),
   slot 1481978965804896476646766 11 (-199682973848092646660500421),
   slot 1481978965804896476646766 12 (-21113329862487072894227228371),
   slot 1481978965804896476646766 13 (-2012750510730224761577535098070),
   slot 1459525324386930614680428 0 (-1),
   slot 1459525324386930614680428 1 (-4075),
   slot 1459525324386930614680428 2 (-5623199),
   slot 1459525324386930614680428 3 (-4816832432),
   slot 1459525324386930614680428 4 (-2868628803840),
   slot 1459525324386930614680428 5 12913024600231564096591604035243270071547546677850036088271321052768560375592228713121689504081879475712502377456,
   slot 1459525324386930614680428 6 (-7552051195074848978141968016469034172881884067110799777732228329775377302554574270077197390253022453864366157324),
   slot 1459525324386930614680428 7 (-8071395921153312603444007975615204285254867933768829375260763383414140477794742472327496002347870494492399036975),
   slot 1459525324386930614680428 8 3878623528678383818760455339834799741221314649551329243179756334464259655501339544382731410807696697198414262067,
   slot 1459525324386930614680428 9 2709078934969549182314702331094023922947532975073922817230808629258602254368826330202947935072821900421803664353,
   slot 1459525324386930614680428 10 (-903294644015896211958433565105054921094980375747837667662322630168227022402401309912049851247675568030694817545),
   slot 1459525324386930614680428 11 (-657759511346537767416710230389200418688830588324544877397715136881452049916181892609941500389508053178365085126)]

def block1200 : List Term :=
  [slot 1459525324386930614680428 12 141027842015469485027465719512202252082740627656787635647334941937028006629130367961742703320121267005388240090,
   slot 1459525324386930614680428 13 115897951794801200298572297609538641127995817110459512178777979471444972254392306857659844317586964051033287406,
   slot 1459525324386930614680428 14 (-16609160491062178849791021859903630797233905404676676746253570528384214149148194635518998315774786503898448345),
   slot 1459525324386930614680428 15 (-14986131602410018839299104570299617214072356115950477076982468075774340348384839032076218068336935570872226768),
   slot 1459525324386930614680428 16 1492525255264133295377527178448700277604429574219046555780810466996410999704021662291772299018943910170178591,
   slot 1459525324386930614680428 17 1483319295049048617860946457209249275189901232643224450282741250678898802412899634340361107146883253179658726,
   slot 1459525324386930614680428 18 (-103472831806455249383673434605349730719415584724128705879097814885877343111916307449088172245125765133280528),
   slot 1459525324386930614680428 19 (-116987449322501219808307136640471441749577054609550576868475077551779043544009892417803771469956167209815901),
   slot 1459525324386930614680428 20 5653489619036306152341746519159560817899870098187040885985861214827910871028295074906265469718292864188169,
   slot 1459525324386930614680428 21 7567687874618159011945859325947695913003704459196573504486937840516272669325192128535632651270699224147811,
   slot 1459525324386930614680428 22 (-245579693202587889261642155559975257837916814589494553759790779669482451895434506710597263322683707197288),
   slot 1459525324386930614680428 23 (-410015868336142024770174888187597195419105793910675727052666176856720333684615138266669132319141000480213),
   slot 1459525324386930614680428 24 8317614223355252897846727853780905952915334061001248081662393628590221484493264729317249896996808506542,
   slot 1459525324386930614680428 25 18912946771310427066110660845471106959905136290082265242621440246647820054024467752641007983737993114873,
   slot 1459525324386930614680428 26 (-203003466044666853994481864125856768357286600620056635288146190624628422656272290915751204463800962610),
   slot 1459525324386930614680428 27 (-752620650309446196950020278198096499368544898711481300935837892697826025013842354881228261421128395857),
   slot 1459525324386930614680428 28 2384619971958788392234308825010231709848880546963412128292332845111259564290863229260738845556907539,
   slot 1459525324386930614680428 29 26116730690707011897595744839940083856924348237252155966206934475411105073147474590583535656980304931,
   slot 1459525324386930614680428 30 73985932462961918061414662088500702343415935394483781799049998396344440157471369639587725518129207,
   slot 1459525324386930614680428 31 (-797361712270741738505942868412829856966553420181137250870389876219794074312383610289823641272915882),
   slot 1459525324386930614680428 32 (-6065403600114228857970985666944776457585423655405521381492916428110554149451229279303273751578907),
   slot 1459525324386930614680428 33 21581459906285213409584744845113313101805812807179625639835040147069951746651139866130465449492296,
   slot 1459525324386930614680428 34 246488152328258941906532657516042225129504098262441562168285615899727252300471093792418393849936,
   slot 1459525324386930614680428 35 (-521278478957852220996589246430396088510719658733447114925352252033455202739707126482691325126897),
   slot 1459525324386930614680428 36 (-7548353365892099615443760527884788869681284303696012273852148903573663091244061888508134110450),
   slot 1459525324386930614680428 37 11302525163868899643866497054516477430350726775212291887133333333856089203404423507821231447714,
   slot 1459525324386930614680428 38 191441091091263537715828392548698215836422001209425955117363065954019505067035937731608062982,
   slot 1459525324386930614680428 39 (-221155675406228075677956796562148909136409699471139682486568417406556712602599437334672849976),
   slot 1437071682968964752714090 1 (-173),
   slot 1437071682968964752714090 2 (-685893)]

def block1230 : List Term :=
  [slot 1437071682968964752714090 3 (-1762393465),
   slot 1437071682968964752714090 4 (-3306935835317),
   slot 1437071682968964752714090 5 (-4829877841280724),
   slot 1437071682968964752714090 6 (-5715145089579792455),
   slot 1437071682968964752714090 7 (-5630909917790066199044),
   slot 1437071682968964752714090 8 (-4711603589965897215796265),
   slot 1437071682968964752714090 9 (-3398112835329532105264766423),
   slot 1437071682968964752714090 10 (-2136761225018998053140998840958),
   slot 1437071682968964752714090 11 (-1182049002093028700102455174527016),
   slot 1437071682968964752714090 12 (-579424669792051702899098718811421365),
   slot 1437071682968964752714090 13 (-253133474101955376701545905525979902555),
   slot 1437071682968964752714090 14 (-99018338373464706556181983716250901420483),
   slot 1437071682968964752714090 15 (-34811246716402826099436213975442306571116059),
   slot 1437071682968964752714090 16 (-11031941869680297465312003158193168005586941634),
   slot 1437071682968964752714090 17 (-3158755146521057931261945853363732029520268221200),
   slot 1437071682968964752714090 18 (-818579543221432106651769030670585351712525200866518),
   slot 1437071682968964752714090 19 (-192223208441055637669180065962868539514239969954629399),
   slot 1437071682968964752714090 20 (-40931274234975358827000860504497780048354488326015406491),
   slot 1437071682968964752714090 21 (-7905112057829415695522359057660944873870446030507904927440),
   slot 1437071682968964752714090 22 (-1384395142289166262651230540250064249208273862267925967789716),
   slot 1437071682968964752714090 23 (-219685499699503845173607258934752321666040333014032587193487983),
   slot 1437071682968964752714090 24 (-31550549493934792363944154004373604533598595066200283105736381267),
   slot 1437071682968964752714090 25 (-4093742503389093126691140366610110605636928514317011917571270004721),
   slot 1437071682968964752714090 26 (-478774406445380672061540883377394243601723506385880688634875832069228),
   slot 1437071682968964752714090 27 (-50319658919332292017528224323153303044364714056979709552475151715818590),
   slot 1437071682968964752714090 28 (-4734824323962897470636763934647020533483948613413436429566178523075738973),
   slot 1437071682968964752714090 29 (-397000279827693092508068818287588960693084810837492253405126780555867940256),
   slot 1437071682968964752714090 30 (-29489508651227697287311176281317916924301528129949905528219244084282821989167),
   slot 1437071682968964752714090 31 (-1926561686790332587473902362162018039738156883473048801058958602981013921776980),
   slot 1437071682968964752714090 32 (-109693551433332333254083133015722670821036821719390401964521209930983149580555395)]

def block1260 : List Term :=
  [slot 1437071682968964752714090 33 (-5380545048481012109181128821571316875410262017073095641561815438494261247095193180),
   slot 1437071682968964752714090 34 (-223962437404336053909535670422971559534841349992002440713166244064169231898412424361),
   slot 1437071682968964752714090 35 (-7753116921598535539234311764901666061560995599591603218215888799925717636859225863939),
   slot 1437071682968964752714090 36 (-217038420257656487238065199000339595626377703209645251160732137228457391761289490221543),
   slot 1437071682968964752714090 37 (-4713330702219763393205904780115236675600864773439737909251922153691770387188653417076430),
   slot 1437071682968964752714090 38 (-74238472380438401419198761046642632325761503327708114169426612564934180781184107374067658),
   slot 1437071682968964752714090 39 (-746275345274489841795794477874949327516055100789926974708802599289302190010215981705497910),
   slot 1437071682968964752714090 40 (-3387561237097296233765005167733762730679610421412040286460848845700335551590503443642226823),
   slot 1437071682968964752714090 41 3939288784015923491549425272424545548520399427077504536297774411535283665932276531464711143,
   slot 1437071682968964752714090 42 66925924451302424070974856804651278571972921780788197313581294717484183486416293984960798,
   slot 1437071682968964752714090 43 (-63693335124478714878484219442484295289629336769414707723535463757809306629924607407313213),
   slot 1437071682968964752714090 44 (-1170393380673374169813394709854644772809379255127520061047445284126601735203410700539323),
   slot 1437071682968964752714090 45 941814270303387945548179023197604251646887537568557225622145034931392521380971846039784,
   slot 1437071682968964752714090 46 18348101039515454090263116873055993826793405860150908238324201519891187287738183827927,
   slot 1437071682968964752714090 47 (-12784197262224356070735980347700569918026720189733431332563035152494761471235689310806),
   slot 1437071682968964752714090 48 (-260207933400798687249946661899787873665843594436272894164197658052188891775013353312),
   slot 1437071682968964752714090 49 159858156121520042808687836389017061892152296279407749421050663478730452489597096306,
   slot 1437071682968964752714090 50 3357914588818463134605112395893079109590364854202617053845538403352188924619376435,
   slot 1437071682968964752714090 51 (-1854199755190710968492492215888767451390180039676304822080058313645193254191201155),
   slot 1437071682968964752714090 52 (-48562738266935055348041753012322580975622706540781511653978549214875259952804508),
   slot 1437071682968964752714090 53 12446200959214451593839922045403706903371015763245824273576296239804406169344771,
   slot 1282698069193055753336959 2 (-124219),
   slot 1282698069193055753336959 3 (-63535214),
   slot 1282698069193055753336959 4 (-23903912378),
   slot 1282698069193055753336959 5 (-7053633877702),
   slot 1282698069193055753336959 6 (-1699813455972433),
   slot 1282698069193055753336959 7 (-343943849934270684),
   slot 1282698069193055753336959 8 (-59626325663154718398),
   slot 1282698069193055753336959 9 (-8992811886428205829970),
   slot 1282698069193055753336959 10 (-1194124581813283699547316)]

def block1290 : List Term :=
  [slot 1282698069193055753336959 11 (-140945328817786333188227933),
   slot 1282698069193055753336959 12 (-14903159704721367541933091974),
   slot 1282698069193055753336959 13 (-1420771087306629004302243972242),
   slot 1282698069193055753336959 18 25207304030087728221538201623991035112489699125046602821697115146691256794173366864793031620118396862359,
   slot 1282698069193055753336959 19 (-18621771241152854454101376610105851751563944987748245661182922491331855227494917215139794579854786919771),
   slot 1282698069193055753336959 20 (-6224629922668643104012868156807743226163610662101871921039486385358012156605037934961252755868514877322),
   slot 1282698069193055753336959 21 7001403383455683277425204081327953006325403290065483201852074079084153536061318018567984979216665108637,
   slot 1282698069193055753336959 22 299998171112865168262779220178502313455377047242225725228763418823962050577064895232521473223293613954,
   slot 1282698069193055753336959 23 (-1127255413226875675690473268536381925519378105887664339495453421626453389428839479586004056789884064394),
   slot 1282698069193055753336959 24 47667818360345079415056058916250059543518001507608336117361756706002489940954274417443657139958338025,
   slot 1282698069193055753336959 25 109209748953943267324134046523333196062265226484153623796562934424476109393220411600183209437475813224,
   slot 1282698069193055753336959 26 (-8271801699488538994863685492789482045600434850088747964437476366984096700853493234862191953509223709),
   slot 1282698069193055753336959 27 (-7466645175838741225717299124401945224376367152147751226047406140863917634225215919317025519329628607),
   slot 1282698069193055753336959 28 650002890098995923697032259558944873097509107014937117490911067207911676915580459245925661795735583,
   slot 1282698069193055753336959 29 395119848100240710534979762469349517211523505420777839414350720244364579425653842212207261731464324,
   slot 1282698069193055753336959 30 (-34148324127956703082754568684720318559479847834125254813923995506226766391166668817212006162827876),
   slot 1282698069193055753336959 31 (-17075017281167427322911837747196985718041900929854080220210418610095678047836369501577992970297735),
   slot 1282698069193055753336959 32 1355005523070492243898812214167535502739885424069036187432993873937507453440750852074119753683400,
   slot 1282698069193055753336959 33 620910379112628865447629270602364773180961856682995536163793415459257140625255594494744599171781,
   slot 1282698069193055753336959 34 (-43084952589761930563999794430331265905302459791416362303224618499794977138275777220383134241702),
   slot 1282698069193055753336959 35 (-19338367046576160510092709187749282259236634682748434675205948432002811704643641160154319295872),
   slot 1282698069193055753336959 36 1133737343319079473640003023640406027391108908680789886346036386503581637960661960441476739591,
   slot 1282698069193055753336959 37 522354886811265739584783517830213958443841300440729955884030327720092598869130963366663172323,
   slot 1282698069193055753336959 38 (-25137623395966081874242188723135000935665985564204905075417645633411107174795325447217758489),
   slot 1282698069193055753336959 39 (-12364000868662022069007254000195210264279863893191941650905244143506783624170997454291344662),
   slot 1260244427775089891370621 0 (-2),
   slot 1260244427775089891370621 1 (-2974),
   slot 1260244427775089891370621 2 (-3817647),
   slot 1260244427775089891370621 3 (-3117377930),
   slot 1260244427775089891370621 4 (-1583286279108)]

def block1320 : List Term :=
  [slot 1260244427775089891370621 5 (-300664949207558),
   slot 1260244427775089891370621 6 371041429903831654,
   slot 1260244427775089891370621 7 571194376190470258782,
   slot 1260244427775089891370621 8 524155271508044510046440,
   slot 1260244427775089891370621 9 386394222760118956699205427,
   slot 1260244427775089891370621 10 244225340409950006313599023509,
   slot 1260244427775089891370621 11 135284096937099933234903268637856,
   slot 1260244427775089891370621 12 66349782632980442640777271794819082,
   slot 1260244427775089891370621 13 28997886074801888899031218097779351770,
   slot 1260244427775089891370621 14 11347681073319270941357750670337904136597,
   slot 1260244427775089891370621 15 3991144301116206933935156970472050774324371,
   slot 1260244427775089891370621 16 1265408920403251911771696420637457711646730430,
   slot 1260244427775089891370621 17 362503935604821333080443112146520817647529297561,
   slot 1260244427775089891370621 18 93992772827684500452473312640469832570594536870382,
   slot 1260244427775089891370621 19 22085018931395590422553941039180563505774031447714277,
   slot 1260244427775089891370621 20 4705765205066591003317139949586739836454376804758293691,
   slot 1260244427775089891370621 21 909482646718887281025884945580209884040424729189301746603,
   slot 1260244427775089891370621 22 159400874626113453156955210743682327204740631211923519436462,
   slot 1260244427775089891370621 23 25317138065371118263150895608677315034247963716451029774627980,
   slot 1260244427775089891370621 24 3639551331775748305096773505617197904464372383250102587133015362,
   slot 1260244427775089891370621 25 472762204388448747463973170818354112004071325595948639524971231146,
   slot 1260244427775089891370621 26 55360347910009265227774907617766509705907692816615997892063438294731,
   slot 1260244427775089891370621 27 5826790629898767047010392992960561365755746132717336446987961744214652,
   slot 1260244427775089891370621 28 549181271953380853276175967627098477008651644905705764497424955520346765,
   slot 1260244427775089891370621 29 46136349191477451815352235497912670328979035598690082203343459117310815977,
   slot 1260244427775089891370621 30 3434898650728549581105968257658858525089953081027559151237523923358101605614,
   slot 1260244427775089891370621 31 225020934736314943663803392040851567293106574083796808184334850973079282670792,
   slot 1260244427775089891370621 32 12855270418178324761130112313590109339291750949535888606219785307150220195135545,
   slot 1260244427775089891370621 33 633218341442932632150715803581382523392273757048059212306322478701057562582086297,
   slot 1260244427775089891370621 34 26500540906213260157345834643581022760852846755308528940991531600234510705319341757]

def block1350 : List Term :=
  [slot 1260244427775089891370621 35 924055462707816204431738005813247863213548801508318608468375142755434174279444621414,
   slot 1260244427775089891370621 36 26131748222264572298290986637565723046056485471418905088798642705828954193810868513471,
   slot 1260244427775089891370621 37 576235340430877469626074857858794662572749896994377804961101473993696833252003679912251,
   slot 1260244427775089891370621 38 9311884187517284179297398913366707871233857843096388504924746516143945359175014285087456,
   slot 1260244427775089891370621 39 98594904716085666322070474678475484379519815330218315489758934268187148964561916754928711,
   slot 1260244427775089891370621 40 526111822721917692858668122104979687126078612906239538121668870538979105512321663081874935,
   slot 1260244427775089891370621 41 257105701440743211269847256117529174858239614105485638848641546271208897767669014086991063,
   slot 1260244427775089891370621 42 (-8632706296317193093448383208623360896064980845269334988004027191300730160676725483801520),
   slot 1260244427775089891370621 43 (-4804148311705010114255085003353511631211346704800300333146245072635351587092779316393199),
   slot 1260244427775089891370621 44 121081437486376040252581869421849024783502971745343278141230782532658527163126048082028,
   slot 1260244427775089891370621 45 80590792728676874318578401829503487680009576352348390512049708773447715931427124829731,
   slot 1260244427775089891370621 46 (-1427238692010298939431219291696147126060575396348840403856274333058327928936278686380),
   slot 1260244427775089891370621 47 (-1221427398054451522220607000114115596048085555733639124403940919574585915863385614643),
   slot 1260244427775089891370621 48 13442480832980613129185844653304869632719128932303055466258133255956267450383130738,
   slot 1260244427775089891370621 49 16818993839674575303036451250301622358391025856677114421918067265243790453524782260,
   slot 1260244427775089891370621 50 (-85754723875392123852482675602534486267910603635661432953904863154125483258590906),
   slot 1260244427775089891370621 51 (-214899753915026623136254199470605529625147761347616915682294382860049809771573212),
   slot 1260244427775089891370621 52 (-5087798439368785641754838348446260119765974883790377789261709518401396333049500),
   slot 1260244427775089891370621 53 (-2352269997798510245258947452023891572816724476555400639841512804353785805237236),
   slot 1105870813999180891993490 2 (-112817),
   slot 1105870813999180891993490 3 (-57703036),
   slot 1105870813999180891993490 4 (-21709470834),
   slot 1105870813999180891993490 5 (-6406031783702),
   slot 1105870813999180891993490 6 (-1543736589047606),
   slot 1105870813999180891993490 7 (-312359749365415150),
   slot 1105870813999180891993490 8 (-54150311538080136216),
   slot 1105870813999180891993490 9 (-8166831862274076389114),
   slot 1105870813999180891993490 10 (-1084432998204983211400454),
   slot 1105870813999180891993490 11 (-127996626718234617343592204),
   slot 1105870813999180891993490 12 (-13533829456693874918146724705)]

def block1380 : List Term :=
  [slot 1105870813999180891993490 13 (-1290210879779048419074796026711),
   slot 1105870813999180891993490 31 681369346595694071612181555947354751463365807006115406728878218681305817034199523294168778,
   slot 1105870813999180891993490 32 (-523020667594093250597362500774032920233097378618275623655750251673560632447446779293825532),
   slot 1105870813999180891993490 33 (-152635314071622957223344227448787007065135367843534874865556736613560380983387574911154747),
   slot 1105870813999180891993490 34 203278509789355585127799120117509682116974986935822358130195483193908596318123695804923981,
   slot 1105870813999180891993490 35 (-10927441264660192426748716777868908354810598897462587822718776393842506314544075273331602),
   slot 1105870813999180891993490 36 (-27570288110710265528922370531411985535726842991230456001591625772240858664531295597449630),
   slot 1105870813999180891993490 37 4524527873300589913565372214721897938905469199096355264537249475634095290786678361915426,
   slot 1083417172581215030027152 0 (-1),
   slot 1083417172581215030027152 1 455,
   slot 1083417172581215030027152 2 8448159,
   slot 1083417172581215030027152 3 26254606413,
   slot 1083417172581215030027152 4 50247846059534,
   slot 1083417172581215030027152 5 71046992183845771,
   slot 1083417172581215030027152 6 79903971634447628819,
   slot 1083417172581215030027152 7 74284421335186581697621,
   slot 1083417172581215030027152 8 58438074576557134184469789,
   slot 1083417172581215030027152 9 39525423163418422187332048511,
   slot 1083417172581215030027152 10 23254796971494728823665516393533,
   slot 1083417172581215030027152 11 12008754770452240372443865868556662,
   slot 1083417172581215030027152 12 5481441015906029519683239419741855272,
   slot 1083417172581215030027152 13 2224006277522966021603471189307598905390,
   slot 1083417172581215030027152 14 805669135495897063651907456454448866705353,
   slot 1083417172581215030027152 15 261506684345104598744953556225559607325172194,
   slot 1083417172581215030027152 16 76259466630790347952665375551059716681472186664,
   slot 1083417172581215030027152 17 20020147428528721041533370064509460531901407916578,
   slot 1083417172581215030027152 18 4738162611384842917834679382516096215713759116038159,
   slot 1083417172581215030027152 19 1011760756534902185060515302159171609088411298167803602,
   slot 1083417172581215030027152 20 194978974861374091318796502243265879442788531180771638625,
   slot 1083417172581215030027152 21 33901690605230110619771902294078658015400838504807067226674]

def block1410 : List Term :=
  [slot 1083417172581215030027152 22 5313992246158681585024926558565608470945541559800784532721649,
   slot 1083417172581215030027152 23 749856248134983377034563014390935861384106214267495410584241436,
   slot 1083417172581215030027152 24 95063310872465803315160428112352786792729709893079076326939254611,
   slot 1083417172581215030027152 25 (-20625668123832836711805608766864983943316232520648320134657431091044914973428354782768883283934247),
   slot 1083417172581215030027152 26 (-15310365702790910312185159678717909388176813047940594231786137218803058476665719609539030310565877),
   slot 1083417172581215030027152 27 2528865651630491026332375208707312907617801206967178136095147410243443138881311735627651774911060,
   slot 1083417172581215030027152 28 4225218219924656523935325942839573039258358493748023397422433212920418189754410279097913153912696,
   slot 1083417172581215030027152 29 234630518330651661746756199108348378636965500661342068414479982454423525242092058176224818107618,
   slot 1083417172581215030027152 30 (-509110477996659618705843456427767926936592959751098244346572684059250795944375236668569295583960),
   slot 1083417172581215030027152 31 (-69018530822631293741896852700630796431206781733196155614795120652159279828965201317353737542127),
   slot 1083417172581215030027152 32 36779812792578921664723171604180414309590079401677017497461611436264333150763380833351484201881,
   slot 1083417172581215030027152 33 6753000938705706842783289720969859502090899027339350406292641001416534730755309821893060722655,
   slot 1083417172581215030027152 34 (-1847285248925576066636066628338868417577824033055776218475218105644236141790890657941419373987),
   slot 1083417172581215030027152 35 (-405653640616245023106867367087452785189399587731518903101135321417994012793157921406638686522),
   slot 1083417172581215030027152 36 70917191500620629247277006205603269494158757114227834813860172400518359897149363475820959048,
   slot 1083417172581215030027152 37 17543312248582427667416709298314180228372294883765726233003337640420158623846700435301965961,
   slot 1083417172581215030027152 38 (-2225126875715936266041781732646816159936598754469565768211340584262102550587774884370009224),
   slot 1083417172581215030027152 39 (-591927277051938153196798173732316256128098922444260096484655743978750997599333819981020193),
   slot 1083417172581215030027152 40 59898432263831926313341854389582441517069465807917891165608454586153692413926078865499000,
   slot 1083417172581215030027152 41 16344093984573981026967453281152927930916128497654564440605263272887120423476623704743697,
   slot 1083417172581215030027152 42 (-1424139022291448253792884205167823912262644429093793067261249966766493751135862846817490),
   slot 1083417172581215030027152 43 (-381293350304469363667919344172827591881469259593964268507415956818466324661530564174422),
   slot 1083417172581215030027152 44 30362736494905831108663439830773122098228922217101099488400753114234344380944868833564,
   slot 1083417172581215030027152 45 7679186589444694241979679820141391647369925850069840278886906127751744750344798913404,
   slot 1083417172581215030027152 46 (-584184079263810352045943326073220532916013656972907486409040677464992445364379883307),
   slot 1083417172581215030027152 47 (-135572199506802740244044701423914073742262317835083755822391637469735317466183259426),
   slot 1083417172581215030027152 48 10168968025318387727774626323129400122572868556296489306837344356519145284950676109,
   slot 1083417172581215030027152 49 2121701672959733291533678858880783056599462776777004618260986711146140293555757406,
   slot 1083417172581215030027152 50 (-161946361483341743813509901827132616127225263489903448983808882708883620108204202),
   slot 1083417172581215030027152 51 (-32786345813941062966920627445592041188362660146640640871250000238041809120520366)]

def block1440 : List Term :=
  [slot 1083417172581215030027152 52 (-2205579617615608873123459105833068100682960007417223494199959647649914178819368),
   slot 1083417172581215030027152 53 (-3917445333004134733158845296383370642589496106759190461458424642919364100672662),
   slot 929043558805306030650021 2 (-101551),
   slot 929043558805306030650021 3 (-51939872),
   slot 929043558805306030650021 4 (-19540879128),
   slot 929043558805306030650021 5 (-5766022052367),
   slot 929043558805306030650021 6 (-1389480460847366),
   slot 929043558805306030650021 7 (-281142184955291024),
   slot 929043558805306030650021 8 (-48737501273604394019),
   slot 929043558805306030650021 9 (-7350330844298786337843),
   slot 929043558805306030650021 10 (-975992697198452569052157),
   slot 929043558805306030650021 11 (-115194702974004807088643695),
   slot 929043558805306030650021 12 (-12179918047357552119996658662),
   slot 929043558805306030650021 13 (-1161110507884266600047140182000),
   slot 906589917387340168683683 0 (-2),
   slot 906589917387340168683683 1 (-2480),
   slot 906589917387340168683683 2 (-3243842),
   slot 906589917387340168683683 3 (-2778673606),
   slot 906589917387340168683683 4 (-1654816795466),
   slot 906589917387340168683683 5 (-727432106487689),
   slot 906589917387340168683683 6 (-244678852910702775),
   slot 906589917387340168683683 7 (-64469535179072129501),
   slot 906589917387340168683683 8 (-13529028127433599108996),
   slot 906589917387340168683683 9 (-2291465535324769666316107),
   slot 906589917387340168683683 10 (-19574354173529944167814267615168110850725819181362211587226278752786740067953012163387490920979775499661849341),
   slot 906589917387340168683683 11 (-15610721036126394866149504301521031334171526732074416658646298607711092717480579275530835552758844179438072307),
   slot 906589917387340168683683 12 13523395065383889655029399566752813497543599676790505273044502241445415265699833751655361207449593861564014119,
   slot 906589917387340168683683 13 11533115587807854921515237541879054207252282836573294037157283138175690564016300896605113311867447086030264932,
   slot 906589917387340168683683 14 (-3179077239583312888385972100030546665309980795350897204440975191560209541412258982686223410486779518006678994),
   slot 906589917387340168683683 15 (-3175727742704788464264239023527640011572611234149659449555961557804589439658319695516025050159892116026111356)]

def block1470 : List Term :=
  [slot 906589917387340168683683 16 420310521988372640573393296291731539404133857577146114881476008636586084736958237398689020785664577000909775,
   slot 906589917387340168683683 17 487339449898175862162592470039762994064166063489339692606441190881531283644910569185258711933365656877919692,
   slot 906589917387340168683683 18 (-43471340957098018061609797671620233233390179277878428818947748201297948268858059886296292914771703423297542),
   slot 906589917387340168683683 19 (-50314923587425913400241975482816596115126370852822468564774807323567956823398723305681626922447536416929884),
   slot 906589917387340168683683 20 4095443844143205683464650707254815926559398312553915984197909531388958161452519772420341854694999741883952,
   slot 906589917387340168683683 21 3877887327978996407155536296027880417914255937110941938377097231628688255284602960971742575428624825454691,
   slot 906589917387340168683683 22 (-336720157853841370381255973118908566286615780362951198026446208757869891472619388742858993218844135753208),
   slot 906589917387340168683683 23 (-236135168949372064982932635034740005129955024984957203908899285870271230968133819028488550973648023277008),
   slot 906589917387340168683683 24 22737723397276088906951034470017390519695639786222360986484432460812603411718065851364304419790298955218,
   slot 906589917387340168683683 25 11725874330139185296994151218874539790125911806540241653630395922540259665064216138407286950715461264867,
   slot 906589917387340168683683 26 (-1248756173875428212425563845833333817089136390240491142419728161349285106990188047392592032555547163699),
   slot 906589917387340168683683 27 (-484927573944046918741426332160237461168317548413291076530925026458786869810644961063780511599068631181),
   slot 906589917387340168683683 28 56606710561792282997167881946547616454615245798317660126070854856305593909227267019567437840394839131,
   slot 906589917387340168683683 29 16985465497944957091678549326204420964508295540532623789519891032263354165138659826227149685260748908,
   slot 906589917387340168683683 30 (-2158028038529651551176107877418547888173571077944082095174550284030582659582622807526797300484443248),
   slot 906589917387340168683683 31 (-511226507385926266121868763814527166060597736926648593220801155302571438524464116479404467875850218),
   slot 906589917387340168683683 32 70359149267564552272301007526017625744338681874226288086903565030074954006386490746739679320082157,
   slot 906589917387340168683683 33 13385005719397206200564531100716848046724638258483353295634428257775802619853828652749217590462935,
   slot 906589917387340168683683 34 (-1989687739835968965991235835200945441717184973255580074132984768737530342090305720122034009227944),
   slot 906589917387340168683683 35 (-308033263532927890950874976376384778537801591502203202278870878041016280670140215266244943139157),
   slot 906589917387340168683683 36 49384266439117006364228988151370246785016715637999671665023369261075499650997205740040727044393,
   slot 906589917387340168683683 37 6285975939789487270784973705253873504542848246492703011864230302284836438221295394423424376879,
   slot 906589917387340168683683 38 (-1086560456328261527137779982214280572568484280957510141193535110763168063374225492283327510899),
   slot 906589917387340168683683 39 (-114608395046179704479973233423706376579208553299280065016209299678631836503058431522381260680),
   slot 906589917387340168683683 40 21371494842270139021444643177177439639762414450733438612543115229175489079906392560558209563,
   slot 906589917387340168683683 41 1879096240024053217669561036825546671792906227384298844011791115942234018277966630781019405,
   slot 906589917387340168683683 42 (-378484135565810998154986610642487571403011726175195705474577171846318487755366578691870023),
   slot 906589917387340168683683 43 (-27861822928801098344239976104893570327781240682181489295560248298800629629411891674821143),
   slot 906589917387340168683683 44 6072655331297725370916089335732572683751027835925878037746525386725601289788036123270058,
   slot 906589917387340168683683 45 375414519426381616172732757483397255794292041165722724219404611410093502845931298695224]

def block1500 : List Term :=
  [slot 906589917387340168683683 46 (-88750252980297757789423809144123575257152321285827192510143057292621125391073773277841),
   slot 906589917387340168683683 47 (-4616194028234268688478518481591255833459014712064666549155774583562416988459271081218),
   slot 906589917387340168683683 48 1187088729027220934242454213728331967549595921320536787926427152635670206258931136000,
   slot 906589917387340168683683 49 51988061829313474948134956240450720336482994196870677976086677921709841019340164464,
   slot 906589917387340168683683 50 (-14594656461530770662813917158855843752357113194576732181534220029580388850095181037),
   slot 906589917387340168683683 51 (-540658175012314342670854410380377839226111405752485595702057603718723086810584395),
   slot 906589917387340168683683 52 161524542117389369999250424013437257568531959749725598351038369680405092316288716,
   slot 906589917387340168683683 53 1364259713732144421311335018672448397425386015794379783021048623593097525407134,
   slot 906589917387340168683683 54 (-3366735657367752106903800845387578667393375998443042185411938048186610486115457),
   ⟨729762662193465307340214,1,3899493522999182522731992643760183818542699318501909207860278058056414921697378440183412388098177010138275721349411569508165793378294747155335004497432331216550208453526445022636148291099679798534843916675006457395800839196010314531718431880719628515920633747715889520652495817289767695142556439287930269475343174111630262937552789372833599887098411749334769334401771644626768494197055658164473293951003804824563583129872414581453216839585909259549048341349995640411906455864428844157001868957309017715781742204300454284082954853662653982116040836763967425817298872946675911339594026797430035014655249210622103872999711356677686024605117888582446912003315345433802314014202412069445180608214692108747392577866670080041691517922273292478168993536225776070609136181442157761338326210967836864577941744667813508958974846115101315846094023421950684013513661383820937414986976728251077382467635188659055460786279021871032086616618796335371752915435817724622005562527353089455289735052143112068111978230839687529775317530669566405686772839593837551234776355931867925702930586752541336979785689231888544796649628146222668307763041859122937451243606180322413494942581474513825632232101112755763554882517976336286728110911361044682007072994259649513988017084043449145889619910951782310513490897125865843684625256269696983879796363971347186796506325673868597844705715256717713851887439707077822309551395459943937919653909205267656⟩,
   ⟨729762662193465307340214,2,-1501895028725370639965635389254747234817545512196554399670322744109918499405802712910642098759347799431358636541550623818349207282545888120729612339757082094580834109621865186051989567715079529995203241800208277104912120120546073880172680523838025339918147152633762801030859764745273474110909503506477579998195583243627836254837574246219637501177892127915745920706058412792105767189134839206519943977166180742096189618655326118282830191882197249267175466266216795544687402242990806568143379483748361942653777630248289602212757891857014747266044586511472478673608097301282731914871043895388314765225962067581826266622313809629448315050580140227444964946331077530326011811945634215382646528748842085527518234043940110505533295080479659312763761007204840841834615398958467539761526420941056292801291322033442836407774963888578211470421447131046174766491349998948591522402912441299647993192098306584802818050152880700149240513725348085960956635503485890748841218050707081460156916815915649945355171077889283803943794499751191141004972380936367407992827710265333709613970804133309071922871073541067279984265626986177156309163804761627755931136710220454421889154688584515002529596460822316139109010824464810422453057893352198302047848616560906843692592696064878763817445209091839692177450638572303742910320388610156591052951862809813991018297320193921301962029449498472621248840970405807002386560605298⟩,
   ⟨729762662193465307340214,3,-2146322570753111619443604681381105972253496666211107099551032501825981210497629823151645017390377566342508601690925093441669666888634328554150676931426721187585168876133601563233177845398293382394101424099947882285581284489362424617124619918494258884469898604997536241030784047029254630901556100425008822542617386905569439098056206051451571704245289088418170254315683548109648845527290451497360156096893103639955985027382044096457915276837572534985810677445333549317623136659753623496026643467094115810747254914420608729595174983276166484042420157896035443673554198837922280647555950740421382616162397527591089193188127075639356929756601852395133980689543967592884830689221318129840203047516598311196448531621954406987690440275449794576267211465969657712141201172211582341290283875162672783067729422419502246634020564935555865842013708824307788246536243640261523472939706378722951521419173691425189137148708067282942265890080761881422577285976458823262586133318524488740415517971159747907119393515805756803642290426604505354638887134565877583880125977694332853360070462769309360734584499117646950000003483943083651847082342486136237732169649101575804757526516797504238828677792389436651752639001300858294571217981269042170888375091906938455514639582765063312724270074156663333385748306260386548419390055926058899334871064093501857755010525073375719065338614484301058433854⟩,
   ⟨729762662193465307340214,4,785404609257890243585229042339125906246543197177612303493380790487809024416529777997660263202060589376380314765810636946432393169549437027218687613741492058306913521013522915312151847328596104597288751670671492237779299833991410446723109898660327171472349701301322935080325159118403306432808924373049639316523427421625023469436221872444677004508688214065419906240048199386791703973077662778652281290455733863293724898095922092294482410983518094180778559123424069620570249427554527716863529879782608111544192632770610056074179278998317857292682972098405753675660921889329810537119472756220668471266538468786417474718616315396508916001130120436863914541602606935948948207904707932542547759514845959574401521614719959576400874007953507471958300840896024480837498829677637483612681607361050294104620257762618867701946154378408493084259017250652223561517254286403815405559966917271439108720102604455098165835854621464257397565018015291763545496483600715150154617317958927251900908946202841333662626434569280922895746259298508224111783818729460901317782464755099297994596704794586751750093785886900261476564390596238057119202410360205066976626740957931334419347147632868499845069922433862551393492621074710023044036143566195817862479728814779952873641759403695336678429704368278079590142310911214019070347865355030976031053062642792002750465949261114512⟩,
   ⟨729762662193465307340214,5,1596880823420696562709509588841910339146595678279047316887681347508696504895578923054485746101096206506081503084393960866804659646162551246852537440365875551426878905208352928870633973791806049646087861096220373287384362400858241906521768404840778671765261165238690170889269351221190842075245685477151398743050363931018541277973570264709818445347919102988801314431341898078963461348722483855316917080031957907662846892843537318194138956684170247758301044523945597731849834727693918130629113264115649920184501680376414609113302029126414370820858037782989485459138257945114670174750422257402204467924483989512256556919501555656093899094047106869396522508975030354571916977101632121426528582623968517882953945858069262613379336889049018627405883566151879966235148921719742662594513729757620361657315013082906032895045057349008965439843900454792947485503317115995480390369188080584343533501948801484236619628202500182098056206378466796454930966961524943246626007275076095138376573355406998578009186708417174078500678584663296170302218897579885394267410669307996064106108405461978297203182652693398115751253889775947764372860430583728083596662596688808794217217708908512150089858780063300804561385780799056176120330555908300319630611544264108652433204492618400355618049636871281347699220893316564528872785366068089465889035815200⟩,
   ⟨729762662193465307340214,6,-237816362399669306466201214493957223783434023750695693528694374455789967000250552717637041619023072854608715539255965705633919199285127210834894640214125798639859751206245022551501198537406744588128388311082433874216207687623780711161980819537438527547127999705612839874108953669901571718028767324727958196204547880016104215314579134097989647047077481595344446631421052932777271373125627143378777446754773418723858315400625119592811879308376980997311860219165923264443977075059020953461161604429032320714789106535136795890167153588271435230539644540048979121489577473379828201065775919705173760094458738658434134249463505468896069019696872668094735760594453442815121157084450683627258156885252119773387204502595053117310938743951385732283842506723946959885024239292352652249459426193399414880910192261690330605765095296796918943967919325462058267251820521083174606673040263992299852845983166152735405230820924094359661414583615252999606060439168950947600267200945861099806886657210459034959132498532961584499549868592003361281191846521393383487020470130396735590924920752562651934017789737363513326668114690725611502547152589042106831546934460041999814498451145744830037454434350515648918994586761713945244613856372897709756615712611533299660613266055380685050474286058953215777622904678751100005040⟩,
   ⟨729762662193465307340214,7,-1411604394668715475045268371357646034982154473157704941390647876380299042173571554619806362032177442659667417271937185525197742661909019646485701950464515335831847049336574553153891004225909201898131731827940903780189579474593623988136957939776113787562841248826222421207102435598431109351707421393529044959378108951268646506030048804281735761340303839549553432041528053736565029132600278976875736769372355432492020018356371726786845718791957963798758897466429251872078075571626969612927140925421550903346865158985103474804731060809677083242450157942371486702141367311311481114671204083548957342097237513049722020229489188108042451770550606231045848286196384304736005234307133321382087526283792791271677485180250373132846678270077622783132574307665835509081393838591121990232217438218773058535852026691945664479553053981283977111322183919549553748035971303706241823820364363013604025841002429393264753233089204881439220130564250623039370286956720938610841245215234887051058533226179681855118007552894975613984366027356343859492737944235727994778027766729991951476845190124145147611922572156410111426899562533258081700309645580126160686971484806859841294152556937686658699515451368112335554667274548946309055564849356904799821022870677004385155870762448061662141045317830592800⟩,
   ⟨729762662193465307340214,8,-108705109870359687077693011027886510366898604220923311770164882791629937196096790435209727307373424949764090319507714764512799107751640054615553717168656520276449095882450084805910400350177742076254054670794428229293892594664667849016857457437915548871941073256849581026425009698637382726609318470027959745490120635562684073636893260384200128263027457956402380948963144264319013486821425808946021706707412974234537080587367573850184262639599746338019661806377320046218562533918864348234299277416066328647816736801400628747977107682077809140031417874396572051293158926550579994106586650748629081490983947202952604148636067652473413249763725311894895391463823364108927184903183079512974901466612773286262097640908926959000221664963067460684666379079990325701079542774598244912443169616446553036049404460488722960689597219651316166924807829990962830378616436291039320151458401689688812516881579574026854039861776913821429689604730845103630147144986097878074410190938511479028508433292274024710651303179049161200456391131985690408396953771132897913921891254356565660501084403026350596724635855591723178804761621939439247553127550487857929463617454156378107771755188654539367494617301679988485835330864482339494190279003132803175559979156575139978547473920⟩,
   ⟨729762662193465307340214,9,1330225633648646426252769242470527530824931254105229575475507447285931423263730039481299700949279185967487514686656083053009881757548924577262511213213156542338916223645951010006116634323262074182018358700579851039910438814920478401885061291221318023426242857342295352574528256661288515968982551644725623937348451813125548034695711484553475825610438466965471305349098136347285294959702047760049993587649459744334970689296109063799578298043302910249054159346307124344611799458336100897140659879060964733846151594012981566928224476177997641094919968665500403410373809293080043898119170234486520737141818710920776109174276977633684429805761456711186969768180484204649203730488227246112648438805688807943063760096553238940676090363875061783875883900546739220944387668035616561719569492368773032596142645668475032981240538618450726754878273082314941131753140111052903400898248518801615947506455577224552443494749396077529701050551559962886166838673277707203678858006061109419608730614572163649286126947524672852685878534289706841900745402526034877215875320569823808271318375285663342541004286216991987035007618231005624053646693443475410176679984888220032797531431066592634864164127420997226839209012778959118566103203323914939383680⟩,
   ⟨729762662193465307340214,10,367190071971958127900971452723342914263652949685840279565230657266154602941239735889352425555240206414446397619695117122983527146938476105288095085319143670693460974940228054993790120899250854216451260290685019346728363834550422458537938585128444405704269624033083600563128418608070111347741795616885109915574821010402808907469732657314536432389357302628289471524643106846183748139718886550051656105598294356156305517596266212323320521591572667427202701486545513470305579353379807947972986916355081516584663434424836056810633432760277511429913915548267838784093762919319890738209470362499348025254388502409207472778922424314117624894086786529236837336447135892560823998980018750348153385538729936960581508922782161035218029724478977758432206495991642691058120302979034345631297295188758421963352078938521821736441920955797477991746595451436073856885114034857996113535730656271234529480831405823083222992056278839082336535589585272973716333006552607468186193761773495299497395581153758331844238014967661021206215175326454551674802339604809435092323803362085948428489744691280030401712517432666961223069124656462755746329820473500258489446242114329248754834314199662201998352822828442071993047916695232000⟩,
   ⟨729762662193465307340214,11,-1280316419696377499068446108781728662263219041470715650944848885459977679984418420312247226587256325404669710985736565300161114952057915254850149537232871774935801985607489744664026526953270066526253863395975741935991581385902885348386318877157949285485530245660976330837407703906302342190380260074903998901673570898729734879971540817835720906106989901948750906036558706266670795352433467321195254612463119721228259923608092342964952874709884049028775355485133216848331769239441066394582137055937552976724921824757059084251766751123382467782669999918965627163615318628672257957947929857531076984040179920123570847324019105827319452641968685538458106797682357621936052722340359055748420643558178257439912455553165288967526627298670814836633667617560177901532837573878348474795715372367980699799179692515493013047208459194506757521709647344695164608193658113761800374112391525098208896277696893332564215236791578572278599649396483412727585046236803791008354191326126163175179477486288478500035307858231752444752488920982787805683850631333805417754969352648392005343399567756568481385437386424708059210037901063267711034235950465333131072390476660151754923741971429295685555538937600⟩,
   ⟨729762662193465307340214,12,-611817616398088538786149265281417082974483463509661703431895987311859270658389275748917618359214589693489189321349580724717160111907771972883048778983483635952496162896938027029086713520424578183685010725249098071421447722545585517510974842381233908055538396569197235662703763754442414358706389487259373420107184486357457443794325566315553345445379075702415101740500834804582563911909490715608481582928105578744456802847156307626963930285696742855112497225654721169311704587732330844492590561299342660870758950701464750376705036680469944605084860734678471601269397587050625346180392171195573744984217736985777794848159118271830401300659326942008080498743646353844576952269135670095130139559198135283750142356224059361300120386302758146996456913971901113829486023278863865489039746983987709466701048622185991857713422716216799775099237932362813681259662167474264902576924283865970459723489053897897102291014023944485600137695221356627584786351070659127029982870879148309836125050331748363588049581596589572979397538805792797174442648055728268823729020646417992742891534712710235731406335200846687160304696447757220858299663731933969773108053836117625548800⟩,
   ⟨729762662193465307340214,13,1257097514584463191982237678174495180522933867482085877346407677553468953255247849656349505711632098419602692664916860295021361085980941479105733879058178161664894941706711767652295153657380891846985093094030287306625207501492783081917738807989328556945783433844397321366486169880082967792351448144352204701041575382097048232880082007501384780252808799068222533089183652992476506850571685057266104813080508695275696434216782633464334380469682359418860096229923536075408394034970870053724925176425508451796424241817198299979817754759198942618132847434498849724591328608842635995617070134553544252977892310233837510992649159478382021981106642885619585351563476560656763083942811276128650193622866982609062630183621021330122787162733449970429265288721698132898637040161158506285888025327533078429959196623828682257187026519007048172631419990018230545287802312400349643734788799729109396461432512419502829624843922449845516874420246702267529307729344626288094219997677666520159076920085746305216901877472260293582652719389452240207636783546565328978553580320779104293856259432581986943878753390374029198696923258073697382081535560012800⟩,
   ⟨729762662193465307340214,14,878783964660217254423540628022134010888941871488735426140579351791877176124008482337438805798204951776135624248449411674525474579474154250074374432794174553003130727591235757581867437436073502980465618550284364077009324913074500228219253461029888154749572494432249711943499149560222184358350624151402313959977193995330046988025855977096613516605297314114865339187701477169986509462826022663382958001813616160613335925949437615624841396885967923959607055654479842554317017727581365118532486765323917686666044387673833733486298428227931656889771621310980146807717898430842002866170696287951848227950200678692857740334485756041950167461341773473802281832331900160105988357446263505776883842146205585944678802736293163592643660314651049317969419502852317252888438605088561052519254632727499294951891956420441755821206181253149295632859804172451884891265944955047842592676950172888224218578093325735620368817540882738520849085868840317530603055990614874347046568420434901804413599407896590192973611227480510072482874174213979715698833904872171115986314824360079920613883109898152596731219753275710300841529804800⟩,
   ⟨729762662193465307340214,15,-1277616669061790946099030603939857670424646719543705868241599703053422530537280042091389895844367628171702280518817935656489026679862000268098614528050502082519680368418814027215366721250768290304806492374361734920604888857756285658073949113028014116628009286544073801970410636458072279813485957325566576278426627526332074532133239029874075292100994020231933205058344560220764617209639834356232540359032400071747692188852452909667607509497430878826393586678641198099147856570673557210566450776330728187479440521037677440676323104884333856992459151884475513965294992834356417670422190008968030376267455537576503638830773900527415006056925323265030033285011131432015597024159443789730024670186742824774760879602576381036940035529909175286608839586783634625237801177437391596480212787270120783215800267191455374480848070589026675344554531986768480900432235238058951168939653551893973225677209134880814423849470155307526912575876286996216002264938228928305729735015540826452736702396692370099675927600178447301638213915474622957675458974527489475888966101870590327830922010843714908160000⟩,
   ⟨729762662193465307340214,16,-1201451521177207567120013508783046981212670945343120292223348784875606106782562919446473703437080008799684317424092094575752696425903212250782461882117452177118399578233893527749709541480789857498501802759722780437910790918100232945286536063365291832349572078752736500176849235603844928233557324708751710641537678762558042974146616827996914589405783796720143604697785684405862613199971510322377214120325110884815746036551605286900960036397948683585761595553307512643031578302185404225796642904542329472826370486808410329027910103589155339140892848776959046128627451035980484886434055884194279226327879711048915112774528062681526659404082540731625880790672018374530517301129400740197391107382404628636659102046645953986189030981994153087447541010594009175320468861406411510699817967912458784083786390371719945496884562027741206633283253639779831595063508495857367002901509000784760752571563287619612092901301285674980906783274657327674987669179574324978637635051217931134978472026533654123599933821670572512050458854909697281553123482894152784293851446444032000⟩,
   ⟨729762662193465307340214,17,1362078110578971297516286494568870677600527663673627811478690874780276572392600591176351998904395401902300166462123821732161135546177862150795789632380016497775555499482396497873746858117762292438224270651953958235256581416915510778124554143549373300693913274477425732262211459755049171675491299547642917336242176058321989263151352975920468364681685755250447323143717066159333050997262530353069354132392873650873020491394550932636120442042372622810404399921433669199625218325800126293424755134209434495603207190673834512502514508033913219254072724282397421091168086458283776471290950335004761244015334294342809709556361532991617565908073528632938254255301258089486554359912241606641707861292925595950469454828799711398209930336186968947674860186554817372100022523882891238152535405337667607086572221413312570374722544464575190638364924797199479695966304969115129454809827122119296248842326817044824877311250392504203995031471906702414330577206759528959587667458642715162481485582269231515387190697156076001358288009620183675238297600000⟩,
   ⟨729762662193465307340214,18,1629446248897941865342422780587102952336881688094396041074394504403960869841163121680793489819436752755987948574773158102002429946115277528135535112027328388158847435187797138084242169477586602000656018908201528687622150805712054843792428118710886725601557980490283277789096890014641140404755863616865072797484229745763178587376986074388800185830232744856198033904121353749813808281212205875049656488389811317290594646352049919605228522239570942685629010883475068687289756461341220077934839642982116874979925000056869593722459368053534477881869762936148350067326769460292326709248905357647438154702505149502509297410886750683969834422219255818462903847914128263634202400111224174079825112906255764970549607799754570867531699092242220073669548383222172935871193591182363128518979250337665560616138893556117469201695286031637447122999929667103167752222859030384303461364026224501971875975503629568542276294882170254771568239690616617063667863430632633735716500134691501478080878170119319648184181086588435398656000⟩,
   ⟨729762662193465307340214,19,-1528000265646614856179484087862658676162276535292066217680827736892042886819729609248436090651953631819757406608648309348905393325644808293855951078393158650410916251652349676077423809670174069339047986720971044402519323231998469775014532400036528912814877166997723884733896442017532511805103061043822220303878697621074285456377512051120181060311080725734652224066448743525994561006278767068994732519314884041426476784543930708145090032425475831099224623633809657026365906207820521217435189548701670843043162448201145259083264098191620998731546537526800955065447239932799072300708971092576685334695598671135168705385408657991400410516945433068942799992648291970264280603701342662775725580580522420019851457381495908841170951345657458950677782682048286105719345023977020123326326355529784865541135910295884047465671644799005864831159300548265746781660092574414981037955413101908121356885914822119491759022255496735385006139803758585707519311391177968683987521056306422890002547286908928000⟩,
   ⟨729762662193465307340214,20,-2226489222243071293661508219712556096266766115035959829509874902903406196677856373614399110340754888129269507624285129808389508848128032721916150404151043974827841535899319014872891767260842058333483459587966763220001651556507265025680400742216454991823984958032711246047686738167141192200508676757505227062456569674702754087781697602320428873999682749755343385637948159921673901817442422837237435921006764208719164549586552320910846296704016848944702068435076569918994846664024968037358175615198068923749682137406787927905078754269443668434869317487262637543665755283163315896057324352805803127738328260781515062004919825338679392624428601373911329803676467748534490298852334925431506380184158792591337664636786991505898508947119551921076668252545774797454327109533671580716703935310934109428316088376270814237974024705558297687008462326187018311460278205056756849271468511301948926656871399777921367576367032340933378008982344140286048298586988969131874713600000⟩,
   ⟨729762662193465307340214,21,1796162852249470183766348640737592281473549489579999784028352366477421718996107825235072691520398897281932700441976485630388469366748973471062881329189961557855965487003682693334303778987350803828379845530942302902613166274935041793907412816763999810010412035978905787156239833083196026741131450755894819722875737917705622241792906583848110740728246250325296389656615310853150108836907022465859865263835008687359149760958675209151738084759630527063564010704570561051516870771294504614547564428564723378905003599521669199392527148667526919733394220251265360294093002222485071277430885016636013954508751051357691627339645130395353956373907783478979995934896156960547019113337707138183997447242688251262933369581431072010157267215835478769429866708361181444462201000994588296345829123536782292788320785000998786247529776336390292564651068548619133700490383764659213996217752499801497901708573190912690112939784333102316609258634311086571520000⟩]

def block1530 : List Term :=
  [⟨729762662193465307340214,22,3067927412264464967536141783294553230888584169561799067964019825200329192192765320734767998271816474795398405987653696954126245015596470857899402198159138785243794705606481930592947903562837767433416769432634784761914194305318276680095647326620669329178165861299732141747329088513497246604211250085517744049429238500098365928329211747863593943347380186206946359970077722508559489196899585451529489173346079300255143048778155931656268935184609739923838366310772605648740198421903426577151525681745431077325203348012021043336273754966437518269118885866284480097336352252120635609691486407942340558885471497011025942704149851678130323476086106982394688505025825975527104121307747811165966247913100947679038205549648031211723137045747173080116940372342845513603905107522104424256399343276357659651723494159341239562597052408719219911906449152396735350760998036428614339176260692650118657942826427877574824019168788480000⟩,
   ⟨729762662193465307340214,23,-2202368256433755764503408619907864075391649739674015765571962717974206815926400141524299948695905011668005392276906097896862099766565212187112551360661440162304417112474607527079830005118655277353666166583170583794840960280363562025812095081975862211247484223512353476174655006926262155971746758405194523259271506862360338820811099771849399293045117723823970103634150896108496333161161775807784181987540438351252169815030066744962013162256950292345995778871810452820775842934211057103300864363426581419888210322844766934827954591447501274096047811451444298776647246557505936403720774821483659581596514016573969238120190573848633613877547861938634807951652148467474772451356109745879299502367815820390530978600822813487409729565070427732810894805244515054032334564170600701915810676586571998837919351602071257089968540092522382797823873499523508789810278369104145244773301030832343339827200000⟩,
   ⟨729762662193465307340214,24,-4249782005353237763431334368485659035514732252437735789849931350972691988762596356210221208106690866753800581853428705245560541373549013080927020705342933221394068012133394603800677227734691293166076891551919187509555350803069037910187556897278599237973839761789891607306297494551729311199704922487930998801305502689180453547401029141757112447202436237468065075622924934833219941980133742045016808817752570293249226663162301479245818194917416081027213255710968034991277481291466311871229853109579315931090582476711876269900640494750030783485363605412832041013956497821869254371722730516283840932010521117065850698676113803447195931762868155981439524298067743067065837715252995600157245517094901749680160632828650000426642524135773744866239442817886580601795116477821168679183040848735315602638019646750090824073245618274488648743262045269365745213657178722124431360000⟩,
   ⟨729762662193465307340214,25,2807602110332122258082059331498008274775358102113710825604004153673091653842768280093836506785383930179680222576213007955875579696937111204184163914463064725119062373864889174835077823243376965991035617960166353848139733139761380403641173645402675913618997193476032280765618711446741886129139214262577200070588366591193117049884411865028335431154176856381143589313015227219492868344390250510978516850663498624047611157712333593235298484873801180939714456064502264454703937502725342161612703700431588942048409362076366901825364744970000888755670278182153738639041544800303250152974643494388459692489699813852604557150710640386838838428914713761927611733402080425974419347466799754872920544319135713010473639220187973842088741987110322057549931682935407460917246882574183189822329328810673233852664045184252312865846694834002073617871667200000000⟩,
   ⟨729762662193465307340214,26,5905257607867598264083285801312115220113248164594028866819198380928951381658914392610694444283639466527847059116166645565550976792482143183777807621494477573325394547307375821279298416224996075221347911619874253634755023572706631780088770461103489558011390337772004338001133163591717709602100298262552987377594817090933249914138167143349958560053546192848108990400067061524649270687088512186968036115167697018139698856443293638195261363564019374199975073379366563469859052564413150152324247251582267161936533667373890646751726291801802745317846563881444764189472954320203779990922387719443543561106662392993196961126809886468853966993719668428772796863491793865422529850012109764485296776387971466127989616392315147618374215589780036275830901514937070783820921034966818986939937284352875066061475168742422268870656000000⟩,
   ⟨729762662193465307340214,27,-3705616126543079740430100347486543870471900650866782817050820123808056855001466337202117052731116986373727925828242495179917508104082234839933575085623169682919590929318512750201345950077882209278396862682478123971676133265956736322746979741077455536516510330969314142588515414383256332416288243078447954363697526835566963712739091339279275506004603512985600088611017988500236190567057523519352213325837265846239843664119269088452464186510402921288432050218566450872859219660931812046819220009532778177585382690400399260950441352711768881469453993196448219747580457801916456221942306283456182868677927808809865141526559359882464848892863851130029556558299022313578805529495810958275000557346855264359804707186276320306461233406602131466612385693073958979879617564543822148357075405619068928000000⟩,
   ⟨729762662193465307340214,28,-8223279948974295743043957226833660032063696962970635756919219404898193244534551999332464520842172087089172489888685876470876266184804052098866156811560535531297936231491945932973879539468461786535141684474695221518204499056674600582220513096168054797656185655231155582115578339399891962702594617050528156916332907780612274643978872680439273931494448657693518470617501811854637747651626699444501255664377306802838052027228334660547167896426978835472729516358030472157688424901234919752664747892560477179776327565541704558113987328147490719667725343711172890740245382295837782040628427667722365358882731960501019443213594420883484693831108399160328582909281628260524238509435797108097341789750711299399311908121164747833143831911475985910749234306898217112647344062464000000⟩,
   ⟨729762662193465307340214,29,5032334496239215890923605084215340213110855182839063575808231842651531629593380354464263880432067932993035382227598263569186793412040806840421684855003518525773636667749821635922754909811693888521292103894585534143375777107376560008590471074267462642040775884521316629435254929980267793666274951285395014819883993068637522505028416513801004053589660378980992124438599202879481778325176874314463373596286219641670789413174181351459293675720816568008214635187869551492465505699999326555558293719099217537584994142530552034879349292083449351539385033125499056655804037870065436083416233856074362973038415183802815386550857712637710702930326546863106114228993457221519312462214900379763641836373783501112509210236857501153494175963579900095365120000000⟩,
   ⟨729762662193465307340214,30,11470635031435036113207943299386258676187428105444467889588671117153597568803588132615716699677514066681378983671571502233554044826544357454359380986913563445795728621298082668436352719958443553373263399956622123813702531659342563934039642495541528062208454416811539902406717762559133873534890694450650894265759349978868981548723794907057660245033944218911172984677121406591120527068806753954030220409657833255660267034845398814756534230997106641439928107275198174993666078106454466590996607278159946212127641153178692240299745258493476641839684693558651133649354718010249499272911072510988245735863643916085514841502254339704482580630973186079025366988229832588276395317146106244254881719681344021863023400589936558080000000⟩,
   ⟨729762662193465307340214,31,-6981743529754875236036456307403610674778646739277194543793717288857282583479240362734086015318015734144208801583554600076804333373005457586767563490991561450008332505370458733889273138188602814210359006867251919825685513872159365205196316414522893235644083297463964729207009368187169198288728366362323171969521884817911266803152704395287777150834982762621066102164025065009774228351575921035020343025185985841821635075978401115839401559608385878374052241833886077535200358688737020807643914883870789733843523506931904770520905132120406333941028858844713839965838723201466784634527715235898003168151689214280703130862453826424077195158472516545611339668412255734447414193801272840641603074785280000000⟩,
   ⟨729762662193465307340214,32,-16023400733472959345241182274771191724966507687861191590265079732559264107789196659200851185337049492884390216121232073347602517274993209352205957620473848199826315093636337094305240780398521332881951056821474426736751456582108271768404875271870300192393027807880188892022326873744650891268361601071458102042661836029315485399044844315416224372444354160982095067188698801084831913803556517705033937450524400635872216711579982013008458460725785169557653205407075225899812116039497574018226199515028282088367374265802903381331155013161412715875740889426941508989563550070712749218820688278952113368139059029588495218843325325817791397009877232284069974381967757653951119360000000⟩,
   ⟨729762662193465307340214,33,9831088286884855360859213045100749090813566405275709871766384613854546042815822550617667721387206446906123198259061995023075886854474500902397085777602836754290245624870661108426673569644262462506534670135380373294970775180697292370919910006118200632107884677980505833579323986066751405273771459933399716284443200084908945155460131556650863890082006794262432852109458172952785730239357586927535766393132107165136176188339372298885511298217548200263507142649294608118960195518930118238931470131065975130705031054176246634539172868068837322125062781350061600840942315982132080352796114546716997563324286080646248951438443270145087197407529475768320000000⟩,
   ⟨729762662193465307340214,34,22413254782478067290899364713538984207714138461774205087376008954134228781141917326533093294691453470844436743911689936214403357119038403985233502681184588525513141522362006207549141636622177697417993101841967092100572130232860769561262930570617998630249769700280136357989670119330527892513167567987276871504786813664836908966784282887230358226758018460987245457472803388376270973974138880997676465028846401473875633197309214721742729210270391545980286586596572792265552290087564159158929307717111634513751278057776160939898683318035657744839668846427089987463312517572989015733837252875663021425196516887747448469056389120000000⟩,
   ⟨729762662193465307340214,35,-13977792080640710255747913500280819374899658342982636928382669670782642567911829474832898240352841640104601357914017386227472834123778738911373987695475881581589452168888484687007297941882307913134307233965425286908805794535012934786263164110596850578806064902110278156163843034424935760415901443658976728755080893225153345713375131667718265287699782927409642143745021724503174092182107485341187484464145209190002033916753106077071163627073482427095034710661634724170983822950059548562065438822989738039152529089616880291703917107435156434312353145989794587632166247241749664563455265281085643161600000000⟩,
   ⟨729762662193465307340214,36,-31394225648302400563252217954829311725778890353146826519443168564878168704627211104358103624984338113541164507926497422338124452414218112175849614943647297814629454268109970159071803672202214227377442371906443919134861932081002582702097781803694747016742296814267932341526288740896175206703821577568110966224028433907199362478648228318147669585002102517873041963021005348513463658885464000831627138129079057834446736878909598482808219194348495158659464392463072454249626506747955750010698521018106271005190282098053538586266355242197881926800784364870457448118524517443174400000000⟩,
   ⟨729762662193465307340214,37,19992162269301794017065962267110500641363682633645129364884390163984155505539785544381075366346936053079128004656890740785093170353332037156950084038272057656987025354772937298619841773615585873405028995023077789147992109717019378927119990875836364072453866518556314394782463789245282959091765588644549967986613507001499576642671769509209580978629580911582727797300905721056098651492337036033421898236811641178408553725860245632783042671345868560745116233474430654733975901225604938177105739612196014688050904035633410901835435033669710932073460531200000000⟩,
   ⟨729762662193465307340214,38,44037882932716037242990110329959443603186223273630103842222394942092337585405109472704031898247289071163226271838041472064430204334660733540005890871613572226066720856531127998459228586039319921594186010732142218893255062139450463338022028505322421823737549905249161864039293979311056100650698820607162744630180443285844520736340186058927213329823154782231963601335808632947773884346329762795720367805052206484599944159050390650481995828286581872444456970959998701526045518120658879201688620033258644212873015938624673703526400000000⟩,
   ⟨729762662193465307340214,39,-28692724565952747718343333182756973180552687968504781676269540848266934640369564140704820293517663744032675293363215038036954701223204372438982997989806690818580003867485451047848007357772723590829737025569639148824607620057480349354512107110257925946790368747882664052331194882018810031635575824556560321014748537657555113344622888734647990679014600858942961426732854527216444140107409941477881339061765606520837390913231946567068098659787766915387990849391267356769364284727518565073128804823387340800000000⟩,
   ⟨729762662193465307340214,40,-61869346471386960751160383078175076587075019500796121522048854468537158937505113090825944166414841499906860461408901532049820746601605361032565655570670945379340125204499483108148283716191949154105889906127570684136107378070832200868606623337057827888672963140607626581631217728823581995270979561837990459091678460897621874055659565032108166102149878790627161437985530000809435461707048332358667728314362640826711246893876956431273405740803842859394239813846899955356642836480000000000⟩,
   ⟨729762662193465307340214,41,41254478197591588543120359161065966922200589516921563517944090096194335911381967044638715295733689579639419114151671356432843908118693194278864434261693416872024860831792832263834892392290904909556665498818651668115686446298603891408095857828375978780484656162242943155880874308230619825864090790046822768703804072023099687107705461667757247828515993912883937182015451748414703930917093656763162394046671019533225278807409148491906622952299597517553664000000000⟩,
   ⟨729762662193465307340214,42,87062247982161742484131853351754701970426769059115585186652115961005655761448722827879219223559288307075145076861432307734425643239920670712699536524810228708083475137345948345488523231374473482845693078562428176944906361463971856538654713212846065796501251657149831926883888898401915390484474481181943900460498466687630826655642480390419885414013201404859563993650233201497358243703769415346343451338144371963935798374290161664000000000⟩,
   ⟨729762662193465307340214,43,-59364920470557881829793656022091727120009132677071293920409791803375091023258079146539173308788001034175460475353405394793014628538498312647519573706354627405419771687447373420974052638981521554508989418272649855325876821249709348143549161487770808796098158762276003772530374575466610524983732694789237771898430697548750340389937088809466107006196477468684737151588121097934862981400475907613101735804928000000000⟩,
   ⟨729762662193465307340214,44,-122718602006899788780160698232886284109634018229335160611008149518132338689068970807278104314747730263960761814518535061036688580475555848121798752081581644749913113165122311147890202484937067735627744374990603809133679158854306852610458037807863312554835623016835320885452519031590578095019015096309664971484558423720394388319584181569770370762206898573402292055727583529579577344000000000⟩,
   ⟨729762662193465307340214,45,85449207217745660926982977640074701284969433400394287821653869342408110796011309437388709366064552265005884917969654444581700067143235118825495596450516927544649476236169173858426134649723411126131767027253794217980487477380190750725234721501444616127837489016557000927668811627813374760370889452278365794741126641416791498739266597410629880675265423605760000000000⟩,
   ⟨729762662193465307340214,46,173270889792917311124176153843567439046458444277386148579739891848218808112109955546494008032266094616790617467122762434605831110055709626065995368516440673733664674877836255133905786686664878525727411405097430016769874993074429531117627432779720445194437645395244126854871006046719523261387936376747216724803768461557176544798965760000000000⟩,
   ⟨729762662193465307340214,47,-122995322811943479176061409027941878987961101015656009259017347499300517542302055094907503202174751176391931376707994593642396696782833364563823892483129656059971199899981581529202029711076966889104315421906740827737003007691734396084473857587719756408987122636054711537818736453782007378274958527491389521920000000000⟩,
   ⟨729762662193465307340214,48,-245060215992897063881708903496889936645702770639284743357343929587845254237733134029456872300363454876902398788721536839797249041556131280485724582491751084826923060081198702389206855697865883374056179986474842137058440921749016314077249003985189343243172880778342623151357509836472320000000000⟩,
   ⟨729762662193465307340214,49,177024009253031578509865079770938804396384560397402894217848179319825654760765196419250265872678709938821911271204888415268252422522027604439357443937110129545722425535088088936691546683491243986662074885280925653753047888896336853174646379861531642202570096640000000000⟩,
   ⟨729762662193465307340214,50,347168881881447364301391151273421254766317503696674483006334526956984725304687536353493544690494663325224129330728200585613114396839559343560572970512576675683206063182207863768355625927723153988415596089691502838608768174672851238912000000000000⟩,
   ⟨729762662193465307340214,51,-254752803404516148968702976582650043204015133195659909028511986685032842897128866218316730538772098632995544335595868714445344103348335209977593722093169594703189728359404405298757500181222196024881508232724480000000000000⟩]

def block1560 : List Term :=
  [⟨729762662193465307340214,52,-492257399949196115597635712215093067092438695059779330487468238910252692759635021182154977614291407112166020860200580392297563284742589423460694211380809324830109830324640146250841194496000000000000⟩,
   ⟨729762662193465307340214,53,372986856919178972692696141108482229868347751318402150656768215142119891721532131651730879661569275505392908993953676166243910415954300136775266571634760413609984000000000000⟩,
   ⟨729762662193465307340214,54,777189707110633237027267473120434890217079023922153135486462020969390754278771291716987040114819051642286103507473183516946883431278575616000000000000⟩]

def spikes : List Term := block0 ++ block30 ++ block60 ++ block90 ++ block120 ++ block150 ++ block180 ++ block210 ++ block240 ++ block270 ++ block300 ++ block330 ++ block360 ++ block390 ++ block420 ++ block450 ++ block480 ++ block510 ++ block540 ++ block570 ++ block600 ++ block630 ++ block660 ++ block690 ++ block720 ++ block750 ++ block780 ++ block810 ++ block840 ++ block870 ++ block900 ++ block930 ++ block960 ++ block990 ++ block1020 ++ block1050 ++ block1080 ++ block1110 ++ block1140 ++ block1170 ++ block1200 ++ block1230 ++ block1260 ++ block1290 ++ block1320 ++ block1350 ++ block1380 ++ block1410 ++ block1440 ++ block1470 ++ block1500 ++ block1530 ++ block1560
def target : ℤ := 4103781957225154566209597054434251857438050263112890056497048678810129421334636306551746060449284830

end BarnardSteinerberger.Witness.Packed

/-! Integer arithmetic in the kernel. -/
namespace BarnardSteinerberger.Witness.Packed
def common : ℤ := 8459186303771933270031071135011330564571916235200
def lowVal : ℤ := 1296494525926929612242688367087251163849670073469598082321908290789081414114782496309096521048490171279433428126120083817945744126945601203662338277543644172785444550499920392553879398903801456741083191696487830976358470649377454589514872741217751669561142162695326664885064669084656165227912334314151231915844198203054169584328343736087202903358432980200998250565901614184989869574083070174003154940670758632561772720458283574898927413466937366204197737227899150363765725478241251552412082867088999660650031380569242787919628688837022827779372954612418622517277019942770187216218436221724572849354930057312745939845933129468519771011683332073553414202464809132031737245542561829760609324267890097144438091190441168321464648831474244863612040363449835406984493133099396424194149152872840519010425504074663020177392393797817076654729364949158670877254684842949110845356728670743015996022326806140492994203982208302829347010475328025104737232286865461438599586952769130278658367597860073260494572904858041375077698354050427297226323257196664229431669051544330873698301912685820232066337370155607053534910113068227042381384970302741067376949519980679377003953692104142499469126551678899632121612910181914971435832528668330123380013910140489299308439472365895063240472937772470546323162976096045285755056366811049898139285183754722600803869272356977624024201511058376496954143345409022398801088790515444173814351428324844111665469105375319247201171345013149945163793437450730537910763507782874062748696390685277476608145499626242491487574454182202814842884209003186659907995807014190124733246025389434038492192014741802184195959523938412759605435524294053884982652500333889023126734905078049086502459418845107274166098164439599344060976703693390951929750142353186279040667951365146151529777509871284354459437007563356810500469389180279882452562464131604587740575413559019744634659358360720566981548235073036941538516879662854910953321336067699794243753512833864703449810865118490354549070349222179666847267250649207324920642932301317592865489087715587694423594553430076701975209508423015916686870879564998606572063623286647082394394994720176757933223508263202677439624002547686066353310224622372935649571392312084636927296641486175704077824953637750854272616015358783479173921276501113055325463198288640832406060520094200889439706447793217803022115195167261934716411801315773225283443689327260983064208565916631955899529659963832086126278925818880317414570651512471677896236779824380151315317436038486987425665125498236920052557121756503716498749164511709785091135687585381557478641648985193189879221349460415191446586265131912027669402233784945058566428602377705101707065761540084571101185310713242437485242298162178475903437004490586457220970686935956693606476441200250703178677469191875830775331733479395560294147463743418471212439900643660668113437078827041262679976684808911855949186132020065411196531553893764561902181162479247998626000539490485873216881232240
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 200000 in
theorem verified : approve spikes 109 big (big * (factorialScale+1) * 65536) stride atom common lowVal target 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by
  decide +kernel

end BarnardSteinerberger.Witness.Packed

/-! The resulting strict lower bound. -/
namespace BarnardSteinerberger.Witness.Packed

theorem high_precision : (4103781957225154566209597054434251857438050263112890056497048678810129421334636306551746060449284830:ℝ)/10^100 < value := by
  have h := approve_sound verified
  norm_num [target] at h ⊢
  exact h

end BarnardSteinerberger.Witness.Packed
