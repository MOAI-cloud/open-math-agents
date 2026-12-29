import Fourier

/-!
# An integer proof system for finite Fourier upper bounds

Research contribution by @MOAI-cloud using Codex (GPT-6).

The general theorem `Sectors.exclusion_test` below verifies a tree of
polynomial squares and the constraints on their input moments. The test
contains no approximation to the unknown moment phases. The angle of a
moment is specified by a real cone for a complex square root. In this
coordinate the exact minimum test is copositivity in two variables.

See `upper.md` for motivation and `Upper.lean` for a numerical application.
-/

/-! A checked integer proof system for finite families of complex moments.
The angular variable is the square of a complex number in a real cone. -/

namespace BarnardSteinerberger.Sectors

structure G where
  x : ℤ
  y : ℤ
deriving Inhabited

def G.add (a b : G) : G := ⟨a.x+b.x,a.y+b.y⟩
def G.neg (a : G) : G := ⟨-a.x,-a.y⟩
def G.det (a b : G) : ℤ := a.x * b.y - a.y * b.x
def G.sq (a : G) : ℤ := a.x^2 + a.y^2
def G.cross (a b : G) : G :=
  ⟨-2 * (a.x*b.x + a.y*b.y), 2 * a.det b⟩

def merge : List G → List G → List G
  | [], g => g
  | f, [] => f
  | a::f, b::g => a.add b :: merge f g

def corr : List G → ℤ × List G
  | [] => (0,[])
  | a::p =>
    let (b,g) := corr p
    (a.sq + b, merge (p.map a.cross) g)

def cop (a b c : ℤ) : Bool :=
  decide (0 ≤ a ∧ 0 ≤ c ∧ (0 ≤ b ∨ b*b ≤ a*c))

def G.bil (d : G) (h : ℤ) (p q : G) : ℤ :=
  d.x*(p.x*q.x - p.y*q.y) + d.y*(p.x*q.y + p.y*q.x) - h*(p.x*q.x + p.y*q.y)

inductive Zone where
  | all
  | arc (p q : G)

def Zone.support (z : Zone) (d : G) (h : ℤ) : Bool :=
  match z with
  | .all => decide (h ≤ 0 ∧ d.sq ≤ h*h)
  | .arc p q => cop (d.bil h p p) (d.bil h p q) (d.bil h q q)

def Zone.split (z : Zone) (s t : G) : Option (Zone × Zone) :=
  match z with
  | .all => if 0 < s.det t then some (.arc s t, .arc t s.neg) else none
  | .arc p q =>
    if 0 < p.det q ∧ 0 < p.det s ∧ 0 < s.det q then
      some (.arc p s, .arc s q)
    else none

structure Quad where
  a : ℤ
  b : ℤ
  c : ℤ

def Quad.plus (p q : Quad) : Quad := ⟨p.a+q.a,p.b+q.b,p.c+q.c⟩

def Quad.win (p : Quad) (l u C : ℤ) : Bool :=
  let v (k : ℤ) := (p.a*k+p.b)*k+p.c-C-1
  cop (2*v l) (2*p.a*l*u+p.b*(l+u)+2*(p.c-C-1)) (2*v u)

inductive Kind where
  | base
  | free
  | link (a b : ℤ)

structure Band where
  l : ℤ
  u : ℤ
  tag : Kind

def Band.rate (r : Band) (k : ℤ) := 4 * (r.l+r.u) * k

def Band.cost (r : Band) (k : ℤ) : Quad :=
  match r.tag with
  | .base => ⟨0,r.rate k,0⟩
  | .free => ⟨0,0,min (r.rate k*r.l) (r.rate k*r.u)⟩
  | .link a b => ⟨4*k,0,
      if 0 ≤ k then 4*k*(a+r.l*r.u) else k*(4*b+(r.l+r.u)^2)⟩

structure Row where
  limits : Band
  zone : Zone

def price : List Row → List G → List ℤ → Option Quad
  | _, [], [] => some ⟨0,0,0⟩
  | r::rs, d::ds, k::ks =>
    if r.zone.support d (r.limits.rate k) then
      (price rs ds ks).map fun q => (r.limits.cost k).plus q
    else none
  | _, _, _ => none

inductive Tree where
  | leaf (p : List G) (k : List ℤ)
  | fork (j : ℕ) (s t : G) (left right : Tree)

def testLeaf (S l u : ℤ) (R : List Row) (p : List G) (k : List ℤ) : Bool :=
  let (b,g) := corr p
  match price R g k with
  | some q => q.win l u (S*b)
  | none => false

def verify (S l u : ℤ) : Tree → List Row → Bool
  | .leaf p k, R => testLeaf S l u R p k
  | .fork j s t a b, R =>
    match R[j]? with
    | none => false
    | some row =>
      match row.zone.split s t with
      | none => false
      | some (z,w) =>
        verify S l u a (R.set j {row with zone := z}) &&
        verify S l u b (R.set j {row with zone := w})

end BarnardSteinerberger.Sectors

noncomputable section
namespace BarnardSteinerberger.Sectors

def G.val (p : G) : ℂ := ⟨p.x, p.y⟩
def G.dot (d : G) (z : ℂ) : ℝ := d.x * z.re + d.y * z.im
def Quad.ev (q : Quad) (t : ℝ) : ℝ := q.a*t^2+q.b*t+q.c

/-- A nonnegative binary form on the positive quadrant. -/
lemma cop_nonneg {a b c : ℤ} (h : cop a b c) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    0 ≤ (a:ℝ)*s^2 + 2*b*s*t + c*t^2 := by
  simp only [cop,decide_eq_true_eq] at h
  have ha : 0 ≤ (a:ℝ) := by exact_mod_cast h.1
  have hc : 0 ≤ (c:ℝ) := by exact_mod_cast h.2.1
  rcases h.2.2 with hb | hb
  · have hb' : 0 ≤ (b:ℝ) := by exact_mod_cast hb
    positivity
  have h' : (b:ℝ)*b ≤ a*c := by exact_mod_cast hb
  have hh : (2*(b:ℝ)*s*t)^2 ≤ ((a:ℝ)*s^2+c*t^2)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right h' (show 0 ≤ 4*s^2*t^2 by positivity),
      sq_nonneg ((a:ℝ)*s^2-c*t^2)]
  have he : -(2*(b:ℝ)*s*t) ≤ (a:ℝ)*s^2+c*t^2 :=
    le_of_sq_le_sq (by rwa [neg_sq]) (by positivity)
  linarith

lemma Quad.win_sound {q : Quad} {l u C : ℤ} (h : q.win l u C)
    (hlt : l < u) {x : ℝ} (hl : l ≤ x) (hu : x ≤ u) : (C:ℝ) < q.ev x := by
  have t := cop_nonneg (s := (u:ℝ)-x) (t := x-l) h (sub_nonneg.mpr hu) (sub_nonneg.mpr hl)
  push_cast at t
  have hp : (l:ℝ) < u := by exact_mod_cast hlt
  have hm : 0 < 2*((u:ℝ)-l)^2 := by have := sub_pos.mpr hp; positivity
  have hh : 0 ≤ 2*((u:ℝ)-l)^2 * (q.ev x-C-1) := by
    unfold ev
    convert t using 1
    ring
  linarith [nonneg_of_mul_nonneg_right hh hm]

def Zone.Has (Z : Zone) (z : ℂ) : Prop :=
  match Z with
  | .all => True
  | .arc p q =>
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ ((a:ℂ)*p.val+(b:ℂ)*q.val)^2 = z

lemma G.norm_val (d : G) : ‖d.val‖^2 = (d.sq:ℝ) := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp [val,sq,pow_two]

lemma G.dot_eq (d : G) (z : ℂ) : d.dot z = (star d.val * z).re := by
  simp [dot,val]

lemma Zone.support_sound {Z : Zone} {d : G} {h : ℤ} {z : ℂ}
    (hd : Z.support d h) (hz : Z.Has z) : h * ‖z‖ ≤ d.dot z := by
  cases Z with
  | all =>
    simp only [support,decide_eq_true_eq] at hd
    have hh : ‖d.val‖ ≤ -(h:ℝ) := by
      apply le_of_sq_le_sq
      · rw [G.norm_val,neg_sq,pow_two]
        exact_mod_cast hd.2
      · exact neg_nonneg_of_nonpos (by exact_mod_cast hd.1)
    rw [G.dot_eq]
    have he := (neg_le_abs (star d.val*z).re).trans (Complex.abs_re_le_norm (star d.val*z))
    rw [norm_mul,norm_star] at he
    linarith [mul_le_mul_of_nonneg_right hh (norm_nonneg z)]
  | arc p q =>
    obtain ⟨a,b,ha,hb,rfl⟩ := hz
    have t := cop_nonneg hd ha hb
    rw [norm_pow,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    simp only [G.dot,G.val,pow_two,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,sub_zero]
    simp only [G.bil] at t
    push_cast at t
    linarith only [t]

end BarnardSteinerberger.Sectors
end

noncomputable section
namespace BarnardSteinerberger.Sectors

def area (p q : ℂ) : ℝ := p.re*q.im-p.im*q.re
lemma area_pos {p q : G} (h : 0 < p.det q) : 0 < area p.val q.val := by
  simpa [area,G.val,G.det] using (show (0:ℝ) < (↑(p.det q):ℝ) by exact_mod_cast h)

lemma area_flip (p q : ℂ) : area p q = -area q p := by unfold area; ring
@[simp] lemma area_left (p q : ℂ) : area (-p) q = -area p q := by simp [area];ring
@[simp] lemma area_right (p q : ℂ) : area p (-q) = -area p q := by simp [area];ring
@[simp] lemma val_neg (p : G) : p.neg.val = -p.val := by apply Complex.ext <;> simp [G.neg,G.val]

lemma cram {p q : G} (h : 0 < p.det q) (w : ℂ)
    (hp : 0 ≤ area p.val w) (hq : 0 ≤ area w q.val) : (Zone.arc p q).Has (w^2) := by
  have ha := area_pos h
  refine ⟨area w q.val / area p.val q.val, area p.val w / area p.val q.val,
    div_nonneg hq ha.le, div_nonneg hp ha.le, ?_⟩
  congr 1
  apply Complex.ext <;> simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_im,Complex.ofReal_re,zero_mul,add_zero,sub_zero] <;> field_simp <;>
      unfold area <;> ring

lemma full_arc {p q : G} (h : 0 < p.det q) (z : ℂ) :
    (Zone.arc p q).Has z ∨ (Zone.arc q p.neg).Has z := by
  obtain ⟨w,rfl⟩ := IsAlgClosed.exists_pow_nat_eq z (show 0 < (2:ℕ) by decide)
  have hq : 0 < q.det p.neg := by
    simp only [G.det,G.neg] at h ⊢
    linarith
  rcases le_total 0 (area p.val w) with a | a <;>
    rcases le_total 0 (area w q.val) with b | b
  · exact .inl (cram h w a b)
  · right
    apply cram hq
    · rw [area_flip]; exact neg_nonneg.mpr b
    · rw [val_neg,area_right,area_flip,neg_neg]; exact a
  · right
    rw [← neg_sq w]
    apply cram hq
    · rw [area_right,area_flip,neg_neg]; exact b
    · rw [val_neg,area_left,area_right,neg_neg,area_flip]; exact neg_nonneg.mpr a
  · left
    rw [← neg_sq w]
    apply cram h
    · rw [area_right]; exact neg_nonneg.mpr a
    · rw [area_left]; exact neg_nonneg.mpr b

lemma cut_arc {p q s : G} (hp : 0 < p.det q) (ha : 0 < p.det s) (hb : 0 < s.det q)
    {z : ℂ} (h : (Zone.arc p q).Has z) : (Zone.arc p s).Has z ∨ (Zone.arc s q).Has z := by
  obtain ⟨a,b,ap,bp,rfl⟩ := h
  let w := (a:ℂ)*p.val+(b:ℂ)*q.val
  have D := area_pos hp
  rcases le_total 0 (area w s.val) with h | h
  · left
    apply cram ha w _ h
    have e : area p.val w = b*area p.val q.val := by simp [area,w];ring
    exact e.symm ▸ mul_nonneg bp D.le
  · right
    apply cram hb w ((area_flip _ _).symm ▸ neg_nonneg.mpr h)
    have e : area w q.val = a*area p.val q.val := by simp [area,w];ring
    exact e.symm ▸ mul_nonneg ap D.le

lemma Zone.split_sound {Z A B : Zone} {z : ℂ} {s t : G} (h : Z.split s t = some (A,B))
    (hz : Z.Has z) : A.Has z ∨ B.Has z := by
  cases Z with
  | all =>
    simp only [split] at h
    split at h
    · rename_i hst
      cases h
      exact full_arc hst z
    · contradiction
  | arc p q =>
    simp only [split] at h
    split at h
    · rename_i hst
      cases h
      exact cut_arc hst.1 hst.2.1 hst.2.2 hz
    · contradiction

end BarnardSteinerberger.Sectors
end

noncomputable section
namespace BarnardSteinerberger.Sectors

def Band.Valid (r : Band) (t n : ℝ) : Prop :=
  r.l ≤ n ∧ n ≤ r.u ∧
  match r.tag with
  | .base => n = t
  | .free => True
  | .link a b => t^2+a ≤ n^2 ∧ n^2 ≤ t^2+b

lemma Band.cost_le {r : Band} {t n : ℝ} (h : r.Valid t n) (k : ℤ) :
    (r.cost k).ev t ≤ r.rate k * n := by
  rcases r with ⟨l,u,tag⟩
  cases tag with
  | base =>
    have e : n = t := h.2.2
    simp [e,cost,Quad.ev]
  | free =>
    simp [cost,Quad.ev]
    rcases le_total (0:ℝ) ((⟨l,u,.free⟩:Band).rate k) with hk | hk
    · exact Or.inl (mul_le_mul_of_nonneg_left h.1 hk)
    · exact Or.inr (mul_le_mul_of_nonpos_left h.2.1 hk)
  | link a b =>
    simp only [Valid] at h
    rcases h with ⟨hl,hu,ha,hb⟩
    simp only [cost,Quad.ev,rate]
    split <;> push_cast
    · rename_i hk
      have hk' : (0:ℝ) ≤ k := by exact_mod_cast hk
      have hc : t^2+a+(l:ℝ)*u ≤ ((l:ℝ)+u)*n := by
        nlinarith only [ha,mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
      linarith only [mul_le_mul_of_nonneg_left hc (show 0 ≤ 4*(k:ℝ) by positivity)]
    · rename_i hk
      have hk' : (k:ℝ) ≤ 0 := by exact_mod_cast le_of_not_ge hk
      have hc : 4*((l:ℝ)+u)*n ≤ 4*(t^2+b)+((l:ℝ)+u)^2 := by
        nlinarith only [hb,sq_nonneg (2*n-((l:ℝ)+u))]
      linarith only [mul_le_mul_of_nonpos_left hc hk']

def actual : List G → (ℕ → ℂ) → ℝ
  | [], _ => 0
  | d::ds, z => d.dot (z 0) + actual ds (fun j => z (j+1))

def Fits (S : ℤ) (t : ℝ) (z : ℕ → ℂ) (R : List Row) : Prop :=
  ∀ (i : ℕ) (r : Row), R[i]? = some r →
    r.limits.Valid t (S*‖z i‖) ∧ r.zone.Has (z i)

lemma price_le {S : ℤ} (hs : 0 < S) {t : ℝ} {z : ℕ → ℂ} {R : List Row} {g : List G}
    {k : List ℤ} {q : Quad} (hf : Fits S t z R) (h : price R g k = some q) :
    q.ev t ≤ S * actual g z := by
  induction g generalizing R z k q with
  | nil =>
    cases k <;> simp [price] at h
    subst q
    simp [Quad.ev,actual]
  | cons d ds ih =>
    cases R with
    | nil => simp [price] at h
    | cons r rs =>
      cases k with
      | nil => simp [price] at h
      | cons a ks =>
        simp only [price] at h
        split at h
        · rename_i hsupp
          obtain ⟨q',he,rfl⟩ := Option.map_eq_some_iff.mp h
          have hr := hf 0 r rfl
          have hu := Zone.support_sound hsupp hr.2
          have hv := Band.cost_le hr.1 a
          have hi := ih (R := rs) (z := fun j => z (j+1)) (k := ks) (q := q')
            (by intro i w hw; exact hf (i+1) w hw) he
          have H : ((r.limits.cost a).plus q').ev t = (r.limits.cost a).ev t + q'.ev t := by
            simp only [Quad.plus,Quad.ev,Int.cast_add]
            ring
          rw [H,actual]
          have hp : (0:ℝ) ≤ S := by exact_mod_cast hs.le
          linarith only [hi,hv,mul_le_mul_of_nonneg_left hu hp]
        · contradiction

end BarnardSteinerberger.Sectors
end

noncomputable section
namespace BarnardSteinerberger.Sectors

def Audited (z : ℕ → ℂ) : Prop := ∀ p : List G, actual (corr p).2 z ≤ ((corr p).1 : ℝ)

lemma update {S : ℤ} {t : ℝ} {z : ℕ → ℂ} {R : List Row} (hf : Fits S t z R)
    {i : ℕ} {r : Row} (hr : R[i]? = some r)
    {a : Zone} (ha : a.Has (z i)) :
    Fits S t z (R.set i {r with zone := a}) := by
  intro j w hw
  by_cases h : i = j
  · subst j
    have hi : i < R.length := by
      by_contra! h
      rw [List.getElem?_eq_none h] at hr
      contradiction
    rw [List.getElem?_set_self hi] at hw
    cases hw
    exact ⟨(hf i r hr).1,ha⟩
  · rw [List.getElem?_set_ne h] at hw
    exact hf _ _ hw

theorem verify_sound {S l u : ℤ} (hs : 0 < S) (hlu : l < u)
    {t : ℝ} (hl : (l:ℝ) ≤ t) (hu : t ≤ u)
    {z : ℕ → ℂ} (ha : Audited z) {R : List Row} (hf : Fits S t z R)
    {tree : Tree} (h : verify S l u tree R) : False := by
  induction tree generalizing R with
  | leaf p k =>
    rw [verify,testLeaf] at h
    simp only at h
    split at h
    · rename_i q he
      have hh := price_le hs hf he
      have hb := Quad.win_sound h hlu hl hu
      rw [Int.cast_mul] at hb
      exact (not_lt_of_ge (hh.trans (mul_le_mul_of_nonneg_left (ha p)
         (show (0:ℝ) ≤ S by exact_mod_cast hs.le)))) hb
    · contradiction
  | fork i s v a b ia ib =>
    rw [verify] at h
    split at h
    · contradiction
    · rename_i r hr
      split at h
      · contradiction
      · rename_i A B he
        have h₀ := Bool.and_eq_true_iff.mp h
        rcases Zone.split_sound he (hf i r hr).2 with H | H
        · exact ia (update hf hr H) h₀.1
        · exact ib (update hf hr H) h₀.2

end BarnardSteinerberger.Sectors
end

/-! Relations in the first moment matrix. A single square is enough at each leaf. -/
noncomputable section
namespace BarnardSteinerberger.Sectors

lemma G.add_eval (a b : G) (z : ℂ) : (a.add b).dot z = a.dot z + b.dot z := by
  simp [add,dot]
  ring

lemma merge_eval (a b : List G) (z : ℕ → ℂ) :
    actual (merge a b) z = actual a z + actual b z := by
  induction a generalizing b z with
  | nil => simp [merge,actual]
  | cons a as ih =>
    cases b with
    | nil => simp [merge,actual]
    | cons b bs =>
      simp only [merge,actual,G.add_eval,ih]
      ring

def poly : List G → ℂ → ℂ
  | [], _ => 0
  | a::p, z => a.val+z*poly p z

lemma G.cross_eval (a b : G) (v : ℂ) :
    (a.cross b).dot v = -2 * (star a.val * v * b.val).re := by
  simp [cross,dot,det,val]
  ring

lemma cross_sum (a : G) (p : List G) (z v : ℂ) :
    actual (p.map a.cross) (fun j => v*z^j) = -2 * (star a.val * v * poly p z).re := by
  induction p generalizing v with
  | nil => simp [actual,poly]
  | cons b bs ih =>
    simp only [List.map,actual,pow_zero,mul_one,G.cross_eval,poly]
    have eq : (fun j : ℕ => v*z^(j+1)) = (fun j => v*z*z^j) := by
      funext j
      rw [pow_succ']
      ring
    rw [eq,ih,mul_add,← mul_assoc,← mul_assoc,Complex.add_re]
    ring

lemma norm_pair (a b : ℂ) :
    ‖a + b‖^2 = ‖a‖^2+‖b‖^2+2*(star a*b).re := by
  simp [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  ring

lemma identity (p : List G) (z : ℂ) (h : ‖z‖ = 1) :
    ((corr p).1 : ℝ) - actual (corr p).2 (fun j => z^(j+1)) = ‖poly p z‖^2 := by
  induction p with
  | nil => simp [poly,corr,actual]
  | cons a as ih =>
    have eq : (fun j : ℕ => z^(j+1)) = (fun j => z*z^j) := funext (fun _ => pow_succ' _ _)
    simp only [corr,Int.cast_add,merge_eval,poly,norm_pair,norm_mul,h,one_mul,G.norm_val]
    rw [eq,cross_sum,← mul_assoc,← eq,← ih]
    ring

theorem on_circle (z : ℂ) (h : ‖z‖ = 1) : Audited (fun j => z^(j+1)) := by
  intro p
  apply sub_nonneg.mp
  rw [identity p z h]
  exact sq_nonneg _

end BarnardSteinerberger.Sectors
end

noncomputable section
namespace BarnardSteinerberger.Sectors
open MeasureTheory
open scoped ComplexConjugate

lemma integrate_actual {μ : Measure ℝ} (f : ℕ → ℝ → ℂ) (hf : ∀ i, Integrable (f i) μ)
    (g : List G) :
    Integrable (fun x => actual g (fun j => f j x)) μ ∧
    (∫ x, actual g (fun j => f j x) ∂μ) = actual g (fun j => ∫ x, f j x ∂μ) := by
  induction g generalizing f with
  | nil => simp [actual]
  | cons a g ih =>
    obtain ⟨hl,he⟩ := ih (fun i => f (i+1)) (fun i => hf (i+1))
    have ht : Integrable (fun x => a.dot (f 0 x)) μ :=
      ((hf 0).re.const_mul (a.x:ℝ)).add ((hf 0).im.const_mul (a.y:ℝ))
    simp only [actual]
    refine ⟨ht.add hl,?_⟩
    rw [integral_add ht hl,he]
    simp only [G.dot]
    erw [integral_add ((hf 0).re.const_mul (a.x:ℝ)) ((hf 0).im.const_mul (a.y:ℝ)),
      integral_const_mul,integral_const_mul,integral_re (hf 0),integral_im (hf 0)]
    rfl

structure Law where
  μ : Measure ℝ
  prob : IsProbabilityMeasure μ
  f : ℝ → ℂ
  continuous : Continuous f
  unit : ∀ x, ‖f x‖ = 1

attribute [local instance] Law.prob

def Law.m (x : Law) (j : ℕ) := ∫ t, (x.f t)^j ∂x.μ

theorem Law.test (x : Law) : Audited (fun j => x.m (j+1)) := by
  intro p
  let f := fun (j : ℕ) t => (x.f t)^(j+1)
  have h (j : ℕ) : Integrable (f j) x.μ := by
    refine Integrable.of_bound (x.continuous.pow _).aestronglyMeasurable 1 ?_
    refine Filter.Eventually.of_forall fun t => ?_
    change ‖x.f t ^ (j+1)‖ ≤ 1
    rw [norm_pow,x.unit,one_pow]
  obtain ⟨hi,he⟩ := integrate_actual f h (corr p).2
  change actual (corr p).2 (fun j => ∫ t, f j t ∂x.μ) ≤ _
  rw [← he]
  have H := integral_mono hi (integrable_const ((corr p).1 : ℝ))
    (fun t => on_circle (x.f t) (x.unit t) p)
  simpa using H

def Law.spin (x : Law) (v : ℂ) (hv : ‖v‖ = 1) : Law where
  μ := x.μ
  prob := x.prob
  f := fun t => v*x.f t
  continuous := continuous_const.mul x.continuous
  unit := fun t => by rw [norm_mul,hv,x.unit,one_mul]

lemma Law.spin_m (x : Law) (v : ℂ) (hv : ‖v‖ = 1) (j : ℕ) :
    (x.spin v hv).m j = v^j * x.m j := by
  simp only [m,spin,mul_pow,integral_const_mul]

def Law.flip (x : Law) : Law where
  μ := x.μ
  prob := x.prob
  f := fun t => conj (x.f t)
  continuous := x.continuous.star
  unit := fun t => by rw [Complex.norm_conj,x.unit]

lemma Law.flip_m (x : Law) (j : ℕ) : x.flip.m j = conj (x.m j) := by
  simp only [flip,m,← map_pow,integral_conj]

end BarnardSteinerberger.Sectors
end

noncomputable section
namespace BarnardSteinerberger.Sectors
open scoped ComplexConjugate

def eighth : ℂ := ⟨Real.sqrt 2 / 2,Real.sqrt 2 / 2⟩

lemma eighth_pow : eighth^8 = 1 := by
  have he : eighth^2 = Complex.I := by
    apply Complex.ext <;> simp [eighth,pow_two]; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [show (8:ℕ) = 2*4 by decide,pow_mul,he]
  norm_num [show (4:ℕ) = 2*2 by decide,pow_mul,Complex.I_sq]

lemma rotate_max (a b : ℂ) :
    ∃ v : ℂ, ‖v‖ = 1 ∧ v^8*b = (‖b‖:ℂ) ∧
      (eighth * (v*a)).re ≤ (v*a).re ∧
      (conj eighth * (v*a)).re ≤ (v*a).re ∧ 0 ≤ (v*a).re := by
  have h : ∃ c : ℂ, ‖c‖ = 1 ∧ c*b = (‖b‖:ℂ) := by
    by_cases h : b = 0
    · exact ⟨1,by simp,by simp [h]⟩
    exact ⟨(‖b‖:ℂ)/b, by simp [h], div_mul_cancel₀ _ h⟩
  obtain ⟨c,hc,he⟩ := h
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq c (show 0 < (8:ℕ) by decide)
  classical
  let R := Polynomial.nthRootsFinset 8 c
  have mem (x : ℂ) : x ∈ R ↔ x^8 = c :=
    Polynomial.mem_nthRootsFinset (by decide : 0 < 8) c
  obtain ⟨v,hv,hm⟩ := Finset.exists_max_image R (fun x => (x*a).re)
      (show R.Nonempty from ⟨u,(mem u).mpr hu⟩)
  have heq := (mem v).mp hv
  have hu' : ‖v‖ = 1 := (pow_left_inj₀ (norm_nonneg v) zero_le_one
    (by decide : (8:ℕ) ≠ 0)).mp (by rw [← norm_pow,heq,hc,one_pow])
  have best (w : ℂ) (hw : w^8 = 1) : (w*(v*a)).re ≤ (v*a).re := by
    rw [← mul_assoc]
    exact hm _ ((mem _).mpr (by rw [mul_pow,hw,heq,one_mul]))
  refine ⟨v,hu',heq.symm ▸ he,best _ eighth_pow,best _ ?_,?_⟩
  · rw [← map_pow,eighth_pow,map_one]
  · have := best (-1) (by norm_num)
    simp only [neg_one_mul,Complex.neg_re] at this
    linarith

def needle : Zone := .arc ⟨1,0⟩ ⟨1,0⟩
def narrow : Zone := .arc ⟨1,0⟩ ⟨100000000,19891238⟩

lemma needle_ok (b : ℂ) : needle.Has (‖b‖:ℂ) := by
  refine ⟨Real.sqrt ‖b‖,0,by positivity,le_rfl,?_⟩
  have e : (G.mk 1 0).val = (1:ℂ) := by apply Complex.ext <;> simp [G.val]
  rw [e,Complex.ofReal_zero,zero_mul,add_zero,mul_one,← Complex.ofReal_pow,
    Real.sq_sqrt (norm_nonneg b)]

lemma narrow_ok (z : ℂ) (hx : 0 ≤ z.re) (hy : 0 ≤ z.im)
    (ht : z.re+z.im ≤ Real.sqrt 2 * z.re) : narrow.Has z := by
  have he : ∃ w : ℂ, 0 ≤ w.re ∧ w^2=z := by
    obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq z (show 0 < (2:ℕ) by decide)
    rcases le_total 0 v.re with h | h
    · exact ⟨v,h,hv⟩
    · exact ⟨-v,by simpa,by rwa [neg_sq]⟩
  obtain ⟨w,hu,rfl⟩ := he
  have hv : 0 ≤ w.im := by
    simp only [pow_two,Complex.mul_re,Complex.mul_im] at hx hy
    by_contra! h
    have := mul_neg_of_pos_of_neg (show 0 < w.re by nlinarith) h
    nlinarith
  have hs : Real.sqrt 2 ≤ 1414213563/1000000000 :=
    le_of_sq_le_sq (by rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; norm_num) (by norm_num)
  have hw := ht.trans (mul_le_mul_of_nonneg_right hs hx)
  simp only [pow_two,Complex.mul_re,Complex.mul_im] at hw
  have hl : 100000000 * w.im ≤ 19891238 * w.re := by
    by_contra! h
    nlinarith only [hw, sq_pos_of_pos (show 0 < 100000000 * w.im - 19891238 * w.re by linarith),
      mul_nonneg hu (sub_nonneg.mpr h.le), sq_nonneg w.re]
  apply cram (by decide) w
  · simpa [area,G.val] using hv
  · simp [area,G.val]
    linarith

lemma turn_bound (x y : ℝ) (h : Real.sqrt 2 / 2 * x + Real.sqrt 2 / 2 * y ≤ x) :
    x+y ≤ Real.sqrt 2 * x := by
  have hh := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg 2)
  have he := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  linarith only [hh,congrArg (· * x) he,congrArg (· * y) he]

theorem Law.orient (x : Law) :
    ∃ y : Law, (∀ j, ‖y.m j‖ = ‖x.m j‖) ∧ narrow.Has (y.m 1) ∧ needle.Has (y.m 8) := by
  obtain ⟨v,hv,he,ha,hb,hx⟩ := rotate_max (x.m 1) (x.m 8)
  let y := x.spin v hv
  have hy (j : ℕ) : ‖y.m j‖ = ‖x.m j‖ := by
    simp [y,spin_m,hv]
  have h8 : y.m 8 = (‖x.m 8‖:ℂ) := by rw [show y = _ from rfl,spin_m,he]
  have h1 : y.m 1 = v*x.m 1 := by rw [show y = _ from rfl,spin_m,pow_one]
  rcases le_total 0 (v*x.m 1).im with hi | hi
  · refine ⟨y,hy,?_,h8.symm ▸ needle_ok _⟩
    rw [h1]
    apply narrow_ok _ hx hi
    apply turn_bound
    simpa [eighth,Complex.mul_re] using hb
  · refine ⟨y.flip,?_,?_,?_⟩
    · intro j
      rw [flip_m,Complex.norm_conj,hy]
    · rw [flip_m,h1]
      apply narrow_ok (conj (v*x.m 1)) hx (by rw [Complex.conj_im];exact neg_nonneg.mpr hi)
      rw [Complex.conj_re,Complex.conj_im]
      apply turn_bound
      rw [Complex.mul_re] at ha
      simpa only [eighth,mul_neg,sub_eq_add_neg] using ha
    · rw [flip_m,h8,Complex.conj_ofReal]
      exact needle_ok _

end BarnardSteinerberger.Sectors
end

/-! A bound from concentration of the second moment. -/
noncomputable section
namespace BarnardSteinerberger.Sectors
open MeasureTheory

def weight (j : ℕ) := j*j/4

lemma sine (x : ℝ) (j : ℕ) : |Real.sin (j*x)| ≤ j * |Real.sin x| := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.cast_succ,add_mul,one_mul,Real.sin_add]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,add_mul,one_mul]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans ih)
      (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _))

lemma cosine_step (x : ℝ) (j : ℕ) :
    |Real.cos ((j+2:ℕ)*x) - Real.cos (j*x)| ≤ ((j:ℝ)+1)*(1-Real.cos (2*x)) := by
  rw [Real.cos_sub_cos]
  have h : 1-Real.cos (2*x) = 2 * |Real.sin x| * |Real.sin x| := by
    rw [Real.cos_two_mul,mul_assoc,← sq, sq_abs]
    linarith [Real.sin_sq_add_cos_sq x]
  have e : (((j+2:ℕ):ℝ)*x+j*x)/2 = (j+1:ℕ)*x := by push_cast;ring
  have f : (((j+2:ℕ):ℝ)*x-j*x)/2 = x := by push_cast;ring
  rw [e,f,h,abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have he := sine x (j+1)
  push_cast at he ⊢
  linarith only [mul_le_mul_of_nonneg_right he (abs_nonneg (Real.sin x))]

lemma parity_bound (x : ℝ) (j : ℕ) :
    |Real.cos (j*x) - Real.cos ((j%2:ℕ)*x)| ≤ (weight j:ℝ)*(1-Real.cos (2*x)) := by
  induction j using Nat.twoStepInduction with
  | zero => simp [weight]
  | one => norm_num [weight]
  | more j h _ =>
    have he : weight (j+2) = weight j+(j+1) := by
      unfold weight
      rw [show (j+2)*(j+2) = j*j+4*(j+1) by ring,Nat.add_mul_div_left _ _ (by decide)]
    have he' : (weight (j+2):ℝ) = (j+1:ℝ)+(weight j:ℝ) := by
      rw [he,Nat.cast_add (weight j),Nat.cast_succ j,add_comm]
    rw [he',show (j+2)%2=j%2 by omega,add_mul ((j:ℝ)+1)]
    exact (abs_sub_le _ (Real.cos (j*x)) _).trans (add_le_add (cosine_step x j) h)

def frequency (L t : ℝ) := 2*Real.pi*t/L
def signal (L : ℝ) (j : ℕ) (t : ℝ) := Real.cos (j*frequency L t)

lemma wave_re (L : ℝ) (j : ℕ) (t : ℝ) : (wave L j t).re = signal L j t := by
  have e : 2*Real.pi*((j:ℤ):ℝ)*t/L = j*frequency L t := by
    unfold frequency
    push_cast
    ring
  rw [wave,e,Complex.exp_mul_I]
  simp only [← Complex.ofReal_cos,← Complex.ofReal_sin,Complex.add_re,Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im,Complex.I_re,mul_zero,zero_mul,sub_zero,add_zero,signal]

variable {ν : Measure ℝ} [IsFiniteMeasure ν] {L : ℝ}

lemma int_signal (L : ℝ) (j : ℕ) : Integrable (signal L j) ν := by
  simp_rw [← funext (wave_re L j)]
  exact (wave_integrable _ _ _).re

def reM (ν : Measure ℝ) (L : ℝ) (j : ℕ) := ∫ t, signal L j t ∂ν

lemma reM_le (j : ℕ) : reM ν L j ≤ reM ν L 0 := by
  apply integral_mono (int_signal _ _) (int_signal _ _)
  intro x
  simp [signal,Real.cos_le_one]

lemma reM_parity (j : ℕ) :
    |reM ν L j - reM ν L (j%2)| ≤ (weight j:ℝ)*(reM ν L 0 - reM ν L 2) := by
  unfold reM
  rw [← integral_sub (int_signal _ _) (int_signal _ _),
    ← integral_sub (int_signal _ _) (int_signal _ _), ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono
    ((int_signal _ _).sub (int_signal _ _)).abs
    (((int_signal _ _).sub (int_signal _ _)).const_mul _) ?_)
  intro x
  simpa [signal] using parity_bound (frequency L x) j

end BarnardSteinerberger.Sectors
end

noncomputable section
namespace BarnardSteinerberger.Sectors
open MeasureTheory Set
open scoped ENNReal ComplexConjugate

lemma as_power (L : ℝ) (j : ℕ) (s : ℝ) : wave L j s = wave L 1 s ^ j := by
  rw [wave,wave,← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

def related (x : Law) (ν : Measure ℝ) (L c : ℝ) (n : ℕ) : Prop :=
  ∀ j : ℕ, j ≤ n → ‖x.m j‖^2 = c * box L j + reM ν L j

/-- Two truncated positive moment matrices give a probability law and a
positive residual law. A rotation and a possible reflection preserve the
absolute values in the second condition. -/
theorem realize {L c : ℝ} (hL : 0 < L) {n : ℕ} {v : Spectrum n}
    (h : test L n c v) :
    ∃ (x : Law) (ν : Measure ℝ), IsFiniteMeasure ν ∧
      narrow.Has (x.m 1) ∧ needle.Has (x.m 8) ∧ related x ν L c n := by
  obtain ⟨μ,hμ,hM⟩ := toe_measure hL h.2.2.2.1
  obtain ⟨ν,hν,hN⟩ := toe_measure hL h.2.2.2.2
  have hp : IsProbabilityMeasure μ := by
    have H := hM 0 (zero_band n)
    rw [pad,dif_pos (zero_band n),h.2.2.1] at H
    simp [Complex.real_smul] at H
    have hm : μ.real univ = 1 := Complex.ofReal_injective (by simpa using H.symm)
    exact ⟨(ENNReal.toReal_eq_one_iff _).mp hm⟩
  let w : Law := ⟨μ,hp,wave L 1,wave_cont _ _,wave_norm _ _⟩
  obtain ⟨x,he,h1,h8⟩ := w.orient
  refine ⟨x,ν,hν,h1,h8,?_⟩
  intro j hj
  have hb : (j:ℤ) ∈ band n := by rw [mem_band];omega
  have hw : w.m j = pad v j := by
    rw [hM _ hb]
    exact integral_congr_ae (Filter.Eventually.of_forall (fun t => (as_power L j t).symm))
  rw [he,hw]
  have h₀ : ‖pad v j‖^2-c*box L j = reM ν L j := by
    have h₂ := hN _ hb
    rw [Complex.conj_mul',← Complex.ofReal_pow, ← Complex.ofReal_mul,← Complex.ofReal_sub] at h₂
    have h₃ := congrArg Complex.re h₂
    rw [Complex.ofReal_re] at h₃
    refine h₃.trans ?_
    have h₄ : (∫ t, (wave L j t).re ∂ν) = (∫ t, wave L j t ∂ν).re :=
      integral_re (wave_integrable _ _ _)
    rw [← h₄]
    exact integral_congr_ae (Filter.Eventually.of_forall (wave_re L j))
  linarith

lemma reM_zero {x : Law} {ν : Measure ℝ} {L c : ℝ} {n : ℕ} (h : related x ν L c n) :
    reM ν L 0 = 1-2*c := by
  have hp := x.prob
  have h₀ := h 0 (by omega)
  simp [Law.m,box] at h₀
  linarith

end BarnardSteinerberger.Sectors
end

/-! Scale by S before bounding the lengths of the moments. -/
noncomputable section
namespace BarnardSteinerberger.Sectors
open MeasureTheory

def sized (x : Law) (S : ℤ) (j : ℕ) := (S:ℝ)*‖x.m j‖

structure Limits (f : ℕ → ℝ) (n : ℕ) (R : ℤ) (L U : ℕ → ℤ) : Prop where
  pos : ∀ j, 0 ≤ f j
  high : ∀ j : ℕ, 1 ≤ j → j ≤ n → f j ^ 2 ≤ U j + (R:ℝ)
  even : ∀ j : ℕ, 1 ≤ j → j ≤ n → j % 2 = 0 →
    (L j:ℝ) + R - weight j * ((R:ℝ)+U 2) ≤ f j ^ 2
  odd : ∀ j : ℕ, 1 ≤ j → j ≤ n → j % 2 = 1 →
    (L j:ℝ) - U 1 - weight j * ((R:ℝ)+U 2) ≤ f j ^ 2 - f 1 ^ 2 ∧
    f j ^ 2 - f 1 ^ 2 ≤ (U j:ℝ) - L 1 + weight j * ((R:ℝ)+U 2)

theorem measure_limits {x : Law} {ν : Measure ℝ} [IsFiniteMeasure ν] {P c : ℝ} {n : ℕ}
    (h : related x ν P c n) (hn : 5 ≤ n) {S R : ℤ} (hs : 0 < S)
    (hr : (R:ℝ) = (S:ℝ)^2*(1-2*c)) {L U : ℕ → ℤ}
    (hb : ∀ j : ℕ, 1 ≤ j → j ≤ n →
      (L j:ℝ) ≤ (S:ℝ)^2*(c * box P j) ∧ (S:ℝ)^2*(c * box P j) ≤ U j) :
    Limits (sized x S) n R L U := by
  let f := sized x S
  let m := fun j => (S:ℝ)^2*reM ν P j
  have he (j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n) :
      (L j:ℝ)+m j ≤ f j ^ 2 ∧ f j ^ 2 ≤ U j + m j := by
    obtain ⟨hl,hu⟩ := hb j hj hjn
    unfold f sized m
    rw [mul_pow,h j hjn,mul_add]
    exact ⟨add_le_add_left hl _,add_le_add_left hu _⟩
  have h0 : m 0 = (R:ℝ) := by rw [hr,← reM_zero h]
  have par (j : ℕ) :
      |m j-m (j%2)| ≤ (weight j:ℝ)*((R:ℝ)+U 2) := by
    have hc : m 0 - m 2 ≤ (R:ℝ) + U 2 := by
      rw [h0]
      linarith only [(he 2 (by decide) (by omega)).2,sq_nonneg (f 2)]
    apply le_trans _ (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (weight j)))
    unfold m
    rw [← mul_sub,← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _),mul_left_comm (↑(weight j) : ℝ)]
    exact mul_le_mul_of_nonneg_left (reM_parity j) (sq_nonneg _)
  have he1 := he 1 (by decide) (by omega)
  constructor
  · intro j
    exact mul_nonneg (by exact_mod_cast hs.le) (norm_nonneg _)
  · intro j hj hjn
    refine (he j hj hjn).2.trans ?_
    have hj0 : m j ≤ m 0 := mul_le_mul_of_nonneg_left (reM_le j) (sq_nonneg _)
    linarith
  · intro j hj hjn hjp
    have hp := (abs_le.mp (par j)).1
    rw [hjp,h0] at hp
    exact le_trans (by linarith only [hp]) (he j hj hjn).1
  · intro j hj hjn hjp
    have hp := abs_le.mp (par j)
    rw [hjp] at hp
    have he' := he j hj hjn
    change _ ≤ f j ^ 2 - f 1 ^ 2 ∧ f j ^ 2 - f 1 ^ 2 ≤ _
    constructor <;> linarith only [he',he1,hp]

def initial (R l u : ℤ) (L U : ℕ → ℤ) : Bool :=
  decide (0 ≤ l ∧ l < u ∧ l^2 ≤ L 1 - U 5 - 6*(R + U 2) ∧ U 1 + R ≤ u^2)

lemma start_bound {f : ℕ → ℝ} {n : ℕ} (hn : 5 ≤ n) {R l u : ℤ} {L U : ℕ → ℤ}
    (h : Limits f n R L U) (hi : initial R l u L U) :
    (l:ℝ) ≤ f 1 ∧ f 1 ≤ u := by
  simp only [initial,decide_eq_true_eq] at hi
  rcases hi with ⟨hl,hlu,hb,hu⟩
  have h₅ := (h.odd 5 (by decide) hn (by decide)).2
  norm_num [weight] at h₅
  have hb' : (l:ℝ)^2 ≤ L 1 - (U 5:ℝ) -6*((R:ℝ)+U 2) := by exact_mod_cast hb
  have hu' : U 1+(R:ℝ) ≤ (u:ℝ)^2 := by exact_mod_cast hu
  exact ⟨le_of_sq_le_sq (by linarith only [h₅,hb',sq_nonneg (f 5)]) (h.pos _),
    le_of_sq_le_sq ((h.high 1 (by decide) (by omega)).trans hu')
      (by exact_mod_cast hl.trans hlu.le)⟩

end BarnardSteinerberger.Sectors
end

namespace BarnardSteinerberger.Sectors

deriving instance DecidableEq for G
deriving instance DecidableEq for Zone

def zoneFor (j : ℕ) : Zone := if j = 1 then narrow else if j = 8 then needle else .all

def admissible (R l u : ℤ) (L U : ℕ → ℤ) (j : ℕ) (r : Band) : Bool :=
  let v : ℤ := weight j * (R+U 2)
  match r.tag with
  | .base => decide (j = 1 ∧ r.l ≤ l ∧ u ≤ r.u)
  | .free => decide (j%2 = 0 ∧ (r.l ≤ 0 ∨ r.l^2 ≤ L j + R - v) ∧
                    0 ≤ r.u ∧ U j + R ≤ r.u^2)
  | .link a b => decide (j%2 = 1 ∧ a ≤ L j-U 1-v ∧ U j-L 1+v ≤ b ∧
                     (r.l ≤ 0 ∨ r.l^2 ≤ a+l^2) ∧ 0 ≤ r.u ∧ U j + R ≤ r.u^2)

def correct (R l u : ℤ) (L U : ℕ → ℤ) (T : List Row) : Bool :=
  initial R l u L U &&
  (List.range T.length).all (fun i =>
    match T[i]? with
    | none => false
    | some row => decide (row.zone = zoneFor (i+1)) &&
                    admissible R l u L U (i+1) row.limits)

noncomputable section

lemma floor_ok {x y : ℝ} (hx : 0 ≤ x) {l : ℤ}
    (h : l ≤ 0 ∨ (l:ℝ)^2 ≤ y) (he : y ≤ x^2) : (l:ℝ) ≤ x := by
  rcases h with h | h
  · exact (show (l:ℝ) ≤ 0 by exact_mod_cast h).trans hx
  exact le_of_sq_le_sq (h.trans he) hx

theorem admissible_sound {f : ℕ → ℝ} {n : ℕ} (hn : 5 ≤ n) {R l u : ℤ} {L U : ℕ → ℤ}
    (h : Limits f n R L U) (hi : initial R l u L U) {j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n)
    {r : Band} (hr : admissible R l u L U j r) : r.Valid (f 1) (f j) := by
  obtain ⟨hl,hu⟩ := start_bound hn h hi
  have above {v : ℤ} (hv : 0 ≤ v) (hv' : U j + R ≤ v^2) : f j ≤ (v:ℝ) :=
    le_of_sq_le_sq ((h.high j hj hjn).trans (by exact_mod_cast hv')) (by exact_mod_cast hv)
  rcases r with ⟨a,b,kind⟩
  have hpos : (0:ℝ) ≤ l := by
    simp only [initial,decide_eq_true_eq] at hi
    exact_mod_cast hi.1
  cases kind with
  | base =>
    simp only [admissible,decide_eq_true_eq] at hr
    rcases hr with ⟨rfl,ha,hb⟩
    exact ⟨(show (a:ℝ) ≤ l by exact_mod_cast ha).trans hl,
           hu.trans (by exact_mod_cast hb),rfl⟩
  | free =>
    simp only [admissible,decide_eq_true_eq] at hr
    rcases hr with ⟨hp,ha,hb,hb'⟩
    refine ⟨floor_ok (h.pos _) ?_ (h.even j hj hjn hp),above hb hb',trivial⟩
    rcases ha with ha | ha
    · exact .inl ha
    · exact .inr (by exact_mod_cast ha)
  | link A B =>
    simp only [admissible,decide_eq_true_eq] at hr
    rcases hr with ⟨hp,hA,hB,ha,hb,hb'⟩
    obtain ⟨h0,h1⟩ := h.odd j hj hjn hp
    have eA : (A:ℝ) ≤ (L j:ℝ) - U 1 - weight j*((R:ℝ)+U 2) := by exact_mod_cast hA
    have eB : (U j:ℝ) - L 1 + weight j*((R:ℝ)+U 2) ≤ (B:ℝ) := by exact_mod_cast hB
    have h2 : (A:ℝ) + (l:ℝ)^2 ≤ f j ^2 := by
      linarith only [eA,h0,pow_le_pow_left₀ hpos hl 2]
    refine ⟨floor_ok (h.pos _) ?_ h2,above hb hb',by linarith only [h0,eA],
             by linarith only [h1,eB]⟩
    rcases ha with ha | ha
    · exact .inl ha
    · exact .inr (by exact_mod_cast ha)

lemma correct_fits {x : Law} {R S l u : ℤ} {L U : ℕ → ℤ}
    {T : List Row} (hn : 5 ≤ T.length)
    (h : Limits (sized x S) T.length R L U) (ha : narrow.Has (x.m 1))
    (hb : needle.Has (x.m 8)) (hc : correct R l u L U T) :
    Fits S (sized x S 1) (fun i => x.m (i+1)) T := by
  intro i r hr
  have hi : i < T.length := by
    by_contra! h
    rw [List.getElem?_eq_none h] at hr
    contradiction
  simp only [correct,Bool.and_eq_true,List.all_eq_true] at hc
  have hk := hc.2 i (List.mem_range.mpr hi)
  simp only [hr, Bool.and_eq_true,decide_eq_true_eq] at hk
  refine ⟨admissible_sound hn h hc.1 (by omega : 1 ≤ i+1) hi hk.2,?_⟩
  change r.zone.Has (x.m (i+1))
  rw [hk.1,zoneFor]
  split
  · rename_i he; rw [he]; exact ha
  · split
    · rename_i he; rw [he]; exact hb
    · trivial

end
end BarnardSteinerberger.Sectors

noncomputable section
namespace BarnardSteinerberger.Sectors

def theta : ℝ := 2247 / 1000
def ample : ℤ := 100000000000000
def seed : G := ⟨-62583657985422,77995421360254⟩
def center := seed.val / (ample:ℂ)
def ray := (theta:ℂ)*Complex.I

lemma theta_pos : 0 < theta := by norm_num [theta]
lemma ample_pos : 0 < ample := by norm_num [ample]
lemma ray_norm : ‖ray‖ = theta := by
  rw [ray,norm_mul,Complex.norm_real,Real.norm_of_nonneg theta_pos.le,Complex.norm_I,mul_one]

lemma center_unit : ‖center‖ ≤ 1 := by
  rw [center,norm_div]
  have h : ‖(ample:ℂ)‖ = (ample:ℝ) := by norm_num [ample]
  rw [h]
  apply (div_le_one (by exact_mod_cast ample_pos)).mpr
  apply le_of_sq_le_sq
  · rw [G.norm_val]
    norm_num [seed,G.sq,ample]
  · exact_mod_cast ample_pos.le

lemma term (n : ℕ) :
    ray^n / (n.factorial:ℂ) = ((theta^n / (n.factorial:ℝ) : ℝ) : ℂ)*Complex.I^(n%4) := by
  simp only [ray, mul_pow,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast]
  rw [← Complex.I_pow_eq_pow_mod]
  ring

set_option maxHeartbeats 4000000 in
lemma finite_error :
    ‖(∑ k ∈ Finset.range 23, ray^k / (k.factorial:ℂ))-center‖ ≤ 1 / 10000000000000 := by
  apply le_of_sq_le_sq _ (by norm_num)
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  have hc : center = (⟨-62583657985422 / 100000000000000,77995421360254 / 100000000000000⟩:ℂ) := by
    apply Complex.ext <;> norm_num [center,ample,seed,G.val,Complex.div_re,Complex.div_im,Complex.normSq_apply]
  rw [hc]
  simp_rw [term]
  norm_num [Finset.sum_range_succ, Nat.factorial, theta, Complex.I_pow_three,
    Complex.I_sq,Complex.mul_re,Complex.mul_im]

lemma seed_error : ‖Complex.exp ray-center‖ ≤ 2 / 10000000000000 := by
  have he := Complex.exp_bound' (x := ray) (n := 23) (by rw [ray_norm]; norm_num [theta])
  rw [ray_norm] at he
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add he finite_error).trans ?_)
  norm_num [theta,Nat.factorial]

end BarnardSteinerberger.Sectors
end

noncomputable section
namespace BarnardSteinerberger.Sectors

def G.mul (a b : G) : G := ⟨a.x*b.x-a.y*b.y, a.x*b.y+a.y*b.x⟩
def exactPower : ℕ → G
  | 0 => ⟨1,0⟩
  | n+1 => (exactPower n).mul seed

lemma exactPower_val (j : ℕ) : (exactPower j).val = seed.val^j := by
  induction j with
  | zero => apply Complex.ext <;> simp [exactPower,G.val]
  | succ j ih =>
    rw [pow_succ,← ih]
    apply Complex.ext <;> simp [exactPower,G.val,G.mul,Complex.mul_re,Complex.mul_im]

lemma im_center (j : ℕ) :
    (center^j).im = ((exactPower j).y:ℝ)/(ample:ℝ)^j := by
  rw [center,div_pow,← exactPower_val]
  have e : (ample:ℂ)^j = (((ample:ℝ)^j : ℝ):ℂ) := by push_cast;rfl
  rw [e,Complex.div_ofReal_im]
  rfl

lemma ray_unit : ‖Complex.exp ray‖ = 1 := by simp [Complex.norm_exp,ray]

lemma powers_error (j : ℕ) :
    ‖(Complex.exp ray)^j-center^j‖ ≤ (j:ℝ)*(2/10000000000000) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.cast_succ,add_mul,one_mul,pow_succ,pow_succ,
      show (Complex.exp ray)^j*Complex.exp ray-center^j*center =
        ((Complex.exp ray)^j-center^j)*Complex.exp ray + center^j*(Complex.exp ray-center) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,ray_unit,mul_one,norm_pow]
    exact add_le_add ih ((mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) center_unit)).trans seed_error)

lemma im_exact (j : ℕ) :
    ((Complex.exp ray)^j).im = Real.sin ((j:ℝ)*theta) := by
  rw [← Complex.exp_nat_mul,ray,← mul_assoc,← Complex.ofReal_natCast,← Complex.ofReal_mul,
    Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
  simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_im,
    zero_mul,mul_one,add_zero,zero_add]

lemma imag_bound (j : ℕ) :
    |Real.sin ((j:ℝ)*theta) - ((exactPower j).y:ℝ)/(ample:ℝ)^j| ≤
      (j:ℝ)*(2/10000000000000) := by
  rw [← im_center,← im_exact,← Complex.sub_im]
  exact (Complex.abs_im_le_norm _).trans (powers_error j)

def period := 2*Real.pi/theta
lemma positive_period : 0 < period := div_pos (by positivity) theta_pos

def massScale : ℤ := 1000000000

lemma interval_formula (q : ℤ) {j : ℕ} (hj : 1 ≤ j) :
    (massScale:ℝ)^2*((q:ℝ)/massScale*box period j) =
    (2000*(massScale:ℝ)*q)*Real.sin (j*theta) / (2247*j) := by
  have he : 2*Real.pi*((j:ℤ):ℝ)/period = j*theta := by
    unfold period
    push_cast
    field_simp [Real.pi_ne_zero,theta_pos.ne']
  have hp : (0:ℝ) < j := by exact_mod_cast hj
  rw [box,he,Real.sinc_of_ne_zero (mul_pos hp theta_pos).ne']
  unfold massScale theta
  push_cast
  ring

end BarnardSteinerberger.Sectors
end

namespace BarnardSteinerberger.Sectors

def pointTest (q : ℤ) (j : ℕ) (l u : ℤ) : Bool :=
  let d : ℤ := 2247 * (j:ℤ) * ample^j
  let y : ℤ := 2000 * massScale * q * (exactPower j).y
  decide ((l+80000)*d ≤ y ∧ y ≤ (u-80000)*d)

def points (q : ℤ) (L U : ℕ → ℤ) (n : ℕ) : Bool :=
  decide (0 ≤ q ∧ q ≤ 411000000) &&
  (List.range n).all (fun k => pointTest q (k+1) (L (k+1)) (U (k+1)))

noncomputable section

lemma box_error {q : ℤ} (hq : 0 ≤ q) (hq' : q ≤ 411000000)
    {j : ℕ} (hj : 1 ≤ j) :
    |(massScale:ℝ)^2*((q:ℝ)/massScale*box period j) -
       (2000*(massScale:ℝ)*q)*(exactPower j).y/(2247*j*(ample:ℝ)^j)| ≤ 80000 := by
  have hp : (0:ℝ) < j := by exact_mod_cast hj
  have hx : (0:ℝ) ≤ q := by exact_mod_cast hq
  have hx' : (q:ℝ) ≤ 411000000 := by exact_mod_cast hq'
  let A : ℝ := 2000*(massScale:ℝ)*q
  have ha : 0 ≤ A := by unfold A massScale; positivity
  rw [interval_formula _ hj]
  have e : A*Real.sin (j*theta) / (2247*j) -
      A*(exactPower j).y/(2247*j*(ample:ℝ)^j) =
      A*(Real.sin (j*theta) - ((exactPower j).y:ℝ)/(ample:ℝ)^j)/(2247*j) := by
    ring
  change |A*_ / _ - A*_ / _| ≤ _
  rw [e,abs_div,abs_of_pos (show (0:ℝ) < 2247*j by positivity),abs_mul,abs_of_nonneg ha,
    div_le_iff₀ (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_left (imag_bound j) ha)
  have he : A ≤ 2000*1000000000*411000000 := by
    unfold A massScale
    push_cast
    linarith
  linarith only [mul_le_mul_of_nonneg_right he hp.le,hp]

lemma point_sound {q : ℤ} (hq : 0 ≤ q) (hq' : q ≤ 411000000)
    {j : ℕ} (hj : 1 ≤ j) {l u : ℤ} (ht : pointTest q j l u) :
    (l:ℝ) ≤ (massScale:ℝ)^2*((q:ℝ)/massScale*box period j) ∧
    (massScale:ℝ)^2*((q:ℝ)/massScale*box period j) ≤ u := by
  simp only [pointTest,decide_eq_true_eq] at ht
  have he := abs_le.mp (box_error hq hq' hj)
  have hp : (0:ℝ) < j := by exact_mod_cast hj
  have ha : (0:ℝ) < ample := by exact_mod_cast ample_pos
  have hd : (0:ℝ) < 2247*j*(ample:ℝ)^j := by positivity
  have hl : (l:ℝ)+80000 ≤ (2000*(massScale:ℝ)*q)*(exactPower j).y/(2247*j*(ample:ℝ)^j) := by
    rw [le_div_iff₀ hd]
    exact_mod_cast ht.1
  have hu : (2000*(massScale:ℝ)*q)*(exactPower j).y/(2247*j*(ample:ℝ)^j) ≤ (u:ℝ)-80000 := by
    rw [div_le_iff₀ hd]
    exact_mod_cast ht.2
  constructor <;> linarith only [he,hl,hu]

lemma all_box {q : ℤ} {L U : ℕ → ℤ} {n : ℕ}
    (ht : points q L U n) (j : ℕ) (hj : 1 ≤ j) (hn : j ≤ n) :
    (L j:ℝ) ≤ (massScale:ℝ)^2*((q:ℝ)/massScale*box period j) ∧
    (massScale:ℝ)^2*((q:ℝ)/massScale*box period j) ≤ U j := by
  simp only [points,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ht
  have h := ht.2 (j-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hj] at h
  exact point_sound ht.1.1 ht.1.2 hj h

end
end BarnardSteinerberger.Sectors

namespace BarnardSteinerberger.Sectors

/-- Sufficiency of the three integer checks for a strict upper bound. -/
theorem exclusion_test {q R l u : ℤ} {L U : ℕ → ℤ} {T : List Row} {tree : Tree}
    (hn : 5 ≤ T.length) (hR : R = massScale^2-2*q*massScale)
    (ht : points q L U T.length) (hc : correct R l u L U T)
    (hv : verify massScale l u tree T) :
    value < (q:ℝ)/massScale := by
  have hp : 0 < massScale := by norm_num [massScale]
  have hq : 0 ≤ q := by
    simp only [points,Bool.and_eq_true,decide_eq_true_eq] at ht
    exact ht.1.1
  apply exclusion (n := T.length) positive_period (div_nonneg
      (show (0:ℝ) ≤ q by exact_mod_cast hq) (by exact_mod_cast hp.le))
  rintro ⟨v,h⟩
  obtain ⟨x,ν,hν,h1,h8,hx⟩ := realize positive_period h
  have he : (R:ℝ) = (massScale:ℝ)^2*(1-2*((q:ℝ)/massScale)) := by
    rw [hR]
    push_cast
    have hs : (0:ℝ) < massScale := by exact_mod_cast hp
    field_simp
  have hm := measure_limits hx hn hp he (all_box ht)
  have hf := correct_fits hn hm h1 h8 hc
  have hi := (Bool.and_eq_true_iff.mp hc).1
  obtain ⟨hl,hu⟩ := start_bound hn hm hi
  simp only [initial,decide_eq_true_eq] at hi
  exact verify_sound hp hi.2.1 hl hu x.test hf hv

end BarnardSteinerberger.Sectors

namespace BarnardSteinerberger.Sectors

/-! Compact notation for the integer data of a leaf. Validity depends solely
on the decoded integers. -/

def readP : ℕ → ℕ → List G
  | 0, _ => []
  | n+1, p =>
    ⟨((p % 100000000000 : ℕ) : ℤ) - 50000000000,
     (((p / 100000000000) % 100000000000 : ℕ) : ℤ) - 50000000000⟩ ::
    readP n (p/10000000000000000000000)

def readK : ℕ → ℕ → List ℤ
  | 0, _ => []
  | n+1, p => (((p % 10000000000000 : ℕ) : ℤ) - 5000000000000) :: readK n (p/10000000000000)

def cert (n p k : ℕ) : Tree := .leaf (readP (n+1) p) (readK n k)
def cut (j : ℕ) (s : G) (a b : Tree) : Tree := .fork j s ⟨0,0⟩ a b

end BarnardSteinerberger.Sectors

/-! Blockwise replay to bound peak kernel memory. -/
namespace BarnardSteinerberger.Sectors

def branch (R : List Row) (j : ℕ) (s t : G) : Option (List Row × List Row) :=
  match R[j]? with
  | none => none
  | some r =>
    match r.zone.split s t with
    | none => none
    | some (z,w) => some (R.set j {r with zone := z}, R.set j {r with zone := w})

def child (R : List Row) (j : ℕ) (s t : G) (b : Bool) : List Row :=
  match branch R j s t with
  | none => []
  | some (a,c) => if b then c else a

lemma paste {S l u : ℤ} {R : List Row} {j : ℕ} {s t : G} {a b : Tree}
    (h : (branch R j s t).isSome)
    (ha : verify S l u a (child R j s t false))
    (hb : verify S l u b (child R j s t true)) :
    verify S l u (.fork j s t a b) R := by
  simp only [child,branch] at h ha hb
  rw [verify]
  split
  · rename_i e; rw [e] at h; contradiction
  · rename_i r e; rw [e] at h ha hb
    split
    · rename_i e'; simp [e'] at h
    · rename_i v w e'
      simp only [e',Bool.false_eq_true,↓reduceIte] at ha hb
      exact Bool.and_eq_true_iff.mpr ⟨ha,hb⟩

end BarnardSteinerberger.Sectors
