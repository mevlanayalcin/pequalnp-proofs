import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_78312__k11_aux
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def mask256 : Nat := 2 ^ 256 - 1
def negD (d w : Nat) : Nat := (w ^^^ mask256) &&& d
def andD (d a b : Nat) : Nat := (a &&& b) &&& d
def orD (d a b : Nat) : Nat := (a ||| b) &&& d
def binD (d : Nat) (isOr : Bool) (a b : Nat) : Nat := if isOr then orD d a b else andD d a b
def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs
def RunD (d y : Nat) (t : ℕ) (ws : List Nat) : Prop :=
  ∀ P : ℕ → List Nat → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (save : Bool),
      negD d a ≠ 0 → negD d a ≠ d → negD d a ∉ (a :: r) →
      P s (negD d a :: kept save a r) → P (s + 1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      (if c then andD d a b else orD d a b) ≠ 0 →
      (if c then andD d a b else orD d a b) ≠ d →
      (if c then andD d a b else orD d a b) ∉ (a :: b :: r) →
      P s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r)) →
      P (s + 1) (a :: b :: r)) → P t ws
section
variable {d y : Nat}
theorem Run.done : RunD d y 0 [y] := fun _ dn _ _ _ => dn
theorem Run.perm {s xs zs} (p : List.Perm xs zs) (h : RunD d y s xs) :
    RunD d y s zs := fun P dn q u b => q p (h P dn q u b)
theorem Run.one {s a r} (save : Bool)
    (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
    (h : RunD d y s (negD d a :: kept save a r)) :
    RunD d y (s + 1) (a :: r) := fun P dn q u b => u save h0 hd hm (h P dn q u b)
theorem Run.two {s a b r} (c ka kb : Bool)
    (h0 : (if c then andD d a b else orD d a b) ≠ 0)
    (hd : (if c then andD d a b else orD d a b) ≠ d)
    (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
    (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))) :
    RunD d y (s + 1) (a :: b :: r) := fun P dn q u v => v c ka kb h0 hd hm (h P dn q u v)
theorem Run.fold {P : ∀ t ws, RunD d y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : RunD d y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (save : Bool)
      (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
      (h : RunD d y s (negD d a :: kept save a r)),
      P _ _ h → P _ _ (Run.one save h0 hd hm h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h0 : (if c then andD d a b else orD d a b) ≠ 0)
      (hd : (if c then andD d a b else orD d a b) ≠ d)
      (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
      (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h0 hd hm h))
    {t ws} (h : RunD d y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : RunD d y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun k h0 hd hm ⟨h', ih⟩ => ⟨Run.one k h0 hd hm h', one k h0 hd hm h' ih⟩)
    (fun c a b h0 hd hm ⟨h', ih⟩ => ⟨Run.two c a b h0 hd hm h', two c a b h0 hd hm h' ih⟩)
  exact hex.elim fun _ hp => hp
end
theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]
theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]
theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h
theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p
theorem run_len {d y s xs} (h : RunD d y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one save _ _ _ _ ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb _ _ _ _ ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega
theorem zero_done {d y t ws} (h : RunD d y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp
def IsConst (d w : Nat) : Prop := (w &&& d) = 0 ∨ (w &&& d) = d
def isConstB (d w : Nat) : Bool := (w &&& d == 0) || (w &&& d == d)
theorem isConstB_iff (d w : Nat) : isConstB d w = true ↔ IsConst d w := by
  simp [isConstB, IsConst]
def Avail (d : Nat) (bank : List Nat) (w : Nat) : Prop :=
  IsConst d w ∨ ∃ v ∈ bank, (v &&& d) = (w &&& d)
def availB (d : Nat) (bank : List Nat) (w : Nat) : Bool :=
  let m := w &&& d
  m == 0 || m == d || bank.any (fun v => (v &&& d) == m)
theorem availB_iff (d : Nat) (bank : List Nat) (w : Nat) :
    availB d bank w = true ↔ Avail d bank w := by
  simp [availB, Avail, IsConst, or_assoc]
def NatReach (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | 0, bank => bank = roots
  | p + 1, bank =>
    (∃ b a, bank = negD d a :: b ∧ NatReach d roots p b ∧ Avail d b a) ∨
    (∃ b a c op, bank = binD d op a c :: b ∧ NatReach d roots p b ∧ Avail d b a ∧ Avail d b c)
def Lower (d : Nat) (roots : List Nat) (T : Nat) (L : Nat) : Prop :=
  ∀ p bank, NatReach d roots p bank → Avail d bank T → L ≤ p
theorem mask256_bit (i : Nat) : mask256.testBit i = decide (i < 256) := by
  rw [mask256, Nat.testBit_two_pow_sub_one]
theorem negD_and_sub {d d1 : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d) (a : Nat) :
    negD d1 a &&& d = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun v => v.testBit i) hd
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [negD, Nat.testBit_and, Nat.testBit_xor] at *
  cases hi : d.testBit i <;> simp_all
theorem andD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    andD d1 a b &&& d = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [andD, Nat.testBit_and] at *
  cases hi : d.testBit i <;> simp_all
theorem orD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    orD d1 a b &&& d = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [orD, Nat.testBit_and, Nat.testBit_or] at *
  cases hi : d.testBit i <;> simp_all
theorem negD_const {d : Nat} (hd : d &&& mask256 = d) {a : Nat} (hc : IsConst d a) :
    IsConst d (negD d a) := by
  rcases hc with h0 | h1
  · right; apply Nat.eq_of_testBit_eq; intro i
    have h0i := congrArg (fun v => v.testBit i) h0
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · left; apply Nat.eq_of_testBit_eq; intro i
    have h1i := congrArg (fun v => v.testBit i) h1
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
theorem binD_const_left {d : Nat} {a b : Nat} (op : Bool) (hc : IsConst d a) :
    (binD d op a b &&& d = 0) ∨ (binD d op a b &&& d = d) ∨ (binD d op a b &&& d = b &&& d) := by
  rcases hc with h0 | h1
  · cases op
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, andD, Nat.testBit_and, Nat.zero_testBit, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · cases op
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, andD, Nat.testBit_and, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; left; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
theorem binD_comm (d : Nat) (op : Bool) (a b : Nat) : binD d op a b = binD d op b a := by
  cases op <;> simp [binD, andD, orD, Nat.and_comm, Nat.or_comm]
theorem avail_cons {d : Nat} {bank : List Nat} (z w : Nat) (h : Avail d bank w) :
    Avail d (z :: bank) w := by
  rcases h with hc | ⟨v, hv, he⟩
  · exact Or.inl hc
  · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, he⟩
theorem avail_of_eq {d : Nat} {bank : List Nat} {v w : Nat}
    (he : v &&& d = w &&& d) (h : Avail d bank v) : Avail d bank w := by
  rcases h with (h0 | h1) | ⟨u, hu, hue⟩
  · exact Or.inl (Or.inl (he.symm.trans h0))
  · exact Or.inl (Or.inr (he.symm.trans h1))
  · exact Or.inr ⟨u, hu, hue.trans he⟩
theorem countP_kept_ge {α : Type} (p : α → Bool) (b : Bool) (a : α) (xs : List α) :
    xs.countP p ≤ (kept b a xs).countP p := by
  cases b <;> simp [kept, List.countP_cons] <;> split <;> omega
theorem contraction {d d1 T : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d)
    (hnc : ¬ IsConst d T) {s ws} (h : RunD d1 T s ws) {roots p bank}
    (hp : NatReach d roots p bank) (hs : ∀ w ∈ ws, Avail d bank w) :
    ∃ q next, NatReach d roots q next ∧ Avail d next T ∧
      q + ws.countP (isConstB d) ≤ p + s := by
  induction h using Run.fold generalizing p bank with
  | done =>
    have hfalse : isConstB d T = false := by
      cases hc : isConstB d T with
      | false => rfl
      | true => exact absurd ((isConstB_iff d T).1 hc) hnc
    exact ⟨p, bank, hp, hs T (by simp), by simp [hfalse]⟩
  | perm eq _ ih =>
    obtain ⟨q, next, hq, ht, hle⟩ := ih hp (fun w hw => hs w (eq.mem_iff.1 hw))
    rw [eq.countP_eq] at hle
    exact ⟨q, next, hq, ht, hle⟩
  | @one s a r save _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    by_cases hca : IsConst d a
    · have hc_neg : IsConst d (negD d1 a) := by
        have e := negD_and_sub hd hsub a
        rcases negD_const hd hca with h0 | h1
        · exact Or.inl (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h0))
        · exact Or.inr (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h1))
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact Or.inl hc_neg
        · exact hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw])
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have h1 : isConstB d (negD d1 a) = true := (isConstB_iff _ _).2 hc_neg
      have h2 : isConstB d a = true := (isConstB_iff _ _).2 hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h1, h2, ite_true] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hreach' : NatReach d roots (p + 1) (negD d a :: bank) := Or.inl ⟨bank, a, rfl, hp, ha⟩
      have hneg_av : Avail d (negD d a :: bank) (negD d1 a) :=
        Or.inr ⟨negD d a, List.mem_cons_self, by rw [negD_and_sub hd hsub a]; simp [negD, Nat.and_assoc, Nat.and_self]⟩
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d (negD d a :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hneg_av
        · exact avail_cons _ _ (hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw]))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have h2 : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd ((isConstB_iff _ _).1 h) hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h2, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
  | @two s a b r conj ka kb _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    have hb := hs b (List.mem_cons_of_mem _ List.mem_cons_self)
    set z1 := if conj then andD d1 a b else orD d1 a b
    set z0 := binD d (!conj) a b
    have hz_eq : z1 &&& d = z0 &&& d := by
      cases conj
      · simp only [z1, z0, Bool.false_eq_true, ite_false, Bool.not_false, binD, ite_true]
        rw [orD_and_sub hsub]; simp [orD, Nat.and_assoc, Nat.and_self]
      · simp only [z1, z0, ite_true, Bool.not_true, Bool.false_eq_true, binD, ite_false]
        rw [andD_and_sub hsub]; simp [andD, Nat.and_assoc, Nat.and_self]
    by_cases hcab : IsConst d a ∨ IsConst d b
    · have hz_av : Avail d bank z1 := by
        apply avail_of_eq hz_eq.symm
        rcases hcab with hca | hcb
        · rcases binD_const_left (!conj) hca with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm hb
        · dsimp only [z0]; rw [binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm ha
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact ha
          · exact hb
          · exact hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      have hcost : (if isConstB d a = true then 1 else 0) + (if isConstB d b = true then 1 else 0)
          ≤ 1 + (if isConstB d z1 = true then 1 else 0) := by
        rcases hcab with hca | hcb
        · have ha1 : isConstB d a = true := (isConstB_iff _ _).2 hca
          rcases binD_const_left (!conj) hca with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq.trans h0))
            simp [ha1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq.trans h1))
            simp [ha1, hz1]; split <;> omega
          · have hzb : isConstB d z1 = isConstB d b := by
              simp only [isConstB, hz_eq.trans he]
            simp [ha1, hzb]
        · have hb1 : isConstB d b = true := (isConstB_iff _ _).2 hcb
          have hz_eq' : z1 &&& d = binD d (!conj) b a &&& d := by rw [hz_eq, binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq'.trans h0))
            simp [hb1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq'.trans h1))
            simp [hb1, hz1]; split <;> omega
          · have hza : isConstB d z1 = isConstB d a := by
              simp only [isConstB, hz_eq'.trans he]
            simp [hb1, hza]
      simp only [List.countP_cons] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hna : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd (Or.inl ((isConstB_iff _ _).1 h)) hcab
      have hnb : isConstB d b = false := by
        cases h : isConstB d b with | false => rfl | true => exact absurd (Or.inr ((isConstB_iff _ _).1 h)) hcab
      have hreach' : NatReach d roots (p + 1) (z0 :: bank) := Or.inr ⟨bank, a, b, !conj, rfl, hp, ha, hb⟩
      have hz_av : Avail d (z0 :: bank) z1 := Or.inr ⟨z0, List.mem_cons_self, hz_eq.symm⟩
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d (z0 :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact avail_cons _ _ ha
          · exact avail_cons _ _ hb
          · exact avail_cons _ _ (hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      simp only [List.countP_cons, hna, hnb, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
theorem mask_idemp (d w : Nat) : (w &&& d) &&& d = w &&& d := by
  simp [Nat.and_assoc, Nat.and_self]
theorem negD_mask (d a : Nat) : negD d (a &&& d) = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [negD, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> simp
theorem andD_mask (d a b : Nat) : andD d (a &&& d) (b &&& d) = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [andD, Nat.testBit_and]
  cases d.testBit i <;> simp
theorem orD_mask (d a b : Nat) : orD d (a &&& d) (b &&& d) = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [orD, Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp
theorem pull_one {d Y k ws} (hd : d &&& mask256 = d) (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a : Nat} (ha : Avail d b a) (hsub : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := negD d a
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hc
        rcases negD_const hd hc with h0 | h1
        · exact hzp.1 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h0)
        · exact hzp.2 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h1)
      obtain ⟨v, hv, hve⟩ := ha.resolve_left ha_nc
      set a' := a &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨v, hv, hve⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : negD d a' = z := negD_mask d a
      have h1 : RunD d Y k (negD d a' :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      have hne0 : negD d a' ≠ 0 := ez.symm ▸ hzp.1
      have hned : negD d a' ≠ d := ez.symm ▸ hzp.2
      by_cases ham : a' ∈ rest
      · have hp2 : rest.Perm (a' :: rest.erase a') := List.perm_cons_erase ham
        have h2 : RunD d Y k (negD d a' :: kept true a' (rest.erase a')) :=
          Run.perm (hp2.cons _) h1
        have hnm : negD d a' ∉ (a' :: rest.erase a') := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase (List.mem_of_mem_erase hm)
        refine ⟨k + 1, rest, le_rfl, hrest_nd, hrest_prop, hrest_sub, ?_⟩
        exact Run.perm hp2.symm (Run.one true hne0 hned hnm h2)
      · have h2 : RunD d Y k (negD d a' :: kept false a' rest) := h1
        have hnm : negD d a' ∉ (a' :: rest) := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase hm
        refine ⟨k + 1, a' :: rest, le_rfl, List.nodup_cons.2 ⟨ham, hrest_nd⟩, ?_, ?_, Run.one false hne0 hned hnm h2⟩
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_prop
          · exact hrest_prop w hw
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_mem
          · exact hrest_sub w hw
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩
theorem pull_two {d Y k ws} (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a c : Nat} (op : Bool) (ha : Avail d b a) (hc : Avail d b c)
    (hsub : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := binD d op a c
  have hz_mask : z &&& d = z := by cases op <;> simp [z, binD, andD, orD, Nat.and_assoc, Nat.and_self]
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hca
        rcases binD_const_left op hca with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans h0)
        · exact hzp.2 (hz_mask.symm.trans h1)
        · rcases hc with hcc | ⟨v, hv, hve⟩
          · rcases hcc with h0 | h1
            · exact hzp.1 (hz_mask.symm.trans (he.trans h0))
            · exact hzp.2 (hz_mask.symm.trans (he.trans h1))
          · exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he.symm.trans hz_mask)⟩)
      have hc_nc : ¬ IsConst d c := by
        intro hcc
        have hz' : z = binD d op c a := binD_comm d op a c
        rcases binD_const_left op hcc with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans (by rw [hz']; exact h0))
        · exact hzp.2 (hz_mask.symm.trans (by rw [hz']; exact h1))
        · rcases ha with hca | ⟨v, hv, hve⟩
          · exact absurd hca ha_nc
          · have he' : z &&& d = a &&& d := hz'.symm ▸ he
            exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he'.symm.trans hz_mask)⟩)
      obtain ⟨va, hva, hvae⟩ := ha.resolve_left ha_nc
      obtain ⟨vc, hvc, hvce⟩ := hc.resolve_left hc_nc
      set a' := a &&& d
      set c' := c &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨va, hva, hvae⟩
      have hc'_mem : c' ∈ b.map (· &&& d) := List.mem_map.2 ⟨vc, hvc, hvce⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      have hc'_prop : c' ≠ 0 ∧ c' ≠ d := ⟨fun e => hc_nc (Or.inl e), fun e => hc_nc (Or.inr e)⟩
      have hne_ac : a' ≠ c' := by
        intro heq
        dsimp only [a', c'] at heq
        have hz_eq : z = a' := by
          cases op
          · simp only [z, binD, Bool.false_eq_true, ite_false]; rw [← andD_mask, ← heq]; simp [andD, a', Nat.and_assoc, Nat.and_self]
          · simp only [z, binD, ite_true]; rw [← orD_mask, ← heq]; simp [orD, a', Nat.and_assoc, Nat.and_self]
        exact hzb (hz_eq ▸ ha'_mem)
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : (if !op then andD d a' c' else orD d a' c') = z := by
        cases op
        · simp [z, binD, a', c', andD_mask]
        · simp [z, binD, a', c', orD_mask]
      have h1 : RunD d Y k ((if !op then andD d a' c' else orD d a' c') :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      set ka := decide (a' ∈ rest)
      set kb := decide (c' ∈ rest)
      set tail := (rest.erase a').erase c'
      have htail_nd : tail.Nodup := (hrest_nd.erase a').erase c'
      have hna_tail : a' ∉ tail := by
        intro hm; exact hrest_nd.not_mem_erase (List.mem_of_mem_erase hm)
      have hnc_tail : c' ∉ tail := (hrest_nd.erase a').not_mem_erase
      have hna_mid : a' ∉ kept kb c' tail := by
        rw [mem_kept]; rintro (⟨_, h⟩ | h)
        · exact hne_ac h
        · exact hna_tail h
      have hrest_perm : rest.Perm (kept ka a' (kept kb c' tail)) := by
        refine (List.perm_ext_iff_of_nodup hrest_nd (nodup_kept ka a' _ (nodup_kept kb c' _ htail_nd hnc_tail) hna_mid)).2 ?_
        intro x
        rw [mem_kept, mem_kept, (hrest_nd.erase a').mem_erase_iff, hrest_nd.mem_erase_iff]
        by_cases hxa : x = a' <;> by_cases hxc : x = c' <;> by_cases hxr : x ∈ rest <;>
          simp_all [ka, kb]
      have h2 := Run.perm (hrest_perm.cons _) h1
      have hne0 : (if !op then andD d a' c' else orD d a' c') ≠ 0 := ez.symm ▸ hzp.1
      have hned : (if !op then andD d a' c' else orD d a' c') ≠ d := ez.symm ▸ hzp.2
      have hnm : (if !op then andD d a' c' else orD d a' c') ∉ (a' :: c' :: tail) := by
        rw [ez, List.mem_cons, List.mem_cons]; rintro (e | e | hm)
        · exact hzb (e ▸ ha'_mem)
        · exact hzb (e ▸ hc'_mem)
        · exact hnd.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
      have h3 : RunD d Y (k + 1) (a' :: c' :: tail) := Run.two (!op) ka kb hne0 hned hnm h2
      have hnd3 : (a' :: c' :: tail).Nodup :=
        List.nodup_cons.2 ⟨by simp [hne_ac, hna_tail], List.nodup_cons.2 ⟨hnc_tail, htail_nd⟩⟩
      refine ⟨k + 1, a' :: c' :: tail, le_rfl, hnd3, ?_, ?_, h3⟩
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_prop
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_prop
          · exact hrest_prop w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_mem
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_mem
          · exact hrest_sub w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩
theorem reach_to_run_aux {d : Nat} {roots : List Nat} {p bank} (hd : d &&& mask256 = d)
    (hr : NatReach d roots p bank) :
    ∀ {Y k ws}, ws.Nodup → (∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) →
      (∀ w ∈ ws, w ∈ bank.map (· &&& d)) → RunD d Y k ws →
      ∃ k' ws', k' ≤ p + k ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
        (∀ w ∈ ws', w ∈ roots.map (· &&& d)) ∧ RunD d Y k' ws' := by
  induction p generalizing bank with
  | zero =>
    intro Y k ws hnd hprop hsub hrun
    subst hr
    exact ⟨k, ws, by omega, hnd, hprop, hsub, hrun⟩
  | succ p ih =>
    intro Y k ws hnd hprop hsub hrun
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · have hsub' : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw; simp only [List.map_cons, negD, Nat.and_assoc, Nat.and_self] at this; exact this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_one hd hnd hprop hrun ha hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩
    · have hsub' : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw
        have ez : binD d op a c &&& d = binD d op a c := by cases op <;> simp [binD, andD, orD, Nat.and_assoc, Nat.and_self]
        simpa [List.map_cons, ez] using this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_two hnd hprop hrun op ha hc hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩
theorem reach_to_run {d : Nat} {roots : List Nat} {T : Nat} {p bank} (hd : d &&& mask256 = d)
    (hnc : ¬ IsConst d T) (hr : NatReach d roots p bank) (ha : Avail d bank T) :
    ∃ s ws, s ≤ p ∧ ws.Nodup ∧ (∀ w ∈ ws, w ∈ roots.map (· &&& d)) ∧ RunD d (T &&& d) s ws := by
  obtain ⟨v, hv, hve⟩ := ha.resolve_left hnc
  have hprop : ∀ w ∈ [T &&& d], w ≠ 0 ∧ w ≠ d := by
    intro w hw; rw [List.mem_singleton.1 hw]
    exact ⟨fun e => hnc (Or.inl e), fun e => hnc (Or.inr e)⟩
  have hsub : ∀ w ∈ [T &&& d], w ∈ bank.map (· &&& d) := by
    intro w hw; rw [List.mem_singleton.1 hw]; exact List.mem_map.2 ⟨v, hv, hve⟩
  obtain ⟨s, ws, hs, hnd, _, hsub', hrun⟩ := reach_to_run_aux hd hr (List.nodup_singleton _) hprop hsub Run.done
  exact ⟨s, ws, by omega, hnd, hsub', hrun⟩
theorem runD_bits {d y s ws} (hd : d &&& mask256 = d) (h : RunD d y s ws) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  have hmi : mask256.testBit i = true := by
    have := congrArg (fun v => v.testBit i) hd; simp [Nat.testBit_and, hi] at this; exact this
  have hmj : mask256.testBit j = true := by
    have := congrArg (fun v => v.testBit j) hd; simp [Nat.testBit_and, hj] at this; exact this
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self
    intro w hm; cases save <;> simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm
    · rcases hm with rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact hw _ (by simp [hr])
    · rcases hm with rfl | rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact ha
      · exact hw _ (by simp [hr])
  | two conj ka kb _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; cases conj <;> cases ka <;> cases kb <;>
      simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm <;>
      rcases hm with rfl | hr <;>
      first | simp [andD, orD, ha, hb, hi, hj] | exact hw _ (by simp only [List.mem_cons]; tauto)
theorem runD_bits_le {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i ≤ w.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (hp.length_eq.trans hl) (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at hm
    rcases hm with rfl | hr
    · cases conj <;> simp only [andD, orD, ite_true, Bool.false_eq_true, ite_false, Nat.testBit_and, Nat.testBit_or, hi, hj, Bool.and_true] <;> grind
    · exact hw _ (by simp [hr])
def moveBits (tag d w : Nat) : Nat :=
  ((w &&& tag) <<< d) ||| ((w >>> d) &&& tag) |||
    (w ^^^ ((w &&& tag) ||| (w &&& (tag <<< d))))
theorem moved (tag d i w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    (moveBits tag d w).testBit i =
      (if tag.testBit i then w.testBit (d + i)
       else if (tag <<< d).testBit i then w.testBit (i - d) else w.testBit i) := by
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  simp only [moveBits, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_xor] at *
  by_cases hi : d ≤ i <;> simp [hi] at * <;> grind
theorem move_hom (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) (a b : Nat) :
    moveBits tag d (a &&& b) = (moveBits tag d a &&& moveBits tag d b) ∧
    moveBits tag d (a ||| b) = (moveBits tag d a ||| moveBits tag d b) ∧
    moveBits tag d (a ^^^ b) = (moveBits tag d a ^^^ moveBits tag d b) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, moved tag d i _ h] <;>
    split_ifs <;> simp
theorem move_zero (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) : moveBits tag d 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; rw [moved tag d i 0 h]; split_ifs <;> simp
def applyMoves (ms : List (Nat × Nat)) (w : Nat) : Nat :=
  ms.foldl (fun acc p => moveBits p.1 p.2 acc) w
def moveOK256 (p : Nat × Nat) : Bool :=
  (p.1 &&& (p.1 <<< p.2) == 0) && (moveBits p.1 p.2 mask256 == mask256)
theorem applyMoves_hom (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    (∀ a b, applyMoves ms (a &&& b) = applyMoves ms a &&& applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ||| b) = applyMoves ms a ||| applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ^^^ b) = applyMoves ms a ^^^ applyMoves ms b) ∧
    applyMoves ms 0 = 0 ∧ applyMoves ms mask256 = mask256 := by
  induction ms with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    obtain ⟨⟨hz, hm⟩, hps⟩ := hok
    obtain ⟨hand, hor, hxor, h0, h256⟩ := ih hps
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).1]; exact hand _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.1]; exact hor _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.2]; exact hxor _ _
    · simp only [applyMoves, List.foldl_cons, move_zero p.1 p.2 hz]; exact h0
    · simp only [applyMoves, List.foldl_cons, hm]; exact h256
theorem move_invol (tag d w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    moveBits tag d (moveBits tag d w) = w := by
  apply Nat.eq_of_testBit_eq; intro i
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  rw [moved tag d i _ h]
  by_cases h1 : tag.testBit i = true
  · simp only [h1, ite_true, moved tag d (d + i) w h]
    have h2 : tag.testBit (d + i) = false := by
      have htd := congrArg (fun v : Nat => v.testBit (d + i)) h
      simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit] at htd
      have hge : d ≤ d + i := Nat.le_add_right d i
      have hsub : d + i - d = i := Nat.add_sub_cancel_left d i
      simp [hge, hsub, h1] at htd; exact htd
    have h3 : (tag <<< d).testBit (d + i) = true := by
      simp [Nat.testBit_shiftLeft, Nat.le_add_right, Nat.add_sub_cancel_left, h1]
    simp [h2, h3, Nat.add_sub_cancel_left]
  · simp only [h1, ite_false]
    by_cases h2 : (tag <<< d).testBit i = true
    · simp only [h2, ite_true, moved tag d (i - d) w h]
      rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      simp [h2.2, Nat.add_sub_of_le h2.1]
    · simp [h1, h2, moved tag d i w h]
theorem applyMoves_inj (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    Function.Injective (applyMoves ms) := by
  induction ms with
  | nil => intro a b h; exact h
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    intro a b h
    simp only [applyMoves, List.foldl_cons] at h
    have h1 := ih hok.2 h
    have := congrArg (moveBits p.1 p.2) h1
    rwa [move_invol p.1 p.2 a hok.1.1, move_invol p.1 p.2 b hok.1.1] at this
theorem applyMoves_runD {d Y s} (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d = d) (hY : applyMoves ms Y = Y) {ws} (h : RunD d Y s ws) :
    RunD d Y s (ws.map (applyMoves ms)) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hinj := applyMoves_inj ms hok
  have hneg : ∀ a, applyMoves ms (negD d a) = negD d (applyMoves ms a) := fun a => by
    simp only [negD, hand, hxor, h256, hd]
  have hand' : ∀ a b, applyMoves ms (andD d a b) = andD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [andD, hand, hd]
  have hor' : ∀ a b, applyMoves ms (orD d a b) = orD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [orD, hand, hor, hd]
  rw [← hY]
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map _) ih
  | @one s a r save hne0 hned hnm _ ih =>
    have e1 : (negD d a :: kept save a r).map (applyMoves ms) =
        negD d (applyMoves ms a) :: kept save (applyMoves ms a) (r.map (applyMoves ms)) := by
      simp [kept_map, hneg]
    rw [e1] at ih
    refine Run.one save ?_ ?_ ?_ ih
    · intro e; rw [← hneg] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← hneg] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← hneg, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)
  | @two s a b r conj ka kb hne0 hned hnm _ ih =>
    have eop : applyMoves ms (if conj then andD d a b else orD d a b) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) := by
      cases conj <;> simp [hand', hor']
    have e1 : ((if conj then andD d a b else orD d a b) :: kept ka a (kept kb b r)).map (applyMoves ms) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) ::
          kept ka (applyMoves ms a) (kept kb (applyMoves ms b) (r.map (applyMoves ms))) := by
      simp [kept_map, eop]
    rw [e1] at ih
    refine Run.two conj ka kb ?_ ?_ ?_ ih
    · intro e; rw [← eop] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← eop] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← eop, ← List.map_cons, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)
theorem reach_map_moves (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    {d1 d2 : Nat} (hd : applyMoves ms d2 = d1)
    {roots1 roots2 : List Nat} (hroots : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r)) :
    ∀ {p bank}, NatReach d2 roots2 p bank →
      ∃ bank', NatReach d1 roots1 p bank' ∧ ∀ v ∈ bank, Avail d1 bank' (applyMoves ms v) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hav : ∀ {b b' w}, (∀ v ∈ b, Avail d1 b' (applyMoves ms v)) →
      Avail d2 b w → Avail d1 b' (applyMoves ms w) := by
    intro b b' w hbb hw
    rcases hw with (hz | h1) | ⟨v, hv, he⟩
    · exact Or.inl (Or.inl (by rw [← hd, ← hand, hz, h0]))
    · exact Or.inl (Or.inr (by rw [← hd, ← hand, h1]))
    · have hve : applyMoves ms v &&& d1 = applyMoves ms w &&& d1 := by rw [← hd, ← hand, ← hand, he]
      exact avail_of_eq hve (hbb v hv)
  intro p
  induction p with
  | zero =>
    intro bank hr; subst hr
    exact ⟨roots1, rfl, hroots⟩
  | succ p ih =>
    intro bank hr
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha
      refine ⟨negD d1 (applyMoves ms a) :: b', Or.inl ⟨b', applyMoves ms a, rfl, hrb', ha'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨negD d1 (applyMoves ms a), List.mem_cons_self, by simp only [negD, hand, hxor, h256, hd]⟩
      · exact avail_cons _ _ (hbb v hv)
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha; have hc' := hav hbb hc
      refine ⟨binD d1 op (applyMoves ms a) (applyMoves ms c) :: b',
        Or.inr ⟨b', applyMoves ms a, applyMoves ms c, op, rfl, hrb', ha', hc'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨binD d1 op (applyMoves ms a) (applyMoves ms c), List.mem_cons_self, by
          cases op <;> simp only [binD, andD, orD, hand, hor, hd, ite_true, ite_false, Bool.false_eq_true]⟩
      · exact avail_cons _ _ (hbb v hv)
theorem lower_iso {d1 d2 T1 T2 L : Nat} {roots1 roots2 : List Nat}
    (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d2 = d1) (hT : applyMoves ms T2 = T1)
    (hroots : roots2.all (fun r => availB d1 roots1 (applyMoves ms r)) = true)
    (h1 : Lower d1 roots1 T1 L) : Lower d2 roots2 T2 L := by
  obtain ⟨hand, _, _, h0, _⟩ := applyMoves_hom ms hok
  have hr : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r) := fun r hr =>
    (availB_iff _ _ _).1 (List.all_eq_true.1 hroots r hr)
  intro p bank hreach ha
  obtain ⟨bank', hrb', hbb⟩ := reach_map_moves ms hok hd hr hreach
  apply h1 p bank' hrb'
  rcases ha with (hz | ho) | ⟨v, hv, he⟩
  · exact Or.inl (Or.inl (by rw [← hT, ← hd, ← hand, hz, h0]))
  · exact Or.inl (Or.inr (by rw [← hT, ← hd, ← hand, ho]))
  · have hve : applyMoves ms v &&& d1 = T1 &&& d1 := by rw [← hT, ← hd, ← hand, ← hand, he]
    exact avail_of_eq hve (hbb v hv)
def pairOK (d T : Nat) (p : Nat × Nat) : Bool :=
  d.testBit p.1 && d.testBit p.2 && (T.testBit p.1 != T.testBit p.2)
def essOK (d T : Nat) (roots : List Nat) (a : Nat) (p : Nat × Nat) : Bool :=
  pairOK d T p && roots.all (fun v => (v == a) || (v.testBit p.1 == v.testBit p.2))
def runChoices (d : Nat) (pool : List Nat) : Nat → Nat → Option (List Nat)
  | 0, _ => some pool
  | p + 1, bits =>
    let code := bits &&& 1023
    let op := code &&& 3
    let ia := (code >>> 2) &&& 15
    let ib := (code >>> 6) &&& 15
    if ia < pool.length && (op == 2 || ib < pool.length) then
      let a := pool.getD ia 0
      let b := pool.getD ib 0
      let w := if op == 2 then negD d a else binD d (op == 1) a b
      runChoices d (pool ++ [w]) p (bits >>> 10)
    else none
theorem getD_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi
theorem runChoices_sound {d : Nat} {roots : List Nat} :
    ∀ (p bits q : Nat) (bank pool result : List Nat),
      NatReach d roots q bank →
      (∀ v ∈ pool, Avail d bank v) →
      runChoices d pool p bits = some result →
      ∃ bank', NatReach d roots (q + p) bank' ∧ ∀ v ∈ result, Avail d bank' v
  | 0, _, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices, Option.some.injEq] at hok; subst hok; exact ⟨bank, hr, hsup⟩
  | p + 1, bits, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices] at hok
    split at hok
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hcond
      obtain ⟨hia, hopb⟩ := hcond
      set code := bits &&& 1023
      set op := code &&& 3
      set ia := (code >>> 2) &&& 15
      set ib := (code >>> 6) &&& 15
      set a := pool.getD ia 0
      set b := pool.getD ib 0
      set w := if op == 2 then negD d a else binD d (op == 1) a b
      have ha : Avail d bank a := hsup a (getD_mem hia)
      have hr1 : NatReach d roots (q + 1) (w :: bank) := by
        by_cases h2 : op = 2
        · simp only [w, h2, beq_self_eq_true, ite_true]
          exact Or.inl ⟨bank, a, rfl, hr, ha⟩
        · have hib : ib < pool.length := hopb.resolve_left h2
          have hb : Avail d bank b := hsup b (getD_mem hib)
          simp only [w, h2, beq_iff_eq, ite_false]
          exact Or.inr ⟨bank, a, b, (op == 1), rfl, hr, ha, hb⟩
      have hsup1 : ∀ v ∈ pool ++ [w], Avail d (w :: bank) v := by
        intro v hv; rcases List.mem_append.1 hv with hv | hv
        · exact avail_cons _ _ (hsup v hv)
        · rw [List.mem_singleton.1 hv]; exact Or.inr ⟨w, List.mem_cons_self, rfl⟩
      obtain ⟨bank', hrb', hsb'⟩ := runChoices_sound p (bits >>> 10) (q + 1) (w :: bank) (pool ++ [w]) result hr1 hsup1 hok
      exact ⟨bank', by simpa [Nat.add_assoc, Nat.add_comm 1] using hrb', hsb'⟩
    · contradiction
def checkCutEntry (dSub : Nat) (rootsSub : List Nat) (LSub s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  let p := (hint >>> 8) &&& 15
  decide (s + p < LSub + ws.countP (isConstB dSub)) &&
  match runChoices dSub rootsSub p (hint >>> 12) with
  | none => false
  | some pool => ws.all (availB dSub pool)
theorem checkCutEntry_sound {d dSub T TSub LSub s : Nat} {rootsSub ws : List Nat}
    (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub) (hncSub : isConstB dSub TSub = false)
    (hprior : Lower dSub rootsSub TSub LSub) (hint : Nat)
    (hchk : checkCutEntry dSub rootsSub LSub s ws hint = true) :
    ¬ RunD d (T &&& d) s ws := by
  intro hrun
  simp only [checkCutEntry, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hineq, hmatch⟩ := hchk
  cases hrc : runChoices dSub rootsSub ((hint >>> 8) &&& 15) (hint >>> 12) with
  | none => rw [hrc] at hmatch; contradiction
  | some pool =>
    rw [hrc] at hmatch
    have hsup0 : ∀ v ∈ rootsSub, Avail dSub rootsSub v := fun v hv => Or.inr ⟨v, hv, rfl⟩
    obtain ⟨bank, hrb, hsb⟩ := runChoices_sound _ _ 0 rootsSub rootsSub pool rfl hsup0 hrc
    simp only [Nat.zero_add] at hrb
    have hws_av : ∀ w ∈ ws, Avail dSub bank w := by
      intro w hw
      have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hmatch w hw)
      rcases hav with hc | ⟨v, hv, he⟩
      · exact Or.inl hc
      · exact avail_of_eq he (hsb v hv)
    have hnc' : ¬ IsConst dSub (T &&& d) := by
      intro h; have e : (T &&& d) &&& dSub = TSub &&& dSub := by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
      rcases h with h0 | h1
      · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
      · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
    obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hnc' hrun hrb hws_av
    have hL := hprior q next hq (avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht)
    omega
def coversP (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s + 1 then
    pairs.all (fun p => ws.any (fun w => !w.testBit p.1 && w.testBit p.2))
  else
    pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))
theorem coversP_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : coversP pairs s ws = true := by
  unfold coversP
  by_cases hl : ws.length = s + 1
  · simp only [hl, beq_self_eq_true, ite_true, List.all_eq_true, List.any_eq_true]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have hle := runD_bits_le h hl v u hp.1.1.2 hp.1.1.1 (fun w hw => by
      have hbad := hall w hw
      cases hu : w.testBit u <;> cases hv : w.testBit v <;> simp_all)
    rw [hp.1.2, hp.2] at hle; contradiction
  · simp only [hl, beq_iff_eq, ite_false, List.all_eq_true, List.any_eq_true, bne_iff_ne]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
    rw [hp.1.2, hp.2] at heq; contradiction
def unorientedCov (pairs : List (Nat × Nat)) (ws : List Nat) : Bool :=
  pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))
theorem unorientedCov_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : unorientedCov pairs ws = true := by
  simp only [unorientedCov, List.all_eq_true, List.any_eq_true, bne_iff_ne]
  intro ⟨u, v⟩ hm
  have hp := List.all_eq_true.1 hpairs (u, v) hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
  by_contra! hall
  have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
  rw [hp.1.2, hp.2] at heq; contradiction
def maskP (m : Nat) : Nat := 2 ^ m - 1
def projBit (rs : List Nat) (w : Nat) : Nat :=
  rs.foldr (fun r acc => (acc <<< 1) ||| (if w.testBit r then 1 else 0)) 0
theorem projBit_testBit (rs : List Nat) (w : Nat) (i : Nat) :
    (projBit rs w).testBit i = if h : i < rs.length then w.testBit rs[i] else false := by
  induction rs generalizing i with
  | nil => simp [projBit]
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.not_le.2 Nat.zero_lt_one, decide_false, Bool.false_and, Bool.false_or,
        List.length_cons, Nat.zero_lt_succ, dite_true, List.getElem_cons_zero]
      cases w.testBit r <;> simp
    | succ i =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.succ_le_succ (Nat.zero_le i), decide_true, Bool.true_and, Nat.add_sub_cancel,
        List.length_cons, Nat.succ_lt_succ_iff, List.getElem_cons_succ]
      have h1 : (if w.testBit r = true then 1 else 0).testBit (i + 1) = false := by
        cases w.testBit r <;> simp [Nat.testBit_succ]
      rw [h1, Bool.or_false]; exact ih i
theorem projBit_negD {dm : Nat} (hd : dm &&& mask256 = dm) {rs : List Nat}
    (hrs : ∀ r ∈ rs, dm.testBit r = true) (w : Nat) :
    projBit rs (negD dm w) = projBit rs w ^^^ maskP rs.length := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_xor, projBit_testBit, maskP, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < rs.length
  · have hdr := hrs rs[i] (List.getElem_mem hi)
    have hmr : mask256.testBit rs[i] = true := by
      have := congrArg (fun v => v.testBit rs[i]) hd; simp [Nat.testBit_and, hdr] at this; exact this
    simp [hi, negD, hdr, hmr]
  · simp [hi]
theorem projBit_andD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (andD dm a b) = projBit rs a &&& projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_and, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, andD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]
theorem projBit_orD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (orD dm a b) = projBit rs a ||| projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_or, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, orD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]
theorem foldl_or_testBit {α : Type} (g : α → Nat) (xs : List α) (acc i : Nat) :
    (xs.foldl (fun a x => a ||| g x) acc).testBit i = (acc.testBit i || xs.any (fun x => (g x).testBit i)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, List.any_cons, Bool.or_assoc]
def coversD (mp s : Nat) (dws : List (Nat × Nat × Nat)) : Bool :=
  if dws.length == s + 1 then
    dws.foldl (fun acc d => acc ||| ((d.2.1 ^^^ mp) &&& d.2.2)) 0 == mp
  else
    dws.foldl (fun acc d => acc ||| (d.2.1 ^^^ d.2.2)) 0 == mp
theorem coversD_eq (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) :
    coversD (maskP pairs.length) s (ws.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) =
      coversP pairs s ws := by
  set r1s := pairs.map Prod.fst
  set r2s := pairs.map Prod.snd
  set mp := maskP pairs.length
  have hr1 : r1s.length = pairs.length := List.length_map _
  have hr2 : r2s.length = pairs.length := List.length_map _
  unfold coversD coversP
  simp only [List.length_map]
  split
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
        Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
            Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true, r1s, r2s, List.getElem_map]
          exact hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Nat.testBit_two_pow_sub_one, decide_false, Bool.xor_false, Bool.and_false, not_false_eq_true, Bool.false_eq_true]
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s, bne] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true, r1s, r2s, List.getElem_map]
          simpa [bne] using hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Bool.xor_false, Bool.false_eq_true, not_false_eq_true]
theorem erase_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (hinj : Function.Injective f) (xs : List α) (a : α) :
    (xs.map f).erase (f a) = (xs.erase a).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.erase_cons]
    by_cases h : x = a
    · subst h; simp
    · have hf : (f x == f a) = false := beq_false_of_ne (fun e => h (hinj e))
      have hx : (x == a) = false := beq_false_of_ne h
      simp [hf, hx, ih]
def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat + c.toNat
  let y := (!e).toNat + (!f).toNat
  if a then (if d then y else max x (max y (x + y - 1))) else (if d then 0 else x)
theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel
theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel
theorem score_bound {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1)
    (v : Nat → Nat) (hand : ∀ a b, v (andD d a b) ≤ v a + v b)
    (hor : ∀ a b, v (orD d a b) ≤ v a + v b) : v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => rw [← (p.map v).sum_eq]; exact ih (p.length_eq.trans hl)
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h; cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | grw [← Nat.add_assoc, ← hand]; exact ih' | grw [← Nat.add_assoc, ← hor]; exact ih'
def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)
theorem eval6_bound {dm y s ws} (h : RunD dm y s ws) (hl : ws.length = s + 1)
    (a b c d e f : Nat)
    (ha : dm.testBit a = true) (hb : dm.testBit b = true) (hc : dm.testBit c = true)
    (hd : dm.testBit d = true) (he : dm.testBit e = true) (hf : dm.testBit f = true) :
    eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, andD, Nat.testBit_and, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, orD, Nat.testBit_and, Nat.testBit_or, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
def sumBelow (v : Nat → Nat) : List Nat → Nat → Bool
  | [], n => n != 0
  | w :: ws, n => decide (v w < n) && sumBelow v ws (n - v w)
theorem sumBelow_iff (v : Nat → Nat) (ws : List Nat) (n : Nat) :
    sumBelow v ws n = true ↔ (ws.map v).sum < n := by
  induction ws generalizing n with
  | nil => simp [sumBelow]
  | cons w ws ih => rw [sumBelow, Bool.and_eq_true, decide_eq_true_eq, ih, List.map_cons, List.sum_cons]; omega
def scoreCheck (dm y s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  let a := code &&& 255
  let b := (code >>> 8) &&& 255
  let c := (code >>> 16) &&& 255
  let d := (code >>> 24) &&& 255
  let e := (code >>> 32) &&& 255
  let f := (code >>> 40) &&& 255
  dm.testBit a && dm.testBit b && dm.testBit c && dm.testBit d && dm.testBit e && dm.testBit f &&
    ws.length == s + 1 && sumBelow (eval6 a b c d e f) ws (eval6 a b c d e f y)
theorem scoreCheck_no {dm y s ws} (h : RunD dm y s ws) (code : Nat) :
    scoreCheck dm y s ws code = false := by
  unfold scoreCheck
  by_cases hok : dm.testBit (code &&& 255) = true ∧ dm.testBit ((code >>> 8) &&& 255) = true ∧
      dm.testBit ((code >>> 16) &&& 255) = true ∧ dm.testBit ((code >>> 24) &&& 255) = true ∧
      dm.testBit ((code >>> 32) &&& 255) = true ∧ dm.testBit ((code >>> 40) &&& 255) = true ∧
      ws.length = s + 1
  · obtain ⟨ha, hb, hc, hd, he, hf, hl⟩ := hok
    simp only [ha, hb, hc, hd, he, hf, hl, beq_self_eq_true, Bool.true_and]
    by_contra hbad
    have hsum := (sumBelow_iff _ _ _).1 (Bool.eq_true_of_not_eq_false hbad)
    exact (Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _ ha hb hc hd he hf)) hsum
  · by_contra hbad
    have ht := Bool.eq_true_of_not_eq_false hbad
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    exact hok ⟨ht.1.1.1.1.1.1.1, ht.1.1.1.1.1.1.2, ht.1.1.1.1.1.2, ht.1.1.1.1.2, ht.1.1.1.2, ht.1.1.2, ht.1.2⟩
def scr (dm y s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck dm y s zs)
theorem scr_no {dm y s : Nat} (pool : List Nat) {zs : List Nat}
    (h : RunD dm y s zs) : scr dm y s pool zs = false := by
  unfold scr; rw [Bool.and_eq_false_iff]; right; rw [List.any_eq_false]
  intro x _; rw [scoreCheck_no h x]; simp
def nextD (dm : Nat) (slack : Nat) (ws : List Nat) (f : List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(ws.contains w) &&
         (f (w :: ra) || (slack ≥ 2 && f (w :: a :: ra))))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(ws.contains w) &&
            (f (w :: r) || (slack ≥ 1 && (f (w :: a :: r) || f (w :: b :: r))) ||
              (slack ≥ 2 && f (w :: a :: b :: r))))
theorem nextD_one {dm y a rest} {save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h0 : negD dm a ≠ 0) (hd : negD dm a ≠ dm) (hnm : negD dm a ∉ (a :: rest))
    (h : RunD dm y s (negD dm a :: kept save a rest))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s + 2 - ws.length := by cases save <;> simp [kept] at hh <;> omega
  have hnc : ws.contains (negD dm a) = false := by
    cases h : ws.contains (negD dm a) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : (negD dm a != 0) = true := bne_iff_ne.2 h0
  have hdb : (negD dm a != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left; rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true => simp [kept] at ht hh; simp [ht, show 2 ≤ s + 2 - ws.length by omega]
theorem nextD_two_sorted {dm y a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hnc : ws.contains (if conj then andD dm a b else orD dm a b) = false := by
    cases h : ws.contains (if conj then andD dm a b else orD dm a b) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : ((if conj then andD dm a b else orD dm a b) != 0) = true := bne_iff_ne.2 h0
  have hdb : ((if conj then andD dm a b else orD dm a b) != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right; apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true] <;>
    first | (simp [show 2 ≤ s + 2 - ws.length by omega]) | (simp [show 1 ≤ s + 2 - ws.length by omega])
theorem nextD_two {dm y a b rest} {conj ka kb : Bool} {s ws} (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact nextD_two_sorted hab p h0 hd hnm h f hf
  · have he : (if conj then andD dm a b else orD dm a b) = (if conj then andD dm b a else orD dm b a) := by
      cases conj <;> simp [andD, orD, Nat.and_comm, Nat.or_comm]
    have hnm' : (if conj then andD dm b a else orD dm b a) ∉ (b :: a :: rest) := by
      rw [← he]; intro hm; exact hnm ((List.Perm.swap _ _ _).mem_iff.1 hm)
    apply nextD_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p)
      (he ▸ h0) (he ▸ hd) hnm' _ f hf
    rw [he] at h; apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]; exact List.Perm.swap _ _ _
theorem nextD_complete {dm y t ws} (h : RunD dm y t ws) :
    ∀ s, t = s + 1 → ∀ zs, ws.Perm zs → ∀ f : List Nat → Bool,
      (∀ ys, RunD dm y s ys → f ys = true) →
      nextD dm (s + 2 - zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one save h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_one p h0 hd hnm h f hf
  | two conj ka kb h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_two p h0 hd hnm h f hf
def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, i => f i && span f n (i + 1)
theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o + n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h; intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)
theorem range_split {P : Nat → Prop} {lo mid hi : Nat}
    (h1 : ∀ i, lo ≤ i → i < mid → P i) (h2 : ∀ i, mid ≤ i → i < hi → P i) :
    ∀ i, lo ≤ i → i < hi → P i := fun i hlo hhi =>
  if h : i < mid then h1 i hlo h else h2 i (Nat.le_of_not_lt h) hhi
def fld (T w i : Nat) : Nat :=
  (T >>> (w * i)) &&& (if w == 32 then 4294967295 else if w == 52 then 4503599627370495 else if w == 256 then mask256 else 2 ^ w - 1)
def bsr (read : Nat → Nat) (h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if read ((lo + hi) / 2) ≤ h then bsr read h f ((lo + hi) / 2) hi
       else bsr read h f lo ((lo + hi) / 2))
    else lo
def hw256 (seed w : Nat) : Nat :=
  let x64 := (((w &&& 4294967295) ^^^ seed) * 2654435761 +
            (((w >>> 32) &&& 4294967295) ^^^ seed) * 2246822519 +
            (((w >>> 64) &&& 4294967295) ^^^ seed) * 3266489917 +
            (((w >>> 96) &&& 4294967295) ^^^ seed) * 668265263 +
            (((w >>> 128) &&& 4294967295) ^^^ seed) * 374761393 +
            (((w >>> 160) &&& 4294967295) ^^^ seed) * 1274126177 +
            (((w >>> 192) &&& 4294967295) ^^^ seed) * 2869860233 +
            (((w >>> 224) &&& 4294967295) ^^^ seed) * 1640531527) &&& 18446744073709551615
  let x := (x64 ^^^ (x64 >>> 32)) &&& 4294967295
  let y := ((x ^^^ (x >>> 16)) * 2246822519) &&& 4294967295
  ((y ^^^ (y >>> 13)) * 3266489917) &&& 4294967295
def hz (seed : Nat) : List Nat → Nat
  | [] => 0
  | w :: t => hw256 seed w + 2654435761 + hz seed t
def hk (seed : Nat) (zs : List Nat) : Nat := hz seed zs &&& 4294967295
def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))
def foundH (S : Nat → Nat → List Nat) (N : Nat → Nat) (htAt : Nat → Nat → Nat)
    (idxH : Nat → Nat → Nat) (s h : Nat) (zs : List Nat) : Bool :=
  let i := idxH s h
  decide (i < N s) && (htAt s i == h) && zs.isPerm (S s i)
def nextD_decor (dm mp : Nat) (slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  dws.any fun da =>
    let a := da.1
    let ra := dws.erase da
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
         let dw := (w, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
         (f (dw :: ra) || (slack ≥ 2 && f (dw :: da :: ra))))) ||
    ra.any fun db =>
      let b := db.1
      a ≤ b && (let r := ra.erase db
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
            let dw := if conj then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                      else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
            (f (dw :: r) || (slack ≥ 1 && (f (dw :: da :: r) || f (dw :: db :: r))) ||
              (slack ≥ 2 && f (dw :: da :: db :: r))))
theorem nextD_decor_gen (dm mp : Nat) (dec : Nat → Nat × Nat × Nat)
    (hfst : ∀ w, (dec w).1 = w)
    (hneg : ∀ a, (negD dm a, (dec a).2.1 ^^^ mp, (dec a).2.2 ^^^ mp) = dec (negD dm a))
    (hbin : ∀ (c : Bool) a b,
      (if c then (if c then andD dm a b else orD dm a b, (dec a).2.1 &&& (dec b).2.1, (dec a).2.2 &&& (dec b).2.2)
       else (if c then andD dm a b else orD dm a b, (dec a).2.1 ||| (dec b).2.1, (dec a).2.2 ||| (dec b).2.2)) =
      dec (if c then andD dm a b else orD dm a b))
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    nextD_decor dm mp slack (ws.map dec) g = nextD dm slack ws (fun zs => g (zs.map dec)) := by
  have hinj : Function.Injective dec := fun x y h => by rw [← hfst x, ← hfst y, h]
  have herase : ∀ (l : List Nat) x, (l.map dec).erase (dec x) = (l.erase x).map dec :=
    fun l x => erase_map_inj dec hinj l x
  have hcont : ∀ (l : List Nat) w, (l.map dec).any (fun x => x.1 == w) = l.contains w := by
    intro l w; apply Bool.eq_iff_iff.2; simp [hfst]
  unfold nextD_decor nextD
  simp only [List.any_map, Function.comp_def, hfst, herase, hcont, hneg, hbin, List.map_cons]
theorem nextD_decor_eq {dm : Nat} (hd : dm &&& mask256 = dm)
    (pairs : List (Nat × Nat))
    (hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true)
    (hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true)
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    let dec := fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w)
    nextD_decor dm (maskP pairs.length) slack (ws.map dec) g =
      nextD dm slack ws (fun zs => g (zs.map dec)) := by
  intro dec
  apply nextD_decor_gen
  · intro w; rfl
  · intro a
    simp only [dec, projBit_negD hd hr1, projBit_negD hd hr2, List.length_map]
  · intro c a b
    cases c <;> simp only [dec, ↓reduceIte, Bool.false_eq_true, projBit_andD hr1, projBit_andD hr2,
      projBit_orD hr1, projBit_orD hr2]
def colB (mp : Nat) (d : Bool) (p : Nat × Nat) : Nat :=
  if d then (p.1 ^^^ mp) &&& p.2 else p.1 ^^^ p.2
def addC (x : Nat) (c : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (c.1 ||| x, c.2.1 ||| (c.1 &&& x), c.2.2 ||| (c.2.1 &&& x))
def cov3 (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) : Nat × Nat × Nat :=
  dws.foldl (fun c dw => addC (colB mp d dw.2) c) (0, 0, 0)
def takeOne (c : Nat × Nat × Nat) (x : Nat) : Nat := (c.1 ^^^ x) ||| c.2.1
def takeTwo (c : Nat × Nat × Nat) (x y : Nat) : Nat :=
  (c.1 ^^^ (x ||| y)) ||| (c.2.1 &&& (x ^^^ y)) ||| c.2.2
theorem cov3_bit (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) (i : Nat) :
    let k := dws.countP (fun dw => (colB mp d dw.2).testBit i)
    (cov3 mp d dws).1.testBit i = decide (1 ≤ k) ∧
    (cov3 mp d dws).2.1.testBit i = decide (2 ≤ k) ∧
    (cov3 mp d dws).2.2.testBit i = decide (3 ≤ k) := by
  have hgen : ∀ (xs : List (Nat × Nat × Nat)) (c : Nat × Nat × Nat) (k0 : Nat),
      (c.1.testBit i = decide (1 ≤ k0) ∧ c.2.1.testBit i = decide (2 ≤ k0) ∧ c.2.2.testBit i = decide (3 ≤ k0)) →
      let k := k0 + xs.countP (fun dw => (colB mp d dw.2).testBit i)
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).1.testBit i = decide (1 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.1.testBit i = decide (2 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.2.testBit i = decide (3 ≤ k) := by
    intro xs
    induction xs with
    | nil => intro c k0 ⟨h1, h2, h3⟩; simp [h1, h2, h3]
    | cons dw xs ih =>
      intro c k0 ⟨h1, h2, h3⟩
      simp only [List.foldl_cons, List.countP_cons]
      have hc : (addC (colB mp d dw.2) c).1.testBit i =
            decide (1 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.1.testBit i =
            decide (2 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.2.testBit i =
            decide (3 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) := by
        simp only [addC, Nat.testBit_or, Nat.testBit_and, h1, h2, h3]
        cases hb : (colB mp d dw.2).testBit i <;>
          rcases k0 with _ | _ | _ | k0 <;>
          simp [hb, Nat.le_add_left]
      have ih' := ih (addC (colB mp d dw.2) c) (k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) hc
      cases hb : (colB mp d dw.2).testBit i <;> simp only [hb, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at ih' ⊢
      · exact ih'
      · simpa only [Nat.add_assoc, Nat.add_comm 1] using ih'
  simpa only [cov3, Nat.zero_testBit, Nat.zero_add] using hgen dws (0, 0, 0) 0 (by simp)
theorem cov3_perm (mp : Nat) (d : Bool) {xs ys : List (Nat × Nat × Nat)} (p : xs.Perm ys) :
    cov3 mp d xs = cov3 mp d ys := by
  have heq : ∀ i, (cov3 mp d xs).1.testBit i = (cov3 mp d ys).1.testBit i ∧
      (cov3 mp d xs).2.1.testBit i = (cov3 mp d ys).2.1.testBit i ∧
      (cov3 mp d xs).2.2.testBit i = (cov3 mp d ys).2.2.testBit i := by
    intro i
    obtain ⟨a1, a2, a3⟩ := cov3_bit mp d xs i
    obtain ⟨b1, b2, b3⟩ := cov3_bit mp d ys i
    rw [p.countP_eq] at a1 a2 a3
    exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm⟩
  apply Prod.ext
  · exact Nat.eq_of_testBit_eq (fun i => (heq i).1)
  · apply Prod.ext
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.1)
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.2)
theorem takeOne_eq (mp : Nat) (d : Bool) (a : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeOne (cov3 mp d (a :: rest)) (colB mp d a.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, _⟩ := cov3_bit mp d (a :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeOne, Nat.testBit_or, Nat.testBit_xor, h1, h2, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, decide_true, Bool.xor_false, Bool.or_true]
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 1 ≤ k + 3 by omega,
      decide_true, Bool.xor_true, Bool.or_true, Bool.or_false]
theorem takeTwo_eq (mp : Nat) (d : Bool) (a b : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeTwo (cov3 mp d (a :: b :: rest)) (colB mp d a.2) (colB mp d b.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, h3⟩ := cov3_bit mp d (a :: b :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeTwo, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, h1, h2, h3, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> cases hb : (colB mp d b.2).testBit i <;>
    simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k <;>
    (first | decide | simp only [
      show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, show 3 ≤ k + 3 by omega,
      show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 3 ≤ k + 3 + 1 by omega,
      show 1 ≤ k + 3 + 1 + 1 by omega, show 2 ≤ k + 3 + 1 + 1 by omega, show 3 ≤ k + 3 + 1 + 1 by omega,
      decide_true, Bool.xor_true, Bool.xor_false, Bool.or_true, Bool.or_false, Bool.and_true, Bool.and_false])
theorem cov3_coversD (mp s : Nat) (dw : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    let d := (dw :: rest).length == s + 1
    ((cov3 mp d rest).1 ||| colB mp d dw.2 == mp) = coversD mp s (dw :: rest) := by
  intro d
  have e : ∀ b : Bool, ((cov3 mp b rest).1 ||| colB mp b dw.2) =
      (dw :: rest).foldl (fun acc x => acc ||| colB mp b x.2) 0 := by
    intro b; apply Nat.eq_of_testBit_eq; intro i
    obtain ⟨h1, _, _⟩ := cov3_bit mp b rest i
    rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, Nat.testBit_or, h1, List.any_cons]
    have hp : decide (1 ≤ rest.countP (fun dw => (colB mp b dw.2).testBit i)) =
        rest.any (fun x => (colB mp b x.2).testBit i) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.succ_le_iff, List.countP_pos_iff, List.any_eq_true]
    rw [hp, Bool.or_comm]
  have hf : ∀ b : Bool, (cov3 mp b rest).1 ||| colB mp b dw.2 =
      (dw :: rest).foldl (fun acc x => acc ||| (if b then (x.2.1 ^^^ mp) &&& x.2.2 else x.2.1 ^^^ x.2.2)) 0 := by
    intro b; simpa only [colB] using e b
  unfold coversD
  dsimp only [d]
  cases (dw :: rest).length == s + 1
  · simpa only [Bool.false_eq_true, ↓reduceIte] using congrArg (· == mp) (hf false)
  · simpa only [↓reduceIte] using congrArg (· == mp) (hf true)
def nextD_cov (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  let len := dws.length
  let covF := cov3 mp false dws
  let covT := cov3 mp true dws
  let du0 := len == s + 1
  let du1 := len + 1 == s + 1
  let db0 := len - 1 == s + 1
  let db1 := len == s + 1
  let db2 := len + 1 == s + 1
  dws.any fun da =>
    let a := da.1
    (slack ≥ 1 &&
      (let pneg := (da.2.1 ^^^ mp, da.2.2 ^^^ mp)
       let uok0 := (takeOne (if du0 then covT else covF) (colB mp du0 da.2) ||| colB mp du0 pneg) == mp
       let uok1 := slack ≥ 2 && (((if du1 then covT.1 else covF.1) ||| colB mp du1 pneg) == mp)
       (uok0 || uok1) &&
       (let w := negD dm a
        w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
          let dw := (w, pneg)
          let ra := dws.erase da
          ((uok0 && f (dw :: ra)) || (uok1 && f (dw :: da :: ra)))))) ||
    (dws.erase da).any fun db =>
      let b := db.1
      a ≤ b &&
        [false, true].any fun conj =>
          let pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                    else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
          let ok0 := (takeTwo (if db0 then covT else covF) (colB mp db0 da.2) (colB mp db0 db.2) ||| colB mp db0 pz) == mp
          let ok1a := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 db.2) ||| colB mp db1 pz) == mp)
          let ok1b := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 da.2) ||| colB mp db1 pz) == mp)
          let ok2 := slack ≥ 2 && (((if db2 then covT.1 else covF.1) ||| colB mp db2 pz) == mp)
          (ok0 || ok1a || ok1b || ok2) &&
          (let w := if conj then andD dm a b else orD dm a b
           w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
             let dw := (w, pz)
             let r := (dws.erase da).erase db
             ((ok0 && f (dw :: r)) || (ok1a && f (dw :: da :: r)) || (ok1b && f (dw :: db :: r)) || (ok2 && f (dw :: da :: db :: r))))
theorem nextD_cov_eq (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (g : List (Nat × Nat × Nat) → Bool) :
    nextD_cov dm mp s slack dws g =
      nextD_decor dm mp slack dws (fun dzs => coversD mp s dzs && g dzs) := by
  unfold nextD_cov nextD_decor
  dsimp only
  apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      refine ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra
        rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 :
          (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra)
        rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hu0, hf0⟩ | ⟨⟨hsl2, hu1⟩, hf1⟩
      · left; exact ⟨hcov0 ▸ hu0, hf0⟩
      · right; exact ⟨hsl2, hcov1 ▸ hu1, hf1⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw]
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r
      rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r)
      rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r)
      rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r)
      rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with ((⟨hu0, hf0⟩ | ⟨⟨hsl1, hu1a⟩, hf1a⟩) | ⟨⟨hsl1, hu1b⟩, hf1b⟩) | ⟨⟨hsl2, hu2⟩, hf2⟩
      · left; left; exact ⟨hcov0' ▸ hu0, hf0⟩
      · left; right; exact ⟨hsl1, Or.inl ⟨hcov1a' ▸ hu1a, hf1a⟩⟩
      · left; right; exact ⟨hsl1, Or.inr ⟨hcov1b' ▸ hu1b, hf1b⟩⟩
      · right; exact ⟨hsl2, hcov2' ▸ hu2, hf2⟩
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra; rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra); rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hc0, hg0⟩ | ⟨hsl2, hc1, hg1⟩
      · have hu0 : ((takeOne _ _ ||| _) == mp) = true := hcov0.symm ▸ hc0
        exact ⟨hsl, Or.inl hu0, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl ⟨hu0, hg0⟩⟩
      · have hu1 : ((_ ||| _) == mp) = true := hcov1.symm ▸ hc1
        exact ⟨hsl, Or.inr ⟨hsl2, hu1⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, hu1⟩, hg1⟩⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw] at hfx
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r; rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r); rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r); rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r); rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with (⟨hc0, hg0⟩ | ⟨hsl1, ⟨hc1a, hg1a⟩ | ⟨hc1b, hg1b⟩⟩) | ⟨hsl2, hc2', hg2⟩
      · have u0 : ((takeTwo _ _ _ ||| _) == mp) = true := hcov0'.symm ▸ hc0
        exact ⟨Or.inl (Or.inl (Or.inl u0)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inl ⟨u0, hg0⟩))⟩
      · have u1a : ((takeOne _ _ ||| _) == mp) = true := hcov1a'.symm ▸ hc1a
        exact ⟨Or.inl (Or.inl (Or.inr ⟨hsl1, u1a⟩)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inr ⟨⟨hsl1, u1a⟩, hg1a⟩))⟩
      · have u1b : ((takeOne _ _ ||| _) == mp) = true := hcov1b'.symm ▸ hc1b
        exact ⟨Or.inl (Or.inr ⟨hsl1, u1b⟩), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inr ⟨⟨hsl1, u1b⟩, hg1b⟩)⟩
      · have u2 : ((_ ||| _) == mp) = true := hcov2'.symm ▸ hc2'
        exact ⟨Or.inr ⟨hsl2, u2⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, u2⟩, hg2⟩⟩
def bar (dm Y : Nat) (pairs : List (Nat × Nat)) (r1s r2s : List Nat) (mp : Nat)
    (SD : Nat → Nat → List (Nat × Nat × Nat)) (S : Nat → Nat → List Nat)
    (N : Nat → Nat) (htAt idxH : Nat → Nat → Nat)
    (ori : List Nat → List Nat) (seed : Nat) (pool : List Nat) (cutHitH : Nat → Nat → List Nat → Bool) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [Y])
  | s + 1, i =>
    let dws := SD (s + 1) i
    !(nextD_cov dm mp s (s + 2 - dws.length) dws fun dzs =>
        let zs := dzs.map Prod.fst
        !(scr dm Y s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))
theorem bar_all {dm T : Nat} {pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH cap}
    (hd : dm &&& mask256 = dm)
    (hr1_eq : r1s = pairs.map Prod.fst) (hr2_eq : r2s = pairs.map Prod.snd) (hmp_eq : mp = maskP pairs.length)
    (hSD : ∀ s j, SD s j = (S s j).map (fun w => (w, projBit r1s w, projBit r2s w)))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 && !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (hr : ∀ {u ys}, RunD dm (T &&& dm) u ys → RunD dm (T &&& dm) u (ori ys))
    (hcut : ∀ {u ys}, cutHitH u (hk seed ys) ys = true → ¬ RunD dm (T &&& dm) u ys)
    (hc : ∀ s ≤ cap, ∀ i < N s, bar dm (T &&& dm) pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ RunD dm (T &&& dm) s (S s i) := by
  subst hr1_eq hr2_eq hmp_eq
  have hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.1
  have hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.2
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    have hb := hc s hs i hi
    cases s with
    | zero => simp [bar, zero_done hh rfl] at hb
    | succ s =>
      by_contra! hn
      let F (zs : List Nat) :=
        coversP pairs s zs && !(scr dm (T &&& dm) s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz))
      have hF (zs) (hz : RunD dm (T &&& dm) s zs) : F zs = true := by
        have hcz := hr hz
        have hcutf : cutHitH s (hk seed (ori zs)) (ori zs) = false := by
          cases h : cutHitH s (hk seed (ori zs)) (ori zs) with
          | false => rfl
          | true => exact absurd hcz (hcut h)
        simp only [F, coversP_ok hd pairs hpairs hz, scr_no pool hz, hcutf, Bool.not_false, Bool.true_and, foundH]
        simp only [Bool.not_eq_true', Bool.and_eq_false_imp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        rintro ⟨hj, _⟩
        by_contra! hp
        have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
        exact ih s (by omega) (by omega) _ hj (Run.perm p hcz)
      have hN := nextD_complete hh s rfl _ (List.Perm.refl _) F hF
      dsimp only [bar] at hb
      rw [hSD, List.length_map, nextD_cov_eq, nextD_decor_eq hd pairs hr1 hr2] at hb
      have hFeq : (fun zs => coversD (maskP pairs.length) s (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) &&
          (let zs' := (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst
           !(scr dm (T &&& dm) s pool zs') &&
           (let cz := ori zs'
            let h := hk seed cz
            !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))) = F := by
        funext zs
        have hfst : (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst = zs := by
          simp [List.map_map, Function.comp_def]
        rw [coversD_eq, hfst]
        simp only [F, Bool.and_assoc]
      rw [hFeq, hN] at hb
      contradiction
def pickMin (seed : Nat) (orig : List Nat) : List (List (Nat × Nat)) → List Nat → Nat → List Nat
  | [], best, _ => best
  | ms :: rest, best, bestH =>
    let img := orig.map (applyMoves ms)
    let h := hk seed img
    if h < bestH then pickMin seed orig rest img h else pickMin seed orig rest best bestH
theorem pickMin_runD {dm Y u} (seed : Nat) (orig : List Nat) (h0 : RunD dm Y u orig) :
    ∀ (syms : List (List (Nat × Nat))) (best : List Nat) (bestH : Nat),
      syms.all (fun ms => ms.all moveOK256 && (applyMoves ms dm == dm) && (applyMoves ms Y == Y)) = true →
      RunD dm Y u best →
      RunD dm Y u (pickMin seed orig syms best bestH)
  | [], _, _, _, hb => hb
  | ms :: rest, best, bestH, hok, hb => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hok
    unfold pickMin; dsimp only; split
    · exact pickMin_runD seed orig h0 rest _ _ hok.2 (applyMoves_runD ms hok.1.1.1 hok.1.1.2 hok.1.2 h0)
    · exact pickMin_runD seed orig h0 rest best bestH hok.2 hb
def gvN (w : List Nat) (g : Gate) : Nat :=
  match g.op with
  | .and => g.inputs.foldr (fun i acc => andD mask256 (w.getD i 0) acc) mask256
  | .or  => g.inputs.foldr (fun i acc => orD mask256 (w.getD i 0) acc) 0
  | .not => match g.inputs with | [] => mask256 | i :: _ => negD mask256 (w.getD i 0)
  | _ => 0
def execN (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [gvN l g]) w
theorem gvN_bit (w : List Nat) (g : Gate) (r : Nat) (hr : r < 256)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (gvN w g).testBit r = g.op.eval (g.inputs.map fun i => (w.map (·.testBit r)).getD i false) := by
  have hm : mask256.testBit r = true := by simp [mask256_bit, hr]
  have hgd : ∀ i, (w.map (·.testBit r)).getD i false = (w.getD i 0).testBit r := by
    intro i; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases w[i]? with | none => simp | some v => rfl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with h | h | h
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp [hm]
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.all_cons, id_eq, andD, Nat.testBit_and, Nat.testBit_and, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.any_cons, id_eq, orD, Nat.testBit_and, Nat.testBit_or, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    cases g.inputs with
    | nil => simp [hm]
    | cons i l => simp only [List.map_cons, List.headD_cons, negD, Nat.testBit_and, Nat.testBit_xor, hm, Bool.and_true, Bool.xor_true, hgd]
theorem execN_bit (gs : List Gate) (w : List Nat) (r : Nat) (hr : r < 256)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execN gs w).map (·.testBit r) =
      gs.foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]) (w.map (·.testBit r)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [execN, List.foldl_cons] at ih ⊢
    rw [ih _ (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))]
    simp [gvN_bit w g r hr (hfan g List.mem_cons_self)]
theorem execN_reach (gs : List Gate) (roots : List Nat)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ (p : Nat) (w bank : List Nat), NatReach mask256 roots p bank →
      (∀ v ∈ w, Avail mask256 bank v) →
      ∃ p' bank', p' ≤ p + gs.length ∧ NatReach mask256 roots p' bank' ∧
        ∀ v ∈ execN gs w, Avail mask256 bank' v := by
  induction gs with
  | nil => intro p w bank hr hsup; exact ⟨p, bank, by omega, hr, hsup⟩
  | cons g gs ih =>
    intro p w bank hr hsup
    have hav_gd : ∀ i, Avail mask256 bank (w.getD i 0) := by
      intro i; by_cases hi : i < w.length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
    have hstep : ∃ p1 bank1, p1 ≤ p + 1 ∧ NatReach mask256 roots p1 bank1 ∧
        (∀ v ∈ w ++ [gvN w g], Avail mask256 bank1 v) := by
      have hg := hfan g List.mem_cons_self
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      obtain ⟨hop, hlen⟩ := hg
      have hand_m : ∀ a, andD mask256 a mask256 &&& mask256 = a &&& mask256 := fun a => by
        simp [andD, Nat.and_assoc, Nat.and_self]
      have hor_0 : ∀ a, orD mask256 a 0 &&& mask256 = a &&& mask256 := fun a => by
        simp [orD, Nat.and_assoc, Nat.and_self]
      have lift_w : ∀ z, (∀ v ∈ w, Avail mask256 (z :: bank) v) := fun z v hv => avail_cons z v (hsup v hv)
      rcases hop with h | h | h
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hand_m _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 false (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, false, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by simp [binD, andD, Nat.and_assoc, Nat.and_self]⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inl (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hor_0 _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 true (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, true, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by apply Nat.eq_of_testBit_eq; intro r; simp [binD, orD]; cases mask256.testBit r <;> simp⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, l⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · refine ⟨p + 1, negD mask256 (w.getD i 0) :: bank, le_rfl,
            Or.inl ⟨bank, _, rfl, hr, hav_gd i⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi]; exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
    obtain ⟨p1, bank1, hp1, hr1, hsup1⟩ := hstep
    obtain ⟨p2, bank2, hp2, hr2, hsup2⟩ := ih (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')) p1 _ bank1 hr1 hsup1
    exact ⟨p2, bank2, by simp; omega, hr2, hsup2⟩
def xs256 : List Nat :=
  [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
   0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
   0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
   0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
   0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,
   0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,
   0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]

theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl

def genWiresD (bpb : Nat) (wireDAt : Nat → Nat × Nat × Nat) : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids bpb 0) :: genWiresD bpb wireDAt n (ids >>> bpb)

def genWiresS (bpb : Nat) (wireSAt : Nat → Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids bpb 0) :: genWiresS bpb wireSAt n (ids >>> bpb)

theorem genWiresD_eq (bpb NW : Nat) (wireAt p1At p2At : Nat → Nat) (r1s r2s : List Nat)
    (hok : span (fun i => (p1At i == projBit r1s (wireAt i)) && (p2At i == projBit r2s (wireAt i))) NW 0 = true)
    (n ids : Nat) :
    genWiresD bpb (fun i => if i < NW then (wireAt i, p1At i, p2At i) else (0,0,0)) n ids =
      (genWiresS bpb (fun i => if i < NW then wireAt i else 0) n ids).map (fun w => (w, projBit r1s w, projBit r2s w)) := by
  have hwd : ∀ i, (if i < NW then (wireAt i, p1At i, p2At i) else (0,0,0)) =
      (let w := if i < NW then wireAt i else 0; (w, projBit r1s w, projBit r2s w)) := by
    intro i; split
    · next hi =>
      have h := span_ok hok i (Nat.zero_le i) (by omega)
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      simp [h.1, h.2]
    · simp [projBit_zero]
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => unfold genWiresD genWiresS; simp only [List.map_cons]; rw [hwd (fld ids bpb 0), ih]

theorem dag_noCircuit (dm goal : Nat) (roots : List Nat) (L cap rmin : Nat)
    (pairs : List (Nat × Nat)) (r1s r2s : List Nat) (mp : Nat)
    (SD : Nat → Nat → List (Nat × Nat × Nat)) (SS : Nat → Nat → List Nat)
    (NN : Nat → Nat) (htAt idxH : Nat → Nat → Nat) (symsG : List (List (Nat × Nat)))
    (seed : Nat) (pool6G : List Nat) (cutHitH : Nat → Nat → List Nat → Bool)
    (hd : dm &&& mask256 = dm) (hncB : isConstB dm goal = false)
    (hndR : (roots.map (· &&& dm)).Nodup) (hrlen : rmin + 1 = roots.length) (hle_cap : rmin ≤ cap) (hcap : cap + 1 = L)
    (hr1 : r1s = pairs.map Prod.fst) (hr2 : r2s = pairs.map Prod.snd) (hmp : mp = maskP pairs.length)
    (hSD : ∀ s j, SD s j = (SS s j).map (fun w => (w, projBit r1s w, projBit r2s w)))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 && !(goal &&& dm).testBit p.1 && (goal &&& dm).testBit p.2) = true)
    (hsyms : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dm == dm) && (applyMoves ms (goal &&& dm) == goal &&& dm)) = true)
    (hcut : ∀ {u ys}, cutHitH u (hk seed ys) ys = true → ¬ RunD dm (goal &&& dm) u ys)
    (hchk : ∀ s ≤ cap, ∀ i < NN s, bar dm (goal &&& dm) pairs r1s r2s mp SD SS NN htAt idxH (fun zs => pickMin seed zs symsG zs (hk seed zs)) seed pool6G cutHitH s i = true)
    (hroot : span (fun s => scr dm (goal &&& dm) s pool6G (roots.map (· &&& dm)) || cutHitH s (hk seed (pickMin seed (roots.map (· &&& dm)) symsG (roots.map (· &&& dm)) (hk seed (roots.map (· &&& dm))))) (pickMin seed (roots.map (· &&& dm)) symsG (roots.map (· &&& dm)) (hk seed (roots.map (· &&& dm)))) || found SS NN (fun s zs => idxH s (hk seed zs)) s (pickMin seed (roots.map (· &&& dm)) symsG (roots.map (· &&& dm)) (hk seed (roots.map (· &&& dm))))) (cap + 1 - rmin) rmin = true)
    (hprop : ∀ zs ∈ (roots.map (· &&& dm)).sublists, zs ≠ roots.map (· &&& dm) → unorientedCov pairs zs = false) :
    Lower dm roots goal L := by
  let ori := fun zs => pickMin seed zs symsG zs (hk seed zs)
  have hori : ∀ {u ys}, RunD dm (goal &&& dm) u ys → RunD dm (goal &&& dm) u (ori ys) := fun h =>
    pickMin_runD seed _ h symsG _ (hk seed _) hsyms h
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dm goal := fun h => by rw [(isConstB_iff _ _).2 h] at hncB; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run hd hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist (roots.map (· &&& dm)) ∧ ws.Perm zs := by
    refine ⟨(roots.map (· &&& dm)).filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ hndR)).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = roots.map (· &&& dm)
  · subst heq
    have hmin : rmin ≤ s := by have hl := run_len hrun'; rw [List.length_map] at hl; omega
    have hr_sp := span_ok hroot s hmin (by omega)
    rw [scr_no pool6G hrun', Bool.false_or, Bool.or_eq_true] at hr_sp
    rcases hr_sp with hcut_hit | hf
    · exact hcut hcut_hit (hori hrun')
    · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
      exact bar_all hd hr1 hr2 hmp hSD hpairs hori hcut hchk s (by omega) _ hf.1 (Run.perm hf.2 (hori hrun'))
  · have hcov := unorientedCov_ok hd pairs hpairs hrun'
    have hbad := hprop zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
def dom_D0 := 0xaaaaaaaa
def goal_D0 := 0xaaa08800
def roots_D0 := [xs256.getD 1 0,xs256.getD 2 0,xs256.getD 3 0,xs256.getD 4 0]
def dom_D1 := 0xcccccccc
def goal_D1 := 0xc880c800
def roots_D1 := [xs256.getD 0 0,xs256.getD 2 0,xs256.getD 3 0,xs256.getD 4 0]
def dom_D2 := 0xff00ff00
def goal_D2 := 0xea00c800
def roots_D2 := [xs256.getD 0 0,xs256.getD 1 0,xs256.getD 2 0,xs256.getD 4 0]
def dom_D3 := 0xffff0000
def goal_D3 := 0xeaa00000
def roots_D3 := [xs256.getD 0 0,xs256.getD 1 0,xs256.getD 2 0,xs256.getD 3 0]
def dom_D4 := 0xf000f000f000f0
def goal_D4 := 0xe000e000a00000
def roots_D4 := [xs256.getD 0 0,xs256.getD 1 0,xs256.getD 4 0,xs256.getD 5 0]
def dom_D5 := 0xf000f000f000f00
def goal_D5 := 0xe0008000a000800
def roots_D5 := [xs256.getD 0 0,xs256.getD 1 0,xs256.getD 4 0,xs256.getD 5 0]
def dom_D6 := 0xf0f0f0f00000000
def goal_D6 := 0xe00080000000000
def roots_D6 := [xs256.getD 0 0,xs256.getD 1 0,xs256.getD 3 0,xs256.getD 4 0]
def dom_D7 := 0xcccc0000cccc0000
def goal_D7 := 0xccc00000c8800000
def roots_D7 := [xs256.getD 0 0,xs256.getD 2 0,xs256.getD 3 0,xs256.getD 5 0]
def dom_D8 := 0xcccc0000cccc
def goal_D8 := 0xc8c00000c800
def roots_D8 := [xs256.getD 0 0,xs256.getD 2 0,xs256.getD 3 0,xs256.getD 5 0]
def dom_D9 := 0xf0f00000f0f0
def goal_D9 := 0xe0e00000c000
def roots_D9 := [xs256.getD 0 0,xs256.getD 1 0,xs256.getD 3 0,xs256.getD 5 0]
def dom_D10 := 0xff000000ff00
def goal_D10 := 0xe8000000c800
def roots_D10 := [xs256.getD 0 0,xs256.getD 1 0,xs256.getD 2 0,xs256.getD 5 0]
def dom_D11 := 0xffff00000000
def goal_D11 := 0xe8e000000000
def roots_D11 := [xs256.getD 0 0,xs256.getD 1 0,xs256.getD 2 0,xs256.getD 3 0]
def dom_D12 := 0x2222222222222222
def goal_D12 := 0x2220202022200000
def roots_D12 := [xs256.getD 2 0,xs256.getD 3 0,xs256.getD 4 0,xs256.getD 5 0]
def dom_D13 := 0x4444444444444444
def goal_D13 := 0x4440404040004000
def roots_D13 := [xs256.getD 2 0,xs256.getD 3 0,xs256.getD 4 0,xs256.getD 5 0]
def dom_D14 := 0x5555000055550000
def goal_D14 := 0x4440000040000000
def roots_D14 := [xs256.getD 1 0,xs256.getD 2 0,xs256.getD 3 0,xs256.getD 5 0]
def dom_D15 := 0xff00ff0000000000
def goal_D15 := 0xee00e80000000000
def roots_D15 := [xs256.getD 0 0,xs256.getD 1 0,xs256.getD 2 0,xs256.getD 4 0]
def dom_D16 := 0xffffffff
def goal_D16 := 0xeaa0c800
def roots_D16 := [xs256.getD 0 0,xs256.getD 1 0,xs256.getD 2 0,xs256.getD 3 0,xs256.getD 4 0]
def dom_D17 := 0xff00ff00ff00ff
def goal_D17 := 0xe000e000a00000
def roots_D17 := [xs256.getD 0 0,xs256.getD 1 0,xs256.getD 2 0,xs256.getD 4 0,xs256.getD 5 0]
def dom_D18 := 0xf0f0f0f0f0f0f0f
def goal_D18 := 0xe0008000a000800
def roots_D18 := [xs256.getD 0 0,xs256.getD 1 0,xs256.getD 3 0,xs256.getD 4 0,xs256.getD 5 0]
def dom_D19 := 0xaaaaaaaaaaaaaaaa
def goal_D19 := 0xaaa0a8a0aaa08800
def roots_D19 := [xs256.getD 1 0,xs256.getD 2 0,xs256.getD 3 0,xs256.getD 4 0,xs256.getD 5 0]
def dom_D20 := 0xcccccccccccccccc
def goal_D20 := 0xccc0c8c0c880c800
def roots_D20 := [xs256.getD 0 0,xs256.getD 2 0,xs256.getD 3 0,xs256.getD 4 0,xs256.getD 5 0]
def dom_D21 := 0xffff0000ffff0000
def goal_D21 := 0xeee00000eaa00000
def roots_D21 := [xs256.getD 0 0,xs256.getD 1 0,xs256.getD 2 0,xs256.getD 3 0,xs256.getD 5 0]
def dom_D22 := 0xffff0000ffff
def goal_D22 := 0xe8e00000c800
def roots_D22 := [xs256.getD 0 0,xs256.getD 1 0,xs256.getD 2 0,xs256.getD 3 0,xs256.getD 5 0]
def dom_D23 := 0x3333333333333333
def goal_D23 := 0x2220202022200000
def roots_D23 := [xs256.getD 0 0,xs256.getD 2 0,xs256.getD 3 0,xs256.getD 4 0,xs256.getD 5 0]
def dom_D24 := 0x5555555555555555
def goal_D24 := 0x4440404040004000
def roots_D24 := [xs256.getD 1 0,xs256.getD 2 0,xs256.getD 3 0,xs256.getD 4 0,xs256.getD 5 0]
def dom_D25 := 0xf0f0f0f0f0f0f0f0
def goal_D25 := 0xe0e0e0e0e0a0c000
def roots_D25 := [xs256.getD 0 0,xs256.getD 1 0,xs256.getD 3 0,xs256.getD 4 0,xs256.getD 5 0]
def dom_D26 := 0xff00ff00ff00ff00
def goal_D26 := 0xee00e800ea00c800
def roots_D26 := [xs256.getD 0 0,xs256.getD 1 0,xs256.getD 2 0,xs256.getD 4 0,xs256.getD 5 0]
def dom_D27 := 0xffffffff00000000
def goal_D27 := 0xeee0e8e000000000
def roots_D27 := [xs256.getD 0 0,xs256.getD 1 0,xs256.getD 2 0,xs256.getD 3 0,xs256.getD 4 0]
def dom_63 := 0xffffffffffffffff
def goal_63 := 0xeee0e8e0eaa0c800
def roots_63 := [xs256.getD 0 0,xs256.getD 1 0,xs256.getD 2 0,xs256.getD 3 0,xs256.getD 4 0,xs256.getD 5 0]

namespace S_D0
def pairsG : List (Nat × Nat) := [(3,11),(5,21),(7,15),(7,23),(9,11),(9,25),(13,15),(13,29),(17,21),(17,25),(19,23),(19,27)]
def r1sG := pairsG.map Prod.fst
def r2sG := pairsG.map Prod.snd
def mpG := maskP pairsG.length
def pool6G : List Nat := []
def xsM := roots_D0.map (· &&& dom_D0)
def NN : Nat → Nat | 3 => 1 | _ => 0
def HT : Nat → Nat → Nat
| 3,0 => 0x29f5571e
| _,_ => 0
def dictB : Nat → Nat → Nat
| 0,0 => 0xaaaa000000000000aa00aa0000000000a0a0a0a00000000088888888
| _,_ => 0
def stateB : Nat → Nat → Nat → Nat
| 3,0,0 => 0x6080804
| _,_,_ => 0
def stateW : Nat → Nat | 3 => 32 | _ => 0
def wireAt (i : Nat) := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def dictP1B : Nat → Nat → Nat
| 0,0 => 0xf0000000000000000f000000000000000ce0000000000000c0d
| _,_ => 0
def dictP2B : Nat → Nat → Nat
| 0,0 => 0xfaa0000000000000af500000000000005ce0000000000000c5d
| _,_ => 0
def p1At (i : Nat) := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def wireDAt (i : Nat) := if i < 4 then (wireAt i, p1At i, p2At i) else (0,0,0)
def wireSAt (i : Nat) := if i < 4 then wireAt i else 0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wdok : span (fun i => (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))) 4 0 = true := by decide +kernel
def SD (s j : Nat) := let pk := fld (stateB s (j/256) (j/16%16)) (stateW s) (j%16); genWiresD 7 wireDAt (pk&&&15) (pk>>>4)
def SS (s j : Nat) := let pk := fld (stateB s (j/256) (j/16%16)) (stateW s) (j%16); genWiresS 7 wireSAt (pk&&&15) (pk>>>4)
def htAt (s i : Nat) := fld (HT s (i/64)) 32 (i%64)
def idxH (s h : Nat) := bsr (htAt s) h 6 0 (NN s)
def CN : Nat → Nat | _ => 0
def CH : Nat → Nat → Nat
| _,_ => 0
def CV : Nat → Nat → Nat
| _,_ => 0
def chAt (s i : Nat) := fld (CH s (i/64)) 32 (i%64)
def cidxH (s h : Nat) := bsr (chAt s) h 6 0 (CN s)
def chkCut (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && chkCut s ws (fld (CV s (i/32)) 52 (i%32))
def symsG : List (List (Nat × Nat)) := []
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
def Z (s : Nat) := bar dom_D0 (goal_D0 &&& dom_D0) pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChk : span (fun s => scr dom_D0 (goal_D0 &&& dom_D0) s pool6G xsM || cutHitH s (hk 0 (ori xsM)) (ori xsM) || found SS NN (fun s zs => idxH s (hk 0 zs)) s (ori xsM)) 1 3 = true := by decide +kernel
theorem propFail : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noCircuit : Lower dom_D0 roots_D0 goal_D0 4 := by
  refine dag_noCircuit dom_D0 goal_D0 roots_D0 4 3 3 pairsG r1sG r2sG mpG SD SS NN htAt idxH symsG 0 pool6G cutHitH (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by omega) (by omega) rfl rfl (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) ?_ ?_ rootChk propFail
  · intro s j; exact genWiresD_eq 7 4 wireAt p1At p2At r1sG r2sG wdok _ _
  · intro u ys h; unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold chkCut at hc
    contradiction
  · intro s hs; interval_cases s
    · exact fun _ h => (Nat.not_lt_zero _ h).elim
    · exact fun _ h => (Nat.not_lt_zero _ h).elim
    · exact fun _ h => (Nat.not_lt_zero _ h).elim
    · exact fun i hi => z3 i (Nat.zero_le i) hi
end S_D0
theorem low_D0 : Lower dom_D0 roots_D0 goal_D0 4 := S_D0.noCircuit

namespace S_D1
def pairsG : List (Nat × Nat) := [(3,11),(6,14),(7,15),(7,23),(10,11),(10,14),(19,23),(19,27),(22,23),(22,30),(26,27),(26,30)]
def r1sG := pairsG.map Prod.fst
def r2sG := pairsG.map Prod.snd
def mpG := maskP pairsG.length
def pool6G : List Nat := []
def xsM := roots_D1.map (· &&& dom_D1)
def NN : Nat → Nat | 2 => 2 | 3 => 4 | 4 => 1 | _ => 0
def HT : Nat → Nat → Nat
| 2,0 => 0xf01de42023f6af41
| 3,0 => 0xf1c91dafabbe3f508ada44a82fcfe923
| 4,0 => 0x2fcfe923
| _,_ => 0
def dictB : Nat → Nat → Nat
| 0,0 => 0xcccccc0000000000c0c00000000000008888000000000000cccc000000000000c0c0c000000000008888888800000000cc00cc0000000000c0c0c0c00000000088888800
| _,_ => 0
def stateB : Nat → Nat → Nat → Nat
| 2,0,0 => 0x101006082033
| 3,0,0 => 0x404186410080834040438340a080834
| 4,0,0 => 0xa080834
| _,_,_ => 0
def stateW : Nat → Nat | 2 => 25 | 3 => 32 | 4 => 32 | _ => 0
def wireAt (i : Nat) := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def dictP1B : Nat → Nat → Nat
| 0,0 => 0xff0000000000000030000000000000000c00000000000000fc0000000000000030000000000000000cd0000000000000c30000000000000030e00000000000000c0
| _,_ => 0
def dictP2B : Nat → Nat → Nat
| 0,0 => 0xfff0000000000000b4800000000000005c80000000000000fc80000000000000b6e00000000000005dd0000000000000eb70000000000000b6e00000000000005dd
| _,_ => 0
def p1At (i : Nat) := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def wireDAt (i : Nat) := if i < 9 then (wireAt i, p1At i, p2At i) else (0,0,0)
def wireSAt (i : Nat) := if i < 9 then wireAt i else 0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wdok : span (fun i => (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))) 9 0 = true := by decide +kernel
def SD (s j : Nat) := let pk := fld (stateB s (j/256) (j/16%16)) (stateW s) (j%16); genWiresD 7 wireDAt (pk&&&15) (pk>>>4)
def SS (s j : Nat) := let pk := fld (stateB s (j/256) (j/16%16)) (stateW s) (j%16); genWiresS 7 wireSAt (pk&&&15) (pk>>>4)
def htAt (s i : Nat) := fld (HT s (i/64)) 32 (i%64)
def idxH (s h : Nat) := bsr (htAt s) h 6 0 (NN s)
def CN : Nat → Nat | _ => 0
def CH : Nat → Nat → Nat
| _,_ => 0
def CV : Nat → Nat → Nat
| _,_ => 0
def chAt (s i : Nat) := fld (CH s (i/64)) 32 (i%64)
def cidxH (s h : Nat) := bsr (chAt s) h 6 0 (CN s)
def chkCut (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && chkCut s ws (fld (CV s (i/32)) 52 (i%32))
def symsG : List (List (Nat × Nat)) := []
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
def Z (s : Nat) := bar dom_D1 (goal_D1 &&& dom_D1) pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
theorem z2 : ∀ i, 0 ≤ i → i < 2 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 2 0 = true)
theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChk : span (fun s => scr dom_D1 (goal_D1 &&& dom_D1) s pool6G xsM || cutHitH s (hk 0 (ori xsM)) (ori xsM) || found SS NN (fun s zs => idxH s (hk 0 zs)) s (ori xsM)) 2 3 = true := by decide +kernel
theorem propFail : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noCircuit : Lower dom_D1 roots_D1 goal_D1 5 := by
  refine dag_noCircuit dom_D1 goal_D1 roots_D1 5 4 3 pairsG r1sG r2sG mpG SD SS NN htAt idxH symsG 0 pool6G cutHitH (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by omega) (by omega) rfl rfl (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) ?_ ?_ rootChk propFail
  · intro s j; exact genWiresD_eq 7 9 wireAt p1At p2At r1sG r2sG wdok _ _
  · intro u ys h; unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold chkCut at hc
    contradiction
  · intro s hs; interval_cases s
    · exact fun _ h => (Nat.not_lt_zero _ h).elim
    · exact fun _ h => (Nat.not_lt_zero _ h).elim
    · exact fun i hi => z2 i (Nat.zero_le i) hi
    · exact fun i hi => z3 i (Nat.zero_le i) hi
    · exact fun i hi => z4 i (Nat.zero_le i) hi
end S_D1
theorem low_D1 : Lower dom_D1 roots_D1 goal_D1 5 := S_D1.noCircuit

namespace S_D2
def pairsG : List (Nat × Nat) := [(9,11),(9,25),(10,11),(10,14),(12,14),(13,15),(13,29),(24,25),(26,27),(26,30),(28,29),(28,30)]
def r1sG := pairsG.map Prod.fst
def r2sG := pairsG.map Prod.snd
def mpG := maskP pairsG.length
def pool6G : List Nat := []
def xsM := roots_D2.map (· &&& dom_D2)
def NN : Nat → Nat | 3 => 1 | _ => 0
def HT : Nat → Nat → Nat
| 3,0 => 0xf9559d70
| _,_ => 0
def dictB : Nat → Nat → Nat
| 0,0 => 0xff00000000000000f000f00000000000cc00cc0000000000aa00aa00
| _,_ => 0
def stateB : Nat → Nat → Nat → Nat
| 3,0,0 => 0x6080804
| _,_,_ => 0
def stateW : Nat → Nat | 3 => 32 | _ => 0
def wireAt (i : Nat) := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def dictP1B : Nat → Nat → Nat
| 0,0 => 0xf800000000000000c70000000000000030c0000000000000063
| _,_ => 0
def dictP2B : Nat → Nat → Nat
| 0,0 => 0xfc20000000000000e780000000000000b3d00000000000005e7
| _,_ => 0
def p1At (i : Nat) := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def wireDAt (i : Nat) := if i < 4 then (wireAt i, p1At i, p2At i) else (0,0,0)
def wireSAt (i : Nat) := if i < 4 then wireAt i else 0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wdok : span (fun i => (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))) 4 0 = true := by decide +kernel
def SD (s j : Nat) := let pk := fld (stateB s (j/256) (j/16%16)) (stateW s) (j%16); genWiresD 7 wireDAt (pk&&&15) (pk>>>4)
def SS (s j : Nat) := let pk := fld (stateB s (j/256) (j/16%16)) (stateW s) (j%16); genWiresS 7 wireSAt (pk&&&15) (pk>>>4)
def htAt (s i : Nat) := fld (HT s (i/64)) 32 (i%64)
def idxH (s h : Nat) := bsr (htAt s) h 6 0 (NN s)
def CN : Nat → Nat | _ => 0
def CH : Nat → Nat → Nat
| _,_ => 0
def CV : Nat → Nat → Nat
| _,_ => 0
def chAt (s i : Nat) := fld (CH s (i/64)) 32 (i%64)
def cidxH (s h : Nat) := bsr (chAt s) h 6 0 (CN s)
def chkCut (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && chkCut s ws (fld (CV s (i/32)) 52 (i%32))
def symsG : List (List (Nat × Nat)) := []
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
def Z (s : Nat) := bar dom_D2 (goal_D2 &&& dom_D2) pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChk : span (fun s => scr dom_D2 (goal_D2 &&& dom_D2) s pool6G xsM || cutHitH s (hk 0 (ori xsM)) (ori xsM) || found SS NN (fun s zs => idxH s (hk 0 zs)) s (ori xsM)) 1 3 = true := by decide +kernel
theorem propFail : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noCircuit : Lower dom_D2 roots_D2 goal_D2 4 := by
  refine dag_noCircuit dom_D2 goal_D2 roots_D2 4 3 3 pairsG r1sG r2sG mpG SD SS NN htAt idxH symsG 0 pool6G cutHitH (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by omega) (by omega) rfl rfl (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) ?_ ?_ rootChk propFail
  · intro s j; exact genWiresD_eq 7 4 wireAt p1At p2At r1sG r2sG wdok _ _
  · intro u ys h; unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold chkCut at hc
    contradiction
  · intro s hs; interval_cases s
    · exact fun _ h => (Nat.not_lt_zero _ h).elim
    · exact fun _ h => (Nat.not_lt_zero _ h).elim
    · exact fun _ h => (Nat.not_lt_zero _ h).elim
    · exact fun i hi => z3 i (Nat.zero_le i) hi
end S_D2
theorem low_D2 : Lower dom_D2 roots_D2 goal_D2 4 := S_D2.noCircuit

namespace S_D3
def pairsG : List (Nat × Nat) := [(17,21),(17,25),(19,23),(19,27),(20,21),(22,23),(22,30),(24,25),(26,27),(26,30),(28,29),(28,30)]
def r1sG := pairsG.map Prod.fst
def r2sG := pairsG.map Prod.snd
def mpG := maskP pairsG.length
def pool6G : List Nat := []
def xsM := roots_D3.map (· &&& dom_D3)
def NN : Nat → Nat | 2 => 2 | 3 => 4 | 4 => 1 | _ => 0
def HT : Nat → Nat → Nat
| 2,0 => 0xd690f6bc877aeca5
| 3,0 => 0xfa27a487f3d7a3c99786f8cc5532000c
| 4,0 => 0xfa27a487
| _,_ => 0
def dictB : Nat → Nat → Nat
| 0,0 => 0xcc00000000000000c0c0000000000000eeee000000000000cccc000000000000f0f0000000000000ee00000000000000ff00000000000000e0e0000000000000aaaa0000
| _,_ => 0
def stateB : Nat → Nat → Nat → Nat
| 2,0,0 => 0x101006101803
| 3,0,0 => 0x4102804041030040410400404103804
| 4,0,0 => 0x4102804
| _,_,_ => 0
def stateW : Nat → Nat | 2 => 25 | 3 => 32 | 4 => 32 | _ => 0
def wireAt (i : Nat) := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def dictP1B : Nat → Nat → Nat
| 0,0 => 0x3000000000000000060000000000000036f000000000000036c0000000000000c7000000000000003000000000000000f800000000000000060000000000000000f
| _,_ => 0
def dictP2B : Nat → Nat → Nat
| 0,0 => 0xb480000000000000a640000000000000fff0000000000000b6c0000000000000e750000000000000fca0000000000000fca0000000000000e7500000000000005bf
| _,_ => 0
def p1At (i : Nat) := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def wireDAt (i : Nat) := if i < 9 then (wireAt i, p1At i, p2At i) else (0,0,0)
def wireSAt (i : Nat) := if i < 9 then wireAt i else 0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wdok : span (fun i => (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))) 9 0 = true := by decide +kernel
def SD (s j : Nat) := let pk := fld (stateB s (j/256) (j/16%16)) (stateW s) (j%16); genWiresD 7 wireDAt (pk&&&15) (pk>>>4)
def SS (s j : Nat) := let pk := fld (stateB s (j/256) (j/16%16)) (stateW s) (j%16); genWiresS 7 wireSAt (pk&&&15) (pk>>>4)
def htAt (s i : Nat) := fld (HT s (i/64)) 32 (i%64)
def idxH (s h : Nat) := bsr (htAt s) h 6 0 (NN s)
def CN : Nat → Nat | _ => 0
def CH : Nat → Nat → Nat
| _,_ => 0
def CV : Nat → Nat → Nat
| _,_ => 0
def chAt (s i : Nat) := fld (CH s (i/64)) 32 (i%64)
def cidxH (s h : Nat) := bsr (chAt s) h 6 0 (CN s)
def chkCut (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && chkCut s ws (fld (CV s (i/32)) 52 (i%32))
def symsG : List (List (Nat × Nat)) := []
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
def Z (s : Nat) := bar dom_D3 (goal_D3 &&& dom_D3) pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
theorem z2 : ∀ i, 0 ≤ i → i < 2 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 2 0 = true)
theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChk : span (fun s => scr dom_D3 (goal_D3 &&& dom_D3) s pool6G xsM || cutHitH s (hk 0 (ori xsM)) (ori xsM) || found SS NN (fun s zs => idxH s (hk 0 zs)) s (ori xsM)) 2 3 = true := by decide +kernel
theorem propFail : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noCircuit : Lower dom_D3 roots_D3 goal_D3 5 := by
  refine dag_noCircuit dom_D3 goal_D3 roots_D3 5 4 3 pairsG r1sG r2sG mpG SD SS NN htAt idxH symsG 0 pool6G cutHitH (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by omega) (by omega) rfl rfl (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) ?_ ?_ rootChk propFail
  · intro s j; exact genWiresD_eq 7 9 wireAt p1At p2At r1sG r2sG wdok _ _
  · intro u ys h; unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold chkCut at hc
    contradiction
  · intro s hs; interval_cases s
    · exact fun _ h => (Nat.not_lt_zero _ h).elim
    · exact fun _ h => (Nat.not_lt_zero _ h).elim
    · exact fun i hi => z2 i (Nat.zero_le i) hi
    · exact fun i hi => z3 i (Nat.zero_le i) hi
    · exact fun i hi => z4 i (Nat.zero_le i) hi
end S_D3
theorem low_D3 : Lower dom_D3 roots_D3 goal_D3 5 := S_D3.noCircuit

namespace S_D4
def pairsG : List (Nat × Nat) := [(5,21),(5,37),(6,38),(7,23),(7,39),(20,21),(22,23),(22,54),(36,37),(36,38),(52,53),(52,54)]
def r1sG := pairsG.map Prod.fst
def r2sG := pairsG.map Prod.snd
def mpG := maskP pairsG.length
def pool6G : List Nat := []
def xsM := roots_D4.map (· &&& dom_D4)
def NN : Nat → Nat | 3 => 1 | _ => 0
def HT : Nat → Nat → Nat
| 3,0 => 0x95a2aef0
| _,_ => 0
def dictB : Nat → Nat → Nat
| 0,0 => 0xf000f00000000000f0000000f0000000c000c000c000c000a000a000a000a0
| _,_ => 0
def stateB : Nat → Nat → Nat → Nat
| 3,0,0 => 0x6080804
| _,_,_ => 0
def stateW : Nat → Nat | 3 => 32 | _ => 0
def wireAt (i : Nat) := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def dictP1B : Nat → Nat → Nat
| 0,0 => 0xf000000000000000ce000000000000000dc000000000000001b
| _,_ => 0
def dictP2B : Nat → Nat → Nat
| 0,0 => 0xf960000000000000ce90000000000000adc000000000000057b
| _,_ => 0
def p1At (i : Nat) := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def wireDAt (i : Nat) := if i < 4 then (wireAt i, p1At i, p2At i) else (0,0,0)
def wireSAt (i : Nat) := if i < 4 then wireAt i else 0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wdok : span (fun i => (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))) 4 0 = true := by decide +kernel
def SD (s j : Nat) := let pk := fld (stateB s (j/256) (j/16%16)) (stateW s) (j%16); genWiresD 7 wireDAt (pk&&&15) (pk>>>4)
def SS (s j : Nat) := let pk := fld (stateB s (j/256) (j/16%16)) (stateW s) (j%16); genWiresS 7 wireSAt (pk&&&15) (pk>>>4)
def htAt (s i : Nat) := fld (HT s (i/64)) 32 (i%64)
def idxH (s h : Nat) := bsr (htAt s) h 6 0 (NN s)
def CN : Nat → Nat | _ => 0
def CH : Nat → Nat → Nat
| _,_ => 0
def CV : Nat → Nat → Nat
| _,_ => 0
def chAt (s i : Nat) := fld (CH s (i/64)) 32 (i%64)
def cidxH (s h : Nat) := bsr (chAt s) h 6 0 (CN s)
def chkCut (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && chkCut s ws (fld (CV s (i/32)) 52 (i%32))
def symsG : List (List (Nat × Nat)) := []
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
def Z (s : Nat) := bar dom_D4 (goal_D4 &&& dom_D4) pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChk : span (fun s => scr dom_D4 (goal_D4 &&& dom_D4) s pool6G xsM || cutHitH s (hk 0 (ori xsM)) (ori xsM) || found SS NN (fun s zs => idxH s (hk 0 zs)) s (ori xsM)) 1 3 = true := by decide +kernel
theorem propFail : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noCircuit : Lower dom_D4 roots_D4 goal_D4 4 := by
  refine dag_noCircuit dom_D4 goal_D4 roots_D4 4 3 3 pairsG r1sG r2sG mpG SD SS NN htAt idxH symsG 0 pool6G cutHitH (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by omega) (by omega) rfl rfl (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) ?_ ?_ rootChk propFail
  · intro s j; exact genWiresD_eq 7 4 wireAt p1At p2At r1sG r2sG wdok _ _
  · intro u ys h; unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold chkCut at hc
    contradiction
  · intro s hs; interval_cases s
    · exact fun _ h => (Nat.not_lt_zero _ h).elim
    · exact fun _ h => (Nat.not_lt_zero _ h).elim
    · exact fun _ h => (Nat.not_lt_zero _ h).elim
    · exact fun i hi => z3 i (Nat.zero_le i) hi
end S_D4
theorem low_D4 : Lower dom_D4 roots_D4 goal_D4 4 := S_D4.noCircuit

namespace S_D5
def pairsG : List (Nat × Nat) := [(9,11),(9,25),(10,11),(24,25),(26,27),(26,58),(41,43),(41,57),(42,43),(42,58),(56,57),(56,58)]
def r1sG := pairsG.map Prod.fst
def r2sG := pairsG.map Prod.snd
def mpG := maskP pairsG.length
def pool6G : List Nat := []
def xsM := roots_D5.map (· &&& dom_D5)
def NN : Nat → Nat | 2 => 2 | 3 => 4 | 4 => 1 | _ => 0
def HT : Nat → Nat → Nat
| 2,0 => 0x7b2021bc6aa7aac2
| 3,0 => 0x83ec57e266079b634387ea262526cfd5
| 4,0 => 0x2526cfd5
| _,_ => 0
def dictB : Nat → Nat → Nat
| 0,0 => 0xf000000000000000c000c00000000000f000f000a000a000f000f00000000000f0000000a0000000c000c000c000c000f0000000f0000000c000c00080008000a000a000a000a00
| _,_ => 0
def stateB : Nat → Nat → Nat → Nat
| 2,0,0 => 0x203006080803
| 3,0,0 => 0x42018040c081804040c38040a081804
| 4,0,0 => 0xa081804
| _,_,_ => 0
def stateW : Nat → Nat | 2 => 25 | 3 => 32 | 4 => 32 | _ => 0
def wireAt (i : Nat) := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def dictP1B : Nat → Nat → Nat
| 0,0 => 0xc0000000000000003000000000000000fc30000000000000fc00000000000000c0000000000000003340000000000000c38000000000000030000000000000000c3
| _,_ => 0
def dictP2B : Nat → Nat → Nat
| 0,0 => 0xea00000000000000b600000000000000fff0000000000000fe00000000000000eba0000000000000b750000000000000eba0000000000000b7500000000000005df
| _,_ => 0
def p1At (i : Nat) := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def wireDAt (i : Nat) := if i < 9 then (wireAt i, p1At i, p2At i) else (0,0,0)
def wireSAt (i : Nat) := if i < 9 then wireAt i else 0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wdok : span (fun i => (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))) 9 0 = true := by decide +kernel
def SD (s j : Nat) := let pk := fld (stateB s (j/256) (j/16%16)) (stateW s) (j%16); genWiresD 7 wireDAt (pk&&&15) (pk>>>4)
def SS (s j : Nat) := let pk := fld (stateB s (j/256) (j/16%16)) (stateW s) (j%16); genWiresS 7 wireSAt (pk&&&15) (pk>>>4)
def htAt (s i : Nat) := fld (HT s (i/64)) 32 (i%64)
def idxH (s h : Nat) := bsr (htAt s) h 6 0 (NN s)
def CN : Nat → Nat | _ => 0
def CH : Nat → Nat → Nat
| _,_ => 0
def CV : Nat → Nat → Nat
| _,_ => 0
def chAt (s i : Nat) := fld (CH s (i/64)) 32 (i%64)
def cidxH (s h : Nat) := bsr (chAt s) h 6 0 (CN s)
def chkCut (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && chkCut s ws (fld (CV s (i/32)) 52 (i%32))
def symsG : List (List (Nat × Nat)) := []
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
def Z (s : Nat) := bar dom_D5 (goal_D5 &&& dom_D5) pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
theorem z2 : ∀ i, 0 ≤ i → i < 2 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 2 0 = true)
theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChk : span (fun s => scr dom_D5 (goal_D5 &&& dom_D5) s pool6G xsM || cutHitH s (hk 0 (ori xsM)) (ori xsM) || found SS NN (fun s zs => idxH s (hk 0 zs)) s (ori xsM)) 2 3 = true := by decide +kernel
theorem propFail : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noCircuit : Lower dom_D5 roots_D5 goal_D5 5 := by
  refine dag_noCircuit dom_D5 goal_D5 roots_D5 5 4 3 pairsG r1sG r2sG mpG SD SS NN htAt idxH symsG 0 pool6G cutHitH (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by omega) (by omega) rfl rfl (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) ?_ ?_ rootChk propFail
  · intro s j; exact genWiresD_eq 7 9 wireAt p1At p2At r1sG r2sG wdok _ _
  · intro u ys h; unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold chkCut at hc
    contradiction
  · intro s hs; interval_cases s
    · exact fun _ h => (Nat.not_lt_zero _ h).elim
    · exact fun _ h => (Nat.not_lt_zero _ h).elim
    · exact fun i hi => z2 i (Nat.zero_le i) hi
    · exact fun i hi => z3 i (Nat.zero_le i) hi
    · exact fun i hi => z4 i (Nat.zero_le i) hi
end S_D5
theorem low_D5 : Lower dom_D5 roots_D5 goal_D5 5 := S_D5.noCircuit

namespace S_D6
def pairsG : List (Nat × Nat) := [(35,43),(41,43),(41,57),(42,43),(42,58),(49,57),(50,58),(51,59),(56,57),(56,58)]
def r1sG := pairsG.map Prod.fst
def r2sG := pairsG.map Prod.snd
def mpG := maskP pairsG.length
def pool6G : List Nat := []
def xsM := roots_D6.map (· &&& dom_D6)
def NN : Nat → Nat | 2 => 3 | 3 => 4 | 4 => 1 | _ => 0
def HT : Nat → Nat → Nat
| 2,0 => 0x8b39700a2dc7120129f665ce
| 3,0 => 0xf194de2dedc431fa9051d3f1481290c1
| 4,0 => 0x481290c1
| _,_ => 0
def dictB : Nat → Nat → Nat
| 0,0 => 0xf000f00000000000a0a0a0a000000000f000000000000000c0c0c0c000000000f0f0000000000000c000c00000000000a000a0000000000
| _,_ => 0
def stateB : Nat → Nat → Nat → Nat
| 2,0,0 => 0x20200c203006100853
| 3,0,0 => 0x4181804041808540c10185404181854
| 4,0,0 => 0x4181854
| _,_,_ => 0
def stateW : Nat → Nat | 2 => 25 | 3 => 32 | 4 => 32 | _ => 0
def wireAt (i : Nat) := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def dictP1B : Nat → Nat → Nat
| 0,0 => 0x31e00000000000000a7000000000000030000000000000000d900000000000003e000000000000000180000000000000006
| _,_ => 0
def dictP2B : Nat → Nat → Nat
| 0,0 => 0x3ff00000000000001af00000000000003f400000000000002db00000000000003f400000000000002db00000000000001af
| _,_ => 0
def p1At (i : Nat) := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def wireDAt (i : Nat) := if i < 7 then (wireAt i, p1At i, p2At i) else (0,0,0)
def wireSAt (i : Nat) := if i < 7 then wireAt i else 0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wdok : span (fun i => (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))) 7 0 = true := by decide +kernel
def SD (s j : Nat) := let pk := fld (stateB s (j/256) (j/16%16)) (stateW s) (j%16); genWiresD 7 wireDAt (pk&&&15) (pk>>>4)
def SS (s j : Nat) := let pk := fld (stateB s (j/256) (j/16%16)) (stateW s) (j%16); genWiresS 7 wireSAt (pk&&&15) (pk>>>4)
def htAt (s i : Nat) := fld (HT s (i/64)) 32 (i%64)
def idxH (s h : Nat) := bsr (htAt s) h 6 0 (NN s)
def CN : Nat → Nat | _ => 0
def CH : Nat → Nat → Nat
| _,_ => 0
def CV : Nat → Nat → Nat
| _,_ => 0
def chAt (s i : Nat) := fld (CH s (i/64)) 32 (i%64)
def cidxH (s h : Nat) := bsr (chAt s) h 6 0 (CN s)
def chkCut (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && chkCut s ws (fld (CV s (i/32)) 52 (i%32))
def symsG : List (List (Nat × Nat)) := []
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
def Z (s : Nat) := bar dom_D6 (goal_D6 &&& dom_D6) pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
theorem z2 : ∀ i, 0 ≤ i → i < 3 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 3 0 = true)
theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChk : span (fun s => scr dom_D6 (goal_D6 &&& dom_D6) s pool6G xsM || cutHitH s (hk 0 (ori xsM)) (ori xsM) || found SS NN (fun s zs => idxH s (hk 0 zs)) s (ori xsM)) 2 3 = true := by decide +kernel
theorem propFail : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noCircuit : Lower dom_D6 roots_D6 goal_D6 5 := by
  refine dag_noCircuit dom_D6 goal_D6 roots_D6 5 4 3 pairsG r1sG r2sG mpG SD SS NN htAt idxH symsG 0 pool6G cutHitH (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by omega) (by omega) rfl rfl (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) ?_ ?_ rootChk propFail
  · intro s j; exact genWiresD_eq 7 7 wireAt p1At p2At r1sG r2sG wdok _ _
  · intro u ys h; unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold chkCut at hc
    contradiction
  · intro s hs; interval_cases s
    · exact fun _ h => (Nat.not_lt_zero _ h).elim
    · exact fun _ h => (Nat.not_lt_zero _ h).elim
    · exact fun i hi => z2 i (Nat.zero_le i) hi
    · exact fun i hi => z3 i (Nat.zero_le i) hi
    · exact fun i hi => z4 i (Nat.zero_le i) hi
end S_D6
theorem low_D6 : Lower dom_D6 roots_D6 goal_D6 5 := S_D6.noCircuit

namespace S_D7
def pairsG : List (Nat × Nat) := [(19,23),(19,27),(22,23),(22,30),(22,54),(26,27),(26,30),(26,58),(50,54),(50,58),(51,55),(51,59)]
def r1sG := pairsG.map Prod.fst
def r2sG := pairsG.map Prod.snd
def mpG := maskP pairsG.length
def pool6G : List Nat := []
def xsM := roots_D7.map (· &&& dom_D7)
def NN : Nat → Nat | 2 => 1 | 3 => 4 | 4 => 1 | _ => 0
def HT : Nat → Nat → Nat
| 2,0 => 0xbb00a868
| 3,0 => 0xbb00a868b477c615556d6f174d83e1d8
| 4,0 => 0x4d83e1d8
| _,_ => 0
def dictB : Nat → Nat → Nat
| 0,0 => 0xcccc0000000000008888000088880000cccc000088880000cc000000cc000000c0c00000c0c00000
| _,_ => 0
def stateB : Nat → Nat → Nat → Nat
| 2,0,0 => 0x80803
| 3,0,0 => 0x80803040400340410080408040034
| 4,0,0 => 0x8040034
| _,_,_ => 0
def stateW : Nat → Nat | 2 => 25 | 3 => 32 | 4 => 32 | _ => 0
def wireAt (i : Nat) := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def dictP1B : Nat → Nat → Nat
| 0,0 => 0xf000000000000000c030000000000000f0300000000000000e0000000000000001c
| _,_ => 0
def dictP2B : Nat → Nat → Nat
| 0,0 => 0xf900000000000000c270000000000000fb70000000000000aea000000000000055d
| _,_ => 0
def p1At (i : Nat) := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def wireDAt (i : Nat) := if i < 5 then (wireAt i, p1At i, p2At i) else (0,0,0)
def wireSAt (i : Nat) := if i < 5 then wireAt i else 0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wdok : span (fun i => (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))) 5 0 = true := by decide +kernel
def SD (s j : Nat) := let pk := fld (stateB s (j/256) (j/16%16)) (stateW s) (j%16); genWiresD 7 wireDAt (pk&&&15) (pk>>>4)
def SS (s j : Nat) := let pk := fld (stateB s (j/256) (j/16%16)) (stateW s) (j%16); genWiresS 7 wireSAt (pk&&&15) (pk>>>4)
def htAt (s i : Nat) := fld (HT s (i/64)) 32 (i%64)
def idxH (s h : Nat) := bsr (htAt s) h 6 0 (NN s)
def CN : Nat → Nat | _ => 0
def CH : Nat → Nat → Nat
| _,_ => 0
def CV : Nat → Nat → Nat
| _,_ => 0
def chAt (s i : Nat) := fld (CH s (i/64)) 32 (i%64)
def cidxH (s h : Nat) := bsr (chAt s) h 6 0 (CN s)
def chkCut (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && chkCut s ws (fld (CV s (i/32)) 52 (i%32))
def symsG : List (List (Nat × Nat)) := []
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
def Z (s : Nat) := bar dom_D7 (goal_D7 &&& dom_D7) pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChk : span (fun s => scr dom_D7 (goal_D7 &&& dom_D7) s pool6G xsM || cutHitH s (hk 0 (ori xsM)) (ori xsM) || found SS NN (fun s zs => idxH s (hk 0 zs)) s (ori xsM)) 2 3 = true := by decide +kernel
theorem propFail : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noCircuit : Lower dom_D7 roots_D7 goal_D7 5 := by
  refine dag_noCircuit dom_D7 goal_D7 roots_D7 5 4 3 pairsG r1sG r2sG mpG SD SS NN htAt idxH symsG 0 pool6G cutHitH (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by omega) (by omega) rfl rfl (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) ?_ ?_ rootChk propFail
  · intro s j; exact genWiresD_eq 7 5 wireAt p1At p2At r1sG r2sG wdok _ _
  · intro u ys h; unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold chkCut at hc
    contradiction
  · intro s hs; interval_cases s
    · exact fun _ h => (Nat.not_lt_zero _ h).elim
    · exact fun _ h => (Nat.not_lt_zero _ h).elim
    · exact fun i hi => z2 i (Nat.zero_le i) hi
    · exact fun i hi => z3 i (Nat.zero_le i) hi
    · exact fun i hi => z4 i (Nat.zero_le i) hi
end S_D7
theorem low_D7 : Lower dom_D7 roots_D7 goal_D7 5 := S_D7.noCircuit

theorem low_D8 : Lower dom_D8 roots_D8 goal_D8 4 := lower_iso [(0xa0a0a0a0a0a0a0a, 3), (0xcc00cc00cc00cc, 6), (0xffff0000, 16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_D2

theorem low_D9 : Lower dom_D9 roots_D9 goal_D9 4 := lower_iso [(0xa0a0a0a0a0a0a0a, 3), (0xcc00cc00cc00cc, 6), (0xffff0000, 16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_D0

theorem low_D10 : Lower dom_D10 roots_D10 goal_D10 5 := lower_iso [(0xa0a0a0a0a0a0a0a, 3), (0xcc00cc00cc00cc, 6), (0xffff0000, 16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_D1

theorem low_D11 : Lower dom_D11 roots_D11 goal_D11 5 := lower_iso [(0xa0a0a0a0a0a0a0a, 3), (0xcc00cc00cc00cc, 6), (0xffff0000, 16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_D3

theorem low_D12 : Lower dom_D12 roots_D12 goal_D12 4 := lower_iso [(0xa0a0a0a0a0a0a0a, 3), (0xcc00cc00cc00cc, 6), (0xffff0000, 16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_D4

theorem low_D13 : Lower dom_D13 roots_D13 goal_D13 5 := lower_iso [(0xa0a0a0a0a0a0a0a, 3), (0xcc00cc00cc00cc, 6), (0xffff0000, 16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_D5

theorem low_D14 : Lower dom_D14 roots_D14 goal_D14 5 := lower_iso [(0xa0a0a0a0a0a0a0a, 3), (0xcc00cc00cc00cc, 6), (0xffff0000, 16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_D6

theorem low_D15 : Lower dom_D15 roots_D15 goal_D15 5 := lower_iso [(0xa0a0a0a0a0a0a0a, 3), (0xcc00cc00cc00cc, 6), (0xffff0000, 16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_D7

namespace S_D16
def pairsG : List (Nat × Nat) := [(3,11),(5,21),(6,14),(7,15),(7,23),(9,11),(9,25),(10,11),(10,14),(12,14),(13,15),(13,29),(17,21),(17,25),(19,23),(19,27),(20,21),(22,23),(22,30),(24,25),(26,27),(26,30),(28,29),(28,30)]
def r1sG := pairsG.map Prod.fst
def r2sG := pairsG.map Prod.snd
def mpG := maskP pairsG.length
def pool6G : List Nat := []
def xsM := roots_D16.map (· &&& dom_D16)
def NN (_ : Nat) := 0
def htAt (_ _ : Nat) := 0
def idxH (_ _ : Nat) := 0
def SS (_ _ : Nat) : List Nat := []
def SD (_ _ : Nat) : List (Nat × Nat × Nat) := []
def CN : Nat → Nat | 4 => 1 | 5 => 1 | _ => 0
def CH : Nat → Nat → Nat
| 4,0 => 0x56f3e3af
| 5,0 => 0x56f3e3af
| _,_ => 0
def CV : Nat → Nat → Nat
| 4,0 => 0x0
| 5,0 => 0x0
| _,_ => 0
def chAt (s i : Nat) := fld (CH s (i/64)) 32 (i%64)
def cidxH (s h : Nat) := bsr (chAt s) h 6 0 (CN s)
def chkCut (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_D1 roots_D1 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && chkCut s ws (fld (CV s (i/32)) 52 (i%32))
def symsG : List (List (Nat × Nat)) := []
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChk : span (fun s => scr dom_D16 (goal_D16 &&& dom_D16) s pool6G xsM || cutHitH s (hk 0 (ori xsM)) (ori xsM) || found SS NN (fun s zs => idxH s (hk 0 zs)) s (ori xsM)) 2 4 = true := by decide +kernel
theorem propFail : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noCircuit : Lower dom_D16 roots_D16 goal_D16 6 := by
  refine dag_noCircuit dom_D16 goal_D16 roots_D16 6 5 4 pairsG r1sG r2sG mpG SD SS NN htAt idxH symsG 0 pool6G cutHitH (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by omega) (by omega) rfl rfl (by decide +kernel) (fun _ _ => rfl) (by decide +kernel) (by decide +kernel) ?_ (fun _ _ _ hi => False.elim (Nat.not_lt_zero _ hi)) rootChk propFail
  · intro u ys h; unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold chkCut at hc
    split at hc
    · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_D1 _ hc
    · contradiction

end S_D16
theorem low_D16 : Lower dom_D16 roots_D16 goal_D16 6 := S_D16.noCircuit

namespace S_D17
def pairsG : List (Nat × Nat) := [(5,21),(5,37),(6,38),(7,23),(7,39),(17,21),(19,23),(20,21),(22,23),(22,54),(33,37),(34,38),(35,39),(36,37),(36,38),(49,53),(50,54),(51,55),(52,53),(52,54)]
def r1sG := pairsG.map Prod.fst
def r2sG := pairsG.map Prod.snd
def mpG := maskP pairsG.length
def pool6G : List Nat := []
def xsM := roots_D17.map (· &&& dom_D17)
def NN (_ : Nat) := 0
def htAt (_ _ : Nat) := 0
def idxH (_ _ : Nat) := 0
def SS (_ _ : Nat) : List Nat := []
def SD (_ _ : Nat) : List (Nat × Nat × Nat) := []
def CN : Nat → Nat | 4 => 1 | _ => 0
def CH : Nat → Nat → Nat
| 4,0 => 0x828dcee2
| _,_ => 0
def CV : Nat → Nat → Nat
| 4,0 => 0x0
| _,_ => 0
def chAt (s i : Nat) := fld (CH s (i/64)) 32 (i%64)
def cidxH (s h : Nat) := bsr (chAt s) h 6 0 (CN s)
def chkCut (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_D4 roots_D4 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && chkCut s ws (fld (CV s (i/32)) 52 (i%32))
def symsG : List (List (Nat × Nat)) := []
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChk : span (fun s => scr dom_D17 (goal_D17 &&& dom_D17) s pool6G xsM || cutHitH s (hk 0 (ori xsM)) (ori xsM) || found SS NN (fun s zs => idxH s (hk 0 zs)) s (ori xsM)) 1 4 = true := by decide +kernel
theorem propFail : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noCircuit : Lower dom_D17 roots_D17 goal_D17 5 := by
  refine dag_noCircuit dom_D17 goal_D17 roots_D17 5 4 4 pairsG r1sG r2sG mpG SD SS NN htAt idxH symsG 0 pool6G cutHitH (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by omega) (by omega) rfl rfl (by decide +kernel) (fun _ _ => rfl) (by decide +kernel) (by decide +kernel) ?_ (fun _ _ _ hi => False.elim (Nat.not_lt_zero _ hi)) rootChk propFail
  · intro u ys h; unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold chkCut at hc
    split at hc
    · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_D4 _ hc
    · contradiction

end S_D17
theorem low_D17 : Lower dom_D17 roots_D17 goal_D17 5 := S_D17.noCircuit

namespace S_D18
def pairsG : List (Nat × Nat) := [(3,11),(9,11),(9,25),(10,11),(17,25),(19,27),(24,25),(26,27),(26,58),(35,43),(41,43),(41,57),(42,43),(42,58),(49,57),(50,58),(51,59),(56,57),(56,58)]
def r1sG := pairsG.map Prod.fst
def r2sG := pairsG.map Prod.snd
def mpG := maskP pairsG.length
def pool6G : List Nat := []
def xsM := roots_D18.map (· &&& dom_D18)
def NN (_ : Nat) := 0
def htAt (_ _ : Nat) := 0
def idxH (_ _ : Nat) := 0
def SS (_ _ : Nat) : List Nat := []
def SD (_ _ : Nat) : List (Nat × Nat × Nat) := []
def CN : Nat → Nat | 4 => 1 | 5 => 1 | _ => 0
def CH : Nat → Nat → Nat
| 4,0 => 0x48aa4d6b
| 5,0 => 0x48aa4d6b
| _,_ => 0
def CV : Nat → Nat → Nat
| 4,0 => 0x0
| 5,0 => 0x0
| _,_ => 0
def chAt (s i : Nat) := fld (CH s (i/64)) 32 (i%64)
def cidxH (s h : Nat) := bsr (chAt s) h 6 0 (CN s)
def chkCut (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_D5 roots_D5 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && chkCut s ws (fld (CV s (i/32)) 52 (i%32))
def symsG : List (List (Nat × Nat)) := []
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChk : span (fun s => scr dom_D18 (goal_D18 &&& dom_D18) s pool6G xsM || cutHitH s (hk 0 (ori xsM)) (ori xsM) || found SS NN (fun s zs => idxH s (hk 0 zs)) s (ori xsM)) 2 4 = true := by decide +kernel
theorem propFail : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noCircuit : Lower dom_D18 roots_D18 goal_D18 6 := by
  refine dag_noCircuit dom_D18 goal_D18 roots_D18 6 5 4 pairsG r1sG r2sG mpG SD SS NN htAt idxH symsG 0 pool6G cutHitH (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by omega) (by omega) rfl rfl (by decide +kernel) (fun _ _ => rfl) (by decide +kernel) (by decide +kernel) ?_ (fun _ _ _ hi => False.elim (Nat.not_lt_zero _ hi)) rootChk propFail
  · intro u ys h; unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold chkCut at hc
    split at hc
    · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_D5 _ hc
    · contradiction

end S_D18
theorem low_D18 : Lower dom_D18 roots_D18 goal_D18 6 := S_D18.noCircuit

namespace S_D19
def pairsG : List (Nat × Nat) := [(3,11),(5,21),(5,37),(7,15),(7,23),(7,39),(9,11),(9,25),(13,15),(13,29),(13,45),(17,21),(17,25),(19,23),(19,27),(33,37),(35,39),(35,43),(41,43),(41,45),(41,57),(49,53),(49,57),(51,55),(51,59)]
def r1sG := pairsG.map Prod.fst
def r2sG := pairsG.map Prod.snd
def mpG := maskP pairsG.length
def pool6G : List Nat := []
def xsM := roots_D19.map (· &&& dom_D19)
def NN (_ : Nat) := 0
def htAt (_ _ : Nat) := 0
def idxH (_ _ : Nat) := 0
def SS (_ _ : Nat) : List Nat := []
def SD (_ _ : Nat) : List (Nat × Nat × Nat) := []
def CN : Nat → Nat | 4 => 1 | _ => 0
def CH : Nat → Nat → Nat
| 4,0 => 0xae198b68
| _,_ => 0
def CV : Nat → Nat → Nat
| 4,0 => 0x0
| _,_ => 0
def chAt (s i : Nat) := fld (CH s (i/64)) 32 (i%64)
def cidxH (s h : Nat) := bsr (chAt s) h 6 0 (CN s)
def chkCut (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_D12 roots_D12 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && chkCut s ws (fld (CV s (i/32)) 52 (i%32))
def symsG : List (List (Nat × Nat)) := []
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChk : span (fun s => scr dom_D19 (goal_D19 &&& dom_D19) s pool6G xsM || cutHitH s (hk 0 (ori xsM)) (ori xsM) || found SS NN (fun s zs => idxH s (hk 0 zs)) s (ori xsM)) 1 4 = true := by decide +kernel
theorem propFail : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noCircuit : Lower dom_D19 roots_D19 goal_D19 5 := by
  refine dag_noCircuit dom_D19 goal_D19 roots_D19 5 4 4 pairsG r1sG r2sG mpG SD SS NN htAt idxH symsG 0 pool6G cutHitH (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by omega) (by omega) rfl rfl (by decide +kernel) (fun _ _ => rfl) (by decide +kernel) (by decide +kernel) ?_ (fun _ _ _ hi => False.elim (Nat.not_lt_zero _ hi)) rootChk propFail
  · intro u ys h; unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold chkCut at hc
    split at hc
    · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_D12 _ hc
    · contradiction

end S_D19
theorem low_D19 : Lower dom_D19 roots_D19 goal_D19 5 := S_D19.noCircuit

namespace S_D20
def pairsG : List (Nat × Nat) := [(3,11),(6,14),(6,38),(7,15),(7,23),(7,39),(10,11),(10,14),(19,23),(19,27),(22,23),(22,30),(22,54),(26,27),(26,30),(26,58),(34,38),(35,39),(35,43),(42,43),(42,46),(42,58),(50,54),(50,58),(51,55),(51,59)]
def r1sG := pairsG.map Prod.fst
def r2sG := pairsG.map Prod.snd
def mpG := maskP pairsG.length
def pool6G : List Nat := [38565098750475,38595431957259,46330182501899,7847275791883,7727016709643,6691878994702,46291528058382,7726763738894,56294994223639,7847006306854,24404323336742,46326374335014]
def xsM := roots_D20.map (· &&& dom_D20)
def NN : Nat → Nat | 3 => 1 | 4 => 21 | 5 => 71 | 6 => 17 | 7 => 1 | _ => 0
def HT : Nat → Nat → Nat
| 3,0 => 0x62d0d99c
| 4,0 => 0xf116f163dfc6e92bca6e610bbf251062be80edb2bb4eba6ba6ae6813a13cebd78c0128017449f3f36e818c176aae30bc685db0e74e4f320c35e90e2c3516e7a7236943610ce00c040a15b758033ccc4502ba6866
| 5,0 => 0xe1beed7adf1acd5edee40521dd3aafc9dbfbb32bd6a7b714d661c4b6d2f43ccfd1ab432fd1278d47c720d046be80edb2ba1a0e56b7a12217b524704fb1db194aafc23200ada69a24ac3e489ca6a7da51a5b6dd87a200724c9d5e256c9ad1903492284a0291a5e6239104cc0e8c9a21ef8403f3958381e15d7edbf9926c504fde6b5ce15f6828d6b266135e96602e855b5090f7185013839c4fec98c64f2fe7dc4cc10d124bba456a43ec370e4353aec63fa034813df7f08a3dc069be350739fd341f0e852c18c8582bc6653f29c7f0eb26c6060822e18a8b1f230de81b6f93a3184b834510297e840fa71f2c0f170ed006bbe3c30678c7e9039f295202ba6866
| 5,1 => 0xfeb0e9adf3b2e739f39eaf70f366610aef6bb4f5edd7bf42e1dbe9fb
| 6,0 => 0xdf1acd5eda8c3291d6d8b84ccfda95eabdfe89d3ba1a0e56b9f19e1db529b3cf91a5e62387b170ba68af90cb66135e965b506ea82a92846926c606080678c7e90295652a
| 7,0 => 0xbdfe89d3
| _,_ => 0
def dictB : Nat → Nat → Nat
| 0,0 => 0xcccc0000cccc4444444444444444c000c000c000c000ccc0ccc0ccc0ccc000cc00cc00cc00cc0c0c0c0c0c0c0c0cc8c8c8c8c888c888cccc0000c0c00000ccccc000ccccc000ccc0ccc000000000ccc00000ccc000008880888088808880cccccccc000c000c888c888c888c888ccccccccccc00cc00cc00cc0088008800c0c0c0c0c080c080cc00cc00c800c800ccccccccc800c800cccc000088880000c0c0c0c080808080c8c8c8c8c8c8c8c8cc88cc88cc88cc88ccccccccc000c0008888888888888888cccc0000cccc0000cc00cc00cc00cc00c888c888c888c888cccccccc00000000cc880000cc880000c800c800c800c800c0c0c0c0c0c0c0c0
| 0,1 => 0xc0c00000c0c00000c0c0c0c0c000c0000000000000cc00cccccccccccc000000ccc0c0c0ccc0c0c0cc888888cc888888cc00cc00c000c000ccccccccc0c0c0c0000000000c0c0c0cccccccccc0c00000ccc0cc00ccc0cc00c8c88888c8c888880ccc0ccc0ccc0cccccccccccccc0ccc0000c000c000c000c0000000044444444cccccccccc88cc88c080c080c080c0800044004400440044ccccccccc8c8c8c8ccc8ccc8ccc8ccc8cccccccc888888880404040404040404cccccccc00cc00cc00c000c000c000c0c0ccc0ccc0ccc0cc88cc88cc88cc88cccccccccc0c0c0c0c0c000c000c000c00cc0ccc0ccc0ccc0c8c8c8c8c8c8c8c8c00000000cccccccc
| 0,2 => 0xcc000000cc000000
| _,_ => 0
def stateB : Nat → Nat → Nat → Nat
| 3,0,0 => 0x6080804
| 4,0,0 => 0x65428028a44c05001d488620003a8304145005063028a00a58a85001d41860a0092830c1450b5065c28400a44605001d46860a003a830c14c805061828f0ea20b85001d44060a1002830c142005
| 4,0,1 => 0x30c3800750c5828028a0c309020149860a003a880c140075
| 5,0,0 => 0x618284001d819c2a14007606182b9001d88aa0c140076000c3050e6940030c1cd1b5000c2803c7d40060a00f205500c305001d81860a003ad6580c305001d88b80c14007606182800ecd81860a0039a60619a85001d80030c142005
| 5,0,1 => 0xc3053c6955030c1450060618e05001d81860a003b760c70b05001d8186381450760618280421d818674140076000cc05001d52030c140076700cc05001d80030a1cd1f50018287348141860a01f07606182b4001d80030c70e875
| 5,0,2 => 0x618280161d88830c70007606182800ec581867614007606182800e8d81860a003bd60618e05005181860a98007610182803a1d81860a00e8760624105001d81860a012876000ca85001d41860a0400765e0c305001d81860a400076
| 5,0,3 => 0x640c305001d81860a0039b60619105001d81970a00e876000c605001d4003001cd9f5061828400758006001cda05780c305001d84030c14007606182800ec180080c140075000c3000e6d41860a0170760619585001d81860a003a76
| 5,0,4 => 0x30c00f1b5000c105001d41861214500600140073e815b030c140076540c605001d81860a003a96
| 6,0,0 => 0xc2800e7d40060a003a05540c305001d80030c140075000c3000e6d41860b000076700c305001d81860a00e876061828a001d81860a01f8760618e05001d818612140076220c305001d80030c1439a506182800e6980030c1401e5
| 6,0,1 => 0x1860a0039b6
| 7,0,0 => 0x30c140075
| _,_,_ => 0
def stateW : Nat → Nat | 3 => 32 | 4 => 39 | 5 => 46 | 6 => 46 | 7 => 39 | _ => 0
def wireAt (i : Nat) := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def dictP1B : Nat → Nat → Nat
| 0,0 => 0x3f00ff0000000000f9fcc60000000000000000000000000038fcfe0000000003c71f3f0000000003ffe3c100000000030603390000000003c01c000000000003c0ff000000000000380000000000000000fc0000000000000000380000000003ff03010000000003c703390000000003ffe0c00000000000380000000000000000003800000000003800000000000003ff00000000000003c0030000000000000000380000000003061f3f00000000033ee3f90000000003ff000000000000030603390000000003c0ff00000000000038e0c000000000030603390000000003ff0000000000000300e30000000000000000000000000000001c3e
| 0,1 => 0x1c0000000000000000000000000000001f3f0000000003ffe000000000000000fc3e000000000306e33900000000003800000000000003ff1c3e000000000000e3c10000000003ff1c00000000000038fcc00000000003061f390000000003ffffff0000000003fffcfe0000000003c70301000000000000fcc60000000003ffe3f900000000000000380000000000c11c060000000003ff1f3f00000000033effff0000000003ff03390000000000f9e0c00000000003ff1f3f0000000000001c3e0000000003c71f3f0000000003c71f3f0000000003ffe3c1000000000038e0c00000000003ffe3c10000000003ffe3f9000000000000ffff
| 0,2 => 0xe000
| _,_ => 0
def dictP2B : Nat → Nat → Nat
| 0,0 => 0x1f00ef0000000000f1d886000000000010488a0000000003ffffff00000000014315340000000002aca24100000000035f7fff0000000003e0dd100000000003f0ff9a0000000003ff90240000000003e0ff1000000000030e27790000000003ff902400000000030e27790000000003fffaef0000000002bca2490000000001535dbe0000000002bceacb0000000003fffaef0000000003e0b710000000000153153c00000000035f7fff0000000003beeffb0000000003ffd8ae00000000030e27790000000003e0ff100000000002bceacb00000000031e6ffb0000000003ff90240000000003a0ef1000000000021c6acb0000000001535dbe
| 0,1 => 0x1405d1000000000015358ae00000000000005100000000003fffa240000000003f3ffbe0000000003aeef790000000002bcc88a0000000003ffddbe00000000000022410000000003ffdd340000000003fcffdb00000000034e7f790000000003efb7750000000003ffffff000000000000000000000000000048820000000003ffffff0000000001124dba00000000004110040000000003ffffff0000000003ffffff0000000003ffb77d0000000000a080000000000003ff953400000000014315340000000001535dbe00000000034f377d0000000003ffb2650000000002aca2410000000002bceacb0000000003aea7790000000000006fdb
| 0,2 => 0x2a0ea00
| _,_ => 0
def p1At (i : Nat) := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def wireDAt (i : Nat) := if i < 65 then (wireAt i, p1At i, p2At i) else (0,0,0)
def wireSAt (i : Nat) := if i < 65 then wireAt i else 0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wdok : span (fun i => (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))) 65 0 = true := by decide +kernel
def SD (s j : Nat) := let pk := fld (stateB s (j/256) (j/16%16)) (stateW s) (j%16); genWiresD 7 wireDAt (pk&&&15) (pk>>>4)
def SS (s j : Nat) := let pk := fld (stateB s (j/256) (j/16%16)) (stateW s) (j%16); genWiresS 7 wireSAt (pk&&&15) (pk>>>4)
def htAt (s i : Nat) := fld (HT s (i/64)) 32 (i%64)
def idxH (s h : Nat) := bsr (htAt s) h 9 0 (NN s)
def CN : Nat → Nat | 4 => 36 | 5 => 88 | 6 => 14 | _ => 0
def CH : Nat → Nat → Nat
| 4,0 => 0xfe69b0f0f61ee62af54950a9f3b2e739ee8fd617ea9c10c2e1a43204d50a44d8cad5ce1fc13e916fbdfe89d3bbcb017fb4d42541b3cde2a3a87c2255a373649e8bbc3090864c63528403f39582af5bdc7cdb46d07c6cd7db6c7f1e88696e787f6704b4004cc10d12440ecb5a36472a982c146c2423a386d0233baa7c21367903182fffec0ff3fdf60993537904e3aeca
| 5,0 => 0xbdfe89d3bdbb81aebb22c1eab9f19e1db529b3cfaea41e51ac8e5718abd97067a96c8a08a95d21b0a87c2255a033b92d9fc9226f9f23ad579b9a938e95974d9894f0a90193285a19898e222687b170ba87070a58847b26be83d588fa7f9b134f7f7be4507ed316af7c05049a6cff4a076c34b6896a09552e68f2aa6f68af90cb5b506ea85aa22c005a15abdf575ee88955f60059513b76614fcbf5c74b6aca274a0aa08e46960de0450a559b3d8a0a1d39505e2938b8419737edae1935d4260c353f15603514ecd733fa0b492a92846926adf6c81d3ccbfe167bbe710eea4a2a0ba1d5910b10ec0d0993537907e5786505c6cb68034a7cb10295652a0062e24a
| 5,1 => 0xfe8089f3fac70020f9e00018f943b6cbf84d46a0f54950a9f3b29b1bef62e1dfe97f57e1e6102d05e5e0a3e4e14ab429e0da4842dee44ea8de49bda9db26d8b5da8c3291d6d8b84cd3625acbcfda95eacd495ef4ca77f2a3c200d048c080f74c
| 6,0 => 0xe97f57e1d3625acbabd97067a95d21b09f23ad57898e22266cff4a074fcbf5c74a0aa08e46960de038b8419733fa0b4907e578650062e24a
| _,_ => 0
def CV : Nat → Nat → Nat
| 4,0 => 0x2000000000000000000000c01020000000000003000000000000000000000000000000000000000000000000000000000000c410200000000000010000000000002000000008410000000000c8100000000000000300000000000030000000000003000000000000200000000000010000000000001000000000000100000000c810000000000c410200000000c0102000000000000300000000000020000000000002000000000000200000000000000000000000001000000000000100000000000010000000000003
| 4,1 => 0x3000000000000300000000000000000000084100
| 5,0 => 0x3000000000000100000000000000000000000001000000000000300000000000010000000000001000000000000100000000000000000000000000000000000000200000000000030000000000002000000000000200000000000010000000000002000000000000100000000000000000000000002000000000000000000000000020000000000003000000000000000000000000010000000000000000000000000100000000000000000000000002000000000000200000000000000000000000000
| 5,1 => 0x2000000000000100000000000020000000000003000000000000100000000000010000000000001000000000000200000000000020000000000000000000000000100000000000000000000000003000000000000000000000000000000000000002000000000000000000000000000000000000001000000000000200000000000000000000000000000000000000100000000000010000000000001000000000000100000000c1101000000000000000000000000030000000000001
| 5,2 => 0x2000000000000200000000000030000000000003000000000000300000000000000000000000001000000000000300000000000020000000000000000000000000100000000c410200000000c110100000000000000000000000002000000000000200000000000010000000000002000000000000100000000000000000000084100000000000000200000000000030000000000000
| 6,0 => 0x20000000000001000000000000200000000000020000000000000000000000000000000000000010000000000001000000000000100000000000000000000000002000000000000000000000000000000000000001
| _,_ => 0
def chAt (s i : Nat) := fld (CH s (i/64)) 32 (i%64)
def cidxH (s h : Nat) := bsr (chAt s) h 9 0 (CN s)
def chkCut (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_D13 roots_D13 5 s ws hint
  | 1 => checkCutEntry dom_D7 roots_D7 5 s ws hint
  | 2 => checkCutEntry dom_D1 roots_D1 5 s ws hint
  | 3 => checkCutEntry dom_D8 roots_D8 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && chkCut s ws (fld (CV s (i/32)) 52 (i%32))
def symsG : List (List (Nat × Nat)) := []
def ori (zs : List Nat) := pickMin 1 zs symsG zs (hk 1 zs)
def Z (s : Nat) := bar dom_D20 (goal_D20 &&& dom_D20) pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 1 pool6G cutHitH s
theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem z4 : ∀ i, 0 ≤ i → i < 21 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 21 0 = true)
theorem z5_0 : ∀ i, 0 ≤ i → i < 36 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 36 0 = true)
theorem z5_36 : ∀ i, 36 ≤ i → i < 71 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 35 36 = true)
theorem z5 : ∀ i, 0 ≤ i → i < 71 → Z 5 i = true := (range_split z5_0 z5_36)
theorem z6 : ∀ i, 0 ≤ i → i < 17 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 17 0 = true)
theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChk : span (fun s => scr dom_D20 (goal_D20 &&& dom_D20) s pool6G xsM || cutHitH s (hk 1 (ori xsM)) (ori xsM) || found SS NN (fun s zs => idxH s (hk 1 zs)) s (ori xsM)) 4 4 = true := by decide +kernel
theorem propFail : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noCircuit : Lower dom_D20 roots_D20 goal_D20 8 := by
  refine dag_noCircuit dom_D20 goal_D20 roots_D20 8 7 4 pairsG r1sG r2sG mpG SD SS NN htAt idxH symsG 1 pool6G cutHitH (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by omega) (by omega) rfl rfl (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) ?_ ?_ rootChk propFail
  · intro s j; exact genWiresD_eq 7 65 wireAt p1At p2At r1sG r2sG wdok _ _
  · intro u ys h; unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold chkCut at hc
    split at hc
    · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_D13 _ hc
    · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_D7 _ hc
    · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_D1 _ hc
    · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_D8 _ hc
    · contradiction
  · intro s hs; interval_cases s
    · exact fun _ h => (Nat.not_lt_zero _ h).elim
    · exact fun _ h => (Nat.not_lt_zero _ h).elim
    · exact fun _ h => (Nat.not_lt_zero _ h).elim
    · exact fun i hi => z3 i (Nat.zero_le i) hi
    · exact fun i hi => z4 i (Nat.zero_le i) hi
    · exact fun i hi => z5 i (Nat.zero_le i) hi
    · exact fun i hi => z6 i (Nat.zero_le i) hi
    · exact fun i hi => z7 i (Nat.zero_le i) hi
end S_D20
theorem low_D20 : Lower dom_D20 roots_D20 goal_D20 8 := S_D20.noCircuit

namespace S_D21
def pairsG : List (Nat × Nat) := [(17,21),(17,25),(19,23),(19,27),(20,21),(22,23),(22,30),(22,54),(24,25),(26,27),(26,30),(26,58),(28,29),(28,30),(49,53),(49,57),(50,54),(50,58),(51,55),(51,59),(52,53),(52,54),(56,57),(56,58),(60,61),(60,62)]
def r1sG := pairsG.map Prod.fst
def r2sG := pairsG.map Prod.snd
def mpG := maskP pairsG.length
def pool6G : List Nat := []
def xsM := roots_D21.map (· &&& dom_D21)
def NN (_ : Nat) := 0
def htAt (_ _ : Nat) := 0
def idxH (_ _ : Nat) := 0
def SS (_ _ : Nat) : List Nat := []
def SD (_ _ : Nat) : List (Nat × Nat × Nat) := []
def CN : Nat → Nat | 4 => 1 | 5 => 1 | _ => 0
def CH : Nat → Nat → Nat
| 4,0 => 0x8119fd28
| 5,0 => 0x8119fd28
| _,_ => 0
def CV : Nat → Nat → Nat
| 4,0 => 0x0
| 5,0 => 0x0
| _,_ => 0
def chAt (s i : Nat) := fld (CH s (i/64)) 32 (i%64)
def cidxH (s h : Nat) := bsr (chAt s) h 6 0 (CN s)
def chkCut (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_D14 roots_D14 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && chkCut s ws (fld (CV s (i/32)) 52 (i%32))
def symsG : List (List (Nat × Nat)) := []
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChk : span (fun s => scr dom_D21 (goal_D21 &&& dom_D21) s pool6G xsM || cutHitH s (hk 0 (ori xsM)) (ori xsM) || found SS NN (fun s zs => idxH s (hk 0 zs)) s (ori xsM)) 2 4 = true := by decide +kernel
theorem propFail : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noCircuit : Lower dom_D21 roots_D21 goal_D21 6 := by
  refine dag_noCircuit dom_D21 goal_D21 roots_D21 6 5 4 pairsG r1sG r2sG mpG SD SS NN htAt idxH symsG 0 pool6G cutHitH (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by omega) (by omega) rfl rfl (by decide +kernel) (fun _ _ => rfl) (by decide +kernel) (by decide +kernel) ?_ (fun _ _ _ hi => False.elim (Nat.not_lt_zero _ hi)) rootChk propFail
  · intro u ys h; unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold chkCut at hc
    split at hc
    · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_D14 _ hc
    · contradiction

end S_D21
theorem low_D21 : Lower dom_D21 roots_D21 goal_D21 6 := S_D21.noCircuit

theorem low_D22 : Lower dom_D22 roots_D22 goal_D22 6 := lower_iso [(0xa0a0a0a0a0a0a0a, 3), (0xcc00cc00cc00cc, 6), (0xffff0000, 16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_D16

theorem low_D23 : Lower dom_D23 roots_D23 goal_D23 5 := lower_iso [(0xa0a0a0a0a0a0a0a, 3), (0xcc00cc00cc00cc, 6), (0xffff0000, 16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_D17

theorem low_D24 : Lower dom_D24 roots_D24 goal_D24 6 := lower_iso [(0xa0a0a0a0a0a0a0a, 3), (0xcc00cc00cc00cc, 6), (0xffff0000, 16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_D18

theorem low_D25 : Lower dom_D25 roots_D25 goal_D25 5 := lower_iso [(0xa0a0a0a0a0a0a0a, 3), (0xcc00cc00cc00cc, 6), (0xffff0000, 16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_D19

theorem low_D26 : Lower dom_D26 roots_D26 goal_D26 8 := lower_iso [(0xa0a0a0a0a0a0a0a, 3), (0xcc00cc00cc00cc, 6), (0xffff0000, 16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_D20

theorem low_D27 : Lower dom_D27 roots_D27 goal_D27 6 := lower_iso [(0xa0a0a0a0a0a0a0a, 3), (0xcc00cc00cc00cc, 6), (0xffff0000, 16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_D21

namespace S_63
def pairsG : List (Nat × Nat) := [(3,11),(5,21),(5,37),(6,14),(6,38),(7,15),(7,23),(7,39),(9,11),(9,25),(10,11),(10,14),(12,14),(13,15),(13,29),(13,45),(17,21),(17,25),(19,23),(19,27),(20,21),(22,23),(22,30),(22,54),(24,25),(26,27),(26,30),(26,58),(28,29),(28,30),(33,37),(34,38),(35,39),(35,43),(36,37),(36,38),(41,43),(41,45),(41,57),(42,43),(42,46),(42,58),(44,45),(44,46),(49,53),(49,57),(50,54),(50,58),(51,55),(51,59),(52,53),(52,54),(56,57),(56,58),(60,61),(60,62)]
def r1sG := pairsG.map Prod.fst
def r2sG := pairsG.map Prod.snd
def mpG := maskP pairsG.length
def pool6G : List Nat := [45192083669259,9926072600587,7847761033739,7753423393294,48568296550926,30812970693646,53906537971733,5708599854357,66190044172309,18868650705177,30997114853401,31044879462425,54134607196185,56131080752421,5648888894501,56105359117350,55126610021414,24447642239286,56333496623670,14405927044107,14466456489995,46253512531979,18735520165131,56256323912206,24301747898382,46369209060878,30967587541006]
def xsM := roots_63.map (· &&& dom_63)
def NN : Nat → Nat | 3 => 1 | 4 => 5 | 5 => 40 | 6 => 339 | 7 => 974 | 8 => 299 | 9 => 19 | 10 => 1 | _ => 0
def HT : Nat → Nat → Nat
| 3,0 => 0x84eba0a9
| 4,0 => 0x37200c2b33a78046244acd6919e2bdd40716a0ad
| 5,0 => 0xfb2d4966b69d635cb15a349cae264ee3ad324ef6ace21da2a59fe252a13399309a6df30281f4ea8d7fd31d2f7a1e9f8a763365227335c3ac6c02f10260a4ca5e5bb568b25a8266a75a03f29e5810a1b9542c9ead4da19a954bf9f99c44fbda6643be91063e2e0f3e3dba25fa2e8283fb2e6c1db42d98b60523354b521c751d6c1ba909e11ba676b213df72d61205c228115ef5730f3920100d421e9d013b4d36
| 6,0 => 0x16e72ea2164c52df1625fd4e1535d74314e6e563142e200b1401c27b13f8c0351387cfb21368d13612a9296912a721211296308011f70a7c11d6ed5711d23665119918d70fcaa51a0ed5e2e20db66ce90da3d5950d79fb8a0d70b1950ce89cde0cdf04bb0cdb75000b078fc50ae9cf1b0ae703050a4519be0a23b9570a017b39096d7bfd0958a144094d7cb40927741108e22f5208aaf9ec08462110078b6d590773771b0737ba8c06328e0d061e649e06166f81060e27c305df047a058c91d6053de8400512986f046fd53b043c51fc037ea41d0352cebc03461bc8032bdc4502ceb80902b5cf1b026fcdb7024f027e0221f89302101e0302058ad600f3de65
| 6,1 => 0x391af31e37cf93453759108737334c7535c9581835435c67353e0f0e34f988c434c3a2e7340915bf33d34cea33c1a29033b6b59d332ba7343227243431490637311fd52c3029b08d2ea4bca62e4ed7432e381cfd2e0526112e0473c12dae82012d79e5362ca7c9a42c6e18392c5ab6dc2bbc92892bb6e5e72bb332062a92a5f82a8a4cfb2a8259252a7445ed2a55bf4629a99d3128bde73c27b4402e26f4b93126cd41af25412e4d23ce357c23bb8e5822e1df8420a97eca207e2c3220719b21204f97e01fc9026c1faffba11f488ff91f27bcf31ddb111b1c3e99bc1b3ede331adba376191f08fa18ee74a217ae2c301786b881173f99a9172b22e11711c2d8
| 6,2 => 0x60b2b3576042c8735ff2cc175f4cfc365e4112fc5df506ae5de3981b5d8823055d58829a5bbcdc235bb2e1d559dd419a597dea4759666c915956bd005777ad35566f5d78562c7cde55fc901c54a1b8b5543ed18e543d7f9153845492528379df51be716b511bd34e506a97084fd8c8e34da19a954ce2ff224cb6b04f4ca7c2144ca025af4c7eca0e4c68849b4bf578394bb32c904b5dcccb4a778bfa4a73983e4a139f4c4966ce2548027de047baa697477292c5470607fa46547cf445156727437bd5cf434ee6de4273692741c51f33409c588a4078955a3fcc48793cb32b413c9fc5c03bb284013b777aa03b4ce3ac3adcbf273a169e89398ad3d5395038ef
| 6,3 => 0x8ecf65f68e9880768d9af1da8d23c42f8c5975948c4537ac8befbceb8bddd94d89b7684c89357c5c87c2f69785474f5a84c424db849a62e68495d6d7831ac29d81ee49f581d68c9b8195381780ee696780bef9de80924b0f808191d4802a2fc97f045b377efb80b77b62da8b7a761a817a6f94b67a39a922783ff8b476e7928e76ae1738762953817584bbc17557251d74ee03d274764f1f732662b272d105ff722e23557202713a7164a2bf71377550711df9c470ce962a6e5f256c6bd505b86bbcdad36b92c90d6aabe19c694ec84768ed1cba683a462c6771e23f650a1fd56402008163aef7e063abbed363a06ce4638e13a8625014f360e8e1ae60c48290
| 6,4 => 0xccc56c13cc471f73cb171bb8ca466bfec8fbded1c8d9a357c6f6a320c68bcce0c5428de1c46fb67dc355e6c4c2b03ccfc0ab65bfc09fabf2c01ad735c00c8ffebf671d90bcb12609bc2f0154bb4a41ceba40da0eba3aab61b547669cb4108161b3cede23b35dee12b1effd8bb1c41eb7b158b43fb1450a07b010b444ae27083da98e5996a960cddba9455957a8dc10cfa88ac645a685b0e1a66ff850a5dd2a3ca3d34cd3a18a82d8a10c1f34a0ddf51c9fd1149b9f3958d09f05d3ce9e4d80a99de1f2619dd25c759d0104639abb196e9a1d878f969b006c95b93dc2950a7c6194d1f40c94cc478094a5561e94a245a4930022fd90eef692900fd5ed8ee1f2c0
| 6,5 => 0xf5792f58f2ea4a90ed8b7768eadb21cde5e96705e3f8e37de0916f41dfd8ca7bdeb2516edb016db3da7d0387da6c0da6d8c27599d44e00f0d39a34d2d28e75fed18fe22ace38bce5cd3760bd
| 7,0 => 0x8671fda0859cb0d0832672107edad6707e30d5d07b53ecc07b19fce07b13c0807ad100f077a8fdc0738a46c072e5acd0703144a06ec570306cff6cb06cea9da06a1f4270693d21a066044600631043205f794cb05b5fb5905a209d90582ac790574557a056570a6055e29c005504d7d05422b61053b8acb04ff196c04fbbc6404c600c104898f62042bfa6903cabca60392bae8038b5c8c036b036b030b296803021e6a02e0af8602d396c802c5ad0b02775257026be89702344e5f022d3204021d2a560211a9f201dae866018a74360166cba7016034e1014b99320135290001312d020123e8ab00e2b79e00c716db00bd428100bb04f40096852e007a532d
| 7,1 => 0x101f53c5101a93c21010b4270f957b6a0f7007870f2b121c0ef471ff0ed7a6e90e9703750e7591090e4329e50e2875130e1ca5d60e19d8e20e03e3440db66ce90da44ed80d9514190d8f10000d8bf3070d0a48800cffe0260cf6cbd40cf130d30ceac4830cbf44930cbce56b0cb6ce090c621d550c06becc0be06c810bbe2fd40b8380dd0b6840680b5ed7240b4fd1f40b2374640aef69ba0a9bb63a0a892aac0a818b1d0a68de260a54c7a20a4f35910a4519be0a339ab00a2c6cc70a1aaaef0a1856430a0c71f409bdff2409749a52095b5ac9094471b609342389092a96c009279b86091ea0b10918bc6508d2d27008a9a864089b93e208994fd9086e8a75
| 7,2 => 0x19bfc33f19b3bb5919644be919543457192bc39419195e0a190b55b618cd787c1849a83c183fd13018084ef117ece42017e7889b17a20f5517875428177149c91762118a17569bdc1704d7be16b224bf16b0df631684542016746e041632ce1c162c2faa1604af8215e59f7715b6785a15b45b3515984caf15346e2d149c1dd514988221144766e3141fddd313dbdb9013ba6dbb137f491d133c2d5f132db48b132d83a8130a81eb12ffbc0012d2e8a412b4f3a71247051b123c3c4f1226e733121aff91120a12d61208e4d711dada3e11cb6060119a17a2119442331179cb5e115b56cf114d2697114c8390110e6b8e10b5a90e109787a2107b2574102754f7
| 7,3 => 0x22527a1022485297224537b7223971fd222c930421fd014121abfee42151cfc1213a9f3c20fa6b2320f68e8720eb5e8c20e2966f20d76ece20d65f5520ba1d2820af23782090d91520805d6c204e6a1920447e162021effa200aa17a1fe943ec1fe57e9b1fb12bd91f3e20db1f3b2c051f2de5111ed438371ed137d01e8ae79a1e7bc7fd1e6a1e4a1e3c284a1df236cb1dbf52681da402f61d89deb61d7a6bec1d732b981d282ab21d1d8ae51cec55a11ce77fd01cd8baf51c7b80c91c62e0361c4beb321c324ce01c2541611c04eb731bcadaf21b9279ff1b58b1a71ab20be51aa580611a96fa1d1a8ff8211a622cd91a1447e51a13b5db19ed5dc919d9568f
| 7,4 => 0x2c7698732c5a9c0d2c4d083a2c1f5c5f2c133dc02bb5d7b82ba0be5d2b2bbf192b2754372b103e7b2afffcd22ae0226e2ab6bfe52aa5adee2a94876d2a83f33e2a7514822a1cd3d729ea346629d188b529b7c125298ddbe12962c115291efe6b28d727a828a4f30e286ca76f282f690427fc118c27adb004278bc4712747f41a2740534c2731a6af2714410626d084e2266b86ad26678aaf2611686225f8200b25e8457125c68e1c259b2942256bc8132537269b251536ed24fc813e24e71d6f24d033ea24cec80f24bf8b6624ac1d3f249e7e4f2408b2792407fa6823f56a9f23b1bc6f23b1b99323897d61237382c923081d3f2307278a22d4e3ef22ac2e57
| 7,5 => 0x3691fb3936838444367a229c3673d9573620c249360897f635ed54bd35e4b89835ab00c235a017933563b1b8355e1248355bdbe73555b1723550f16f352ef6ac34fe72ac34d5119034c497f634bc7290340e0496340742e533a8ff6d3324089d32daac8532cb71c632c88f8f32afd6cc32992c8932482566324690343212eb413206c47e31e5d8a931b45a813194fa26313cfb0431385072307a3b72306ff5df2fdbe9c92fbe8c102f9c17032f8e07a42f824a252f43d6d62f2c27d82f2bf7d82e40f9f42e3585962e197b6d2deaf3602dd246692dc491ec2db26b0b2d8fb4eb2d7a80dd2d7a0b112d55a4dd2d280dd82d2541752cfb91432ce3a19a2c7f3a8d
| 7,6 => 0x41e44aa641cea01441abe8ec415b9f0e41566cae4150d92340bda32740833a3740558492401c7d833ff847f23fd4fbe53fac38523f80d0ec3f5ebe853eea19063ecbfbb93e9b421d3e8c2d163e6d798b3e642b423e4fbbb73e08067b3da8f6be3d426ea13d27b92c3cf333a93cbdb1d53c83484b3c78284a3c3e85a83c374c0e3c36834f3c01df533be6313c3bcd84453bb47cda3b8513283b2daab73ad4b4843ab2b81b3a86e3053a7d5c133a4f31a93a4d35933a48e86539c16b27397d76e93953e6793924bf5c3907313438b4a9ac38a8821c387d89ea38728b0c381b0f0738109e1b381024d837f450f437bea95836d0754f36ce6c9836ca9fe036a595a2
| 7,7 => 0x4faf1d514f602bbc4ed247bd4e9767dd4e85fc104e695ec54daf22c94d7b54194d4e2ec74d3e80b34d3e33634d2d0bd34c8701134c6b96424c38119b4c2f85d84b6f0e244b49ddfe4b467efd4b37817a4af31b084abb25e94a1921d049ee0e9949af15f449717da9494da159492f975548e667b148b349fc48aac362487587e848059b09480372ef476a7b2d4758a4e44742795946fa6bb946f626ac46d0cf3a46920a05468d6bf54665bffe460df00645bf5c7d4572dd114522af02451cfac544a48287447bb4ad4436bc9a4407957d438b583d432d817842ecdd5a42e248e24263d240425baa92422fd57e422d8de7421385d24212231641f46bc341ebd730
| 7,8 => 0x5cb8ca735ca5a3905c814f5e5bb764b75b930d9f5b4cae665b417e095b0850fe5a8757d35a7bddfc5a37d4db5a37527e5a29160259d3b0a359c2d8c359a72f3358b944f258b67901583b518957e6d020579b46a25791af525751022b574bda02574733e15726971d56ea79b756ae085855c84f05558132435570570f5559e8c25548d7795543532c54c4655154890df7547eef6954613e73542d33c953f0421c53ef485053e79f09537e2a4b53508e415336cd755333e14652fbc93352c1e69c52888905525f46e85238c1aa51eb97c651debd6c51c6655751b2487d51ac54845109efc250fea0f350f90e9b50ec356550a16ae5508c6fbd505bc3d35033f7fd
| 7,9 => 0x679ddf776794620467926a7067696ff8672eaa966708c5fd66723f3d6637ddcf6628da9e662549df661f2d6e65ef730a65de067765c29ba665be619c65967cd7657ca035654dfb8c653dfc5f64e3185c64bfef4b64a5aee464a17f4a647a9b70647928c56478c649644925e96436d2f464254fe363ddd2df63acf90a6351f95f63415b7c62da4ace629627fc6271d55b624ce7d9623a5810620ae02361b96ddd617303d7615abc98614a4cd96118862160640864602f50426013f2e35fbd40b25f888e1a5f83bc975f69f9b95f5e369e5f1421835eee82265ebead9d5e765c735e4ee5e75e4a9a2c5e41e3005e398f705df825205d5b69985d10e3e05ce1fc31
| 7,10 => 0x764df12475ff5ffb75ce9d0075a7513c75a4065e75a1a0d8756794ff7558221f749a9a5a749a2eb0745a5ddc7432495f741dec7d73a021ec733c35c2731bcc977315088b72d528e672c88a7772a565cc726cea8072588fac723578ed71fdcb3171bb45da719b83dc7197cc6a713e0db871392284706f70be7032336f702831966fc6dd586fa2baf56f9a5be86f7e06316f4c7cad6f246c466f0ce8f26eec589f6ee32d3e6e3a0cb76dfd55756de0872c6d9c4cb56d9385bf6d53cdad6d10a7446cfdd5a66cc4cb086ca66daa6c7607076bccefe76bbde5976b8428c76b597d6f6a21a76b6a02173769b2125a6975232a68b84a4968a04ecc688654a8687ec536
| 7,11 => 0x881e9feb874a4a8b871de651867c76ad865a7ea785ba325f85acf64a857547778516e70384f0dc4684a05766845f3479843e6bff84030a7883db51c783acba20839f443a831b852c82cc7da082bd285b8252e0178238bc2c82325bf5822d899a81a9573d80fcae7e80b0640b7fe6b00b7fd420427edd8ce07e40b3a97e1f0be37de8863b7d68736a7cc99e4f7c354a937bf0176f7bd1332c7bb5c85b7b7cdef57b016a777a761a817a6bf2fe7a45091379bcdcf8793ff84c7939011a7903b7207901769f78f3de0478c745c178c35d4d78b4a2bb786a3ef37827dbe2780ff4ac77e0abc7778d78ab777012d77764a6da772bc0cc771765a376e2b231766c3634
| 7,12 => 0xa09e6b07a0869610a04d6bfba0309d2ba0241121a022dbb99f7b66c09f22b4f99e083f569df3d8189d6c44c59d4cb4919d3d77409d09c42e9c6d1f639bd0f2029a510bfe9a276c269a06ab2b99d0f80799b5d47d999fe6d59911e8cc990668209884e90397ec1ca497c3c61f96d771cb96988b72968bf8d6965b0ab99612c42294d0b99593914bf9931f673692ef9a3492e2f5d7927ffa48927d585c91b351f791a750a790fabe6490ee3da090734b7d8f5ef89d8e8ad33b8dc67b568da6e6c38d34760b8d19c9f38c9329788c2c2e4a8c17c3908bf49baa8bba96a18b75f6e48b6d9f8d8abb9db68a9c0d828a3ac1138a37edff8a10b90289d8cd5a88989281
| 7,13 => 0xbf21144ebeb86babbd6b64e1bc88edefbc70649fbc37e1c0bbe32fdbbb1385efbb04fd4ab99071eeb83b3f0bb78fb920b6e9afa4b688cf79b624798eb5e437b9b56aafe0b53c63e5b4a71e52b40f16b5b350b33db3380cb0b32a5725b2c7fdf6b2a49ba7b1c41eb7b0a3fd3ab0143ba9af1bd086af0065b5aecab00aae08d6f4ad1e5243ad05e9a2acecc1efac8b84b0ac037d32abf65ca3aaf0242daacc5148aabaf167aab79bd8aa66bc85a9188ff3a8e5d0a0a8bd1021a8a2bf79a7c1c586a71862e4a70110c3a6dc7a05a61fc640a5e6587ca597fdbaa471c52fa40e73d8a3448edda320f1fea3117ab2a289ec4fa1db7804a11a667ba1072ce5a0b00b7f
| 7,14 => 0xe98d6391e96e80f2e92360c5e8cfde1ce85b1d20e667c136e569a84ae4537ba8e3c73a5ee2e499dee09193deddbbbbccdd7ef5dfdd10eaeadcc3d6aedc07ad7bdb4de033db0c62e0daf35493da7d0387d85ff3a3d7ea0361d74b924fd736edc3d6affeb9d5e2d578d5dadd46d56243abd53265b9d43c14e6d436c362d2a5098cd28fb10ad206a8aad09aa3cdcfc722c5cfb99a2dcf72de71cde68fa8cda4cb87cd720980cd3b8b2ccd32d559ccea842fcb8e9463ca09622ec9fe6350c81b56efc7f04971c7cb7736c7a9c683c7531a6ec685bb69c5f65c10c5b279ebc494732ec24fff38c1cbe4e9c1074fafc0b7d01cc082feedc018976fbf76cba4bf548306
| 7,15 => 0xfe619b95f7f3418ef7d3fc1ff7cd22baf66ef0a0f5fae3a6f538d14ef14a7e25f133e435ed146b06ecf10879eb180d85eada567aea344cfe
| 8,0 => 0x240553832389f6a4231e20e722d789a122cae42f2021effa1eaa1d8f1e6205351df236cb1d19d1f41c08cf581c0190dd1bc125ed1ad36b7c1a9e9e381a29cf281955cf691943f92016bd1d7b162210d6160019d215f2e9b914de4a0f1449dc9b1346f34a133c2d5f130f60aa1207d1bf11c05021116016d2110afd6410d56d4210778152103b0ff30ee511e50ea906110dd185780cd60d1e0c9e0c570b9b48830a818b1d0a68de260a5ddf480967067a08bbc98b08b5f41c086ed880086e3579074105ae073c45ab069eeccd05f958d2053b8acb051016e704c600c104b6c6020333774f03021e6a01a33d06016d9e610166cba701174c1400b87262002036cd
| 8,1 => 0x4b8149c94b4ee5b24ae73b4c4aaeb1894a77d23b4a55932f4a1e008f48e8174048ce066d482ba1ab47e6bb2f4531225344f5fc3544ad0dbb436028a942749e3441d8ef99410fc0823fe8a9b13efbfb803e8c2d163daf1dde3d25fb183b9d66963aefadf33a8ba30839f4d4f13992ca8138109e1b370a5b9a36ce6c9835984d463578405a34496b1533e0e99533a956f5336013b83322435f3307e325324f5ca031a894ee31583b83309131682f57c43f2f3250042e7da6f22d3802a22cb9ff2f2bf6c3792b839b572b1c93cd2b1109472b01a7932a26a5c529d188b5284b0c5028250d042720f3cc26afb98d265d0a2d264dd9c12604fb91250ca549249c32c6
| 8,2 => 0x72e1d72b7271ea4c7197cc6a7166bafc70db1ef56fdf2c546e9645016cdaf1296c1b40146bbc4c436b8b3b116b7c0fc56b3f9e666a3d7e8069ea3c6069cb0dc868c2c60768512e5e67ce467b67cd9406679122a7675ac90866bc0dd166ba78c5666e2e9664b537a86486e97e6311fb1062ae7f7261af219e6136ef2361197c9460e48e206096f6235fd3b6655f7ac0325f6de2c35e22b4685e037eee5dee1fb85d93f1265c26154f5c0b1aa25867cae95850d10b57e6d020568baba255980e5c556c4c155519d7095500d6b054330f0c54241068529bb847523a9e1b51fe2cbc51aca28f516de78650c8e11c5067636d500a601f4e4849064e0c2ba04cbec953
| 8,3 => 0xadf301b7adbfaf3ead11a648ad05e9a2acd9cc30acaf8645a92241ffa8e5d0a0a7d4d934a798f9c3a7400390a735ed92a6ed1827a622179ea514b3a0a07bfe809fc471629f1e29959ed5d86b9d79e89f9d20f26c9a06ab2b9990bb8998c991c497c01cf09649e08295f78a54948df6ae946e667a931f673692f2a3eb92ae1a5c91285d14907ccecd8faa4ba28ee578088d5113b38b6eed9e89a1ac3188d503e0883c91158756041c858003b484e82d3f8432fb9082d41a2c8297a8cd828f5176827c3dfc806d28287e3f983a7db9ea837c92b47f7c1e97c07aa8645d79ff44287903b7207839c262781e6067772bc0cc76d2ca9976b75fc8750b1f27745a5ddc
| 8,4 => 0xfac160a6f5fae3a6f363dbb2f3477720f19b4916ed11bd31ed07dd7beccc1bd6eb180d85e98d6391e7b8711ee5f8bf78e3ede827dd10eaeadbcb958cd736edc3d55657a7d06b8fc6cebbeb1bce230107cc36ac9acb1b19aecab9bb3eca1572a8c9b876f6c7e637e2c7a9c683c143c10ebfa19f6bbeed291fbc1fa13abaf8495cb8531572b7bb5335b6987d8db660eaedb6291c1cb41d557ab2844c61b27ce81ab1a1579fb15f4649b0e8c5f0
| 9,0 => 0xf88f504ad38e9142c7e637e2b3415323a92241ffa514b3a095f78a54932f154a91285d1482d41a2c6b7c0fc5370a5b9a3322435f31ad54f12f32500426ec2aec1077815204f3376101a33d06
| 10,0 => 0xd38e9142
| _,_ => 0
def dictB : Nat → Nat → Nat
| 0,0 => 0x3333333333333333fffff0f0aaaa000000ff00ff00ff00ff55555555555555550000ffffffff000055555555aaaaaaaaffffffffaaaa0000ffffaaaaffffaaaaeeeecccceeeecccc5555aaaa5555aaaaaaaa5555aaaa55550f0f0f0f0f0f0f0fa5a5a5a5a5a5a5a5ff00ff00ff00ff00f0f0f0f0f0f0f0f0eeeee0e0aaaa0000eeaacc00eeaacc00c0c0c0c0c0c0c0c0eaeaeaeaeaeaeaeacc00cc00cc00cc00aaaa0000aaaa0000cccccccc00000000aaaaaaaaaaaaaaaaffffffff00000000fff0f0f0fff0f0f0fa00fa00fa00fa00ccccccccccccccccaaaaaaaaaaaa0000ffff0000ffff0000fcf0fcf0cc00cc00faf0faf0faf0faf0eeeeeeeeaaaaaaaa
| 0,1 => 0xffffffff5555555555555555000000005f5f5f5f5f5f5f5fa0a0a0a0a0a0a0a0050505050505050500000000ffffffffeeeeaaaaaaaa0000eeee0000aaaa0000fffff0f0000000000f0ff0f00f0ff0f0fafaf0f0aaaa0000fffaf0f0aaaa0000ffff0000aaaa0000fff0f0f0aaa00000ccccc0c08888000000000f0f5555ffffff00f000ff00f000eeaa0000eeaa0000e0a0e0a0e0a0e0a0faf0aa00faf0aa00eeaaeeaaeeaaeeaaf0f0f0f000000000eecceeccaa00aa00aa00aa00aa00aa00ff000000ff000000fafafafafafa0000fafafafafafafafaf0f0f0f0f0f00000ffffffffffff0000c8c8c8c8c8c8c8c80000ffff0000ffffaaaaaaaa55555555
| 0,2 => 0xa0a0a0affffffff00000000fffff0f0afafafafafafafaf0a0a0a0a0a0a0a0a0000afaf0000afafffff0000ffffffff00000000ffff0000f0f0f0f0ffffffff00000000f0f0f0f0ffffffff00000f0f0f0fffff0f0fffff00000f0f00000f0ffffff0f0fffff0f0f0f00000f0f00000fffffffff0f0f0f0ffffffffaaaaaaaaaaaaaaaa00000000fffff0f0ffff0000bbbb3333bbbb3333ffff5555ffff55555555000055550000ffff0f0fffff0f0f0f0f00000f0f0000ffffffff0a0a0a0aafaf0000afaf0000f5f5f5f5f5f5f5f55050505050505050ffff5050ffff5050f5f5f5f500000000ffff000000000000ffffffff0f0f0f0f0f0f0f0f00000000
| 0,3 => 0xff00ff00fa00fa00fffffffff0000000f0fff0ff00ff00fffcfcf0f00000000000000f0f0000ffffffff0000fafa0000ccccc8c8ccccc8c8ccccccccc8c8c8c8f555f555f000f000aeaeaeae0c0c0c0c0f000f000f000f000000ffffffffffffffaa0000aaaa0000fff0f0f000000000fff0f0f0f0f0f0f0ffffffffcc00cc000000ffff5555ffff55555555ffffffffffffaaaaaaaaaaaaffaaaaaaffaaaaaafff0fff0f0f0f0f05555ffff000000000f000f00ff00ff005555ffff5555ffff000000000f0f0f0fffff8888ffff0000ffff8800ffff8800afafaaaaafafaaaaf5f0f5f000000000aeaeaeaeaeaeaeaeffffffff50005000f0f0ffff0000ffff
| 0,4 => 0xfafa0000fafa0000eca0eca0eca0eca05a5a5a5a5a5a5a5a00000fff0fff0fff033303330fff0fff0707070777777777fffffaaaf000f000fff0faf0fff0faf0ff00aa00ff00aa00888888888f8f8f8fff888888ff88888807077777070777770777077707770777ffff8888aaaa8888f000f000f000f000f8888888f88888888888888888888888f8f0f8f088008800f8f0f8f000000000070f070f070f070ff8f8f8f8f8f8f8f8f0f0f0f080808080faaafaaafaaafaaaaaaaa0a0aaaaa0a00fff0fff0fff0fff7777777770707070f8f0f8f0f8f0f8f088888888f8f8f8f8eaaaeaaaeaaaeaaa000000005555fffffcfcfcfcf0f0f0f0fffffafa00000000
| 0,5 => 0x1133113355ff55ffffffcc00ffffcc00a8a0a8a0a8a0a8a0030f030f030f030f050f0f0f050f0f0f050f55ff050f55ffffffaa00aa00aa00faf0faf0aa00aa00050f050f55ff55ffffc0eac0ffc0eac0eac0eac0eac0eac0153f153f153f153fffffc0c0ffffc0c0eaea0000eaea0000ffffffffaa00aa0000005f5f5f5f5f5f131313135f5f5f5fffa0a0a0a0a0a0a0ffa0a0a0ffa0a0a0eca0a0a0eca0a0a0135f135f135f135f050f050f050f050fff00fa00fa00fa00050505050505ffffff00fa00ff00fa00fafafafa000000003333333337373737fe00fe00fa00fa00ffffc8c8c8c8c8c8ff00c800ff00c800feccfeccfa00fa00fcf0fcf0fcf0fcf0
| 0,6 => 0xe0e0e0e0a0a0a0a01111111155555555fffffffff0f000000055555500fffffffcf0cc00fcf0cc001155115533ff33ff050555550f0fffffcccccccc88888888050505050f0f0f0feeaae0a0eeaae0a000000f0f55555f5ff0f00f0ff0f00f0ff0f0a0a0a0a0a0a00000555555555555a8a8a8a8a0a0a0a0005555550055555505050f0f5555ffff000f0f0f00ffffffeeeeccccaaaa0000115533ff115533ff333333337777ffff33ff33ff33ff33fffff0fff0ff00ff00ffffaaaa00000000f0f0f0f0a0a0a0a0333333333f3f3f3fccc0c8c0ccc0c8c0eeaaeeaae0a0e0a0eeeeeeeeeaeaeaeaaaaaaaaaa0a0a0a0000055550f0f5f5f00003f3f3f3f3f3f
| 0,7 => 0x404040404040404008080808080808088c8c8c8c8c8c8c8c5500550055005500f0f0fffff0f0ffffaaaaffffaaaaffff0000ffff00000000ffffffff0000ffff00000000cccccccc00000000ff00ff000000aaaa0000aaaacccc0000cccc00004444444444444444ff00ff00000000000c0c0c0c0c0c0c0cfffff0f0f0f0f0f0fafaaaaafafaaaaafafaf0f0fafaf0f0ffff00000000ffffaaa0a0a0aaa0a0a00033333300ffffffffffffffff000000aaa0a0a0a0a0a0a01111555555555555000033ff33ff33ffffccccccff00000000ffffff00ffffffffffffffc000c000fcf0fcf0fcf00000fcf0fcf00000000033ff33ff33ff0000ccc0c0c0ccc0c0c0
| 0,8 => 0x3333ffff3333ffffcc00cc0000000000cc000000cc000000ff00ff00aa00aa00f0f00000000000000f0f0f0fffffffffcccc8888cccc888855555555505050500000555500005555c0c0c0c000000000ffffffffc0c0c0c0c0c00000c0c000003f3f3f3f3f3f3f3f88888888000000008888000088880000fffffffff000f000c000c000c000c000ffff555500000000cccccccc0c0c0c0cf0f05050f0f050505555000000000000ff00ff0055005500f0f0f0f05050505044440000444400000f0000000f0000005500550000000000ffffffff550055000c0c0c0c00000000440044004400440050500000505000005050505000000000ffff0a0affff0a0a
| 0,9 => 0xaaaaaaaaf0f0fcfcf0f0fcfcf0f0fafaf0f0fafaf0f0a0a0f0f0a0a00000000055555555ffffccccffff000033333333ffffffffffff0000f0f00000ff00ff00f000f000fffffafafffffafaffff8888ffff88887777777777777777aaaaaaaaffffffff0000cccc0000ccccffaaffaaaaaaaaaa0f0f0a0a0f0f0a0afafafafaf0f0f0f0f555f555f555f555ccccc0c0ccccc0c0fafafafaaaaaaaaaffffffffa0a0a0a0fffffffffafafafafffff000fffff000f5f5f5f5f0f0f0f0f5f0f5f0f5f0f5f00000f0f00000f0f0cccccccccccc0000ffffffffcccc0000fcfcf0f0fcfcf0f000ff00ffffffffffff00000000000000eeeeaaaaeeeeaaaa
| 0,10 => 0xff88ff8888888888fcccfcccf000f000f8f8f8f888888888faaaf000faaaf000f000a000f000a000ffffaaaaffff0000f8f88888f8f88888faaafaaaf000f000f888f888f888f888f0000000f0000000f8f8f8f8f0f0f0f0ff00ff0088008800aaaaa000aaaaa000ffffffff888888880000000077777777ffffffff88880000faaafaaaaaaaaaaaff008800ff008800ffffc000ffffc000fffffffff8f8f8f8f800f800f800f8000707070707070707faaa0000faaa0000c888c888c888c88805550555055505550ccc0ccc0ccc0cccaa00aa00ffffffff8800880088008800aaaaaaaafafafafaaaaa0000ffffffffccccccccc0c0c0c0aa00aa00ff00ff00
| 0,11 => 0xfa00f000fa00f000fa00fa00aa00aa0005050f0f05050f0fffffaaaafafaaaaa00ff55ff00ff55ffffffccccffffc0c0cc00cc00c000c0000f0f5f5f0f0f5f5fffffaaaaf0f0a0a0f0f0f5f5f0f0f5f5ffc0c0c0ffc0c0c0ffffffffaa000000eaeaeaeaaaaaaaaafaf0faf0f0f0f0f0ff00c000ff00c000faf0faf000000000c8c0c8c0c8c0c8c055ff55ff55ff55ffffffa0a0a0a0a0a0ececececa0a0a0a0cccc000000000000ffffffffa0a00000ff00a000ff00a000fffffafafafafafafffafafafffafafafefafefafefafefaffffc8c8ffffc8c8ffffffffc8c8c8c8c800c800c800c80037373737373737370500050005000500fffff000f000f000
| 0,12 => 0xf0f0f000f0f0ffc00fc00f000f000030303030f0f0f0fcc888888cc88888800cccccc00ccccccffaaaaaaaaaaaaaaee00aa00ee00aa00cc88cc8888888888ffffcc00cc00cc00ff00ff00ff000000cc00cc00cc000000eeaaaaaaeeaaaaaaeeaaeeaaaaaaaaaa33ff33ff00000000f3fff3fff3fff3ffccccccccc0c00000ffaaaaaaff000000fafaaaaaf0f00000c8c8c8c8c0c0c0c0fa00fa00f000f0000c0ccccc0c0cccccfffffafaaaaaaaaafffff0f0fafaf0f0ffffccccffff8888ffaafaaaffaafaaa3333333377777777cc00c000cc00c000fffff0f0aaaaa0a0fff0f0f0ff000000fafaf0f0f0f0f0f0ff00f000ff000000fafa0000aaaa0000
| 0,13 => 0xfffffffffffff0f0a0a00000a0a00000a000a000a000a0000000ff000000ff00cccc888888888888ccccc0c0c0c0c0c0fafafafafafaf0f0000000000000ffffff00cc00ff000000ee00ee00aa00aa00
| _,_ => 0
def stateB : Nat → Nat → Nat → Nat
| 3,0,0 => 0x180802004
| 4,0,0 => 0x1208840180950401c0c0502280c040105025410070783812a0803834180b5
| 5,0,0 => 0x400c5811158158061213044000560904400391c01581007090340a0b60f04822051882580034090440a095000202405098854000309044401f50006430120b851400030901434145000482205048c14001208814381b50002022050a87541003090441e0d600020060509875446030904400226
| 5,0,1 => 0x1848480a110258102708834180b60002024050a85144627088001809601808220a048a183c1208814123060f0486a1102825800370901412365040445c2d028a18100706038120b61984804110282580032090440a095040bc220f0282580008018480a1350007822050487540008090142c145
| 5,0,2 => 0xc81c2205060258100300844000c60f0482205060258322f08814180960000c22050d07540611150a4180960401c242502811810070883c0a096
| 6,0,0 => 0x2024600881438c23018484a1100015c1003090440a096cb82006120881412af700020241c0f85042c0801848220504a6dc0050090149e1410b0001003128f03e1d60006024110587c74c0801ab4220506025c0008328480a090a300010180905c1614601844540a0602450e002400c24090f85181003088ac5c05143800100309014c45c6
| 6,0,1 => 0x6400c24116381412e002880c242a0e07d8000836848220b0fb000001208814121b50000c222b028a074c000400d48110282581003090440a095d380006123e01412146041cc24110282478e002704822050507180019298440a090eb0001007091480a1c60184822000293c28e0801844140c049d5c0612710440a095eb800fc0309044121f6
| 6,0,2 => 0x414c24110781412e000184854050e19d80041018480a1c203000101809014161460002024114181442c000c0480a0b0a0e9810b309045640504b80010120881416d260014c6e52028243ac000c80c22090f8758100309018220002b801000308814121d60013822050487474c00018480a1c0a0e98000801848220952b00010530901412366
| 6,0,3 => 0x1012088142ca0004130220525875800080901412143db0209c1208814440970002024470487c28c000400c22050e1a580008270440a1c0eb000106d09014161463f00c2411028251ee000400c2200060a181003092151a0504b800101202824285b600048222a1c01412c003800c24110507181003090440a7604b80010120681478216
| 6,0,4 => 0x20f4120881438c0004048c0110487d8007a09298220504b000461202824287460002006120284c78c000404822d40282581003092140a091d382006120881412dc7041b424116981416e00040484a3c0f88581003091dc220504b8001003548440a096000640605048503ac00040480a5d2e08581003090440a0954382006120881412967
| 6,0,5 => 0xc241102870bcc08090440038028a1c0008091800a090a30000612150243e6760400c24110282508e000002024d4028254000801848f2090a300010270883c0a096001409c11028243ac000404822050e1bd81003038481a0504b80010030913412146000dc22050487442c000401c24520487d810121389422050238214603090440a097
| 6,0,6 => 0x2030120587c28c000400c24051e8ed81007091480a0947b8212a12089480a0970400c24110282426e0801849400e04af5c002313844140c04b00006120e07c283a60006424050485042c370904522050482dc004e0901414090a3020061208814129a7000203012029a028c001b8cc2411028258005a090440a1c2cb0200e120881412047
| 6,0,7 => 0x2006120282426c0801848220504b3dc101213898220504b80010031581450146040cc24060881412e08018082205048a1c006d09044540505b0001052028243a54601848222a0003012e001984822056c13d8000809014c80b0a30006e124f8440a096001386e120282428c0000020061202a75410030904586056138000051273240a095
| 6,0,8 => 0xdc22050482c3ac00018484a3c0f8e98100357048220504b8008412130440a09600020061223014bac5001848022a02825c000809044121f37b000c203090440a1c66e80c24110001412e000184822050e17d80003091600a1c2bb02006120881412cc70400c2411028259ce00040cc22050e0759620309004540504b82006710901412e97
| 6,0,9 => 0x2024110282da0c000c80c241704851800033584854050e30204e1107814180970400c24116201412e000400c8c05228758000809014121437b0009c12088000a0960014c6e1202824aac08019c42405048f1c460309044000c04b80010072901418096000200612088ac44c002204822050e0e98003f018480a3e0a30000612088243e5e6
| 6,0,10 => 0x13024110292c74c001b80c22050e0758100300844140c04b8001033088243e1d60406024110282d0ee5101848540504b19c100309284220504b800a652028243a3a6000001012088142aa002800c244f0f8518100309045ac0504b820061208834180b70000010030901426a0001848c6110287181003090459a0c04b820062c0881418097
| 6,0,11 => 0x426406120881412e0801848220504a71c0612408a80a0968b800103302824281d60400c4e110003012e5001848220527b5dc00512704854050e30001003088a418096001400612029b828c00019fd4c11028258e0be21048220504b800321213844121f60400c24240288812eb901848222a02825c00083984822090fb02006b6090440a097
| 6,0,12 => 0x48222a02824dec1929848220506025c000822048221c0fb02006b80881418097001388411028243ac00003b424110282541003090440a095fb8217c03092801c09700020e6120282428c000190c22050487580019090bc220504b000100309014263b61b84822050702416e000429d3e1102825800030901412142fb00032030901438146
| 6,0,13 => 0x20fa110282442c000414ca4090f87580023210440a1c0eb000104409014381460400c24890881510e0801848220504a19c005609014121410b02006120881412b0700020240504954a8cea01848220002825c0011028703a211d308c8412030440a0970007866120881412c0001848220527b7981003090440a096038200612428a80a097
| 6,0,14 => 0x401c24050702416e000400c240504aed80672090440a09763800322708814180960002006710901438c001984454050487580008018484a9e02b00010034c2440a096019c8241102b8012e000412824090f925800370181412140eb0001033090440a1c60002006115a83012c001984822050e0e98321208800700504b80010033f844121f6
| 6,0,15 => 0x200612128153ac0004048222e02871810030922d140504b82006120881412e77000003c120881412a230409c0c1102825c00110487c3a211d302006120881412c17042f84e111581412e0801849c61102825c1003510440a2204b800e612088a80a0960000c24110487d04c000400c240504a318461208800700504b80010276d8440a096
| 6,1,0 => 0x20061208b1412c1901848220504b2dc000827048121f0a3000464202824281d60002006051e0ec3ac0002824281d108e9800080181c0c0504b00010110e07c3a2160014022052787442c08178440a0c0482dc1003090440a095bb8200627010440a097722f806120881412e00018480a09350518002321044121f0eb00010030903812bc6
| 6,1,1 => 0x6484120881438c080909c220d0282dc0008018484a0509b0dc241102830120b70002066120287028c00000202405048d94109708a440a0905b8200612470440a0970406024060881416e230909c220002825c1003089485605143800067d08814123a60400c24110282528e00019c82411028718001808814161d1d30001003090440ae86
| 6,1,2 => 0x20a612290703ec1901848220504b29c00080184822780e30001011158b80a28600020121f0a07442c0801848220504b85c0008018449a090eb000068115014121d600020242e0282428c000414c24090f9558003709014120b0a3000241102870423a62080c2411028247ce700400c248502825c000809014783b10b020061208ab00a097
| 6,1,3 => 0x400c241102825aae000404822052387181003090440a096d380084121a8440a0960008c6e11028243ac000400c24051e2a9800085f0440a0972b0212433090440a097001386e11028243ac00019c824050485181066090440a090a380c24110037c0a4f70002024d42901412c0801848220504a4dc0051018a8121f0eb0000e72091480a096
| 6,1,4 => 0x2006e60883012c0803848a40570025c0023210480a1c0a302006120881412eb7000480a1c0a08474c0004044560514085800030910c0a1c0a3000100309014783b60400c24110282556e000400c24851581580612088a8520504b82006120881412b470002006125008812c082601c241102825c0008330480a090a3000106c0901416146
| 6,1,5 => 0x90940a3c108e98100309240220504b80010030e07c281d6
| 7,0,0 => 0x20248b088141221700144061215014180970002252030901412147000202411638141221700000061202824283a60002006120282428fe7000200612c08440a09700020300309044381f70000c241102830383a70400c241102988121480400c2489a48440a0980002024270881412f570414c061208814440980002024050485042f9700021e01208814120b700000a203090a8121f6
| 7,0,1 => 0x2024250881412217000484a1102824423a7000200612230141214700002a003090440a0962880c241115014128f8000209c12088a80a1c7000200612028242874700000101809044161f6000203003090141214700020061208be8121f7000203012088141614700060061202824283a7003e0101208814382170400c2411b6014140980002006120881412d27000200612160440a097
| 7,0,2 => 0x3802006110283012288001400612978440a4f70002006120293c38147044a40612448440a09800000820309014124060400c24810881412d18000009c37090440a0960002006120883038f3700020061208a780a0970002006124b844121f700020242708814382170400c24a60881444098000217c12088163a09700020061202824285c70000c240504850b83a70002006120881720097
| 7,0,3 => 0x400c2411488165a098000200775090440a0970000c22057a0243a3a70002006120881438f7700020241100014122170000c2411029b8383a7000200607090940a0970000c24110287074f770000c6612088a80a0970002006120282429177042cc241102838120b80002006120882812ca700021901208814120b70000006121501412676044e8061208a440a0980002006120881748097
| 7,0,4 => 0x1680611028243a3a7000217203090440a09700020060504851e21d70002024110482c3e217000004637090440a09600020da030901412147000200612158141214700020061102825e61d7001406e03090440a097000001003088ac0a28600000e0030904414096000231403090440a0970008c8412128440a09700020240504a3c2821700020061297814121470008c061102828121d7
| 7,0,5 => 0x2024fb0881412f570400c2411ab014128f80000c242502824783a7000001003088141269600000104e08814121d600020061106814121d7000200612088174a09700020061296044121f7000001003090143814600021e003090440a09700020b40308814121d700020980308814121d700000061202870283a6000200612088170a097003c0061208814123a70406006128e0440a098
| 7,0,6 => 0x20242508814382170000c241102a3c383a7000200612500301c09700020061202be81214700020061223014381470400c240608815e8098000200612088243e3b700020061212a7c0a3c70414c241102838120b8000230803090440a097000200612218440a1c700020066b09044121f70002024ef08814122170002006120298812147000203003090143814720820061208814128f8
| 7,0,7 => 0x2024f208814382170002024fb08814382170002006124b814121470400c242708815c009800020061208814139b70400c2411028243875800020061212844f0097000200612448440a1c70000c8412150141214700144061215014128f7000dc0612178440a0970400c24114881413328000200612028242904700020061202870285c70400c252e08a440a0980000010180901416146
| 7,0,8 => 0x400c24110037c0a098043c0da03090440a09800020061102871e61d700020061208814136170000c220506024503a70002006128e0440a1c700020241102870423a700140061208815b04f70400c24fb088141c09800020061102bd0381d70010410030901438147000226c0308814121d70002007960881418097000200627030440a09700140103309044121f7041b4061208b4c0a098
| 7,0,9 => 0x4141003090440a1c70400c241102826883a80002024050482c28217000200612128440a04700020061102824801d700020061202b601214700020061208814383e700020079a090440a09700020980308814381d70000c24110487c423a70000c2411028707c3a70400c24b8088141228800020061208cb4180970002006e6090440a097000200625088243e1d70002006270882818097
| 7,0,10 => 0x20066b09014121470400c24110282428f580002006c9088a80a1c70400c2411028249e758000200612088243e57700001c803090440a0960000c24110487c745770002006120881412bc70002006110487c3a3a70002006120487c284970000c241190014123a70000c241102c64123a70008c1042090440a1c70400c24111501412ca8000200612960141214700020241102825f8217
| 7,0,11 => 0x400c255708814128f8000219003090440a1c7000200612048703e147000200612bf8440a097001400612028249e1470000c24110282c383a7000200612048a03e1470400c24011501412288000200612ae0440a097000007e03090440a3e6001441011028243a21700020222a028243a2170400c2411028249ef1800020061202824283b700140100308814381d700000107a090440a096
| 7,0,12 => 0x20061208814134670406006120881412758000200612088703e2170400c24114881413538000200612010440a097000206e0309014121470002006f2030440a0970400cd61208814128f80400c252308814121c80000c241102824ea3a700020841208814120470000c241102870963a700020a603088243e1d70000c241115016820970000c24110487c283a70400c24110781418098
| 7,0,13 => 0x20240504850ea217000003203090442e0960400c241102990121480002006120282428217000202411028250e21700022740308814121d7000220003090141214700020241102871f8217000200783090440a09700020061202828381470002006120881439027000202405048504254700020062502824281d70008c1007090440a09700020252308814120b700000101208814126f6
| 7,0,14 => 0x200612b90440a0970400c4e11150141809800020061202870283b70400c241163814121c80400c24110282428f98000001003090940a3c60002006120282429227000202427088243e21700000061212814783a600020240504851e22170014c6e03090141214700020061102cb4121d7a6020061208814128f80002006125c0440a09700020061208816321c70400c258c08814124f8
| 7,0,15 => 0x2024052e824282170400c248908814122180400c241102824dc1480002006120282428f570400c252308814124f8000202411000e00a09700000061208814125e60400c241102d0412c28a900c241115014128f80400c2411028251f4a800020061208814134070002006120493c3e1470002024110681412217045940612088144409800000101208c800a0b60000c241102826803a7
| 7,1,0 => 0x6120487c283a6000200612008a80a09700020a60302824281d70400c2411028251e57800140061208814184f70400c252c08814120b80400c84120881412ca80400c8412088301c098042f80612088161e098000200612088143875700020061208a0c0a097000200612af0440a097000200612088703e14700000a003090449e1f600000b4120881412596000200612c60440a097
| 7,1,1 => 0x20241102bd0382170000cb011028243a3a700020061202824290770002006120287028217000203003090243e1470000c240506024283a70000c252308814123a700020242708814161c7003a8061208814140970000c241102ccc133f7000dc0612089480a097000200612d18440a09700020061208814f00970002006120881478fc7000200611028243b3270002006120881438f17
| 7,1,2 => 0x400c24114f0141809800020253d08814122170000c241102825843a7000003203090440a09600020242f088141221701848222a028281228800020061244844121f700020061202990121471182006120881412ca80002006120487c285c70400c24a64f8440a098000202425088243e21700020241102871e6217003e0101202824282170400ebe1208814128f80000006120881413426
| 7,1,3 => 0x2006970881418097000231233090440a0970000c248b08814123a70002024110487c423a7000200612b88440a097000200612908440a1c700002e803090440a0960008c1011028243a2170002006120282428f9701848229102828124f800020241102826262170000c2252028243a3a7000200612130440a0970002024fb088243e217000202427028242821700020061202825e25c7
| 7,1,4 => 0x400c2559089480a0980414c06120881682098001c006120882818097000001003090703e14600021e00309044121f70400c2411028249ed7800000a003090149e1460400c2411028247c14800140101208814382170400c2411028281275804060061208b1c0a09800020061202824dc14700020061202974125c70014c241102824163a7003e01003090440a1c7001419003090440a097
| 7,1,5 => 0x6e820061208814121c80002006120881412d77000200612028f43814700020061208c240a1c70400c2411290281809800000103308814121d60400d2a12138440a0980400c255408814128f800022c003090440a097b2020061208814440980400c24a608814122880000c242708814383a7000200612028303814700000a003090440a6e6000200612918440a1c70002024050485043267
| 7,1,6 => 0x45b40642090440a09800020061208b1c0a1c70000c241115015b009700020078f090440a097000200612448141214704320061208814121480014406121501412c27000200731090440a1c700020242502824282170000c240504a3c283a700020061212814143c7000003203090440a1c60000006122c01412576118200612500440a0980400cd82708814180980000c241100014123a7
| 7,1,7 => 0xc24ef08814123a70002006057a024281d7000dc061208a440a097000003212138440a09600020061212814783b700020061208e4c0a097000001073090440a096000003218090440a0b60400c244608814123a80400c24a00882818098000200612bb0440a0970000c241105030124f7000fc061208814383a70002024f202824282170002024fb02824282170400c24112901444098
| 7,1,8 => 0x400c241190014121480400c241102c64121480002006120881413477001440612128a80a09700020061212844781f700021e0030901412147000200612028247c14704060061208d6c0a098000200612128440a1c700000100309045060560400c24110282478ca80000c241112014140970002006128e01412147000200612778440a09700020240504850423a7000200612088707c1f7
| 7,1,9 => 0x400c2411006800a098000202411028259421700020061202a3c38147043c0061208814128f80400c241148814133480039006120881418097000200612088000a1c7000200612088000a28700020a61202824282170002006127d8440a1c70400c2427960440a0980000c24f208814383a700000061208816673f6000202205048f03a217000200612088168609728820061208d04128f8
| 7,1,10 => 0xc241102825f83a70414c0612088ac0a09800020061202824161470000c241115014141c7000001044090440a0960000c24050482c283a700020061208870961f7043c0061208817480980400c24110282478e5800020061208c6c0a1c7001446e03090440a09700140100302824281d70400c241102824388780006406120881414097000001003090340a3c6045e806120881682098
| 7,1,11 => 0xc2205050249e1d7000200612088141330700000100309014ba5c60002006120487c2821700020061208816f2097000200612028707c147044d4061208a440a09800020242708824161f7000202401088141221700020060506024501470000c2411028249f3b700020061202824961470014c061208814383a700020061208814391a7000202411028248a2170002190030901412147
| 7,1,12 => 0x380217c03090440a098000200612530440a1c7000200612900141214700020061202c641214700000100309094781f604060061208814133080400c4e1102830123c80400c248908814120b80400c24110282438f680014c6e12089480a09700020061102c94121d7288200612088141334800020061208974121f70400c2411150141334800020061102ccc121d70002006120881412d07
| 7,1,13 => 0x1401012088243e2170008c061208815b00970002006120282c381470002006120282428547000001044090440a1c6000204e110283012217000200612bf0440a0970002006120881413037000003253090440a096003741003090440a1c7000200612aa8440a0970400c24114881444098001441003090a80a1c70002024a0088141221700020061212814183c7000200787090440a097
| 7,1,14 => 0x400c24110283812e580002006121284456057000009c1208814123a600020061115014381d73800c841208814180980002006120881412c670000c2427088243e3a70002024112901438217000200612088169009788020061208814121c80000c241102825e63a700020061208814ba3b70414c061208815b009800020061202870961470400c241115014136e8000202205070243a217
| 7,1,15 => 0x200612088143903700020061208b1c121f700064061208814180970002024ee0881412217000200611290243e1d7000200612500161e09700020073109044121f70400c24110001414288000006e0308814121d600000a637091480a09600020061208814390b7040600612088141378828820061208814440980400c241115014440980400c2411028251e7580406006129b8440a098
| 7,2,0 => 0x20061102826681d70000c2425088243e3a70414c241102830120b892020061208814121c8000209c0308814121d7000200612028702875700048229102824423a70008c061208814141c700020061208814388770002006126d8440a097002c41003090440a1c7000200612908141214700020a61208824161f70000c8411028243a3a700020061208830440970002006120881730097
| 7,2,1 => 0x20061208c300a1c700020061212844f20970000c242702824283a70002006120881439187000000612088149f3b600000104e090440a1c6000200612088340a1c700020061208814137d700020061208e640a0970000c242f08814123a70000010033f8440a09600130061208814383a70400c252cc00440a09800020061213844381f70002006120287028f170002006120881413627
| 7,2,2 => 0x400c2411028268a2880400c24ee088141c0980002006120282584147001401003090440a1c7042f80612088ac0a098000226a0308814121d7000209812138440a0970400c240108816de098001400612530440a097000200612088162c1c70002006120881438f670000c24110287074f6700020241102cb4120b70400c241100014121480008c242708814140970400c8412030440a098
| 7,2,3 => 0xc24a0710440a097000200612a70440a09700020061208e500a0970400eea12138440a0980400c241102974120b800020a6120282416147001400612128440a4f73802006120881412ca80400c252cbf0440a098000202411120141221700020061277844121f70014c0612088243e3a7118200612030440a09800020068108814121d7003c00612088a80a09700020064208814381d7
| 7,2,4 => 0x400c241102828139d80002006120881439087000200612088703e3a70000c241102cb4123a7000209c12960440a097004a81003090440a1c700020061102826241d70008c100308814381d7004a80612530440a09700020061208814391378a820061208814121c80400c2401b80440a098004401003090440a1c70400c241163814128f800020061208a0c0a0c700020061102888121d7
| 7,2,5 => 0x6e12088141221600000061208814126a60000c241115014383e700020061208825f81f70400c2411028249eca80400c241106038124f80400c0e6c090440a09800020061208814390670400c240608814440980000006120881412826000200612088161a09700374100309044121f70002006120001412147000209812138440a1c70400c24110282438e580002006127d81412147
| 7,2,6 => 0x2006120881412fd7000200611028301275700020240507024782170002006127781412147000200612088173809700001e003090a80a0960002022050493c3a2170400c2411028250e218000202411290243e2170000c2205048f03a3a700020073708814122870400c24a008814121c8000200767090440a0970400c24111501413448000fc1003090143814700020061102824081d7
| 7,2,7 => 0x400c24110681412218000204e1102830120b700000114d090440a09675020061208814121c80400e621208814120b804108241102838120b8004901003090440a1c700104064209014121470400c255d08814128f800020061212814381470000c241106038123a700020661208814121c7001441003088243e1d7000200611150243e1d70400c4e1102830121c80002066120881412287
| 7,2,8 => 0x200671090440a09704568061208a440a09800000464208814121d6040484e1129014121c80400c241102825959280400c24a008814124f8002c4100309044121f70400c24114881413398000203011028243a21700020d812088141221700020061253014121470414c0612448440a0980400c2411000e00a098000200612790143814700000220504874423a600000a203648a80a096
| 7,2,9 => 0x20248108814122170000c24a008814123a7000208412088143821700000ac03090440a0960002006120881438ca7000202452028242821700020061208814139f700000104e09044121f600020241105030122170002006129b844121f700020a60309014381470413006120881412148000200612770442e097000200611028f0381d700020240608814122170002024057a02416147
| 7,2,10 => 0x20f412128440a0970002024110288812217004541003090440a1c70000c2205070243a3a70000c2411028708a3a70008c105308814121d7001400612088243e3a7000200612088171a0970400c241102826262180400c220506024503a8000001033090440a096040600612500440a0980000c24110487c74f670000c245808814383a700020061208814138b70002006122e8243e147
| 7,2,11 => 0x28820061208b0c0a0980400c24db0881418098000001003090940a3d60002006120883013397000200612088243e597000200612ac0440a0970000c24110487c74597000202411488243e2170002006120881438e57000200612938440a097000200612089480a1c7000200642088243e1d70000c241129014383a7000200612008440a1c7042f806120881412148004ac1003090440a1c7
| 7,2,12 => 0x8c1003088243e1d70400c252f088171a0980000c24ee08814123a7000209803090141214700020253e0881412217000200612138243e1470000084120881413a26000fc1003090440a3e7000001003388480a09600020061217844121f70400c24a0088ac0a09800022da03090440a09728820061208814121c8000200612d08440a0970008c06120282812147000200612850440a1c7
| 7,2,13 => 0x200612c70440a0970400c2401088141409800020241102c3c122170400c253708814128f8003a81003090440a1c7001441012088243e217000202411150243e21700020061208814390170002030124f8440a097000001033090440a1c6000482205048f0423a700020062708814181c70400c2411028251f518000209c12c08440a09700020da33090440a097000200612770440a097
| 7,2,14 => 0x400c2411028251e5980400c2411158b40a0980400c241102cb4121480400c241102825942180000c241102c94123a700020061217814121470400c2411488141317800020061102826721d70000c2411150000a097000202427089480a1c7000200612128243e1470002006110282450ca7000200611060381228700020064202824281d7000200612790940a3c7000217c030901412147
| 7,2,15 => 0x200611048f03e1d70000c2205048703a3a700020061208816281c700144101202824282170400c2425130440a098000001012088b80a0960400c2427088000a098000640612128440a097000203012770440a0b7000200612a78440a0970002006120487c283a7000200612c88440a09700020661208814140970400c241102824791f8000006e1208814120b60008c100302824281d7
| 7,3,0 => 0x200612088248a1f704620061208815b0098000229a1208814180970000010110487c3a2160400c240608814121c8000202205048503a217000200612088243e55700144061208814383a7000200612088164a1c700020301102824161d700020d81208814120b7000200612028262214700020061208d04128f70400c249f088144409800020061208cf0121f700048220507024423a7
| 7,3,1 => 0x208412028242821700020061202825fa147000001053091480a0960400c241102dac123c800000a61229014123a6000641003090440a1c700020061212b1c0a097000202411028383821704060061208814137b800000a20309014131a60002006120881438ff70400c241102c78123c800020061202c34121470400c248108814121c8000200612088900a1c7004ac100309044121f7
| 7,3,2 => 0x200612128440ac2700020220504a3c3a217000200642090440a1c70002006120282428e570400c2411028251e5580008c1012028242821700020061208816c6097000200611028243b17700020061208b60180970002006110293c381d700020061208948381f7000001005048503a2160002066120881418097000006e03090440a1c6000000672090440a096000200612088708a1f7
| 7,3,3 => 0x200612030440a1c7001401003090243e14700020241102d0412217000221c03090440a1c7000001066090440a0960000c841115014121d7000200627028301214700000106c090440a0b600020073809044121f7000200612500141214700020300308814381d700020066c090440a1c700048220504870423a70400c0e1208814124f800020061277044121f7000000611028703a3a6
| 7,3,4 => 0x2006127701412147000200698090440a0970400c2411028247874800020061208814441c70400c259e08814140980002006120487c284071180c24250881414098000000612218440a0960400c241106038120b80002006129f0440a097000200612408440a1c7040600607090440a09800020061208ad40a0970000010033e8440a0960400c24110282438678000003242090440a096
| 7,3,5 => 0x206e0308814121d7000004642090440a096000000612218440a1c6000001053090900a0960400e701208814128f811820061208814123b8000200611048703e1d700002d403090440a0960002024111701418097001400611028249e1d70400c24060881414098042cc0612088340a09800000241102824423a6000202405048f02821700020061208a44381f70014424111501412217
| 7,3,6 => 0x208412028241614700020060108814180970008cda42090440a0970400c2406088141221800000100309044f00960002006121a8440a0970400c241148814123e8000200611050301228700000a212150141221600000241102870423a600020061202c9412147000200612088161e1c700144100309044381f7000200612088a8381f70414c0612088340a098000200612b48440a097
| 7,3,7 => 0x20241102824762170400c241102d04122880400c241102bd0128780400c24a0710440a09800022ee03090440a09700020061208815c00970000c241102838383a70400c241102824783b80400c257008814122880400c241102888122180002006ad090440a0970002024970881412217000202405070242821700000105309148121f60000c2205048503a3a7000004642090440a1c6
| 7,3,8 => 0x232e03090440a097000200612088163c1c70000c241102824383a7000200612088243f3b72880c241115014121c800020061202824783b70400f0e12178440a09800020060709044121f70400c24110282624148001400612088a8121f7000000605048503a3a60002022050487443267000200612088141386700020061208816de097000001003088703e1d6000203012088141c0b7
| 7,3,9 => 0x400c0e1208814128f80008c8412088141809700022b412138440a0972800c241115014128f8380200612088ac0a0980400c24a008814123a800048220506024423a7000200612c10440a09700020061102a3c381d7000206612128440a09700020061202826241470008c10030901438147000202405048702821700021e00308814121d7000200611028247c1d70002006420901438147
| 7,3,10 => 0x200612088172a097001440612088a80a1c7001b4061208814123a700000100309014783b6000200612088163a1c70002006120881412aa700022d003090440a097000001012028242821600108241115014120b70002024111c014140970000c244608814123a70400c254b08814128f800020241102870282170014406121501682097000200612150243e147000200612940440a097
| 7,3,11 => 0x20061208814123b7000200612b30440a097000226a12089480a097000202411028707c217000200612ab8440a09700020063309014121470002006120880018097000200612128180a3c70002006124f844121f7000000612088000a4f6000200612028263e147000200642090940a3c7000208812088143845700000a203090a80a09600020061208dcc0a097000200612028f038147
| 7,3,12 => 0x41b40612088141214800022f803090440a0970400c252308814123c80002024050485042f570002006ef08814121d70002006120282438147000fc100308814381d700000100309046e605600000461208814127460008c102708814180970465c061208814180980400c241102824381480002006124b8440a1c70002006120283838147
| 8,0,0 => 0x2024f208814122170002024fb08814122170400c2427088141c098000200612448440a09700020061202824285c70002006120885c120b700020242508814122170000c2411028251e3a70400c24f208814123c80002030030901412147000001003090141214600020061208814181c700000061202824283a600020241102824432670400c242508814123c80400c24111581418098
| 8,0,1 => 0x20061208814120b70000c241102824163a70400c2425088141c09800140100308814121d7000200612088151e1c70008c1042090440a09700020a612088141221700020061212814123c7000001003090143814600021e003090440a09700020061208814123e70400c241102828121480002006128e0440a09700020241102824423a700020061102bd0121d70010410030901412147
| 8,0,2 => 0x20061208814161c700020061208814125470414c0612088141c09800020061208c800a0970002006120881413a7700020061208816320970400c241102830122180002006120282812147000200612088243e21700020061208814383e70400c24110282428218000200611028301228700020061208814124b70400c24f2088141c098042cc0612088141c098000219003090440a097
| 8,0,3 => 0x3e01003090440a0970400c242508814121c80400c241102828120b8000200612908440a0970400c242708814124f8000001003090940a3c600020061208814ba09700020241102bd012217000200612028242821700020242708814120b70002006120881412f170400c24254f8440a0980400c24110283012148000200612088141275700020061208814384b7000200612088243e147
| 8,0,4 => 0x20061208b1c0a097000200612088141326700020061129014121d70400c242508814124f80400c2411068141c0980002006120881412c27000003203090440a096040600612138440a0980400c2411028251e1480400c241102824503a80000c242708814123a7000203003090440a0b7000200612918440a0970400c24f208814121c8000001003090243e1460014010120881412217
| 8,0,5 => 0x400c241102830120b800020061208c6c0a09700020061208824161f70400c241102824161480400c24110282438fc800020061208814123a7000200612028251e147000200612088000a0970002006127d8440a097000216603090440a097040600612128440a098006a41003090440a097000200612128440a097000200612088141268700020a61208814120b7000fc1003090440a097
| 8,0,6 => 0x400c24250881414098000202411290141221700020a603090440a1c700020241102bd0120b70002006120282416147003741003090440a0970400c241102bd0121c8000200612530440a0970002024110282443327000200612790440a1c70400c841208a440a0980400c24270881414098000200612128440a1c700020a603090440a097000200612778440a097000fc1003090440a1c7
| 8,0,7 => 0x400c24250881412218000200612088340a09728020061208814124f8000209803090440a09700168061208814123a700020061213844121f70400c2427088141214800020061202824287570008c0612088141409700020061208814128770002006120881438fc70400c242508814123b80400c241100014140980400c241102bd0124f828020061208814121c800144100308814121d7
| 8,0,8 => 0x2006120881413137004401003090440a09700020061213814121470400c24250881418098000200612178440a09700020061212844121f700020061208814125970000c2411028247459700020061208815e81c7000226c03090440a09700020064208814121d7280203003090440a098000217c03090440a097000200612088162c0970002006120881412f670002006120297412147
| 8,0,9 => 0x28020061208815b00980400c242508814128f80400c241129014121c80400c24112901412288001401003090440a4f70400c24110282438458000227403090440a0970400c248b08814128f8004901003090440a09700020061208814131170414c0612088141809800144101208814122170400c242708814128f8001401003090440a1c7000200612088243e3a70008c100308814121d7
| 8,0,10 => 0x1011028243a216000200612088141255704060061208cf00a0980002006122c0440a0970000c245808814123a70400c241129014124f8000208412088141221700064061208814120b70002006120881412ca700020061102824781d70400c2411028251e3a80400c24f208814128f80400c841208814123c8280200612088141409800020061202824283a70002006120881413a27
| 8,0,11 => 0x20061102838121d700140100309044121f7000001033090440a09600020062708814180970400c8412088141c098000200612500440a0970400c24f208814120b8040600612089480a0980400c242508814120b80002006120881412e570008c10120881412217000200612089480a0970000c241129014123a7004ac1003090440a097004541003090440a0970002006120881412457
| 8,0,12 => 0xc241115014123a728020061208814128f8000200612088162809704060061208a440a098044a4061208a440a0980000c241148814123a700020241102824782172882006120881682098000200612770440a0970400c241148814124f8000202427089480a09728820061208814121c828820061208814122880400c24111501412288042f806120881418098000200612089480a1c7
| 8,0,13 => 0x200642090440a0970400c2411290141809800020061202838123c700020061208948121f70400c24f2128440a0980400c24110283012ca8000641003090440a097000202411028381221700020a612089480a09700020841208814120b70400c841208814121c8000200612088900a097288203003090440a098001441003090440a09700144061208814123a7000200612088164a097
| 8,0,14 => 0x20061208a44121f700020061208814131270008c1003090440a1c700020241102824382170002024110282450217000200642090440a1c70002006122901412147041b40642090440a098000200612030440a0970400c252c088a80a0980008c1003090440a09700020300308814121d700020066c090440a097000001053091480a096000000611028243a3a60414c0612128440a098
| 8,0,15 => 0x20061208814781c70400c241148814128f8044d80612128440a098000004642090440a0960400c248108814140980002006120881412677000001012088141221600000241102824423a628820061208814180980400c241102838121c80400c24110283812288000200612088161e0970400c24f208815e8098000200612088a8121f700020061208814123c7005481003090440a097
| 8,1,0 => 0x100302824281d60400c241115014120b8000200612088163c097000200612088141c1c71182006120881418098000200633090440a0970400c241102828123c8000001003088243e1d600020061102824281d70400c841208814180980400c241115014128f828020a603090440a09800020061208814131f70008ca003090440a0970002024110282443a670014410030901412147
| 8,1,1 => 0xc241102828123a70400c2411028323c09800000a203090a80a0960002006120881413a670000010120282428216000200612088141274700020061208814501c70400c24ef089480a09800020241102830122170400c2411028321e09800020301208814120b700020061208816820970400c241102830123c80002024110282442f5700020061208814121c70000c241102824383a7
| 8,1,2 => 0x20061208814123d700020061202824381470400c2425030440a0980002006120881412577118200612128440a098001401033090440a0970002006120881413a870400c8412128440a0980400c2411028243814800020061208814123b70400c24110282428498
| 9,0,0 => 0x400c24110283812e000404822050488581003090440a091e388c1003090440a097000200611028243ac0801908241102825ca20801848220504b8200612089480a0970414c06120881412e08018482205048e9c1003093c8220504b8200612128440a0970400c24270881412e080184822050482dc1003090440a0947b80010030901412146
| 9,0,1 => 0x801848220506025c000801848220504b020061208814121c7
| 10,0,0 => 0x1003090440a096
| _,_,_ => 0
def stateW : Nat → Nat | 3 => 40 | 4 => 49 | 5 => 58 | 6 => 67 | 7 => 76 | 8 => 76 | 9 => 67 | 10 => 58 | _ => 0
def wireAt (i : Nat) := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def dictP1B : Nat → Nat → Nat
| 0,0 => 0xfc3c7c7113f30600fffc0c000f0000000ff00fc0ff00ff00fccf8cbff01c1800000fffffff000000fccf8c800fe3e700ffffffc00f000000fff0737fffe3e70003f3838eef0cf900fcc0737ff0e3e700033f8c800f1c180033f3f3cf0f0f010030c3808f00ece600f00ff03f00ff0000cc0c0c30f0f0fe0003f000000f0000000333800e0f0c000000000000e000f80003307340efe3ff000003800e000c0000033000000f00000003c3838000000000033073400fe3e700ffffffc000000000fc0c0c3ff0f0fe00c00c703000f3000003c3838eec0cf900033073400f000000fff0003fff000000cc0f8c0e000c0000cc0c7c30f0f3fe0003f3f3c00fe3e7
| 0,1 => 0xfffffffff01c1800fccf8c8000000000ffffffffff1f19000000000000e0e60030c3808f000c00000000003fffffff0003f073400f00000003f000000f000000fffc0c000000000033fc0c0f0ff0fe00cf3c0c000f000000ff3c0c000f000000fff000000f000000fc0c0c000000000003c000000c0000000003f3fff0ffff00f00c003f00f000000330000e0f0000000000000000e0e600cc007030f0e300000333f34e0fefe700cc0c0c000000000003c3f38000e300000000700000e30000f000003f00000000cf3c7f70ff000000cf3c7f70fff3ff00cc0c0c30f0000000ffffffffff00000003000300ec00f900000fffc000ffff000330737ff01c18
| 0,2 => 0x330737fffffff000000003ffff0fe0033f3f3cf0fefe700033073400f0301000003f3c000efe700fff0003fffffff000000003fff000000cc0c0c3fffffff0000000030f0f0fe00ffffffc0000f010033ffffcf0fffff000003f3c0000f0100fffc0c3ffff0fe00cc000030f0000000fffffff0f0f0fe00ffffffc00fe3e7000330734000000000fffc0c3fff000000ff3c7c711ff30600ffff8cbfff1c1800fcc0003ff0000000fff3f3ffff0f010033f0000f0f000000ffffffc00f03010033f0000f0f000000fccf8cbff0fcfe00cc0c0c30f0101800fffc0c3fff101800fccf8c8000000000fff0000000000000ffffffcf0f0f010033f3f3c0000000
| 0,3 => 0xf00ff03000f30000fffffff000000000cffc0fc0ff00ff00cfcc0c00000000000003f3c000ffff00fff00030ff00000003c0030eec00f90003c38380ec00f900fccf8cb000f0000003f3f3ce0c0c01003003f00f000f0000000fffffffffff00f33000000f000000fc0c0c0000000000fc0c0c30f0f0fe00ffffffce000c0000000ffffff0ffff00fccf8cbfffffff00fff073400fe3e700f330737f0fe3e700fc0ffc30f0f0fe00fccfffc0000000003003f03f00ff0000fccffffff0ffff000000000f0f0f0100fff0033fff000000fff0003fff00000033f0734f0fe3e700fc0f8c000000000003f3f3ce0fefe700fffffff000100000cc0fffc000ffff
| 0,4 => 0xcf300030ff0000000003800e00ece600cf3c7f70ff1319000003ffcfff0fff003c307c4fff0fff0030f3f0fff3ff1e00fffc737000f00000fc0c7c3ff0f3fe00f000703f00e300000300030f0f0fe100f300033f0c00e10030fffccf03ff1e003cf3fccff30f1e00fff003000f00e100c00c003000f00000c30003300c00e100030003000c00e100cc0c0c0000000000cc0c0c000000000033f3f3cf0f0f0100cf0c0f30fcf0ff00cc0c0c000000e000c33c73700ff3e700033000000fe0e6003ff3ffcfff0fff00fcfffcf0f0f01e00cc0c0c30f0f0fe0003000330fcf0ff00033073400fe3e7000000003ff0ffff00cfcf8fb0f0f0fe00fffc7f40000000
| 0,5 => 0xfc3c0c7fff1cff00fff3803fff0c00000000000000e0e60033f073c10f03010033f3f3cf0f0f010033ff8fcf0f1cff00fff0700000e30000cc0c7c0000e3000033f383ffff1cff00f000703fe0e3f80000007000e0e3f800ffff8fff1f1c0700fff0003fff00f80003300000ef000000ffffffc000e30000000fffffff1f1900fc3c7c7fff1f1900f000000000e0e600f000003f00e0e6000000000e00e0e600fffc7ff1ff13190033f383cf0f0c0100f00c703000f3000030c3808f00ffff00f00c703f00f30000cf3c7f4000000000fc3c7c7f13ff0600c00ff03000f30000fff00300ec00f900f000003f00000000c3cff3b000f30000cc0f8c3ef0fcfe
| 0,6 => 0xe0e600fc0c0c3ff01c1800fffffff0f00000000ccf8c80ffffff00cc03803ef00c0000fccc0cb1fff3ff0030cf8c8f0fffff0003c383800c00e10030c3808f0f0f01000330000e0fe0e6000003f3fff01f1900cc03f3f0f00f0100cc00000000e0e600000f8cbff01c18000300030000e0e6000ccf8c80f01c180030c3f3fff0ffff0003f3f3c0ffffff0003f383800f000000fccc7ff1f0f3ff00fc3c7c7ff3ffff00fffc7ff1fff3ff00fc0ffc3f00ff0000fff0734000000000cc0c0c0000e0e600fc3c7c7f1fff07000000000ee000f8000333f34000e0e60003f3f3c0efe3ff000330734000e0e600000f8c8f0f1f1900000fffff1fff07
| 0,7 => 0xe0001800030003000c00010003c3838e0c0ce100f00f803f001c0000cc0ffff0f0ffff00033fffc00fffff00000fffc000000000ffffffc000ffff000000000eec0cf9000000003f00ff00000000734000e3e70003c0000eec00000000c3808ee00c1800f00ff0000000000003c3838e0c0c0100fffc0c30f0f0fe00cf307370ffe3e700cf3c0c30fff0fe00fff0000000ffff000000000000e0e6000c3c7c40ffffff00ffffffff000000000000000000e0e600fc0f8cbff01c1800000c7ff1fff3ff00f3c383bf000000000fffffc0ffffff00ffffffc000000000cc0f8c3ef0000000cc0f8c0000000000fffc7ff1ff0000000000000ee000f8
| 0,8 => 0xfc3ffff113ffff0000038000000000000000000e00000000f00ff00000e30000cc0000000000000033f3f3ffffffff0003c0030eec00e100fccf8cb0f0101800000f8c80001c18000000000000000000ffffffc0e000f80000000000e0000000ffffffff1fff07000300030000000000030000000c000000fffffff000f000000000000000000000ffff8c800000000003c3838e0c0c0100cc0c0c30f0101800fcc0000000000000f00ff03f001c0000cc0c0c30f010180000c0000ee00000003000000f00000000f00f800000000000ffffffff001c000003c38380000000000003800e000c0000cc000030f0000000cc0c0c0000000000fff0737fff0301
| 0,9 => 0xfe3e700cc0f8fb0f0fcff00cc0c7f70f0f3ff00cc000030f0e0e6000000003ff01c1800fff383bfff000000fc3c7c7fffffff00fff00030f0000000f00ff03000f00000fffc7f7ffff3ff00fff0033fff00e100fcfffcfff3ff1e000330737fffffff0000038380000cf900f33ff3400fe3e70033f0734f0f030100cf3c7f70f0f0fe00fccf8cbff0fc180003c0000eec00f800cf3c7f400fe3e700ffffffc000e0e600fffffff0fff3ff00fffc003ffff00000fccf8cb0f0f0fe00fc0f8c3ff0fcfe00000c0c0000f0fe0003c3838eec000000ffffffceec000000cfcc0c3efcf0fe000ff00fffffffff00f00000000000000003f0734eefe3e7
| 0,10 => 0xf30ff3000c00e100c3cf83b000f00000cf0c0f000c00e100c33c00300ff00000c000003000e00000fff0737fff000000cf000330fc00e100c33c737000f00000c30c03300cf0e100c000003000000000cf0c0f30f0f0fe00f00ff00000000000033000000fe00000ffffffc00c00e1000000003ff3ff1e00ffffffc00c000000c33c73400fe3e700f000003f00000000fff0003fff000000fffffff0fcf0ff00c00c003000f0000030f3f0cf030f0000c33000300f000000030003000c00e1003cc38c8ff00c180003c3838eec0cf9000000703fffffff00000000000000000003307370fff3ff000330003fffffff0003c38380e000f8000000703f00ff00
| 0,11 => 0xc00c003000f00000c00c700000e3000030c3f3cf000f0100fff07370ffe3e7000fff8fc0ff1cff00fff383bfff00f800000380000000000033ffffcf0f1f1900fff07370f0e0e600cc0f8cb0f0fcfe00f000003fe000f800ffffffc000000000033073400fe3e700cc0c7c30f0f0fe00f000003f00000000cc0c7c000000000000000000e000f800ffff8fffff1cff00fff0000000e0e60003c3838000e0e60003c0000000000000ffffffc000000000f000003f00e00000fffc7f70fff3ff00ff3c7f7ffff3ff00cf3fff7effffff00fff0033fff00f900ffffffc0ec00f9000000000000000000fcfffcff13ff06003003800f000c0000fffc003000f000
| 0,12 => 0x3f3f3c00f0f0100c00f803000f000003030704f0f0f01000300030e0c00e10003c38380ec0cf900f33073400fe3e7000000700e00e30000030383000c00e100fff3800e000c0000f00ff03f000000000003800e000000000330734e0fe3e7000333f3400fe3e700fffc7fc000000000fffc7ff1fff3ff0003c38380e0000000f330737f00000000cf307370f000000003000300e000f800c00c703000f0000003c3838e0c0cf900fffc7f400fe3e700fffc0c30fff0fe00fff383bfff00e100f33c737f0ff3e700fc3c7c7ff3ff1e000000000e00000000fffc0c000fe0e600fc0c0c3f00000000cf3c0c30f0f0fe00f00c003f00000000cf3000000f0000
| 0,13 => 0xfffffffffff0fe0000000000000000000000000000e00000000ff00000ff000003c003000c00e10003c00000e000f800cf3c7f70fff0fe000000000000ffff00f003803f000000000003f00000e300
| _,_ => 0
def dictP2B : Nat → Nat → Nat
| 0,0 => 0x5434645113c20600ffff6ddbbfc2d6000d500dc0b500d600a8cb08acc0181800000dbff77fc2d600a8cb089bbf677300ffffffdbbfc2d600fff6f77fffe7e700fffbdbbfff7ffb00a8c6b76cc0a5a500573948933f5a5a0032a2d20b0a0701006596255835e0e600f2aff23f4aff2900cd5d2df4f5f8fe00ffff6ddbbfc2d600f7bbd23f7f7f6b00894909a4e438f800df7dfff7ffffff00a28b922e483d2900573040133f424200abcb9b88800090005734f7533fe7e700ffffffc880809400ffff6dfffffafe00d22df2374aff2900abcb9baeec3df9005734f7533fc2c600fff2403fff424200efdfbfeec8bdbd00df7dfff7ffffff00ffffffdbbfe7f7
| 0,1 => 0xffffffecc0989c00a8cb088880001000baebdaafca1f19004514255035e0e6002082000800000000000000377f7f6b00fff6f75bbfc2c600fff2401bbf424200ffff6dc88080940032af6dcb0ababc00df7d6dd3bfc2d600ffff6ddbbfc2d600fff2401bbf424200ffff6ddbbfc2d600abcb098aac00d00000009224403d2900f2af603f4afa2800f7b2403f7f424200c51d257475f8ee00df74f237ffe76300f7bff77f7fffef00cd5d2dc080809400fbeffb9b8ae7b1005224f2130ae72100f2a2403f4a420000df7dfff7ffc2d600df7dfff7ffffff00cd5d2df4f5c0d600ffffffffffc2d6008b499ba6ec3df900000dbfc000bdbd005734f76440988c
| 0,2 => 0x1220d2377f7f6b00000000377f7a6a0077b6f75b3fe7e7001220d2030a0701000004b74000a5a500fff2403fff7f6b00000000377f424200cd5d2df7ffffff000000003475786a00ffffffc88085950032afffcb0abfbd000000920000050100ffff6dfffffafe00cd500034f5404200fffffffcf5f8fe00ffffffdbbfe7f7005734f74000808400ffff6dffffc2d600573464533fc24600fffb48bfff5a5a00a8c2002cc0000000fff2d23fff47430032a2400b0a020000ffffffcb8a87950077b2401b3f424200eddf2dfcf5f8fe00884908a4c0181800fffb48bfff5a5a00eddf2dc880809400fff2400880000000ffffffcb8a87950032a2d208000000
| 0,3 => 0xf2aff23f4aff2900fffffffcc0c09400cd5d2dc0b580d600efdf2dc88080940000009200003d2900fff2403fff424200abcb9baeec3df900abcb9baeec3df900e8cf28bcc0f8380077b6f74a0885850032a2d20b0a070100000dbff77fffff00f7b2401b3f424200ffff6dc880809400ffff6dfcf5f8fe00ffffffeec8bdbd00000dbfe440bdbd00a8cb08bfff7f7b00fff6f75bbfe7e700f7b6f77f7fe7e700fffffffcf5f8fe00a8cfbfc88080940032a2d23f4a7f2900a8cfbfecc0bdbd00000000030a070100fff2d33fff42c200fff2d23fff67630077b6f75b3fe7e700eddf2dc88080940077b6f75b3fe7e700ffffffecc0989c00cd5dbfc080bdbd
| 0,4 => 0xdf704037ff424200e79fb77e7dfdef009a69daa7ca1f190000009fc33f07d700143044433f07470030a2403d535a0a00fffff77cc0f8ac00ffffffffffffff00f2a6f23f4ae72100030093032e27e100f3a2d33f6e67e10030af6cc9029a1c003cf24cc993021600fff2d31bbf67e300c00d203440f82800c30093366c65e100030093022c25e100cf5dbfc288a5b500cf5dbfc08080940030a2400902020000cf5dbff6fdfdff00cd5d2dc0a4a0f400d73df7777fffef00573465533fe2e6003ff2dfcbbf07d700fcff6cfcd1d81e00cf5dbff6fdfdff00030093367d7deb00d73df7777fffef0000000024403d2900efdfbffcf5f8fe00ffffffc8808094
| 0,5 => 0x410046475184e00fffbd23fff7f6b004714b7523de5e70010204001020200002082920800050100208b0dc800189c00fff6f21b8ae72100df7dffd38ae7b5002082002c75184a00fbeffbbfeefff900db6dfbb7eefff9002492044811000600fffb49bfff7afa00df704037ff424200ffffffdb8ae7b50000099aa74a1f1900102040274a1f0900f7b6655835e0e600f7b6657f7fe2e600e796257e7de0e60018604881820210002082000800000000f2aff23f4aff290020820008003d2900f2aff23f4aff2900df7dffc0808094005434645113c20600f2aff23f4aff2900fffbdbaeec3df900f2abd23f4a7f2900fbeffbbfcaffb900efdfbffefdfdff
| 0,6 => 0xcd5d2dd0b5e0f6000000002440180800fffffffcf5c0d60008490880b53d7b00efdb923efd7d6b0008400891b7425200208b088b0a3f3900abcb9b8aac25f1002082000b0a070100f7bf657f7ffaee0000009224401d0900cd509234f5454300cd542550b5e0e600000908a4401818004714b75035e0e60008490880801818002082922c403d290000009200353d6b00fffbdb9bbf42d20008442dc0808094005434647553ff2f005d746dd1b7c2d600ffffffffcaffbd00fff6f74880808400cd5d2dd0b5e0f600543464531bc70700abcb9baeec3df900f7bff77c75f8ee00ffffffffffffff005734f75035e0e600000908830a1f19000004b6531bc707
| 0,7 => 0x884908a4c018180002009202080501002382930a2c25e100a08b002c40180800cd5dbff4f5fdff00573dffd33fffff00000dbfc000809400ffffffc880bdbd00000000266c3d6900000000374a7f29000004b74000a5a500abc2002eec004000a8cb08acc0181800f2aff208008000002282920a08050100ffff6dfcf5f8fe00df74f777ffe7e700df7d6df7fffafe00fff24008803d2900573465533fe2e6000414244035bd6f00ffffffffcac294005734655035e0e600000908a44018180000042dd137c2d600fbebdbbfca4290000d5dbfc0b5bdff00ffffffecc0b8bc00efdfbffefdc0d600efdfbfc8808094005d746dd1b7c2d600abcb09aeec38f8
| 0,8 => 0x543dffd113ffbf00a28b920800000000a282002e48000000f2aff21b0ae72100cd5000008000000032a2d23f7f7f6b00abc2932eec25e100a8cb08acc018180000090880001818008949098080009000ffffffece4b8fc0089400024e400400076b6f65b1bc707000300930000008000030000022c004000fffffffcc0f8bc008009002440382800fffb488880001000abcb9b8a88059100cd5908b4f5585a00a8c2000880000000f2aff22c40980800cd5d2de4c0989c00a8c2002cc000000032a2400b0a020000a08b000800000000ffffffecc0989c002282920800000000a08b002c4018080088400024c00000008849088080001000fff2d23fff4743
| 0,9 => 0x133f676300cd5dbff4f5fdff00cd5dbff4f5fdff00cd542574f5e0e6000000002440180800fffbdbbfff42d200543464777fff6f00fff2403cf5404200f2aff23c40f82800ffffffffffffff00fff2d33fff67e300fcff6cfdd3da1e005734f7777fffef0000099b80003db900f7bff75b3fe7e70032a2d20b0a070100df7dfff4f5f8fe00e8cf28bcc0f83800abcb09aeec38f800df7dffd3bfe7f700ffffffd8b5e0f600ffffffffffffff00ffff603ffffa6a00eddf2dfcf5f8fe00eddf2dfcf5f8fe00000d2dc000b8bc00abcb9baeec00d000ffffffeeec80d400efdf2dfefdf8fe000d500df7ff7fff00f2a2400800000000fff6f77fffe7e7
| 0,10 => 0xf3aff30a2ca5e100ebcfbbbcc0f8b800cf5dbfc2aca5f500d73d60377ffa6a00c004203440e02000fff6f77fffc2c600cf509336fd65e300d73df77440f8ac00c30db3366cfde900c000003440400000cf5dbff4f5f8fe00f2aff20a08a52100573460133fe26200ffffffcaaca5f50000000035535a0a00ffffffcaac80d400d73df7533fe7e700f2a2d23f4a672100fffb403fff7a6a00fffffffefdfdff00c20db23648fd290030a2400902020000d73040377f424200830993266c3de90028c20888800010002bc29b8aac05d1005224f2377fff6b0002009202082521005734f7777fffef00573040377f7f6b00abcb9bace438f8005224f2374aff29
| 0,11 => 0xd22d60374afa2800d22df2130ae721002082920800050100fff6f77fffe7e7000d590dc0b518de00fffbdbbfff7afa00a28b922c4038280032abda8b0a1f1900fff6f77cf5e0e600cd5d2df4f5f8fe00fbeb49bfee7af800ffffffdb8ac29400df7dffd3bfe7f700df7dfff4f5f8fe00f2ab403f4a7a2800df7dffc0808094008b499ba6ec3df900addb0decf518de00fff66558b5e0e600efdfbfd8b5e0f600abc2000880000000ffffffd8b5c0d600f2a6603f4ae22000ffffffffffffff00ffffffffffffff00ffffffffffffff00fffbdbbfff7ffb00ffffffeeecbdfd0082099226483d290074b6645913c206002082000800000000ffff603cc0f828
| 0,12 => 0x920000050100e28fb23c40f82800102040030a070100a382932e6c25e10009499b80a43df900f7b6f75b3fe7e700f2a6f23f4ae72100a38b930a2c25e100fffbd22ec83d2900f2aff23f4ac20000a28b922e48000000f7b6f77f7fe7e700f7bff75b3fe7e7005d746dc080809400dd7d6df5f7fafe00abcb9bace400d000f7b6f77f4ac28400df74f774f5c0c6008b499ba4e438f800d22df23440f82800228b9b8a083db900ffffffdbbfe7f700ffff6dfffffafe00fffbdbbfff67f300f7bff77f7fffef005434647553da0e00a28b002e48382800ffff6ddbbfe2f600ffff6dffcac29400df7d6df4f5f8fe00f2af603f4ac20000df704013bf4242
| 0,13 => 0xfffffffffffafe0045100010354042004004201000e02000000db20000bd2900abc2930aac25e100abcb09ace438f800df7dfff7fffafe0000000000003d2900f2abd23f4a420000f2aff21b0ae721
| _,_ => 0
def p1At (i : Nat) := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def wireDAt (i : Nat) := if i < 426 then (wireAt i, p1At i, p2At i) else (0,0,0)
def wireSAt (i : Nat) := if i < 426 then wireAt i else 0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wdok : span (fun i => (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))) 426 0 = true := by decide +kernel
def SD (s j : Nat) := let pk := fld (stateB s (j/256) (j/16%16)) (stateW s) (j%16); genWiresD 9 wireDAt (pk&&&15) (pk>>>4)
def SS (s j : Nat) := let pk := fld (stateB s (j/256) (j/16%16)) (stateW s) (j%16); genWiresS 9 wireSAt (pk&&&15) (pk>>>4)
def htAt (s i : Nat) := fld (HT s (i/64)) 32 (i%64)
def idxH (s h : Nat) := bsr (htAt s) h 12 0 (NN s)
def CN : Nat → Nat | 3 => 2 | 4 => 16 | 5 => 262 | 6 => 4256 | 7 => 7009 | 8 => 416 | 9 => 6 | _ => 0
def CH : Nat → Nat → Nat
| 3,0 => 0x2070a8101b3a566d
| 4,0 => 0xbe97369caabff324a372f69c9c5f32048ea960c58c5975947903a1db75ac5ea3596921f842a639bb347616932b8d0cd41222e86c0c9690a80bbfefb701105869
| 5,0 => 0x1e953fce1e6a1e4a1e15152e1d2ecd021cf516ac1c63b0131be90d901ba646c81b8d4ec61aa151271a4665b019edb4b017e1797817ae2c30177149c917394e3916e72ea216ae6d9416aabd4316a1c0c716845420162ac0821571f770150fb4c314c5ae64144dd4dc13b0a8b312a8d49010fb333110c1cb3710b529a610224dae0fd37e210ed6503a0e3740b20e23bca80ddbd3380d0ee7c80b4fd1f40ae0ac490a87200e09e54d1609b32b92096f3a14096d8712095b5ac90942d65b09277411091ea0b108bf57f108aaf9ec07c8babe072ec61505bea12605a209d904aa911703cc27e9031675d702ef4a7d02ce4d3402aaadda025514d6006587d5002cf91b
| 5,1 => 0x4b7a6a4a4a73983e4a4de3294a32383349f341664955484c471c453746920a054404b10b42dd5dc64176f21b40af3c654009839a3ec2c23b3ea8cbd43e732f643c9650493c1ff9eb3ba59c573b8393ad3a82a5c238139920381024d8380a4023378d79c23673d957362f88e036167af735ed54bd35d7628d3525ed71349f46b933d11fe7332ba73432801f5532201d3a30dacc46307940dd300bc9e72f347f062cc639442ca8ba6d2c90dc542aaadc7729d6a4a328bde73c288175dd27daca34272060ed26f4b931266fa9e925ad1b62251d92002503f6782230ad9221a9513521a305e921832fc421030cf720d65f55201f360d1fe94eff1f9662221f25a3f7
| 5,2 => 0x757c3a4175588ffe7534c0377527d9ae73dfeec07305957b72e65425725a7eec7197cc6a711df9c4711894436e9c23f86e17c7026d9629ef6d7826a86d3b41296c0c37756b5f34ac6b5b277a6ae3e1496a81a6156a370ada683a462c67926a7066eb2f0b6600821265bd6c63656f9ba864a5aee46462075463abbed362da4ace62cf853c62b04f0a6282ede16126c41160e8411b5f6769d65efc6b8e5ddf97f25c9b97c95bf5988b5be1f9e15b2472505ac31aba5885b739581372da5804f48956d88d3556950f7756543bcc54b26e7a546b8d6953f06989537e2a4b52f8f02251be716b5182000c5146fd4a503552f84f6beb814e54e4a54cac7c194c274f7f
| 5,3 => 0xdad4d748d4070a25d38e9142caec3994c630eb03c45fa790c3cb1552c17996e6be7d83b7be100fb0be0913b5bacc6a06b5fbed8ab40b62c0b350b33dadbe008cac0b868bab7424a9a98485bea6d66951a685b0e1a6493f82a5effd4ea40e73d8a2d824e8a0b00b7fa06f8529a02411219e0423f69de1f2619a9bc0909a15457499dcee34970b099e965b0ab99537c3ab93faaa448d3fc2f98c870f878c5975948be6e4ca8b7d1d0f8aee16b68950f0b2882a0ad28826571e87e1af5887bb111d8618b0b885ba325f83db51c781f2735481d8da788121475680b11c347ed2d1f97e6a35627e0c9d007b64f3bf79e2ff3577f80e0077e0abc776fe40787601a6cc
| 5,4 => 0xf14a7e25eff82f46e7fd3456e6a8155fe2e499dedc05223d
| 6,0 => 0x1f695dd01e0b43301e0b22d01dcf6e301ba127701b91d7001b802fe01a33d060183bfc4017ae829016c29a3016ae5520166cba701606f8e015f5d480153a1f3015370a7014c6cf4014b9932014a6b5701471e640139dd20013613e501346f1a013423260127646601203b98011c8c700113eb91010c75cf00fe099000ec5e4d00ebc76a00e2c91400de3ea600c95d4200bc530a00ba61f600b7f3c800a6ab4d00a418190096852e00940371008c808100899d4c0089213600802efb007a532d0072b43800718f1e006141b80060329a0051c16c00516037004bcfb600476ddb004098d5003a18fc002df48000286fb8002525f30023a4720021e387002095c5
| 6,1 => 0x3e9caf303e3058203de975403dc80d803cabca603c6757303c35db303bb1ed503b51f8e03b4d03603a9dedc03a6ba8203a2dc3a03a225f503904c08038faa8b038a4c8b037895330376c9ac03667edf034dfa9e034d1273033fec8e032ea27a032aba8c0320748d030c6c3b030b29680304a0fe02fd07b002ed6df502eceb9b02e16dbc02d84d3202d31dd902c3b33502bfaf0d02b91bdb02ad721e02aaadda02a8486402a7900d0294b0c30281643d027de28102733a01026ce39b02664f3c0262887c025eddae024abb2802454dc40239dea60236013c02344e5f022ff699022baa75022b70dd0222f5aa022250940221bcb8022058370217ceb70211a9f2
| 6,2 => 0x59babea059621fd0595481f0594c91305931c1f05929669057c16a00575b74a0574557a056dff2f0559db200554ff3605524d4b054dd9790547cadb0535324e053165cd052b3a4305299e0a0511b4fb051016e7050d8f6f0508c9630505766c04fbbc6404f3376104f0577404efbdf104ee3ce804eacfcb04dd4abd04d7879304d6f81a04d4b8f804cde1d204c3b3ed04b40c3604a0663504968668048aa2020488c37f0483b80b0478a03f047769be0471916c0471832c0470d0ed0464d9f5046308e7045d1c3404528ce9044455130441691404408aa2042b13e104191b73041652fc041058810410530003fdaa0e03fbddb403f11dba03efa3a603ea3a11
| 6,3 => 0x7d448f007d3665b07b7796407b5d94f07ad84cb07ad100f07a72aed07a3f1f7078a3e3007839ada077db80f077274a3076e52f7076b84b407684cf2076419be074b30aa072f5c0e072e8b370723e89b071e6a5607188f6d071118cb0703144a06f9883906f5cdd706f2241c06f1197b06ed078306ec570306e7a80b06df6cc706cea9da06c7d90606c52eaa06b4dd6a06b496e406ae4ce70696bd6c0670100a0661cb56064e0221063e9a6306317862062abb2f0620ccc30618d60905fd0d7e05f958d205f55be605e57e7905e1f3d105dfa79805dd8eb105bfc81205bea12605b72eb705b2153605ae9fce05a3e51505a209d905a1bdec05a153d2059eaedc
| 6,4 => 0x9a23d1a0997849409977223099647360990d4bc098ba13309844a9609808148097b0423097ab4f3096d7486096817f20967b384095b5b93095904e20958a1ab09461ad209434eb00921b66a091e62bf091ae8ac0915ea14090f2262090ee92e08fbf40f08ef1d7e08ebf62808ead49f08e316e508e29aaf08d6c69208d2d27008cf7bda08be385108be1b4e08bbc98b08ab73c208a9820308a4791108a430c4089fdc57089b012f088aa2b9088a57c1088620470882039b086cc90d08649d550859cb0d085570c70854d1ec0854b7ad08548e3b084e28e708499ee70843a76a084387890840401f082cdd460804f06e07f9fbb507f74ace07eb877907e558e6
| 6,5 => 0xb7a8b6e0b6ffa360b69de0e0b69d9d50b53803e0b4fd1f40b3673520b32f8300b25088a0b24392a0b2374640b1e76880b1bd40b0b1360950aff1a4d0af6ac390aef3a760aeb87510ae4ee580ae4d3790adc64170adbfac00adb67b40ad705c40ac1cbca0abe83fa0abb99440ab57c130aaa485f0aa690240aa0a5890a9bb63a0a91a6fe0a83048d0a818b1d0a7a44720a779dc90a69ac0c0a68de260a6808220a60a8140a5ddf480a552d060a50e9e50a4656090a3dd3230a339ab00a3220d90a29799c0a1fa3630a1e700d0a0f1a950a0a0a7e0a07728509ff10ef09fdbe2509f77eeb09e3acba09e1280709d8c03009add65609aa3edc09a4b93109a4987a
| 6,6 => 0xd4cc7730d461b470d3bde420d39fead0d338ef90d3087680d2637340d1731890cf3b5d00cef5f220ceebc850cd95fee0cd60d1e0cd321010cc8630a0cb558f70caeb3580ca90abd0c9b3c240c9a56de0c94229c0c8d34a50c82e6570c7a4dd70c72d5d40c6aeefb0c62c5940c58e08d0c419ecb0c3efe6f0c3623290c35c8be0c34e1740c301ca00c2c95cd0c1f36cd0c1ed2420c1bfbd70c0d097e0c066d1c0bfd98eb0bf09adf0be501c60be2a4520be058840bdeaf740bdaa2a30bcf352f0bcceb7b0bca5f3c0bc95de00bc8f0690bbe7f6a0bba340a0bb781280bb5f4b50ba6c2ab0b9acdef0b8fda230b8d01030b8b14ab0b7fc2a60b7b4c720b7ab9cd
| 6,7 => 0xff935840ff5a3770ff478080ff170fb0fea4da00fe6b61c0fe0e6500fce2a4a0fc865bf0fc77fb10fc1c5510fb47c0a0fa864c40f9e66b90f99b6cc0f94613b0f8b65920f886c2e0f7ad6c10f6b99a00f28507b0f1af5340f06bfee0ef471ff0ee97d040ee7fdfd0ed3be3a0ecf82a60eacf07b0e9617540e960ce50e84bd310e8057f00e696ab00e5b40700e5add560e5118fc0e4f69d30e481ba00e2b78fc0e29654b0e2317440e0d82ec0e04f38d0dfcce260df9ad5e0decc9ec0debe96e0de8677c0de142a50dd440b70dc8bb4c0dbe966d0dad11290daa59a40d9977ea0d8654aa0d81c6ca0d7f26810d7c48a10d7226c10d65b0240d5f0fcb0d4e55a2
| 6,8 => 0x124b0df8122746c7121807ec12160062120c88b51208bac31207d1bf12075ec711ea9d9c11e9537e11df08ff11dada3e11c0502111bb99f811bb6aac11b756a211b7315611b1debf11ac396811a4ab631199ff99117f9277117e7f3f11750463116f76ec116bbd26115c53b5114879ab1143db9b1140f4261126dc69111992101117f61d110df82d11042ce91101b50610fe7efb10f7e42310d56d4210cada2910c8e11310bef71e10be354c10aeeb6d10a9a2e810a8e47d1092af861088eafe108535c61082dcd2107ae76f1077815210681871105ee24d1057078f1050dedb103862cc1037d557102f4d8c10276bc71022714f101ae5d5100881490ffd758a
| 6,9 => 0x149463921489d18e147c53c8147653991464988314581a42144f60b1144eea5414466f351443630f143f3cce14369ee514294b961427a1de14215148141f7371141db7a01418d0d2140eaadb140dd454140a807513f498d413f1173c13eb529a13e4dc7313dbdb9013c5c90b13c28eb713bc575a13b4eda713a0d2a0139d0003139745d91390c5321373e10b13651c471350030c1342b324133b4a3013302a33132db48b132b46f4132947e31322d1ac12f39d8412f2f05712e4655a12e27d7d12d4627012c9575f12c1c4ea12c0006e12b0ac0e129e0f19129e05d4129b40be128ab16d1282d76812800c25127f4a13127b8a871277686a1268ceb7124ca62d
| 6,10 => 0x16b99ca816b4ee1a16ac340116ac114c16a8f51216a4757d16a0c98e1699cf8d169596d61692cb6716845420168198f61663d12216639c1b166262d7165fb1a5165f8d9d164ee4a2164b3d2d162c9f7c16269b38162210d6161d95cc161cdfd7161952961616d12716046edd16009777160019d215f2e9b915ee8e2f15ee7c8215e8a81815e7235d15c571f115b9815715ab8d5315a75a7415a0169e159c2c231594f05e157ea399157b4c5b156ef4ea1560d38c154681c6153020921529c799150b6ac314fc31fa14f38f5414eedd6014e2416e14cef96e14caa00114c9b38e14c7327614bf70c014b5ef4114b3e66814ae486814a85cdf14a5ce0c149d4c78
| 6,11 => 0x188b8d2e18873fea18869a161872c8a3186d21be18689667186476c71861fd9d184ea661184a8018184a7e0e1849a83c183fd13018322ac5182aa63f18182c631816f37f180b37c018085dd117e9914b17e3358417e1b2d117e0f2ce17dbd1e317d9659c17c2e6b917b81f4f17b7d9d917b649c017b606b417b0a0ad17afb5f917ac6f4917aba62b17a6d26017a56b121787547b177fe146177149c9176dd787176db8e017668ddc1758679d174c12b51749f17e17462abc1734d86a17339aee173323d71732a02417329a181724f612171a56ef1719e33e171545cc1710963216f8d13916f7a99b16f089df16efd60316d7f35a16cc7d9516c67d1b16bc8889
| 6,12 => 0x1ad36b7c1ac9ab4e1ac90b301ac6b2dd1ac567e61abfafa21abaac1d1a9ca5c01a97556c1a8f10f21a89e6171a85fbd81a8218711a80bf561a6f02e71a6444471a5d03261a5ae0d11a5a36d41a543cca1a4c50821a2f0cd61a2318221a197b251a13b5db1a13301d19f9dafa19f1590719f08c9119ed161d19e6747d19d8f4c219ce764619cd93a019c2ae1f19bf7e4519b2b0e519ab3f1e1993a58e1970bc61195ad6f919543457194e370e194d87871943f92019333b00192f30c1192b2d681922d17d191f6a05191de74119169bc01905665b18fbc39c18f1f76918eaef6218e37dad18cffd0518c2e78618c2464a18bf81fd18b687bb1899cfb318914e87
| 6,13 => 0x1cf139691ce8fa8c1cd8baf51cd5083e1cd16a0d1ccf70d51ccf6d711cbe61551ca56dd01c9585c91c8d28841c7d11581c7b80c91c6db26a1c6b97541c6898b01c62e0361c5889c21c266ed71c22d6801c0bee231c0a4dad1c08cf581c084bec1c02f7bd1bf0ce4e1be7128b1be5c0a61bd680631bcfcf3f1bcadaf21bc8d04a1bc540461bc1cbcb1bbd80b51bbd775d1bbb79931bb8c7281b9e01e81b9d20e71b8e7c661b85a3031b7cdde61b776aae1b6d13281b6bc0c71b6b2d3d1b6958d21b5f88911b51f7d31b330be91b329c7c1b31c6321b2e4ad61b2ab1bd1b166afb1b1533dd1b0a0e001af2db471aebb8781ae39b541adeff361adb16251ad8f3cd
| 6,14 => 0x1f0c19a31f09d89d1f0615ab1efeb0441efe90611ef8d40e1eecd6ef1eeaabd31edff4a51ede501b1ed438371ecdcabe1ec6ee241ebaacd61eb966671eaf61a61eab47d61eaa1d8f1ea8f97f1ea8244a1e87f4781e8721b41e7e56aa1e67a2e71e59be3f1e55df491e46fc051e3accfc1e347dcd1e2bbc691e292f551e1fe36d1e1e2c0b1e16ed231e153aa31e1400481e0400f11e0204c71df671891de2030a1dd039221dc0776b1dbc76961db7db461db757bd1da7b0e21d96c6381d92e27f1d7fc7081d7b16ee1d7177261d6b974f1d57abb61d4aa3b41d433b3e1d3f91241d35e1e81d3143021d3111321d30ab751d306c5f1d2b92821d19d1f41d0912ba
| 6,15 => 0x20f2e46220e8379920dd555420d564fe20cd59c820c1ea8320b7679720b5626120b5378320af237820ad23a420a9262120a2b4c920a14492209f3d0f209c58422095c80c2092abcf208c56cd207ab84a20733eed205b9771204d01c6204817dd20436daa2040a1fd203bde3b20391683203852dd2034c229202da1ee2026b1f72021effa201edbdb2019b66b200c147e200a57e51ffbe17e1ff949ba1ff864fd1fe992751fe57e9b1fe3a2831fe347861fe0e55f1fc8ffae1fc452391fc19cdc1fb7e77a1fab104a1f9f6eca1f935f311f88c8eb1f88649f1f826e481f81cab21f6881431f5e63ec1f5e547b1f5dad3b1f51bd911f383b121f3742341f0c901e
| 6,16 => 0x233c48e6233498b6231d684223174b2723155005230c17342307278a2302fd6822fc837922d789a122cfe80022cfbcfb22cf94ea22cc606222ca95d822c3d9d422be0fdc22af244422ace19522ac2e5722a43f7b2295aa8d22952a6022945dd322862ec722858da32280eb47227aced6227047db2263b11c225e232c2254415a22511c6d2240e4c8223591352226d8f6221a1e63220d0aeb220acd712206199c21ff042921fd014121cdfe2e21c8e50521c2d4b821bd448221aca0da21ac824221abfee4218b4218218a9f1a21823f8a217f51232174e8d5216620d021448583213c11ce213980ea212e820621114f082106183b21029c1a20f70e0e20f68e87
| 6,17 => 0x259b2942259584cd259558da25774108256d9a76256bc813256b2e412567b62a255f83bc254887f2254343e0253cd0152537269b253024fb25230ce8251816db250ca5492507f6ed25044ca924fe65bb24f0579124ee7f9524ebf8de24d033ea24cec80f24cc7c9124c04cc924a653b6248a50ea246ef89a246d915f24587d56244af2762441d0d3243f58a22419d2222411163124102829240ff00724098e042405b89a2405538324025116240165ce23dd609e23d2f59a23cae59923bc72d223b4306723ac1c25239b045e2397637f23925c1923897d612388f99f2381076a237e829f2374c2b72374ba74237382c9236ebcb5235a2b7d235557062344c63f
| 6,18 => 0x27bbab5a27b162ba27ae976127aae75927a0646d279fe0d1279ecbb92798dc69279731d827893792276ff259275f5bfb274e19152747f41a2742147d273f83c3273b0084273424e92732ee78272634b1271ec1202717264e270ac9e02707917526fc924926f1c95a26f05b0326ec2aec26ead25426e7f23526e5d04b26e2139926dfab0726da2b9426b438fc26a58cec268c8c63267765f926663016265c38a5264dd9c12646420f2644cbe6263e32d926374df0262fcdb7262252af261cf27c261a987c2613bd992613726226117823260f70cb260bec6c260990d125e7f4eb25db65c025d411fe25d1cd3225d040a325c49cff25b985f325b387d825a254d5
| 6,19 => 0x2a22d39a2a17e95e2a12a02629fe45d129ec052a29e91aee29e450cd29da60e829d7cfcc29d188b529bd336229bb3ed629b90d8829ad579429945b38298cd30c2984828129788044296496ae295387fd295077a5292f6063292a30fa29133379291289202911db08290b721c28d3df7c28ce3e1b28cba78b28cb7bae28c57f0728c31a3b28b6ac0f28b3c9ce28af527528a7798a289fff84289cd12128830f6e28764a3b2875929b2866f74c285a168728505b73283bc7a4283bb3a0282eb0fd282d492a28294fc92824f444281bff3b281612a82805757727fb3cc927fb279b27f0480127eb6c1627e8e77b27e2045227d9bea627d3f31e27d3cf6727c216c8
| 6,20 => 0x2c62bd362c5a9c0d2c5076542c4a92082c2ef8ed2c2d751c2c25cceb2c1674652c162b2f2c133dc02c0ed5452c0bfac32c0bc5e02bffe9322bfd19bb2bf6c3792beb74002bdfcfaa2bccd0332bb77d762bb3d85a2bb2de9c2baae65a2baad6212ba7b7da2ba2f12f2b8e1f492b85d4792b6f2cee2b628a5e2b568e352b4f4f562b4dbe652b46303a2b43388d2b328dd22b306a192b18bfc82b12bb652b0c6eec2b043a892aebec752ad82bf52ac94e9b2abd4d722ab6bfe52ab09e692aaba53f2aaa33772aa2c8e12a9bff822a99237f2a81dc452a7d4e2d2a769c372a746a7c2a7289c42a70010c2a6adaf42a64a0d32a44fb5d2a2eb0fc2a27951c2a26a5c5
| 6,21 => 0x2e8f83d92e88c5ba2e86aa3c2e81bdec2e81a7972e7da6f22e75a8682e7543e72e7340fd2e6ca6de2e67708d2e652cb32e5d007e2e5c19d12e587a682e4edcaa2e48893c2e43da882e3d36852e336e352e3234c02e2401962e1fe40a2e173f0f2deaf3602de25e6d2dca86a52db92dc42db2cbb62db26b0b2dac94fa2d86a3292d75d8732d701c182d4ee7ef2d461a362d4141ca2d3802a22d2103d62d17d2032d174ac92d079c812cff9fc12cf142942cd45b3f2ccfb28e2ccf4a892cc8c9be2cc4c30c2cb9ff2f2cb93e732caec5c82cacfe7b2caa47402ca922562ca813e02ca76f312c9f5d792c8d306c2c8808f42c7e83b42c7d63d72c6cc3022c67cb78
| 6,22 => 0x31626f383158ed6931583b833154ed6e3150961231452488314402423139d771313850723136d4e93130098130fbdf1330f47e1c30eabb2330db1d6230bf025430b9489430b35c0130aaf6fd308db8093081bdb9307f6693306917113067b6583066299030653efa305413023050af08303d71a4303cb2ac2ffee0b52fecb6792fdff6b42fde157c2fda4aff2fd9f2912fd460c22fd033692fce4acc2fca4f1d2fbe12942fbac4222fb84c002fab4b552fa56f8f2f9f99002f781e392f748c192f7211be2f6d294a2f4edcff2f4865832f43d6d62f42883c2f3767912f3250042f31983c2f1e8a392f027df32eea22d12eda475c2ed1d4f62eb5dc812eaa411a
| 6,23 => 0x3320dab13320919a331c6dc13317fe883316a2f333169f7c3313acc9330ce7cb330cd1453306e78d33056fe032f6d61032ed9fb932ebeb4e32e51d7f32d435ea32d34de532cd746632cd2bc832c097f032bbd1e232b5cd0932afd6cc329beb963294896a32933fba32908f8d328e10943279e5a232753f8a32711f893266eda13262dbaf325f380c32585cb532578577324f5ca032310103322fafed322b761c3229cfa1322899d032275a843224911032049adb31fe127331eaaad531e6899531e5d8a931df686a31d9626931d7e9f231d0f8cc31cc0e0031c50cef31bb664631b14aca31aef7b831ac24f031a894ee3191cbfd319127003186290631808ecc
| 6,24 => 0x35b0e35e35af6a5235aafa6c35a7f2973583cdcf3580c33d357a77993573ecc2356f2108356e5b523563b1b835519de335432b11352881ae351a8057350701b634ffbb4934f19fc434e8e09f34e75eec34e4753d34e4507834da472734c65f7d34c497f634bdf09034bdc7f3349f11eb34937eca34931bb0348ab662347f0c743472f42a3472909a346de9c0346199ba34606d2c344fa725344b816934496b1534389a6e3433c6b534333473342e58d7342c7c4e3408cef5340429ad3403392233eede1b33e8ef1533ce08d733b6d8cf33919c0b337cfeea3377015633737e66335f11c9335a51eb3356130a334b60363330ec2c333015c73324d1dc3322435f
| 6,25 => 0x37d3b37937d19e6b37c85fea37bea95837bb79ca37a7ff5f37a694b63797aa7e3791d8f43787de9037812fcf377eee733774a66137719e143770068d37660bd23741a0203733890c372d682937140c3f370a5b9a3706aff836f415da36ee6d5536e93e8036e1715336dfb1bd36ce6c9836bc2da336b6fae936a077c7369d200d36913a44368e242b3687631236847cc5367a229c3673d9573667a5fd365944393642b21b3639c56c36318a3d36316259362e72b5362bd1423626fa9b36244523361e1cf136118f53360efee5360897f6360546bf35ffe72035f788e535ed54bd35eb4e7735e4b89835e137d135d2560a35cd97b835c6811635b93d0c35b4e8fb
| 6,26 => 0x3a26245e3a0f4a983a07208939fa329039f86b6439ee6cb639edbc6339e0a0fb39c16b2739bf0f7139b629c339b0d9d539a4578d398dbc0339829a86396f063c396d8f4139668e9039647db8395e4f793953fd0e394de3c3394967f93946e5113942c3bb39382028392b9e6f3922382b391cf8e339188cce3907313438fedbf138d73e0f38b9d39238b563f538aaf0b438a4f6b63889c8563882884038800207387279f4386dfb8b385e4739385d48fc385c57ab385772293843d191383ec86c383c67c33838cd3a38303bec3824d8663823320b38188bec381024d8380e51fd3800e5a837fc471c37f55b8f37f44fa237e67ee537e1dd2437d7631737d58cb6
| 6,27 => 0x3c81574c3c7c56bd3c7208d13c61d9d53c45765f3c4529b93c3dfe373c31c41d3c270be43c1f50eb3c03ece13bfbf25b3beef61f3be9ce763be220283be0cb423bd60ffc3bd5fa153bc343fd3bb6111f3b9dd3ae3b9d66963b8513283b83f5003b8393ad3b72c9483b72568e3b5fe5a63b57805d3b514cf93b504d923b4c0e5a3b4ab3513b42fce43b39c6c03b307f743b2a9f9a3b2a3b333aead9de3ae9b0a53ae64b073ae250683adf004f3ad6be7f3ad4b4843acf20c73acdb5653ac6319e3ac353d73ac000e83aad253e3aa5f0ae3aa31f6c3a90d4f43a90ba723a72d8c73a6c95003a5d2a0a3a4fab8e3a4ac4213a49a4d93a4826073a42e4853a395fa1
| 6,28 => 0x3eef66163eeeb4e13eea4d053edc84f53edaee973ed5a5773ece6e723eb626aa3eb387c03e9f9bf73e9f2e383e9791433e93b3b93e8defda3e89546e3e8539a83e7020493e699a6e3e66f14b3e642b423e5fabe93e58af1b3e4cbb623e38bb773e3526d83e281daa3e27b9e33e19e4ef3e1275f33e1107e23dfba2933dec490f3deb33243de359b23de032323ddf236b3ddede9b3dc89b883dc74eb03dc6e8553dc593a43db66f3c3db245123daf1dde3d6e6a623d62b9dc3d365f403d2b37123d2764bd3d1c1c7f3cfadeb33cf28bed3ceb7d013ce8e25e3ce522003ce3fe3e3ce1c74f3cd7d0763cd7c8d83cd19c483cb2b54c3ca358f83c9de3883c9634be
| 6,29 => 0x414d571b413976ee41304359412e0192410b37cd410814de4104288f40f808bd40e964ad40e81ce040dfe20740d32a2140c7b42340bbe6a340b3159a40545e37404d6b24404a51784046af0b403f38ee403e3c394035a7ad4035988b403476e34029cdd64024087740218f12401d12c4401c2ce93ff007783fe9ada43fe77b473fda96fc3fd05b043faadf3d3fa10b5b3f9f48363f8e2bff3f808ead3f7f77233f7b06bd3f78fdbc3f523cac3f515ae33f48dff83f47fb803f4580cb3f4155403f37dc5f3f362b1f3f3573423f30d7e33f2782963f2380073f1f439f3f1160003f0f526f3f0bab2c3f0744643f04d1b63f0240f03efbfb803ef5d3d83ef38e23
| 6,30 => 0x4456f710444bc27e444a21ff442e53944424be2d4419135f4404b10b4402d820440178a143c94942438b583d437b8da5435ff8ff435a8ff94354b4a443500363431deec84304f42e42f9a16d42e19c7b42c0960242bd359e42b9cfcb42b98d2a42ae40ca42a4a83942a3abc2428d0caf4287407c427a809f42788da5426ffa69426c9083426ae8ad425baa924255c543424a5d924248a07c422ab95a4220d474420da8c842088c1141f6e26041f0081141ed30ca41ebd73041e2773741db605141cea01441c88b4541c36c9841abe8ec419bf3ed419a7dc9419627534187d333417fc968417c3152417bd4104176f21b41751d99416f778d415a2aa441566cae
| 6,31 => 0x4718d87047182fb746f626ac46d0cf3a46b237b046ad14a746a74d2546920a05468cedc5466df8b04665bffe466400524661fa9246608d30466064364657fb394652222d465127af464ab3a546425b3546405638463e4c324632f3224620827a461b8a07461838ea460d627345fc4f6845e1e59d45daf9e045d71e5d45d20c2045cdc72445c938a245bab6b545b0192545ad6b6f4596af6e4594bd9c458bbf354585f58d4577c68e455ab667455a9066453f28ba453260e4451e33ed451cfac54514b57d4511b6ee44f3c21244f3044844e917e844e0dabe44d39d5d449a59484498ffe44494dee0448a0e8d44850bf34474e95c4460f9fa445fe54c445870c5
| 6,32 => 0x49a3958049a2ad7249a1e297498b2bd3497c835c496c3fc74962d9154955484c4950bbde49506a4c4948c18a4947f3d649386a7849288dcb492512af491bf8d5491a78ec4901ee6448fef5ed48eb0f1548d5efe848d10ac048d02bb748ce066d48b78df448a08ede48962d8948951b33489418d8488e8f244875797c48720e3b48707a624866212f484c652248363324482ba1ab48232b71480372ef47e94cd747e8fa3f47e76d0847db95ee47d7204d47c6dd8b47bc037b47b0adf247aad8e5479b8e8e478f650247877c2147864cab477cdab84761a99f475df493474e6275474d3c2b47452c5147427959473ffd7a47358e00472b864b472804564725a65e
| 6,33 => 0x4c79ea2e4c78d1924c6a89624c631d644c5fa1534c4929914c47ecf04c2ce4994c2ac1c64c232e7e4c0e0e094bee20d14bd609ad4bce2a6f4bba29fd4bb976574bb8323e4ba9f6a44b7f98484b7b1d9e4b767b084b70fa344b6d567f4b67b6d74b6579aa4b624dbd4b4ee5b24b4ccd6c4b4ab4874b4882d74b467efd4b4578d04b3ed8e84b3e31c04b3c4eff4b3c1e174b1c25dd4b07fff14af2749a4ae8dc474ae8973b4ae157a44adcdaf54ad8c6564ad337ac4abfd08f4ab8bcfc4ab15c5d4aaeb1894aa33fb14aa1d4484aa193134a9e66114a84eda74a62bdf54a60e49a4a55efbe4a42493c4a0421f249f336c149c9651f49c3c09e49b2823049af15f4
| 6,34 => 0x4fb15d714f9509d74f8a84f34f70581c4f699a0b4f6941d44f5ce38e4f3e85dd4f30c8124f2800d64f221e954f1918244f14b5ef4f0a26a04f05bf224effe0554ee065984ed294004ed247bd4eb727f74eb684cb4e857ae14e7fef1b4e79901e4e6b282d4e4849064e40983a4e2fa6e04e2f2a524e1c79414e0c2ba04e0badbf4df325434def63a34de57b864de52aff4dd440994dcf75714dbfa30a4db393394daf04154d77663d4d745c844d6d6a484d67fca84d6481994d5085164d4e2ec74d42bd484d3e80b34d2b243e4d2987894d1e59e64d0101a64cfe32bf4cfd2e144cee61e04cee3ce74cdaebb54cd2dbc34ca82c774c9d3bcf4c819eb44c7db4f1
| 6,35 => 0x52b7d8b55298665f526abb6f5257ee83524acbe9523a9e1b5237018852333b0a522c2fde521e8207521ae6a45219108f5217d0395215c7f751fac34051f7f96351e1870551df3e7051d9fbcd51cbe31e51c628255187b8455186d372518110fe517e71e0517b4bc4517894e9516de786516d8da2516b20af5165bc37516270e5515e446f515504b4514a8e4b513ece20512d66605110760e50fea0f350eed16550e98fb350bb4d6c50a17d65509da5d65086d69f50815f0350663fdb5059725c5045778b5040711e503e8e365033f7fd501e75255015d08a5013bc1b500b4983500a601f5006fb834ff697854fd512ba4fcf68284fc2fb724fc0aaa84fb66dd8
| 6,36 => 0x5515def05512afe3550ab2db54fd949d54f5c3ae54dd0baf54db382454c6487d54b2562854a5c391547f2aa8547eef69547bfb1a5476399454613e73545a39d95455b7015453636f5449e593544559e8543ffd015438b824542eb395542aebd554299ba55428c88d5428666654241068540e522c53ff717853fc8f0e53f0421c53ef485053de2a3253da7ace53bccd1353bc905153b5f49153b09a0653aca42753a56c44537e2a4b536d443053561dd8534c178b5341b8ec533c60e053353cec5330c8b75313d6df5310f8a9530f564c530ae5b152fb1bfb52f1024d52e5fa9252e258a852dc05c752d89bbe52d8059152d28dab52d1411e52be6c0f52bcefee
| 6,37 => 0x5828e89d58245d1457f9848e57f15a7957eff3b957e519fd57dc50e257be581957a7b7d95795c4415793e64957936da85783eeec5762ecc95751022b574054bd573fbd83573de6aa573adff15731f16e572a533957285650571b67ab570d14d857064cc556d97ca156d8fb3b56d19a9f56bde3fe56b2b10056a56e8056a37a33569566a15687f170567922715666b442565d0ee75647002856417d635628a477561eb43e561cceca560a6a33560579ae560294cc55fb8ec155f5d0ea55f3522d55e3f1fa55dd0f3f55cdde1955c84f0555bd5df255a4b8e655a1813b559a395e556c4c155566abfc556174255543532c55388431551d08985519d7095519907d
| 6,38 => 0x5b798d1b5b68eba25b581b6c5b55a7155b530e5a5b4a24685b41fa7b5b362ed45b29b4665b20f9d05b17b06b5b06c42b5af9adfb5af934bb5af0412e5aef4a815aee13c55aed96535ae577a05aaca6695aa634af5a9176955a8311595a6f9f2e5a5e76985a3d74445a252b6a5a2256975a11da325a01942f59fd2b3759f5b0d759c2d8c359b7d9e559b5ba2659b56a2159a5aefa5971e97e596ca9fd596535d659618eaf5960c4ba595e81d9595179885938a99a59334687591f5f36591f2a605912d036590269f7590013e458ffa38358df458a58db1fc658ce046058ca51d258a45f51588d7f6d5883c54d587b872d58743d6e5855ade4582f2698582ccd0d
| 6,39 => 0x5e8c3a155e7136035e711dea5e632f835e5f0cae5e4ee5e75e4333df5e2c92d15e2c86b25e298ff15e2515a65e0f86695e08cba85e05ace85e037eee5dfaf05a5df17a0e5dd129e75dbe22725dbc99275db83c175db485195d982c195d93f1265d825e455d6b22655d62c1b65d477e775d3e32e05d2a9f7e5d1b5ec25d10e3e05d05647c5cf664475cd3c8a45cc1952b5cb8ca735cabe9515ca5a3905c814f5e5c5fda525c4f39765c4b5fe25c3d18c15c3c50455c2cf7995c26154f5c2587515c1d69e95c1d2b1a5c09cba55c06a9d65c020d535bea11105bd1a64e5bcc4eb05bc694935b9ec8005b9c99275b98219f5b912f9d5b911add5b8464475b7bbae7
| 6,40 => 0x61d943aa61d536cd61cf4b9561cd938561c9bd1d61bb8d5261b4fc9f619babfc619600e561818652616c4122615e0538615abc98614dbe9a614a4cd9611cc148611bb5ce610b78da60fb271560e0132960d8c3a660c6c81b60aa604860a07b52609dd6386092c27a60919a9f6088f7d260854f62607ff1dd607b45b7606275cc60565d8360563a0c60508f87604ea5686040dcca6003c64a5ffc669e5ff74ea75fe054a35fda0f7d5fd930495fc960b35fbc28155f854bf75f845ee15f816e855f72b2fe5f6e7b685f6200c95f613edd5f4b06855f4112d25f2fc6b25f2be79e5f0f395a5f0830345efc6b8e5ee453135ec4ad5e5eae5e595ea7385a5ea16d84
| 6,41 => 0x656cf440656591826557e1b5654dfb8c6541f94f65376b6765248dc6652431d6650894ff6506a742650595cf6502696864cf477a64c3f43f64bfef4b64bc7b2764a5aee4649357e764833d4364655dd664490656643bb94664392c326427c08c64254fe3640841bf6404a88163fc60f463f5fdac63d5acd163cd411463ca38e563bfb22063a44394639ae022637cb69e6375959c6364ea4a6363213c635b749763591cae634808bc63415b7c633ab7cc632bbdda632b7cae6324e85963243bfc6322cc2162daf9bb62da4ace62a4c80f62963c27628e3628628d0a336287af28627ad156622dd05c6222e13f621f6d40621dd90562035dca620176dd61fa13e7
| 6,42 => 0x6862aff1685d1f0468512e5e684dc503684ac932681e4c63681b1fb368028ea767fb434167e12d1767dab9a567d87f7667cd940667bccdc367b25716679e4846679844d867926a706789468b676fb9fc676b2ff76760a323675dcf7a6751fadc674dc26367490598673abf4767341aeb67265bed67200069671fd817671587ad67108d8466f39ec766f390b666e03bca66df55e366ce9fc266c3d0d366ba78c566b9596466aa9e2d66a58e2d66a5329b668e6f216674bfed666e2e966635b7ab6624d09c661fddaa660e88c9660ba5296604904865ef730a65e7fe1665e2503965cb0f2665a4deaf65a16f036597071065967cd765914f82657ca03565775f7c
| 6,43 => 0x6bcf689c6bc235ba6bbc4c436bb898e56bb71a516b89e7806b82114c6b81a60c6b7c0fc56b6c37cd6b663b3b6b48a4dc6b4040606b0dff0b6b0679f86ae384116ad6a6dd6ab7b5a16ab2ac446aa568fe6a93c81f6a74472f6a6cd5506a6c0bcb6a5b50ca6a52c1ff6a4405696a3d7e806a3c42df6a0b472169f9a47769f1d3f769ea3c6069e9f2be69e1edca69d9374569cb678369cb0dc869c9046b69be3ee469b484fa69aafd9469aa81a1698cac7869807da1697564af695d83cb695a43156950a4c46934a73e6926c93d69128ab068fb9d9068c6a47868c3e59c68c2c60768bc149268af0ddd68a5ccd86889ae6d688654a8687ec536687d0424687461dc
| 6,44 => 0x6eec589f6ee610cf6edf57a06ecd6ef96ecb9c4c6ec69d366eb2b3566eafe7406eadf4106e81d4f36e734f1a6e6885336e6109ba6e5a20f06e5755006e41446a6e021b586dfe444d6dfd0d3a6dee845f6ddb34a76dbfa2a76dbf22436db002396da464336d924de26d8de81d6d6dec7b6d4f9c6b6d359a816d354a5a6d2fa9806d26a92d6cfdd5a66cfaf78c6cf150296ce3edb96ca66daa6ca5478a6c9054816c8a194d6c798ce16c78d7066c7351cd6c645c736c63fb376c40a6496c3852676c3549396c2c08b86c24c4d46c21ef586c1fa9936c1442346c140a846c0a608f6c08adc06bfd6d4c6beef5be6beebb766be9ec276bdf5c346bd6f7106bd13c87
| 6,45 => 0x729e90de7292ef75728e1c437281becd72761fcb72722eef726653fc7260c68b7236c09872362ddd722fe9e9721a631d7214388671fdcb3171ebc85071d6445271c7b7f471c7510471b3766771b312ff71b2b8fa71aa337f719986617197cc6a718b6ef77166bafc715471e2712e945f7118ca3c7109d83f7105134c70ea7f0f70d6c8b570c3c03870ae94cb70adb9bc70a8d757707d1305707bd67d7070b8877070565670703aab7058c38c700b0bbe700217376ff664766ff0883e6fdf2c546fd1b4da6fc7fd1a6fa48cea6f972bca6f924d7a6f7e06316f6bfc2d6f581a296f3f219c6f3c99286f3adc7b6f33ab226f1365336f1046e66f0f73d46efa01fb
| 6,46 => 0x7664e76d760dcc9a760cb13375fdaf8f75ce9d0075be8cca75b9ac4f75b85f3e75acb6fb75a1a0d87594963675900d78758c78067580cd6d7554cd77754cbc4775267eaf752359cd7519853174fb018474f491c474f19cc674efc72274eedca374db9a8174d74e6974bfbcc9749caabf749a2eb07491b4ed74912138748aa9b6746f3c7a746e1dd3743663f5742089cd740165d573f9c02373f9a9dd73f8a6e473e90e1c73b8bee973a417e3739d749573996023738f0ac873840858738035e57377d439735ca51173555e3f734d6770732e07f77320d40b7315088b72f7340e72f2312e72f1374572df175d72d644cd72cd7d6672cc814672be783c72ae5a46
| 6,47 => 0x7a69716f7a64ce807a5717fd7a44b3717a390a057a2d046f7a22b3e47a15371a7a11d8ff7a10a81679ecdf4479d9777479cb1d9f79b8e2cc79b78cc579a224957991bdc2794ed962794c4df2793ff84c793cf0077939011a79132439791209e3790a7fdc7908c9be7903b72078fe342378d9861b78d93979788ddf3d7876fbb3786eb247786804bd786073d0785c54487856b8ae7849110f78429ad87836e00b7834757f7832f8677827dbe2781e606777e740ad77e64bac77e0abc777dbf65177da519577da023477a43a687795c63e77823eeb777eeaae7764a6da771956c8771765a376f3b67a76c0a43176afffee7698ce92768dcdd076872744766bf0bb
| 6,48 => 0x7ea5b4f87e94ebdd7e9174617e4470837e3f983a7e3752d37e19c3307e179d407e17560f7e0ed74b7dfea0267df36c7a7dd595ad7dc925c47db580567d74b5837d7476067d6a680f7d62f6497d45733b7d0b4cde7d039a247cfdac897cf9493c7cf14dd67cec2eea7ce7967b7cd9c34e7cca25037cbb592a7cae61f67cadf1327c93ab877c8f01427c655bad7c5273a67c37cf807c2ab7287c25c8ff7c2137377c0a2cb57bf958167bf25c377bd770b77bc74d3c7bc575057bb614817bb496aa7b80f7d87b6dee4c7b4efe997b43faae7b33f0127afce87c7af288747ad2add07ad218617ac84f867ac45ec77ac3c41b7abdeece7a9b74c97a800f7e7a7ceb98
| 6,49 => 0x82dd88eb82dcb9eb82d41a2c82cb829382c62a7d82b503f88299d24b828f5176828610c8828072ac826bd2de826907b5822e3f298205515f81ea106a81e3ae7781dd890c81b8db2581b7ca2381ad46a981a9573d819fca7a815f5d4c810c6f0c810629f980e2399180aed7c880ae971d80aa3bfb80a18aab808f952a808d8c418088b1f9807326948069deef8062cd6080600205805a189380522dc98047b95e802f9268801d0041800ac7718008b369800550e18005438b7fddd7a57fd6d3027fd114997f654bdd7f44ad6d7f430b907f35e4667f3330be7f1b450a7f1adc0e7f13e0b17efe58077efdc0527ef523047ee9fc167ed61b6c7ebb448a7eb7ec9d
| 6,50 => 0x8620de9f86149c2f860c207186097c7185fbfdd485f75ee585cf54ad85ba325f85af57a585aadff9859a6f8e858a3dfd8587bf468583ab54857f7980857dc100857547778568818b856292938545952c8540e248853a3ec78536e36e853697fb8535f5ed84f92f8484f0dc4684e82d3f84e78b4084e2d06a84d6d59b84c4db4584c33de984b16fb784ac038e84a7e0ae848f9b3e84735dc6846b68018466b9c084649225845f3479844f2dd4844c2f8c843f8c3e843e6bff8429408e84077b1784007ff283fd2a9683e1643583db51c783da45e583d660ad83c135b9839d4cd3838987b283711fe6835592bb83316234830955648300bcd682fad93782efb587
| 6,51 => 0x8a1bd0298a1839b589fc30d989ea46ef89dc344389d7356789c6d93289b087d889a1ac31897216f3896fe9918959d2ac894a09468949c0b589452776893fd1c589397b958937fca88935600d88ff5a9388ed5b4688e463fa88de43aa88bc45ea8883d44d88817a878880683b887ffc7a885edf85884a66a5883e041f883c911588323b23882c36ab88100034880f172787f4526687eb54b687e85e7a87e2917e87db09d687d7848787bffa4687aebe4387a57d4687a04f688797ed0287969eb98782451b87731ab687611f058756041c8755684887381a3d86f0e19386c9c2bb86acf620869a59c686964b2386667ab28642ecee863788ff8634619f8632912e
| 6,52 => 0x8eb08c4e8e97a6ea8e8af2138e75ef9f8e69d2698e5255c88e4c5fab8e34fa3a8e24964b8e1ac0808e0abee88dd6d5288db68a008dacb2078da70c9f8d8783f88d7f843e8d4d530d8d4cff1a8d4b9a3d8d40cfa98d24acf58d19f3e98cf7bfbb8cd2d0da8cccd9258cb99fde8cb8ab838c9329788c63115f8c5d7bdc8c5052428c1a62ea8be9c4258be82d798bdf696a8bc8b21f8bc77f8a8b8c5e598b7131258b6f4f958b6dbe828b67645b8b5755948b54d6638b4421e88b2ded848af78d8d8af4b6ea8aefa1708aebd1098ad091c38ac0d4ce8ab949ea8ab2b1598a9c0d828a966ac48a7f13298a6e6d728a65c0038a59bb268a48066c8a25bf538a1c3258
| 6,53 => 0x92c0ad0f92afdbd4929cfd7f927c9589926c84ac925a314f92505b6a924e1f039234367c922a22c89227677a921dc3b4921d4e9d920dcb1c92067e9a91f48cfb91ec0ade91eb32ae91e41aa891cfcddf91c525e891a55c649188775a91869f4b91770f889170b6bc9168b27d915f21a3915712ce91285d149124ed30911a817f911085b1910fe42590fabe6490dce19490c2e4e290b60bc990b15e9f90b0674b90a5f8f6909ec51b909e6018907f8e9290671a5b9035d9a38fff9e518fed6f128fc4a4658fb453d38fae9ca38faa4ba28fa6140a8fa2d44f8f9bdc048f8d21408f6f685c8f6561528f4c141a8f32b03f8f21a1848f0593bb8ee72d148ecbce36
| 6,54 => 0x97c01cf097b1468197a3d6f597933646978761fd974c885d973d6ce897277f469716d2a896f4e5f196db747b96d771cb96d2595196a806d596988b72968bf8d6967bc789965b0ab99628136e961d3b3d961c005695f0377b95ef656995cb467d958106da95711c2c956bf71295678ab2954edf6f950e328a950d7149950b8ad59507b21f94fe1e6a94e9c59794e0b3d3947ec5399478a332946f59ea946e667a944d548c942d07af9422c18e9412a2b593cb4bee93c6476a93bdcab093a948169391c60c93915a3a93826e21937c0e20935947d3934233689341ec01933f57f093216566931f6736931aea5b9303751e92f2a3eb92eb3a9092e2f5d792cb17fa
| 6,55 => 0x9cf154ff9ceaf1b09ce16acf9cd72dd79cc9e3239cc327299cb7f6749ca6cff49c96285c9c818fee9c63c18b9c59f5f09beedf039bea469b9bd0f2029ba069e19b9a220f9b6515c79b1840419b12816a9af2e0ec9ae0d0369add17209ad73c5e9ad2b3339a7d48ba9a6d67e09a5ccc9d9a5596489a1c0d329a11807899f2ec9699da440999d1e06099ae6e94999f6836999253869960e63b9959c3ba9948bc569920dba29911e8cc990f5db3990e0a0c98f1070e98dd21e598d7521b98d4c7cb98be6e37989163c698801f759877b5bf98661a7898652caa985ba3c8982669b7981c7c93980d24459806b4d398040f3897fda7f297ee767a97e5c77c97d62ca4
| 6,56 => 0xa181d05ba17a5d10a14ee283a1427698a11a667ba1000d8ea0fa0bafa0e40c12a0e32b50a0c85de9a0b00b7fa0a9d222a0a133cda09fad95a094aee3a090070fa08a351da08194eba07bfe80a066e521a0534055a04a451ba023fcada01b066ca013478d9ff3644f9fe79fc29fc23ad89f8df29a9f89b6d69f6faf009f5592649f5294409f36d0359f27de349f23f7e89f22b4f99f1e29959f134d5f9f114beb9efd1fc89ee6439a9ee160e89ecb01b59e8329139e6bd7369e69390d9e57d8559e4de6149e4442d69e3c7e2b9df7dd5f9deafde49dd0ade89dc94f0f9dbd3dd99da43f529d92b1f59d8f885c9d6f38719d549e009d41bf979d3c75369d1ab0dd
| 6,57 => 0xa70d8ad2a70d276aa70110c3a6fbade4a6f6dd0da6c39a57a6b297afa66763bea6622d81a63eb547a62e39c1a62c03dba6281ccaa61f9725a6025798a5e85adba5e14451a5cdfa06a5cb050ba5c8e0baa5b6c45ea59ca28fa58fea0ca5819027a578804ea57324aea56f3bc3a54b797ca52b9790a514b3a0a4e16837a497fa53a48b4079a47e0a4da4629519a4538615a43d0b02a40e73d8a3d4d487a3c25231a3b90518a3af8735a3a3d84fa35f8dfba345ac48a341e7c7a334756ba32dfca8a32c189ba324ec22a320f1fea3165187a2d824e8a2d49d46a2d0d70da2b01875a277d1e4a26c9cf4a235c8c7a2306b07a22680cfa1c3ad9ba1bbd8c2a198aec1
| 6,58 => 0xac2c7639ac0b4678ab9750e3ab850778ab47b934ab22307eab03ae52aaf74a0aaaf5cea5aacdbb11aaccbf76aac87fbbaabaf167aab874b1aab02dfdaaac500aaaaa0e90aa7bdd39aa694093aa447e6eaa421283aa27f512aa15df6da9fca484a9eb7132a9e36beca9c16932a9ba75d1a98ee98ba9893537a980ab9aa9759ad6a95e56a2a934f5b0a924e410a92241ffa8f0336ea8ec0802a8e5d0a0a8b86188a886090ba876ed06a85ff678a859d0d3a851402fa82e9cdca81b81a5a8027e43a7ed453ba7ecc451a7df3793a7d5b330a7b0def9a7a859dda7a2a96ba78d85bea7594f53a7457979a7422ce6a73a2df1a738b53ea735ed92a73111c2a713c0b7
| 6,59 => 0xb1f313ddb1f0eb60b1cf474db1a1579fb197fcc9b186c451b186ace3b14e2251b1491735b1291f32b11e0128b1171c77b0edcd62b0a02997b093c3c2b074aea2b06197a3b02f3b95afe675b4afdce879afc68b48afbcedbdafa1fd30af613bfeaf5ee644af4b69a2af44f63eaf08268baee449f7aed791f7aed38e32aecdb007aecb19b9aea35b91ae853a78ae8107d2ae721472ae71d2a3ae6e81b6ae64ce71ae4db378ae46cacaae4680e1ae239e89ae22e1b1ae08d6f4ae022e71adf0e6e5add7ae7ead89c106ad820de5ad4b41bdad4a7b45ad359dc0ad1fded9ad0ea42fad05e9a2acf36bb2acecc1efacc1256aacb83a5cacaf8645ac973483ac532b82
| 6,60 => 0xb83b3f0bb836d166b803488eb7f753e5b7c077fcb793dc83b7671b86b7609ae5b72d8eddb72a1a64b6c2c012b6b54a07b6987d8db688cf79b6579ccdb637e478b6263af6b624543fb618849cb5f79adbb5e437b9b5cfc172b5b87d83b59451b5b5804577b558dc55b53c63e5b529b9ddb52203e2b5205fa0b4fb100cb4f8a0c7b4f667b0b4ec0951b4e792c3b4a508aab4790d31b4748b72b46426a7b4467661b42a57c1b40954fab3e363e1b3b37737b3aa9f5fb38c2828b38bd5a6b3880c0db3870157b361d625b35a3433b350b33db3415323b32c381bb32ae7b2b2f27eadb2eaf25bb2e20dc1b2d4ef32b2a49ba7b2a1c6c7b27ce81ab22ae6c9b1f69479
| 6,61 => 0xc0c096efc0982c49c08b73f5c04a57f2c03e70b6c018976fc018724fbf84184fbf83d0c9bf79d402bf216456beed291fbee8c44bbecd7c8fbe593377be367940be335c26be2cef18be2b2b22be09c903be004680bd8c6778bd4761c4bd020f36bcf336bfbceec15dbce40a7fbcd206b0bcbcb44dbc8f891fbc8ba65cbc55d675bc37e1c0bc35ad48bc246642bbe7d622bbd9744abb8cff9fbb7ebafcbb7416b7bb5bc9c1bb566edebb52430fbb31c4a7bafd1255bab59eabbaa2dd97ba525eeaba4390b2b9d99063b9a81c11b99f30b4b97eba77b9680faeb95b3c67b9284c2ab90d2d3db8a66e49b894534bb889a0e2b8784a9bb864299bb85c1afdb8531572
| 6,62 => 0xc924b952c90f32e0c8dcde67c8b07438c859d260c83551fbc82f526dc7f04971c7e637e2c7d69e3cc7a265dfc78d1b5dc78cd298c77d5515c76b20b9c7098922c7064cddc6ee694fc6de2ee2c6b257a9c669615bc662d422c64c7bcfc61c5dc1c5f6028fc5c9dd0ac5bd0b65c5b12e1fc5b0ca87c56088b7c51a6b39c513a4edc4fe07cec4f79644c4d17d00c4cad47bc49849a4c4716049c43bce22c3f83bb5c38e3ce0c33f5f56c3362932c3330e18c320f501c3209a7ac311579ec2e7c393c2dae308c2d0a083c2975bbfc28a4774c2572d20c24b38b3c20bfaccc1d5f59dc1ce500bc192bd59c165909fc143c10ec1074fafc0e9a690c0e4df3fc0c569da
| 6,63 => 0xd1484aded1162116d0fd4006d0b32341d093e95fd08808f3d0775110d00b6b98cff9c14fcfcd1050cfb80d5acf949b3bcf7324a0cf6636dccf2f123fcf2b627ccf169b5ccee1d9fbceadb2b8cea5645ccea19458ce11052cce093915cdffa71bcddff9a1cddad340cdb7371fcd93a14ccd66743acd3b8b2ccd36c4aacd312986ccb7ddb4cc56fef6cc05cff3cbf70573cbb9e0f6cbb4fe55cb906d23cb3e4571cb349439cb21c4f3cb212ee5cb1b19aecaf18aa3cadd3263cad296e2cad10cd5cabcee94cab9bb3eca98e910ca804b54ca7ad78cca676673ca2fcd6cca28ad84c9d081c8c9bf7afac9b3747cc96eba5cc96a4c63c94f858cc93c497bc92bcb41
| 6,64 => 0xdcc3d6aedcb72926dc8d0165dc8007c0dc0cb1e5dc04b0a3dbf4253ddbcb958cdb728d45db574f78db4de033dad5a2f9dabc17b2da9fcfdcda8fea7fda7caa06da41fe6bd9fd7c70d9da7f04d9d845b6d9d1b6a3d91dc9c1d880c61ad8517245d8280b1ed7b2b270d7a79c78d7745de4d74b924fd736edc3d6b45949d69e7b8ed66538a8d63b32fdd627e8d5d624d828d6247a60d60f70f1d5e2d578d56bc055d55657a7d54f16bdd53fd52cd5354fdfd53348c8d518972bd4f284f9d46d363ad45e7176d44c28aad41eb094d3fb723fd3cc3f30d398669cd38e9142d32581bbd314be9cd2d237f1d2a5098cd25d192ad251439bd214801ed19304ead18c43b8
| 6,65 => 0xeda94f31ed9ba966ed7afa0ced11bd31ec771a0fec6d0020ec5c84dbeb6df756eb6ba8ceeb414265eb0c9980ead8f502e98d6391e96e80f2e95b1a16e92360c5e85b1d20e80d39aee80045ffe7b3d931e77d3c42e73a42f1e623fbace5ec7682e5890e14e5804c8ae569a84ae4de0612e49a30c9e4816542e44186c7e3f57196e3f39958e3eaf0b3e3dadf3ae3247043e30c5b37e238e0bde217f693e1f6b01be1eb3401e1c2cdb4e16fedf6e13d2e50e0dc9cb5e0be8ce3e0b8bd05e093ebf4e04b00d6e0144fe2e00aee4fdf6a0345dec8253fde451699de406bffde0aa252ddfe81f2ddec68c9dde79314ddab5b82dd9a0fa9dd42600add40c0ccdd10eaea
| 6,66 => 0xfe722358fc2328cafac160a6f9f46ccaf999485af7f3418ef7e4ff2ff78f3506f76277a3f6bf8834f5c5317ef58dd8c5f50a052bf505302af49f9957f496cc22f47bab48f3477720f2d4840ef2a74242f27d4f31f1d3bd76f183e618f15cfc84f14a8e41f14a7e25f14242ecf133e435f00ca879efffb2d7ef7532f2ee47171a
| 7,0 => 0xfcfa7100fca0ab00f7a52e00f0810800eed02a00edb6af00e9796100e64bab00e1433b00e12bc500dde69d00db1e7000dadab500d5415100d4bd8b00d2938000d1f0a400cc549400cbeb6600cafd5300c0984600bebd0800b89ea500b8726200b3707000b0448a00ad31de0098059f009618170094e19600913d6e008e7be700899d4c00890b97008251cd00819cd300802efb0072437800718f1e006f2f34006e40b400686efd0063834c006240db00621e0600516037004e9f3b004d9c9d0049ff6a0042c08d003eace1003d8474003084fa00246dd0002036cd001e1d3a001816f00011daaa0011af76000fb09d000d1fef00049da00003c9500003a938
| 7,1 => 0x22d8d13022c7d87022afd0302253a1402217f42021a6ad002163fe402115414020e5ab2020875da01fb5f3701f9b11e01f8477601f4470601f431a401f2c2a901e0416801de46fe01d8121501d7bae301d0390601cfcad401c5802701be7e5101b9971e01b88c4b01ac66bc01a33d0601a2c55c019b3b2d018c534f018788c601802705017d681f01766e390171662a016f8b8b016d9e610169b8bc0164bc34016294b0015f48a5015b50e1014b024e0143ab39013fe610013f2f2b013e8a06012f53f2012db3be012764660126542401204d70011ec3c70118c4f301174c1401171bce0116882b01158ee401114130010ded6e010c27e40106f7660106b3c5
| 7,2 => 0x37d6448037bc7ef0378953303737f59037245cb036f7be1036f63f4036ebc2e03699952035f729d035e450a035d7fb9034f4c67034e2e8103479ac80346b88a03452774034407cc0342ecb70339cfb50336e7c803343ff60333774f032eb74c0324090e031da7320314d416031498db03118ff1030c4f2802faca6202f51e5702ef73b002ed6df502de5de102de272d02dbc7c202d9ac5402d5e0cb02d31dd902cff4e302cc347602cbac6802c18bff02bec9a802b9afcc02b7c73f02af525802ac39df02a91ce602a68e2a029c5efd029b261c0299f3ed028bbf30028a4b8202842a9c027e30470277e15e026b5ac8025f04ff02562bf1024dafec0245894f
| 7,3 => 0x4b1d4ff04b02f3c04a9958404a865bd04a6d54304a1e6b904a1e05e049c954b049a82ce04972f4304966a2e0495db0f049144d10478064b047631bf046a192f0464318004622889045f5ff3045cd86b045c204a045bae75045a5ec0045685ea044658500445e9690443f52204253bac041157af0410ef60040db5c40408ff5103f7c8d803f77b1803f720cb03f1c0c803ecc70403ebbff403e4104e03e27f9203de975403dbf20603d600a903d57efe03d2484c03d1446503cdb24303cbb1da03c8a6f503c1230c03b929b903b8156403b681dc03b5c4ec03b42d5403b1cfaf03aee87803aeda3f03ad726303a9cac603a4711a039faebd039045880386a1ec
| 7,4 => 0x5dc5d5605d65a3c05cf8d7305c56d7d05c3a4f105bf008e05b48c5605ac4f4d05a7bd3705a3e51505a2c2c505a16122059f751d059dcff7059c5f8b059530f605931c1f058f7d33058318a9058316b90575b74a05623d7d0555bcf90554b141055249e5054dd9790548a2820546c42b053b1bc5053a5228052f07f5052dde06052d3559052d13e2052ae2c1052aa7d5051b9cf80511a3ba051016e705100a8a050e35c704ff97d304fef14904fa811f04f8fee104f4e8d304f4d08b04f3376104f28d2c04ed836604ecf4a204eb74fc04ea0ed804e886d504e606e304d5207404d4b8f804d41daf04d3a58804cf27f204c59c7d04c3b3ed04bf672a04b6c602
| 7,5 => 0x70d12ca070c9eda0705a0fa0704944f06ffd44c06fe813406fd904006fcc76b06ebec4006e7a80b06df0f2006ce21ac06cb65ce06caf6b706c99faf06c80e0506c3c7ca06bd2d5106bcd5ac06bafdc606b6969d06b6080206ad8a8e0686e6f9068287c1067d403d066ef84b066cab4b0668204a066754b706610bad06606903065f785f065c8648065ba47606592feb065628cf06551f83065218c5064c1447064a759a06479769063c988b06308617062d4ee906288bbc0620ccc3061f3317061be7590617f6c10615a54e060974e70606333f06009ba205f958d205f2045705f0f68a05ee16b505e9bec105e57e7905e3771705e2ff4305e083bd05dd3ad1
| 7,6 => 0x84e0f6c084b752c08487d5b083613930836013e0831c41a0830e0aa082bafae0828e2e60827c8330824f37e0824b370082297c2081c81550818460d08139a5608114e70080c2b2f0807a49808065e6207f6583c07f512a807f41d0e07f1b02b07f19e0a07edf72907ec483107eb812d07ccaad707cc25b307c9ed0307bb448c07ba760b07b05c8f07a7e8a907a3f1f707a2ab4e078fb72a078e8cb9078bc70c07873f37077dfc9a077bf4c40777e6620774930b0772582d076aa0120766119507657c830758594307583a360757bbb9074105ae073c45ab073a61ec0739be8b0735968607303ac8072baeb007293cdd0723de8a07230c8807169cee07154dd2
| 7,7 => 0x9ae29b009add65609a4987a09a48951099e6e53099475fd09854aed09844a96097457920967067a096227bb096189590956d74009551b7d0954397f09471a53093dca46093d85d2091cbc2e091b8bc00913977c0912af2a09088875090845790906470308fed0bd08f2721808f0699f08e8b18408e7281608e3867308db0d6408d95c8208d4059c08d33ffd08d2103b08cf1c9f08bc1f7508bbc98b08b5f41c08b4c66108aa7c5a08a5c0d708a58eb1089c72fc089a28710896e36e08907df8088cf858088b852608889b48088697bf08862047087f582c087c11a1086e3579086a70460868e8a10861f5ae0861a4f9085f2a6c0857fd9b08548ef608534507
| 7,8 => 0xaddf0940adbdd930ad1e1720ace49f40aca8a370ac1cbca0ac0125e0abec8ad0ab1b7ea0ab011880aadf87b0aaaac4f0a9c74c40a9610df0a949abd0a83b9960a79b7760a76fb9e0a71287c0a6dab2c0a6b5c610a6403660a6210150a60a8140a5ddf480a5aead70a57c0720a51980c0a4ee56b0a4e19240a4a90590a4a18bb0a216de90a20c1430a0989d60a0875cb0a0645ef0a05df540a0542ea09feca3f09fc4ffd09f932c109f87c6709f77eeb09f6173709f35ac009f19a2609f11c9909f0823109ee4b7a09e5f47109dd1bd209d967a609d5830f09d0625909ce1f8c09cd1df909ccc80009cabb5709c85ecb09c5396909c3067309bd43c409bcf2a7
| 7,9 => 0xc3b73570c3673050c3633920c34e1740c30a48b0c3056d40c2f9ea30c2090c10c2081710c1c48e50c1b6c7a0c1b24be0c186d640c0614170c040bf40bfd25d70bf6691e0bf30bca0bf2e6f20be9cd870be94a340be4f7330be214d80bde07bf0bd876310bcfed520bcb75b50bc7bf8a0bc5ffa10bbe7f6a0bbcc0ac0bba340a0bb781280bb072510ba9855a0ba5f7720b9d3fba0b9b48830b8fda230b8d01030b8c084b0b8995a10b6c5edf0b6b9e390b5707ac0b5033680b4fa16c0b46da810b43bb360b374d8a0b365d380b321ba20b2bfe030b24ad510b243c690b22dc310b0acb9e0aff48010aff47db0afed2d10afc678d0afaef2a0ae773c10ae02e40
| 7,10 => 0xd6ac3b90d6a8a9c0d68003b0d53ae0a0d49ca180d4907d80d471b780d4516610d42a98d0d41ecc50d3fd7420d399d860d387c580d363c860d30ee800d303bab0d2dbda10d2d9d070d2432090d2388f40d236be10d1d3cac0d17aa9b0d07644a0d043f220d00d9910cefa5c60ce69cab0ce0fd830cd9ce7b0cd97a100cd8590f0cd60d1e0ccd18920cc94fdd0cc341610cc1cca80cbf39340cbe0f3f0cb8b44a0cb6c9ba0cb426850caf63e40ca4617c0ca419400ca24ddb0c9e0c570c9b3c240c999bbf0c9777d00c94b15a0c946c110c841de40c7529da0c6e61d90c6cc1100c6a959c0c619af80c563a950c4fb7de0c484d720c4338620c419ecb0c3c3b7a
| 7,11 => 0xe6b3dbb0e61f5c40e5d64cd0e5b89550e5add560e5605b70e5392c10e4e24ce0e4d8adb0e48ed730e47cb070e4723bc0e44ef7b0e4257800e4248be0e31ca120e3182570e3097fc0e3068d30e302cdb0e25df330e20fc6f0e20a6dc0e0cd48b0dfae6090df4ee020df321420df077930dee64fe0debe96e0dea18480de8cd0e0de68b020ddd4e0f0dd7a8f80dd6ffd50dd2dfdd0dd185780dc1e6a20dc0c3750dbf96df0dbf41ce0db9ad740db82a2b0db7dec40db7a5250db7560e0db514e70daf56ac0dae9d1d0dacafa80da42bf10d9f27ab0d9f09640d9b9fc00d8654aa0d7f72250d7c48a10d786edc0d76d34e0d74e4220d703e490d6e3c080d6d7a1b
| 7,12 => 0xf7eb5840f7a07830f791cfc0f73ef610f72efd10f72a1c60f71a0280f57722f0f44ce520f3bdcf40f3aa6730f3637f20f35403c0f34806e0f336d9a0f2c6f780f2c33d90f2883480f2816aa0f261e7f0f2276700f1704d90f164b430f159f5c0f0a86200f07b3580ef29e010ef15c3d0ef1446b0ee77f870ee511e50edbe2950ed505f00ed21be90ec4c6160ec4bb570ec0687f0ebec8270eb8dad60eb8d6ca0ea906110ea473e30ea2ddf70e9dd3830e9957fd0e960ce50e9372510e8e22990e8c7e830e845da90e8174910e8147e70e813ea10e8080130e7eb0b60e7cfcf30e78a6ed0e78509d0e77539e0e726f5b0e721b760e7073900e6f3ffa0e6c94b2
| 7,13 => 0x10b1421810afa3de10af2cb210abd57e109babc9109a0be31098fbe31095f5c91095100a10936629108eaaa6108e8f76108c837010821dde1081b3fa108194ab1081397c1077815210757916107524b21073bffe107145be106a6d3f10622d78106075f8105f492a105f057e10563479104f8d86104c1b68104542b310439aad104392d4103ca4e2103bf860103b0ff31039b31e102b509d1017d6d810102c6f100f8e731007d60e10077fc5100689840fefbccc0feeb2b40fed88290fe857410fd469ed0fd3dda00fd184520fd016280fbae6390fb948080faf93c90faae4270fa9859d0fa14af20f9670e50f9572540f9456190f88297b0f86f0a20f856b0b
| 7,14 => 0x11d669a011d662b611d1a2fc11cd267411c0502111bddc3a11ba01a911b7de8611b5fee511b3df4c11b3b58511b2678911b07f5d11aae4c011a69deb11a4ab63119eb0c41190f9e8118f3de4118b8392118aa88d118806751183dec21178ecbd1174304111717b1b11717894116f3bb2115eb38e115b6ae8114f123311442c2e113ac2cd11316f8a11311753112d5ef4111da63b111882611117890c111615ad1114b411110e7168110ca5c5110afd641106674410febd7a10fd429910faa6ab10f135a310f0a17210e9f31210e75cda10e7367e10e371c310e2bc1c10d6cf5310d56d4210d1757010d0d9bf10cc454010c736dc10c5701910c3727310b16818
| 7,15 => 0x12eaf67d12ea3bc112e055e212daf80012d6f32f12d5054012d2c64012d2787512bbfe9912b7a9cf12b6b43d12b3a2db12aec42e12a8cdfc12a70895129e0f19128def8f12828fe812813b5f127e8d43127ce7311276e6411274bf23127359311271c5261270c9ad126fd24012659c6a1255eb6e12547ff9124bbdc1124ac2c91249b5a01245136712445edc123f47b7123ceaea1235a67012344ea612332e3a12320347122746c71226584a1223607d1218dd3412180e9a121804421216006212127c391210f6be12089c8312021e811200ca1911fb392611f9c87311f8be1711f5585111f0a25a11f050ab11e7002f11e6fdd011e6939011ded31511db2223
| 7,16 => 0x14525716144a1d4e1449dc9b1448a7d0143f3cce1430ac33142a703c1420a06714112d66140fcf1713ff279513fd4b2b13fc2cf613fa7b3d13f6d43413f20bbc13f1fc5b13f078fa13eff8ad13e4dc7313d6e09813c9e62713c0d9cc13bc575a13bb6bc513ba4b2f13b380ff13a23fdc139edb5413979261138f9cbc138f73db138f5f65138eaed3138e4bb2138a9ade1386282b1375ffb6136b1c111366e65c1366b3231360ae8213598c841356be05134cb5a61347d6221346f34a13435afb1342ce9b133dac071336e6191330b5bd132e2779132a6a20131ee501131d605613168cf1130f60aa130617e71301c42f13003eb512fa74ba12f59d2f12f21db0
| 7,17 => 0x15b0b81715ad1d6215ab912515a6a85715a3fec315a1bab8159f733415998330158e10b11585bce6157c5a6e15719840155f5df9154d25ed154473141542d87515413cf7153071071527cb591522b263151d21f7151a14dd15152300150cd01d150b2550150984b41503918b1502ef251502a87a1501cc9914fa961014ece45f14e8ec1514e094cd14de4a0f14c96d4814c84e4914c7118014c58a1314c4e5f114ba5b1114b7413c14b5bbbb14af349614a3972d14a1a25e14a18620149c4b6e1495c77d1492dd5a148d21dd148946bf1488c42014861b4f147ec1091479969a14790e34147741ce14765399146fd443145deccb145d9ec0145c9c47145b4aba
| 7,18 => 0x16f8d13916f7b21f16f6b4be16f60fa916ee0c8c16ec8a5916e6362016dcd36816d63a0e16cf437816cae8bd16c1950a16bd1d7b169f6222169be8a216984b6f168d097a168c5b7b168b878e1682e2c516812e7916794cc3167861ff1675c33f1671d921166ace211664ee2c165f8d9d16572b2f1656dbc0165544b61650c9a0164ed428164c7370164753a5163951e01637c53216329ab7162d16bd162a89311626ed8a162210d616081b561607bc8316056d9a160019d215fdab1b15f8b27215f38e7415f2e9b915ea9f3c15e5bc9715e496de15d604be15cfb77915cc9c2f15cb4b5e15c3a87315c2b80115bbc1b615b8d0f615b79f2c15b4ee0115b3b780
| 7,19 => 0x188cbe0618859f2418846888187902061876a1f218664b3a1860d443185cfa2318576ebd185684bc1848362818454e7118440b0b182f7f1e182b42671823f5cd1818b602180d556b18088afc180867d51807dbfe180403f018026f6617fd2a9a17f4011717e4352517e0f2ce17df2d1717d6b33617d5452717c597fa17c3c5da17b6b67c17ab80d817a3c35c178f9288178e2e7c178a8f711782d01b1780f23a177b4c77176dd787176d9425176989c6175efb36175df63e175ca49517562a5c1755ecd51751cb1d174d7ce217483376174279c5173ed1cd172f3041172ae6ed172a9aed171e735417131cf017105a6b170d53b1170572b21702f8b616fc3ebd
| 7,20 => 0x19decd6b19dd313619d2bb2019c05c1619bfe12119b9c17a19b1c40919ab93d5199f9cc61998b2a819931cf11983076a1964ec1e1961a238195a76231955cf6919543917194d70b61943f920194367b119405d5919397251192fc54a192e7666192bccc9192b5e31192aa128192975611927d53b19236e0919232849191e45cc191c346a191096b2190e9ad4190ce63e190c6a6a190787c11905665b18fd00f218f88b3718f718cc18f4ce1118f3177618f1388d18f0ea8218e7e86018db6c2d18dae7bd18d98b4118c8ad0818c1f1b218bc75be18bb68f018ba635018b9b6c018b4859c18af799618ae93ee18a957c618a7174a18a307fe189ff867189628dc
| 7,21 => 0x1b5e59151b5e03d91b5ccd581b594f6c1b54902e1b50958f1b5028771b31b89c1b2e028e1b2dbcf81b280e7d1b2668f51b1c893f1b166afb1b1035161b01d52d1af5fafa1af59fc21af5660d1af209b01aebeb081ae66a5c1ae61fd61ae203731ad78d511ad41d391ad3d2561ad36b7c1ac5c4741ac198af1abd2f5f1ab867851ab799291aaa835a1aa2da841a9e9e381a981a5c1a97d5a21a90e7e11a8e57161a88d6d21a8806e41a7ccff91a6444471a5d7f281a5d03261a5428cb1a5044f51a4a9bf81a41bfbd1a41663e1a3ae1121a3808e01a3145211a29cf281a227f4e1a210dc91a0cf0411a075cbf1a046c1f19f9dafa19ebf1ee19e36a1719df753f
| 7,22 => 0x1cc97e9c1cc7e60d1cc47a7f1cc0b8791cc0b4641cbc32c81cb93fc11cb604761cab9af51ca5dfbd1ca4fbb21c9e1e801c9923021c942cf41c7eabca1c7c60cb1c7bbdef1c7a9abb1c74cd831c6b97541c56c6d21c43db291c4266871c3a65f81c34d3e71c316ae51c25358f1c21d2251c1c8dc31c1a18871c166c851c156e141c1534301c08cf581c0190dd1c00a93d1bfb8c611bf5ef471bf5bd741bf147891becb90c1be0d5e81bde41351bddb7791bd40bc41bd14ff71bcedfca1bc8aede1bc7ab161bc699571bc125ed1bbf1b021bbe6c9e1bbc472e1bb244581bb23f8a1bb1beb61b9d8f031b9d4ac01b98d3491b864d541b7981e21b6269201b625bd9
| 7,23 => 0x1e09c3471e039e681df7a9ab1df336491dea52581de9b53c1ddee4181dd34d471dd039221dba6ba61db7a0621db738f51db164c91dae71411dadf47d1dac13b01da9bf2b1da906221da5604a1da431091d9983fa1d9314d01d8c6cb61d8b93761d85a9131d825a591d79aaa01d78bfe41d6b47c11d67b0bc1d624e221d61dfbf1d5bb8041d5a20f81d57f1461d3fcd201d3c0ca81d390e751d34752e1d3473cf1d335b0c1d3315911d2f4f4e1d2cb2e01d27be171d21512e1d19d1f41d0f7dbb1d0d36981d0becce1d0912ba1cfacd2c1cf438c01ce89d251cdfc9251cdf625b1cdcc02b1cdb99421cdb366d1cd5abc21cd508101cd0537d1ccd64261ccad269
| 7,24 => 0x1f2388381f18dabe1f165ac41f143dca1f0ee03f1f0edb411f0e66cb1f0335351efeb0441efdfa1d1efcc3671efa244a1ef8d40e1ef642021ef187d21ee4f8731ee2745a1ede67e91edd7e481ed8db221ed461381ed0eb131eb9ac8a1eb642e41eb3a2151eb348661eaf835c1eaebd611eaa1d8f1ea18f461e9d61261e950c481e90d2181e8f0e611e8963201e80db3c1e7e4c651e7c95ca1e78b3581e7730b61e7663501e75a5831e7121d31e6e18b51e6dac301e6c839a1e6bb9411e627d821e6205351e61b72a1e58bc661e4c6c0f1e3a8dad1e347dcd1e334a8a1e30c4541e2ac8e91e292f551e2556321e1da9f61e1c5c4f1e1754e81e1676b81e13cbbd
| 7,25 => 0x20ba009c20b8af9c20b7e53020ae233420addd2b20ac43e620abc94120aaeb0520a991e120a6771e20a2f05c2096a36a208c4a2620882a0620790b0220708725206d65e3206d2082206c7800206aae872047f45720426246203852dd202c6d4b202b82a2202a5a3d202a4334200b82f82008fef31fffd6d91ffcea381ff184381fe40cc61fdb41f71fd7e4821fd1c7411fcfba801fce6b641fcdaad41fc21fae1fb072971fadcd7d1fabbd391fa11d1d1f9c11ed1f924dfe1f8ebdf21f883b851f8259181f824bc41f7cacb31f6d6f4c1f63a2f21f6284bd1f57a0471f540dce1f4ae4eb1f42e4631f2fac151f2c1d421f2b7df11f2b661e1f27e8b41f24b53e
| 7,26 => 0x21f5f31121f1d2de21ef497b21eda8a121ec71e921e071be21ded7c021d2ae2921d0983721ce99a821cc5ea321c98bd821c8aef721c49ce821c08a1121b981b221b7bace21b780d521b17c2321b0817821ab377b2190827d218fa942218f2ab4218d1a792180d15e217f42e0217ef423217cb71c216acce3216a106e21672fd3215f10ac215e1121215c22e421552ee8214dd0f021448583214231262136b30f2131c09a212b38fc212111ab211fb185211b73472119a2d22117b5912111a5cf210bbd09210ac55b21083d9820fd29f320f54f3b20ead84420ea4e8a20e41f7320e1203920dd555420dc4df420d6dd2d20cd293c20c6be8620c1ea8320ba4cee
| 7,27 => 0x23636afe235a9bd523598d47235752e1235674ac233787ab2335ff4f23311f36232e1e9e232dfff4232b9cfc231e20e723163c87230a51c622f9486322f409e422f1592f22df3f3622d9ceba22d789a122d54d9222d3c7cb22cf94ea22cf675f22cf5d2622cae42f22c20f6922c1c5d322be23fe22b8e27c22a9406722a86e1b22a55f2a22a2a1b322a09f27229b1842228e1b36227cca572278c793227512eb22693c9a2268f377226344152259e5ee2257524222543b6b22514e72224c82f822426b54224134f3223f7ab6223ef57a223c5634223be7712238ac0c2238833222263ac6222247372220b7af221a5584221716da2213677b2206199c2203a10f
| 7,28 => 0x24cdcb1624cc601924cc414f24bc8cf424bbb19324b0524424ae715424a81a4724a7b1d124a0cfdb249c32c62494b35d248d9fc4248abaa32480b457247f4034247b67a2247a51992477b0f2247792d024723b842466efb6246060da245b50182459dcad24581b1f2455be072442a38d24366b052434df7f243215e92428cf53241a4d98241802c42415c0fd2414211c240930e92405538324024d6c23f24a2223e6f8e923dcd99223dbf9c323d99c7323cc726c23cae59923c85f3123c0c07923be73b223bc72d223b5c30f23aa5171239fdc5d239df7da239dad71239bea552396cfdf238c05482389f6a4238275a6237c0cd723708944236b4ef0236a1208
| 7,29 => 0x26386f68263655d6262473c9260fe91f260eb29e260a2f5e2608cfea2605f6c026055f082604fb9126003b8e25fc22d525f8687625f41cc925f25c0025eee6e125eafa3025dd85ae25d0b15425cecb1b25cd90ff25c4d99425bd244725bc51fe25b471d825b041f825afe22325aca6a825aa32c625a7455b25a00c11259fc483259e10dc259c221b25956818258bae7325896c582582408c25759e3d25675fd8256434e72562180f2561a112255fb0bc2556ebf02547bfaf2525db282525d8c92510f781250e0b25250d6361250ca549250ac3502505251b25031aa824fa274324f8721d24f6964124f5f23024eda4b024e5422e24dad8a724d706a424cdf62d
| 7,30 => 0x2791dd79278910122785e28b2785662927840832277d036b277bf34827741d83276d0755276ccb4e2764d99a2763e9512762549a27617c50275226b527514c9b274d375327487e80272f75732723d64c2720f3cc270efe23270c10172701984326f26e7326f0b87126ec2aec26e379b426dfab0726dd1cfb26db8fc626cf1e2e26c8df3626c7d0bc26bed87026b7d7eb26b6fe8f26afb98d26af88bf26a9b3ee26a70340269ff967269a13e92695fc802683dd5e2682ee3b2682740c2680b412267d9caa267838b5267653a1266db645266c511e266a5e33265d7a00265d0a2d265c91d9265938e02653cdeb264e0d0d264dd9c1264b9ff0264777592645ea86
| 7,31 => 0x28b6ac0f28b5127c28b4598a28b3f15128afa85528a6b96728a3e17f28a111b5289f5936289d6ed62899894e2898b8722880c84e287ef0eb287ab21b2872c8bd28717a16286f42d728687f34286832dc2864f1db2863f662285c1c49284fb1d3284b0c502849400a2848f5d928481b8228427f8c2837e09e28327722282e041d2829770c28293a1328250d04281543e72812256f280f8901280591f52803c1fb280265d32800681a280007e027ef558427ea424827e2045227de638c27d74a5227d7222527d63bf627d57cbc27d4063027d3dce127ce4ed827cd8b4727bcab5027bc65c727b7de3127b6566827b3381e27acbb2527aae75927a978b427a0b368
| 7,32 => 0x2a4a63952a44f4a52a42ea692a40a4532a36b0fb2a368d182a2ef4c92a2bb7e72a26a5c52a1af14e2a10d5ef2a0df16e2a09492729faad4129f1b16229f0cd8b29e9f31929e6d21429de028829db4e0e29d911f229d3c76b29d39d5229d0fea229d06e3929c8f52c29c89ca129c8324b29be421b29bd336229b6e35629b16c9d29a46a3929a2412a298ac0682982d0592974e84f296b91d02969642a29687b3729607c1529561815293c91742939dd5d29337b18292a30fa29296a6e2928153e292371d7291f21ff291d349c2916bbe52915db972913fc4b2913828d28f8c4d328f1911428d87eed28d85e2928ce3e1b28c8b06b28c6294c28c497df28c1ba39
| 7,33 => 0x2bea98b52be7c6252be3241c2be1aa992bb6c70a2ba762f52ba49bea2ba47e022ba3e4cc2b931e8e2b8e1f492b8d20572b8981a72b8527382b839b572b790f352b621fca2b62023a2b5fdec02b5cd04b2b5bc9532b5268942b4bea352b4864262b4851c32b4765f52b4729f82b46303a2b39283d2b36fff82b36bcfa2b367d822b306a192b30072a2b2613382b205f982b1c93cd2b14f4042b1283942b1109472b090c072b01a7932afa29752afa17da2ae2acfa2ad583802ad57b9f2acedd912acd1d052aba27702aaecbcb2aad87c62a8478b12a81deb02a78be512a75836c2a7452272a725baa2a66be4b2a6257dd2a61736a2a5f85e72a5c60352a4d6d5b
| 7,34 => 0x2d8c0e342d8521242d78f8262d69b6532d680ebe2d6133f32d5c631b2d4d5d662d461a362d4141ca2d4106eb2d3cbc0f2d3802a22d36f4c62d2467072d240b142d215fe12d1e64792d1accf22d198fd22d1269ce2d0ff8912d0eb7fd2d0d37202d0cff292cfdcb072cf9c51f2ce799b52ce5365c2ce27cbb2cd6e2142ccb29fa2cc8c9be2cc67b172cc37dc22cb9ff2f2cb964ca2cb6fddd2caa12b82ca677922ca57fb82c9f5d792c9c217b2c9368f22c8ef5e22c8e83752c7d8dd02c7bc1512c7295082c7166bf2c6d02f72c6004bd2c5be4fd2c5335722c360a142c3406da2c2606c52c1eca3a2c05d0d62c0498ca2bfd19bb2bfc78f32bf6c3792bed9f2e
| 7,35 => 0x2f04b0c62f027df32f00fca22f0086ce2edee5c62edbbb052ed93bc32ed080ea2ecc9a922eca7f672ec0e3872ebdb1af2eb0caee2eaf6eed2eaa773f2e95197a2e81bdec2e7f9db72e7da6f22e7d116f2e7a70322e774e922e7189342e6cd6282e56cb842e517b382e38011d2e3775352e34f6382e2e15e32e2781522e2545552e2401962e18e0932e1657ae2e1265272e0f49e62e07243d2e0459432dfb0ae72df747c62df6d8e12df255e22de85afd2de508d72de23dbf2dde1bf12ddc1e842dda41262dcf78dd2dcb1ce62dc7478b2dc0f6312dbeed812dbe28542dbc88932db7235f2db4a51c2db2cbb62dac37ad2da0693b2d9ab3c92d99ffaa2d92d8a8
| 7,36 => 0x303f7561303c251f303586a630306730302ed09830288e54302824583026f46f3024c648301d6632301c1f69301bd7aa301b21fd3013985e3007e2c130069a742ffcc90c2ff50d362ff48c252ff2d51a2ff262222fede3322fed4c3a2fe03eb12fdea9cd2fdc88562fcb50102fca7f322fca7d0e2fc071892fbd22002faeb7832fad9b732fab52bd2f9f99002f9e9cd42f9b8b132f9a303a2f954ca62f8d75d52f89a14c2f7fb05c2f74e0802f6d294a2f69fb642f68d5412f61a4a72f5e9e502f5b762f2f5a79cd2f57c43f2f56b7a22f525c8a2f3f0efc2f3459b82f3250042f31983c2f1b52e02f1a13842f16d20f2f16bd7f2f1557a92f13c25f2f135893
| 7,37 => 0x31d60bc831d5449431d4da6031c8b18d31c1879731bb0d6731b9c60c31adce4b31ad54f131a894ee31a38bda31a27bb731a0d297319a22a1319970a53190d76f318ff1ea318b86b131894f88317e05d4317cb267317be9b7316e23cc316c238f315d3f02315d3566315baf87315a392c31585f4a31583b8331500fe3313f4259313aedbb312f83a33120ca5b3120a967311cb8983116222a310db6493107c69531041ecf3102656630fa166930f58a2830cc98a230c6d37730b8403030b6a5a330b3e7dc30ada11e30aa41e730aa22ba30a7a425309b2bd3309761e8309131683087c6cb3084bb223074056f30700186306e84943057808c304d245a30492c7d
| 7,38 => 0x3353a220334d8aca3347e2c4333aeb7b333912d63330835b332c38f43327a1e33322435f3322086033187a8f330c36553307e32533071d853304f3dc32ffb65732ff5acf32fd6fe432faabed32f4a0ec32f3925b32ef511132ed980d32e914dd32e8ee9c32e53bf432df6c2532d4e0ed32ca9dc932c9c99f32c1410e32bbd1e232b71ce732b24d6032ad25db32abfda932a3c72232a256a0329f9ef2328fd2a43287664832852a2f3281d43732813c18327ad60f32758fb532757ef5327519e132710a9b326e240e3254b7d6324f5ca0324f1397324e3f6d3241e37e3220ab1e321baa523217de4a320fee9a320c508a31fd293131f0c4ca31ed5ffc31e6cff0
| 7,39 => 0x351f0df6350f435c3501938034f3d88b34f225c434f1230834f01ece34ea09c434e4753d34cc98ea34bcae4034b88db034aa4d0e34a8efde34a3a0d63490fc5c34901c4b348124c3347e2bb934797a35346e0536345c05fb34548afd34496b15343ed585343612543433c6b5342db629342c9e4a3420fa7d34124b58340cf9b63400c57c33f8ef8933f745ba33ec850633eb251833e443c133e0e99533dff15b33dfbe6133dca46033d6d24933d4673533cfb40e33cd063933b35aa033b2584733b20d9533ae3e0433a956f533a75849339a70ee33972fab339632923394031b337f061d3377015633751b563366e244336013b8335a51eb3359eebf3356130a
| 7,40 => 0x36d384b436d2ccec36c912cb36c3368736c10f2936bc2da336ba912436b535aa36af420736ad2d5136abf31836a93b0c36a8ed0136a04e5c369d82f2369b8d06369a87b336931e2d36815a9c367ae68c3670bbf236650d3c36506b39364356a1362bac72362862d7361bfe5e361b6bb4361b0a26361650b935fd487735fb65b335f75e5135f622da35f5c38d35f0b7e535e39a2735e2b01a35e261d635e0d17735df4e4e35d83b2135d62c4a35d2560a35cd21cd35cbda2135c2f5f035bc4d4035ae60f635a9df2135a892cb35a84c7935a7590b35a04a49359d955135984d463594c46a358257ee3579bbed3578405a3569434c3559a20d3545a2b63539a762
| 7,41 => 0x3857c91d385463a438409b233838a2e53837a521382d4dfc3825ebf93825dea63823320b381fe115381022f63809766c3802054238016fd23801643937f5877537f104f337ef2d3d37eb777a37e9b69737e1c12b37dd82cd37d13ab937ce857d37ccc8c837cc7abd37c2b8ee37bee46f37bd89f237bb79ca37b344de37aa8b6c37aa50b637a74e1d378dab633782f40d378219ff377f952f377ec5fa377df038377c1fd9376f544e375dfef1375bf50937540fed37531114374a8e873749d684374682ae3742867d373c54e5373afda437226541370ba818370a5b9a370354fb36f09c5736ee0cd836e669bb36dedcf536dd5cda36dba4b736dae2e236da4c27
| 7,42 => 0x39ea593b39db657039d750bc39c65eb139c4be7439c4799939bf0f7139b6f14639a1b401399b3c3339974c66399318fd398dd721398b791939829a86397a3e9c397a3c193978e0853973e8f6396ba144396982153960570e395eed443953b664394e89a13946e5113944dc953941b47b39410a34393e3b7439398dcc393918833938166139318461392cbb15391999b638fe359f38f9963538f4795638ed960538eaa69938e9f00b38e7351b38da1de738d221ff38ccb4fa38cbca4a38c8370338c2122d38b78bec38afbd4638aa036338a367c438a1938338977b3d38892fa63888d655388196aa38787ed638784d643870ef7c38697d0338693cfe386561b2
| 7,43 => 0x3b640e273b60f5373b5f892d3b59cf6c3b51bdeb3b5130263b41197b3b3cf1fe3b3bf5b73b3be3343b39c6c03b338d243b2fae993b2875da3b24db203b22925e3b1ff7943b1df0d53b1b06053b0ab1413b00d8da3af3a8c13aefadf33aef0fca3aeab8e23ae7265b3ae08fb23ada75d23ad6d5f53ac089123ab4cf233ab329e23aab1b403aa4bdcb3aa2b1803aa2a95f3a90d6d53a90d4f43a8bace73a8ba3083a8698b33a7852683a72d8c73a648f413a63f0d53a5caeb83a5b529a3a4d25773a4853b13a41303b3a40bac13a36899a3a3667683a311cf73a1dac393a1856323a158ae63a0dc0c93a03bb843a02fb1d39f6bad139f4d4f139ed3bd239ec06c9
| 7,44 => 0x3cec5a1b3ceafd3b3ce3689d3ce1c74f3cd7c8d83ccd455a3cccb6da3cc91bd93cc08df63cbf37ac3cbb731a3cb062d03cad61633ca49d073c9de3883c99096d3c9525bc3c86af573c85c9333c81667e3c75cec33c7267243c71da893c70e9bf3c7035193c6bb7ce3c59c23c3c4ea8063c4e29823c4c747e3c44a2de3c2a52183c26dfa43c2616733c2421573bfcefb43bf84f603bf733163bed0c613bea9fc53bdbe4e43bd9640c3bd8d7303bd7c2e23bd2514b3bc3a0de3bc343fd3bc285673bc25cc33bc05fb63bbf1bc83bb3e97e3b9ef3da3b9dd3ae3b9d66963b9bfa8c3b92bad33b8146bb3b7e38b93b7adc343b7a8e293b705ebe3b6cb0323b68f7fc
| 7,45 => 0x3e48fdcb3e45f28c3e44b8283e3d285f3e3ab33d3e35ac413e2d290f3e2675263e1cfefb3e10652b3e06f6593e0625633e006e6d3df47a483df260853de8f4513de4df1b3de466bd3de356bd3de1b9583de01c423dde6bc23dd5540d3dd2cf903dd06e2e3dcbc4bd3dcbc1923dc89b883dc084d43db640cf3daf1dde3daebcb53dad73ea3d960af23d88c3253d8535e43d81ad063d745fd43d72ac7f3d6ab3133d691f0b3d6876e03d6144c33d4e52393d4d77c73d4b0c333d48c0283d46b3073d43759f3d3bb9f33d3ade573d364fcc3d2b2fd73d25fb183d25ad0d3d24d3643d1f5fe93d091df53d07d0253d05f9873d0232233cfcb5123cfc47fa3cef26ab
| 7,46 => 0x40228bd840200b0f40172a0340153b144002668040008c423fffd8833fff7b3b3ff97e743fedb38d3fe8a9b13fdea2373fda96fc3fd42a843fd12f3d3fc87bd23fc1d05c3fb6f7b03fae446d3fa68c523f8b2fc63f87f4a03f7ded1d3f7622363f75fd0e3f7243f23f72379b3f69fba93f609ec43f4d961f3f4d69de3f475fe43f3573423f30192e3f2e74203f2c42f13f236c153f1160003f108c4a3f1008fe3f0dff423f0bea3a3f0af9603f0658293f0334a53efbfb803ecf54e13ece6e723ec8a7ed3ec4225f3ec402313ebf8a213ead61f63eab904a3ea3b9503ea145ce3e9d630e3e92a6963e8fe16b3e76d93c3e74b17a3e721da03e699a6e3e5294af
| 7,47 => 0x4183c24e41750cee4174a08441717b574168577d41654eb24163b47c415ca0924158f96b415257cb414ffd00414ff053414b91dd4146e3c8413d3184413509f84134fec241341b45412cf76741244687411e2c85411ce77f41143c47410fc082410e5c1b41098e6040f7a9e640ee890940ebfb3e40e257a540e1eaa240dee81740db67e540d34f2340d1fec640cc3e7540cc2a3640c5d4d340c5a4e640b27ff940ae430140a8914c40a7d39640a66a8e40a63a3f40a5794340a3346040993422408d81bb408cb542408c94cd4083206a406ecf63406de5fe40674e7c4066062d4061854340544d4840527b2d40446f7c403908c140344b85403160d340291d48
| 7,48 => 0x42ebe84c42e10b1a42df74e842d7ce0242d7a60a42c94cba42c91fa542c4974c42c3812b42bcdc8e42b4bd5a42ac03f242a46ebe429fefa6429cd386429c4981428cae4642879eec42855d414281f9114281c7c942811ffd42749e34426ae8ad42672ab942623c514260e89d4255c5434254cc4f42547380424d1d26424be6e24246f97342382cd5421d130c421bf45e421a90fc4217c0e74211f6ef420adc0d420a242f420800954201e83341ff61e641fedf9941fb562b41f83adc41f39d5941f34d0f41f2ed5341e64fe541e52fbe41dbf33241d8ef9941d4889241cb6d7841b509c541a290a8419c1735419a7dc941912a7b418fba80418aab7a418435ba
| 7,49 => 0x446206bf445fe54c445763084455f9884453b6cd44526d19444f3483444bc27e444a540e4448f8c24440ed44443266f34431fa344409108c4407f6254407b25b43fedb1843f9931643f979c743f937fd43f56c0c43e48afe43e21da643cf7aaa43cdfc0a43cd7cba43bfc5e743b3ef6443b05a0243aadc9743a4f62d43a404c143a2a4714398c2b0439884934397d56143964944439148de43896108438688a443806d1b437fa776437f4a0743721a4643646ea143638644436028a94354b4a44351ec5e435126de434ad4ee4348f4ff433b24b14326b1434324f640431e7afa431deec8431d8b7d431637bd430dd230430a2b094304f42e42ffa47842f3119b
| 7,50 => 0x460b8463460acf1e4609702a46095f4445fc4f6845fa80f145d6a19c45d65ce745cec38345c58e2645bada1045a4119e45a09d3e45945dc045878a07457cfc38457c319f4579ef684577d2bb4568cbfb456358c1455c683345538f60453e8618453d133e453911e5453122534529a4c445231c434521a86d4514b57d45149d8045135de145123fb44511f3ec450e174c450c22124508d6a944fe4f7644f84a8844f5fc3544f3682544f1248844e7298644dea37544d9db3e44d4acba44c24fb344bce0cd44ba405f44ad0dbb44aacb7244a3f7a3449d04c8449ca286449b8c384490d8b94488fb7a4488b14744870ec14480903b4476946f446f418b44632fcd
| 7,51 => 0x4780c251478055e7476dcaab476c29754764bff14761a99f47578fd84754bf5e4751ce364751265147506bb74749b2174747e8854746cf58473b78034736b43447333489472ef4834728e7be4727ec4547273f9b471b4963471a4ea44719216a470b77264705a5da47040b714701346846f891eb46f7e56b46f1334046ea3b0946d6394546d4406546cff18b46c4274946be1f0746bad69246b4894246b3f85246b3748646b16db846b14edb46af5db746a69eb84695c6ec4694b44b4692fcdd468d6acc467660f546759f8a467554fd466d6e97466d3aa6466960b746532ad24640f1e446394e88463406474631a9324620f0774620827a461f67fe460ffaeb
| 7,52 => 0x48ec9f4248eac93848e8174048d9ed4248d8735e48d10ac048ce066d48c62e3348bcf65448b57bf348ab9c3d48aa42ae48a57a154895056b4890ad5b488a3c69488422ce48799a9a4878ca33486ae162486856164863cc7a48634d0b4855f8d84854704d4845bd3e48441ca748401209483f3904483e11c34834e57b4832b384482db685482c8004482519d648241daf4822f66c4822c0d54819f03b48189a20480e05f84807e7454803f03f47f7e2b947f15c0147f114a147ef304c47ebf41647e94cd747e6bb2f47e4d3d047dcc58947da9c3c47da499747d848a947d6a3bf47ccc3bb47c4cda347c15ab847b4a34247ac2740479f64d4479b8e8e4786b6f5
| 7,53 => 0x4aa33fb14a9ce1234a9b8cc14a9433154a93f6294a89d97e4a860b0b4a847b4e4a7cca514a77d23b4a72402a4a6a669d4a67daaf4a614b164a54a9af4a516e804a4d778a4a4b8e904a4713cb4a33b3fc4a2d35dc4a2ce7d14a1e008f4a0f7fcc4a0d645149fbd3ec49f782c849f6215449f4815749f0406149eae4e349ead5dc49d9670849c6727049c3f2b549b7420449b23ac749b0fb2f49a482c549a25063499cfe41498ed622498be574498638d2497dcfa9497b10a14979a1e84978b58549781ae1496afc82495d4ab44949226a494230394940f1f34935db7f49354c4649335cfe49205c9b491887764906128b4905ffd848fef5ed48fa6ff248f1baec
| 7,54 => 0x4c7ded344c6f31de4c6a89624c6975ee4c66a23d4c65dac94c5d2eec4c50950f4c4ee4de4c35db1b4c2743164c24f9714c1324fe4c111e554c0fcd884c0e8a124c0d92ed4c0aa5434c055c284bfd74694bfa499c4be919624bdacacf4bd15f2a4bce2a6f4bb5441a4bae81474ba8a8cb4ba09dbf4b9257144b8e492d4b8149c94b7c10574b6d567f4b6ca10b4b6652d34b5dc9354b5d60dd4b5711db4b569dcd4b4ee5b24b4e98c94b3ed8e84b3e28424b3080e04b2ed1a64b26a12a4b1b15204b1a2c6e4b12e0f74b0f79b74b0802134b06ba194afd15204af899694ae8f41c4ae73b4c4acdfac14acca0b74abfd08f4aaeb1894aaac9ed4aa89f3f4aa58a27
| 7,55 => 0x4e7e78134e7af84c4e6ff7a14e6f440b4e6959ed4e63b27f4e4849064e4287c54e4151444e309e174e3049074e2f2a524e2b44174e29857c4e19575e4e15b2994e0f80854e0c2ba04e0aa81f4e08dc414dfc4eb64df99fe74df78eb34df4813a4df0544a4de12b7d4ddf5b304dd35ef14db93c6f4da8fcc74da89d3a4da735484da3af8b4da2f1134d85db614d6d75774d6806234d587b684d4ca0c94d4417744d3b5e0b4d32c6664d2f1fe44d2a65b74d27a4da4d1e64324d1db3a04d19785c4d13cbad4d1180584d092de94ce7cc8d4ce1d1c04cdfca0c4cd8952d4cd7118f4cc9301e4cbec9534cb439ca4ca39b1a4ca133494c9d61c84c8257f44c802543
| 7,56 => 0x504093f5502b9ae05024c5bc5024510c50236772500ec3ae5002c9ab5002656f4ff8a2f64ff2e1dc4febd4d24fcf46d84fcdeec04fc5ba984fc4674b4fc1876a4fbb4f3c4fac6e0b4faa92c74fa796ee4fa0b6b44f994ceb4f97fa9d4f91ee354f7f78a74f713d244f6f849b4f6978304f6720174f64f16c4f63c4214f5fea0e4f5fac364f53cee64f50b5db4f4acfaa4f466c5e4f435d7f4f3ef8ff4f2e97bd4f2ccfaf4f28dc374f2800d64f2764cd4f1c1a7d4f13dbe94f12545e4f0c528f4f09faff4efefa4e4ef8e1d54eed039a4eeb8f774eeb35e24ee810bd4edf81cd4edbf4284eda25f34ed5a3d34ec023ee4eb570fa4eaefee84e9967aa4e8d9b73
| 7,57 => 0x51c01b5951babe3751b56eff51af0cad51aca28f51a29b15519e3076519c38e5519c33955192a19351913f6c5189a7d35186961951767d115170c4a5516de7865169418351663acf5165fd0e515f43a9515504b4514a8e4b51463281514566d95142554251421a915139c37d512df0a3511f7efb511b99a351197cdd511869c151111f76510b58c25108ff3051044fd850fc022350f7828150efc73b50c8e11c50b9330850b54b7e509db031509d8d8d5095e8b5508d8789508ca0cb5086e7bf5086e23a5086045f50845a5f5083a7d3507dbbef507db2eb5070421d506f89285069d8455067636d50612ebc505fd259505f3afb505529045050d8d15047b8d1
| 7,58 => 0x52f17c9a52ef849052e909e252dbd9c952db937052d1411e52d05d5752cf7e0f52c12c8252c04e9b52b2860652b1673052af08a452aac39e52a333f252a0cfce529cb5d7529bb847529666b95294f6835294cfbf528bde80528999e25285a9f55279c8725270fbbe526cf8fa5263de7d525c9c46525b258e524d7357524cb0a0524b4be652459802524389e8523a9e1b5234b69c5228ed86522809e952219640521ae6a45219ff475215c7f75214be35521344b45208547d5208324c52022f5b51fe2cbc51facb9551fab98e51eeed5251eddc9551e70f3551de253951d9569851cfc4ff51ccc67351cba6d451c9ed3451c6282551c56ce551c3f90f51c2e172
| 7,59 => 0x543d04c0543c2fc0543bea3554391b275434ebe454330f0c54303a93542f270954286ef254241068541960a6541573d454120913540eea82540878e45402648053f87a8553f604b653f3cce453dd8e5c53dd785453da7ace53d7a7b253d3506e53d348f753b38b3353b29dbb53b0cddf53a8ce0453a5ebeb53a5d0ca53a0e31d53997f7f5399586a5393a21753925ed553915626537e65fa537ca4a65374a95b53732f3b53724905536c93305368773c5359555f53561dd85354122e5353ec9253527a995347ecf253413caf533d613a5336ebdc53259e195324c09e53220f255313d044530fb02c530b00e652fce7d352fb58f152fb1bfb52f7d27d52f6fe41
| 7,60 => 0x55fe94dc55f5d0ea55f220fc55d37a7c55d2617f55c21ae755be247855b8c4e355adadbc559d09dd559c9f3b55980e5c558d27725589d458558860485582f1cc5578e4d65578cb17557123345570cf56556caf9f5569f9a2555b9cfd555b5cef555182695547f11855444e16554421375532984c552fdab655234b025519d709551429325500d6b054ffb07054ff53ac54ea0bd254e1b85354dd65aa54da6a9154da58e954da4bd554d8f77554d4fa8154d01ac654c9eacf54b70a7954a3003e548b9f3e547c0c7d54795a4f547256d954686cbd545fe4c9545bbbc8545a3c8a5456c797544d1b2c5449e23a5445e3915445e201544020d5543ed1b9543d591b
| 7,61 => 0x57caa2ae57c9dd8e57c65bef57bc5b8c57ba721557b2d35857b27fe057b24f0257b2377857ac063f57a09091578ab3bc578879b8577d8e72577b40b85779459657750884577363d75769cdb0576505205760a0f8575207ff57501ba8574fdcd0574586535743dfed57410500573cfd02572487e757196a1f570d14d85707c77456e2b58656e14f6a56db73c656daa7a256d75f8c56d36e7956c9358656c6ce5c56c3417856b9537756b8e75956a9b6b956a953f656a56e805699688c56939caf568baba25687f1705681fda2567b767c566e4f9d5666836156651f6856600bab5658fa8b5655ec6e565419025650cd37564700285632c7d85619a9ad560d80f5
| 7,62 => 0x598f1207598b8bf159830cc2597a5105597869f6597116c2596dc74d5958eb295957cfd359548764594a2a1d59482ecc59313f915930082b5926dc52592129515913dc1f590b98e9590973b659083d355901b58958f893b758f1bf6858f0008958e8ae3658e0245558dc267a58db1fc658d850ed58cbd22458b6673558b29fd158aa5a7e58a0141958909145588bd2e8588ad0fe5886694d5880ee8d58804d655876b6cb58756150587547b9587463a8587431ab5867cae95858d7675837c0a7582b598a58230233581c3d5a580feeb9580f8caf58064eed5805f17e5804ce9257f6e6e557f60bd557ed1acd57ecc65d57e6a4b857e2e6a757d7775b57d12248
| 7,63 => 0x5b3dc4315b3b30b95b362ed45b316c225b2bf8285b27ce8f5b2653335b0f39785b0956fe5b0582535af9431d5af5c1355af4160e5af1380a5aeb3cfd5ae4ec065adc50c95adb85105ad241405aceaaf35ac7620d5ac5d5365ac160195abad9f05ab929325ab7a4af5ab720d65aaa608f5a9176955a86d1415a84851b5a8286415a7a84155a74c4565a6f9f2e5a6dcf7c5a67a2a55a60abb75a5eae7c5a5e6fe45a5a4f3a5a52cc415a4c359d5a469a425a40c0925a0e0bfe5a0beb185a07da565a020aa15a01bc965a00423b59fae86e59e898c159dcb1d559d923ee59d6771c59c414ee59c2b37359b7d9e559b6fca759b3a3d659b1d68559a5dee85998471b
| 7,64 => 0x5cc552d95cc4299d5cc176745cbc092f5cb7f5675cacb0c15ca65a905c8a53f65c7c5af05c7b26aa5c6bd1c55c5fbbd95c5f859f5c5d28815c539ac65c51f97f5c4fdecb5c4b728c5c42fdb45c365df45c31d9d65c30b24d5c3007bb5c2ea2ad5c2d07155c26154f5c1f7be05c1f057d5c1963355c0d5e6c5c0b1aa25c06a9d65c0690de5c047e435bf9697c5bf50f2f5bf2cf0a5be9a3f05be7a0545bcf2ba05bcc44735bc468575baf8f355bae93bc5baa60a55b9aa5565b98219f5b94aa945b902ad65b8ecc945b89a43e5b8483815b7961405b7771555b685bad5b611fe45b5d6b2f5b5cd4a65b5c42fa5b5c32de5b581b6c5b5766dd5b5507ae5b530e5a
| 7,65 => 0x5e28d8cd5e2897815e22b4685e22804c5e1f062b5e1dfe4f5e15ca525e0b9e005e037eee5e0167b55df585475df25a1b5dee1fb85de8eccd5dcf2ca15dc9be355dc677d05dc100085dc0c8e95dbe41be5dbb78f25db149135dae95695d9bef155d982c195d97059a5d9577f75d93f1265d84f6b35d8117695d802ca35d7b7f4c5d7944035d788f4b5d77cca45d7744095d6c70035d66fe165d655dfd5d5be2745d5ae32f5d577fc75d53d74e5d4b0bc15d43747a5d37a9a65d3613835d35d2b45d3225c35d286e235d260db55d2581585d1f1f525d1224c85d0ae00a5cfd3dea5cf835d75cf188d95cec02c95ce841765ce4c5765cdf946e5cd0fee25cc576b2
| 7,66 => 0x602f67df602829e4601c82886013780b6011ca6a600996df6008511f600769295fff2c975fe24d115fde3eda5fd3b6655fd39f875fc5078d5fc079b15fbafcb05fa147165f854bf75f845ee15f7ac0325f7397cf5f72f2cf5f6ecb835f6de2c35f64f56a5f62c4645f613aea5f5f42325f355cee5f3171645f2be79e5f197a755f173e1b5f098e665f06ced95effcf655efc6b8e5ef2d28a5ee39df75edceebd5edc24785ed41f015ecf3c395ec4d6bd5ebffa2f5ebbc2685ead4e7b5ea714315ea3116d5ea07d5e5e9c3bd65e9b9b595e9525205e8f39bd5e8d28fc5e83598e5e7ae1e65e5f859f5e3d2afe5e3c2eed5e39f2f15e2c92d15e298ff15e28f7da
| 7,67 => 0x623d32df623a5efe622dd1236226585f620ceae2620c5aa1620c4eff61ff776861fd948e61f6887f61e39d9361e2865761e229bd61c2710461b8cbd861af219e61aecace619d1794619b7011618722a761837dfd615f3ca4615ab7426155701c614e5f87614e5b7e614d76bd614af5ff6147f589613e3ed4613ae7b9613ab6796136ef2361335c8a61197c94611572516115665c60fd109a60f9896160eee89b60ee439360e48e2060e0f38160d73c8660d6d9ce60c5884860bc6a5e60b3d5a960b307e360b2cb3560a217d360a117b960a03f7c609e259e6096f62360935283608e72cb60833f186071104b606af54f6056db06604a76a9603c3832603a85c8
| 7,68 => 0x6427394e64181c816414871b641239296411a7a1640c4cf46402180c63fcba8863f93db063e1b7d463dddcc163d51afc63c3043963ac4d49639ae022639403fd6391943e63894d35637cf6916379e78a636a5976636893836367ed8663563f4e6351a7f2634da9926348b8af63433d186341addd6336c9d1632eda966322cc21631c58c6630ef7536308983162faf39c62f5259862e4f79262c5a0fc62bce1a262b931fd62afdce662aed5b062ae7f7262a739c1629e29a66299b3306293788a628f2c6c6286dc0d628205836276acea6271f9c16264ff0662622ac9625e16d9624f66aa624eb317624e1e5a624bcb3b6249df1d6244dea062421357623dfe03
| 7,69 => 0x664c972666389a266632f3b86626d427661e75da661c37c3660ba5296602445c65f809af65f488d865ea87fc65ea1f1665d90c7d65cc0e5065c7b84765c6ac5865c2c4ee65c211fb65c1059465af3e2365ae113465abd7f765a9c70b65a52d1065a4deaf659c69d26597cffa65970710658f0c1c658e87bd6576e53a6557e1b56547c68b6545dac66541ccae653a48a965376b676526d325651de9cb651d4e3d6517b23e64f7597e64e06e3e64df14d464ddbe8f64cfea0664cfb96464c7568d64ba948564b537a864ac51bc64a58994649aef206486e97e64819cf8647e2326647734cf647700c96469ba49645f884d64584055643306ec6430e42a642fe7a1
| 7,70 => 0x68195a296814bcff68149a466812ebaa680728f467f8849367f7575167ef52f667ec402667e0cfed67dab9a567d6f4bc67d49c7b67d1ea2167ce467b67cd940667c7d54067c5f14567c2b16a67c0769e67ba803167b4728e67a9fa7f67a5979267a17bd967989e5c6791a85d679122a76780ec37677dacb26775544c676f32d9676f240f676cb9d5676b86dc675ac908674dc263674ca5ea674818b16735b01b671f9e3967033d5f66f6377e66f3d19366ef2ed866e351fd66e2c26b66e1cd0566da8d3a66d6719a66c3d0d366bf2a7e66bc0dd166bade9a66ba78c566b0876466a3bfad66a08d18669de1b3667f9c72666c20cc666bd5cd66572bb66652ab3d
| 7,71 => 0x6a9f8e046a9742cb6a8bd2096a878d086a78c8736a68f79f6a5b50ca6a5b25656a58cc336a4952176a3d7e806a270a696a1b934c6a16e94c6a1425e16a010d2169fc904369f7caab69f1d3f769f1916569ea687c69ea3c6069cb0dc869bd274769b00fc269adcb01699ee6a4699e4e85699b8f6d698e9c69697faa80697269a9695d83cb6956586969546e126951582069463f4e692c756a692a49f869200763691a793469173dcf6900f5e068f181a268e8dfe168dfb38968db7a3468da723c68c2c60768c162a468b6d3a468b54d0e68ab2cc568a14d0f688be13f6887848b686f01b9686c8b67685d1f046854d8a768512e5e684f7ba868394532683312b7
| 7,72 => 0x6c7b55696c792c046c74bded6c5fea986c5bcee26c500a4d6c476ce46c41d4d36c40b44f6c3b46646c3793e36c266d5e6c2136c06c20b5396c1b40146c1a884c6c0b96d36c0504f06c0435e96bffdc106bfb4b5c6bf031fd6becd2c46bd2409e6bd18e426bc3c9a26bb5ed896bb3bb256bb3a9746b9c5fe46b98f3e66b8f14306b8b3b116b893f356b803aa76b7fdae46b7e91e26b7c0fc56b695cfd6b672a466b6697026b5ffd9f6b5d774e6b577bce6b51d80d6b4ec9b26b491dc46b4833756b44e6806b412db56b3f9e666b29ef2c6b23b7f96b18673b6b0f83ab6af7e7a86af002686ae740a56ae584db6acf69926aa633486aa568fe6aa1ec216aa1e7ce
| 7,73 => 0x6edaa4db6ed3d5876ed1e63b6ebeae0c6ebd9d8f6e9d87806e9d4d5a6e9645016e8873706e6630616e63c3876e48f7496e412b936e4021236e3a4b4d6e32b2096e2aed5c6e1dabdd6e1819cc6e15b97e6e1572f86e134d616e1233686e0e7a746e05070f6dffb4f56df9ed436def3a666dec85506de13a7e6dcec5756dbce14b6daf65086dab90816da25e7b6d951ab46d90e6f16d8f654a6d8de81d6d8ad2576d813f676d640ee36d59cf466d4d6aa96d43d62a6d3a8f8c6d38e5b26d2c60b36d1b2da76d0ffabe6d02678d6cf3b8706cf37afb6cf249656cdaf1296cce5b7f6ccae16f6cc9c7086cc673b46caf65d16ca192ca6ca023dc6c86c9646c7e4632
| 7,74 => 0x70db1ef570d0c54270c8b9e770c5e8aa70aa1e8370a6235770a44bf3709cb93670903f8c707fa193707d2c6b70703aab706d133770691f5f7068e37870575cd5704fa4ba704a9d0670461fa07044c144703fc30e703f4fdb703e01a5703b0eeb7036549f702d31eb701ead327016b3ec700b336f6ffe18cc6ffca9a06fecd1ab6feb20136fe89f046fdf13d06fd47fb66fbe35cd6fb0abcc6faf70916fa965566fa161ad6f9e96d26f885d886f87f0346f7dc5416f78b5f06f6bfc2d6f6416d06f62d1ff6f569e6d6f33ab226f1d45f46f1c49006f187f576f1046e66f08cb5b6f0790db6ef47dc26ef430f16ef0829b6eef2e136eee368f6ee1637a6ee0e6b4
| 7,75 => 0x72e6ae8272d8fb6972d2291772c09a6872bd18c572bcbf0b72b8a36772ad888772abfcee729e90de729e6d2472973eda728e47b172896d317286635f72781b847271ea4c726b486f7260c68b725f2dd47259d67972526ba9725065ac7248695f723f6ff3723e48a77239b09c7231843e722b513d722097cd720e1c05720d76617207b739720226c3720220de71f118cc71f0fb4571da7ec571d65b0671ceadd571ca661771bef43d71bcbafa71b723ab71a3d89471a253ff7196a87b7168d0ce7167296e7160698b715da0c37153629b714d92077141dba77139366d71369a237128524f711b712d711754c97100da3a70f80e1f70f52b8770f39eb470e0094c
| 7,76 => 0x75289779752359cd751b026c750df6cd750b1f2774fe696d74f37f0074f19cc674edf65a74e7b7e274e5e12c74e2706374e100e674ddd53d74dd827d74d07ba974b1da5274ab7c0874ab571574a6566b749caabf74803cb5746989287462ad4b745438ce7453254a7451379a7446771574385acb7428bfde7421285b741edd817411ad687401633e73fc8ad273f9508d73f8a6e473f34baa73e7e26173e117f673c01c2973bf4e1173bc358573b9140f73b75ca873a15e2d73909ed1738b72e573882a957377d4397373c86273701ef6736e42d8736a1dcd735cc96773596ad27349080e7348d309732fe95a732a1e9773227144731af90c730ceaa872f08043
| 7,77 => 0x774467eb773dfb0377392aee7723f458771e4d51771686ff7714d11276fc706976f68a4576f667e376e6f81676d76bdb76d2ca9976c6e72d76b75fc876b5a3c2769b6d3e76939259768e85de768e01e3767d905676772a3e766ea68e766b8a96765ad03a765816987657ddd47652147f76404d6f7635234b76325fd07630bdff762872527626ff3c760faf3d76068e1a75fa95de75f2488c75ece14475be8cca75ace5f275aa4c3575a3c42e7593b6377591caba75839c177580cd6d7580a1e8757b123475739095756fd489756c73be7566c63975653717755c9449755678f27552bdfa754c70dd75479d9a7543e7527540c4a1753c1a79753b386a7538e874
| 7,78 => 0x79aa70a8799dfa43797f66a3797d446c797be42a79753a3d796eb411796b49917961bdf67948975b7945df1b79452614793fd3df793dbe7179332bb7792d51e5791604ac7914ce2b791000de790192d378f2b6c078f22f2b78f060ce78e6f1ed78e6ddac78d7ab3d78c5361378c0587d78bd90b678bc0ff078b2c1a978a789e7789e21b8788c993a7879e65978715c9a786fd634784e1d69784bacac7839c26278338b2a7831cff3781e60677808e7a478029ccb77f8a38077ee94fd77d7eb4377d2002677b9c46d77b1164a77ac8e1a77a31b40778f3fa8778351f67781b3d8777eeaae777ba4547772ded17760f587775bfcdd7755e60b7752d1c3775144f0
| 7,79 => 0x7c1e97c07c19dd847c18e9b97c1357a87c0793ae7bfdb8777bf17e097bf15d287bd272337bcec0287bc03aa97ba2d0437b94e2b97b9443837b8b4ccd7b6fb7307b6256b27b54b4897b3f2a157b3ef6b77b391c087b3895a37b372edb7b2f33527b29b7c07b0dcdef7afbf7ce7afa8ca67af68ff27af289e47aeeb8d77aca7a477ac4003e7abc0e847abb27ab7aba78fa7aa8cee47aa8645d7a9c92d07a96693b7a8d52db7a6f71397a6d0b1d7a6996bd7a6298847a6265b47a60a2987a605c7d7a558e0d7a5278b37a2c2caa7a2793077a272df47a230afe7a2161127a1af32b7a1a96117a12230c79ff442879f1314579e986e679e5ee7c79c9fe7679af7cb8
| 7,80 => 0x7edb47287ed0eb767eceb1577ec72e767ebbc01e7eabc3a57e9d41677e97689e7e9174617e8eda4d7e8dad277e8c0c007e68f90b7e5d7e517e509bb57e4f35d47e4182cf7e3f983a7e3dcfac7e35a8a37e32a0fe7dfb8cc17df952d17df79ded7ddc3a857dd3c4897dc189317dc1655d7db9ea837db43c357d9a813a7d9696057d90bea97d86ead57d77cad67d6876597d47f8cd7d402cf77d3cac9a7d3a2bf77d364e187d17526c7d003b3b7cffc78e7cf43a0a7ce7967b7ce5fe4d7cd823727ccd272b7cca25037cc349df7cb1728b7cad77657ca001a07c92b47f7c8b9c1d7c88ebe67c86f4f17c80a0ce7c6796297c4821a07c43419d7c3b41827c276042
| 7,81 => 0x81b9897b81ad6fc981aaf6fb81a1220481921efd818f7b14818e39e5817dff8f817ae2148179332081734999815622318153c7f7814c1dfc813fe0dd813fb101812e349d812c7c5380fdac4080fd1a0280f14a2c80e851c980e5ece280dcfa1080db22fe80dae55d80c5c6c980c572b780aed7c8809cc75a80959c4c806d2828806a5f4d805d0202805be3d78047b95e802ec061802a73bb8020ce14801a23058019a702801798d98012d88080019ca37ff356e47fee025c7fd2e0b77fcc94c27fc44df87faf7d197fa912457fa502397f9150597f8f7d927f8af8217f8499b07f71e4d87f57eaf27f1cafe47f1b450a7f0343a87ee8fa6b7ee135017edd3f32
| 7,82 => 0x83b2c91f83b0671383a8fc0f839dba528398dae783974d9c838b5a8f8386b274838307d68381bf0d8380f7d9837418c68356ba36834c85dc833f4fbd832e82cd832dbc41832779fd830bc58c8304965383043df68304104082f05abb82e95c5982d74b0682d41a2c82d28da582d05db582d0122682c94e7d82c6cb2d82be5edc82b55de982a2f1c9829fb866829c9a8e8297a8cd8294b02e828f5176828cdd1e828a70fe827f99cf827c3dfc82715c09826b3bbe8268960c826630f28265d3d1826198d28257b91c824a8d0b824997a8824337028230eab1822417328220674d820f9e328205515f8200c8ef81fc788881f50fc881f2241881f1988381e56674
| 7,83 => 0x8615748b86153078860c7b8986097c7186085f5f86024dba85f74edc85db9d0685d86fb985ca648785bf1c0485b868ed85b744888591c478858a15438588b687858606c38582139c858003b4857e8fd2857a00e6856fc6c5856b4cbe855cd789854f78ca854b2a73852d66a885062e988503b09484f55bfe84f20cf984e82d3f84d9133a84d1c13584c8c49d84c7758184c6966284c09e6584b95c1084b720b8849be091847b35ec847a6da1846e2a63846c9d70846b68018466b9c08463836c845be94784582c648435ba528434ebc48432fb90841f024c84195572841790bf840d5a918401f24283fd2a9683ebefa283e0860f83da72dc83d270e883cad6f5
| 7,84 => 0x883c91158830d290881a0c3a881098d7880e132f88001fb687fe279987f04c6487ed8c1387b9948487b3729b87a704bf87a6062b879d33aa879d0274879a823b8797a19987849e9987811ddb877ce639877730468774da2e876e723e876c8164875cb60c875bf1848756041c874cc622874794f5874127b58735085c872e907b872a6315871e17a3871992bd8710cd9a870418358700135786f7acb486f1545886ef948d86e8af7386d197d686acf620869e29198695e0048694010186928a4c8681db2a867950b8867302c8866f772e866571bc865692c386510d8e8650fd208642ecee8639643b86359f548634959d86314616861afab1861a3b9c8617e843
| 7,85 => 0x8a2165b48a1587288a0d9c898a043e0789ec4e6889e3743989df099289dc116889d937d089c9a41989c76c1889c6f13689c1616989bff93b89a8180589a1ac31899b7279898c6c0e898526bb897605e68974a1da8971649b896f3d9c895d948e895494b9894ecf8e89492333894076518939d971892db862892273c1891dca818916f39a89110e4b890dbcc78908c1d28904ce578901359f88fe2d9988f014db88e515fd88e0416b88dbc16488d503e088c60d1a88c59be188afcb9f88ab6d02889752c188900231888d6af0887fd12f8873187a8872f684886f7cb2886be06c88647e358861d15f885b11168853871088508900884569748843bf20883e041f
| 7,86 => 0x8cfacf8e8ceee33f8cdc13208ccbb4bf8cb8ad6e8cb8ab838ca9cccb8c9c6aa18c9015248c8140da8c6248268c6240b38c4f5e098c4e816b8c4db14c8c4b58258c23f4988c21b3568c1b587a8c1ab3e88c157dc98c1244bc8c062d908bf172198bc8b21f8bc536728bbff9e18bbcd4d98ba89cea8ba79c948ba4f4c88b8304018b6eed9e8b5d43d38b48641d8b36fc498b34f5a38b32acef8b314b3e8b2214b58b174d748b05ed678aff69a98ae149cb8ada16e88ac919d68ac880408ac4fffc8a8fcb248a8b39e98a7e24388a76fbae8a6cfda48a60a6628a58a0bd8a5531558a54baf98a4f30f48a4ea0678a4995de8a4765838a2c4ef38a2c06428a23e108
| 7,87 => 0x8f4828778f3e3d888f3d4cc68f238e2b8f2229948f13fa528f127e568efe20798efb00408ef7b1af8eee21e68eeafb688ee74a0f8ee6e1c68ee578088ee216b08ecbccd08ec6be408ec11a608eb6c6db8eb19a1c8eade5688eadad168ea808898ea772008ea1655c8e99c4118e4c5fab8e45a3d08e3990578e2f5bfd8e1ed2528df31b628dea1d618de99ee98de8656d8de7e5aa8de6c62f8dc8265d8dc184de8dbaf6448db5b4c18db292cd8dacb2078da723218da2701d8d9b58c18d828e878d81c2868d7675888d6f54238d6939838d5113b38d4d530d8d4c53b08d3a40e88d22b4508d1c12038d1564c78d1117528d0d52518d09187b8cfce36b8cfbfa45
| 7,88 => 0x92628414924d588d92421c89922fa9fb922f9c43922cdea6921d4e9d91fa21f091f9714a91ed611c91eaf82e91e5d08e91e30ebd91da82d591ce98d191c5577691bb806a91bb43ff919f32da91991ec99197aca091785f23917614cc916e5e59916cda80915e5697915419809148928e9141d8b59141914d913c470b91285d14910d0078910cb7889102d9c390ff4e1c90fdfeba90fddd2c90fc8b4590f3444b90e637cf90e23b2690bd0b4b90ad9847907ccecd905091a8903b7c579024850590132eb290113c47900e16878fec3a468fe067e08fd4e31a8fc7589d8fb497568faa6dcc8faa4ba28f76ff328f7342d78f728dd18f650ca38f60c31d8f585cf2
| 7,89 => 0x94c4317894c1468494bb7fb994b4b3e394a9478b949ac97e949880b5948df6ae9480d9dc947e489a947aaeed9472ad0c946e667a946c2b2b946b26f19469755a94667def946676a79465e60594631e1e94575d75944ff6d2944d3fb19446e66194346a2a941c3d98941b3740941105ee9410a11a93f9c9bb93e38fad93dd1d3293d0dbe393cfe48d93ce5d2d93c5198a93c149d993bb489493b11a779375d0359366c0aa935f388c935947d393489497932f154a931cda02931c0798931101f7930c05f2930c054292f2a3eb92f0237992ed350292e013a792c9e36c92aedf2992ae1a5c929b7807929648bc9294856f9289c9ec927e484b927c2f8b926acd85
| 7,90 => 0x97d9363497d40b3697c01cf097bf50b997bb1da597b4f143978eccd4978ca2ec9789466b978761fd9782c01f976482c5974b1d74973b6fa397395b7397158ece96fd131596fcddd396f76adf96c0a35596a684fa9682c7e49665dbcf96621eb5965ea483964d5c43964b3f6e964a46189649e082963fb16b963ae1de96360df7963175b09626370c961faa64961916c2961697899616228b960cbdd995f78a5495e23fca95d8677f95b4dc1495b42add95a5ce6b95648cd1955f5e8c95534b2d954df973954662b2953ef2f3953d8c5f9535d44495291f499526594895245f4695024e6794f6dbaf94e7f5c994e55e2194dd68b494d405db94d3c17594d3a520
| 7,91 => 0x9af06ec19aec19339ae8ff5b9ae3d64d9ae0d0369add17209ac5a0dc9ac26d939aaab6bc9a9fba429a99eb459a9788a29a8e91ff9a5b17439a593c1b9a4c687f9a438d239a4135e99a32cd6b9a1f03819a1e4d2d99f2ec9699eb113099d9784699d58e6699c83cd999ba14cf99b0e62d99a7864099a41e519994703d9990bb89996c5a4099677def9965615e99544a2a994516b9993f7783993a5431993a1514990c8fc198d2ec7b98c991c498b47f73989f75579894359d9893c2bb988899b9988047b7986fff0798522a44984fe0a69833db05982fa386982c5de4981f1ee4981e6fe798091bf79805d75397fee82497e9fc8597e8629897e4a8e097dfb98c
| 7,92 => 0x9e9feb009e92c0639e7894399e70f9359e4de6149e348e9e9e2da7f99e15e64c9e0c4b339e0ba52c9e01463e9dfd4c8b9dfba3b89df18fd39deea31f9dc94f0f9db6d9459d98bf049d8ca0049d8c32cd9d79e89f9d5649539d47c3719d44fc9c9d42cffb9d3dc8de9d38d97a9d3154449d2afef29d24f2aa9d20f26c9d1f1f6f9d1abf2f9d0935ac9ced9d279cc8f46c9cc357259ca7ec549ca13c0c9c8436da9c83980d9c57461b9c4d66659c484bc69c3fdd9c9c358cc39c2ba0179c2679f49c180dd29c0e612b9bfcb6899bcd600e9ba7cb539ba069e19b9367799b8d94329b893b559b6f5baa9b66f83e9b4934739b46f2709b3118b39b1c877b9b108454
| 7,93 => 0xa218b437a20dc711a1d60535a1c97a80a1a975c4a1a8ae8fa19c8c6ba19498b8a18d4460a18abe7da1844891a17dc3e6a1758ab6a168b8f7a15ec056a15d9042a13b7ea0a12013cfa0f682efa0eef934a0e611d8a0e118e9a0ae36b2a0a4951aa0a133cda09a5bcea091fa8aa07bfe80a071da78a06efe01a06a34a0a066e521a05cd8bea05bb952a0544a54a03f8d21a0296b8ba0200bd2a01b066ca0124ca39ffec9699fe271239fd166be9fc86b6e9fc15e0a9f9f5fd49f8d4f729f8cdec29f7f444a9f79e3fc9f6668fb9f5dfa5d9f56dd059f36c9e79f2c6d0a9f2c53d69f2474419f1e29959f114beb9efdfd209efd1fc89ee1b8369ed5d86b9ec86020
| 7,94 => 0xa58eaeb4a582eb7aa580de9fa57b0473a57361a1a572cb9da54b797ca548938fa53a1e6ea51acea7a5155649a514b3a0a5081a9ca4e76f13a4e52da5a4e4d8f9a4cc29c9a4c2262ca497396aa48debb6a4735f0fa470b7d1a4629519a460c7bca4518624a44b5700a44ab914a4395d5ca41a6759a3f8bc5aa3e7a0b8a3dab041a3d94b41a3cf606da3cefca9a3bed004a3b90518a3b64117a3ad40cca3975594a38f9955a38d0b99a37e5926a36a4f23a367f9c9a3585527a3432396a3405742a32dfca8a324d820a2edfc43a2e27c8ba2c1f2dea2b4fb3da28d000aa28205b1a25c133da2565ca9a2513a65a24b5dcba244ed46a22bce0ea21c2389a218cb8b
| 7,95 => 0xa8577d7da854464aa830f4c9a822e92da8217a8ea8194c95a80d1b65a7f96a6ca7f48828a7d999dda7d4d934a7d16286a7c52077a7bf53c8a7aac3e5a7a013f2a79dc288a79d7103a798f9c3a797054ea790107ea78f1fd6a781aa12a76a3e70a72b407da7272f63a71d0aeba715060fa7102bc2a70fb244a6fc93d8a6fa5c8fa6f6e0a0a6f2a474a6eb2141a6e85824a6e73198a6cb3c61a6b4450ca6b14a06a67b9887a6700f22a6622d81a645b37da6398433a62edac8a622179ea620c8f9a605efcfa60340c1a5ff4083a5f9f0aca5f8fe3fa5f0a5f6a5cacc92a5c50d7aa5c4a156a5c1fb83a5c12719a5bd4ffea5b6a499a5b206c3a5abb617a5a0968c
| 7,96 => 0xab89f6a2ab89dd72ab876b3bab7a011aab6e66b8ab4ff573ab4f09ccab47b934ab42c55aab3ddc34ab275507ab1b2f2cab10b04eaaf133d3aaea0864aacddb8faabb9280aab3961aaaad9705aaab8903aaa1a94daa9fbe39aa87d9bfaa854794aa6c7d1faa602840aa4263a6aa38524faa334384aa0ad20caa0acee7aa06e990a9fca484a9ec07c8a9e8ec47a9e70518a9e37644a9cf0a27a9c7b4d3a9bc7bbba9afea62a96da961a95ff381a9529668a9453338a9430295a93b1452a9394b1ba9317bb5a924e410a92397dba92241ffa920480ea90b5b66a8f95483a8f5137ca8e01b37a8c9e5bfa8b86188a89fbe56a89e29e9a87770b3a86a3724a85b8cce
| 7,97 => 0xaf70d68daf34676daf1db1eaaf0cfbaaaefd6425aed38e32aecdb007aec7dd60aebbb2f3aea26b39ae970d48ae8d3329ae6d9935ae6a8f60ae54e83aae522e64ae50abf6ae4db378ae49fbb0ae0f8f59adf301b7ade34947addefaf4add7bb34adcd81c8adbeef3fadab512aada84a94ad7756d9ad5737ffad5644f8ad554100ad51b7eaad3932caad295048ad2285b5ad11eb48ad11a648ad0ea42fad0bf89ead0bb1e0acd9cc30acbcd148acba162eacb5e850acaf8645aca84892ac8fc36eac7e2b1dac7314e6ac670cb5ac51c5dfac4a1ed0ac2aef4fac2ab0cbac138a20ac11f347ac0408e0abe70321abe0e2ecabcb75d9abc8e7f9abb65ed8ab968adc
| 7,98 => 0xb269ad95b267dc2cb25a0538b259db56b2468419b24076bbb21f2b76b2014735b1fe4eb8b1f3adcdb1ee9da5b1e0d6aab1df69f9b1c62e0cb1c4f3f9b1c4135eb1a97a14b1a1579fb1998facb19679beb1903ed5b187f5f8b1830a77b15f4649b158aaf9b13de719b12b9bf3b122d4eab122c42db1100ad7b1036699b0fe02bcb0f18ad0b0e8c5f0b0e142f2b0ddfa41b0bd95cbb0bd603fb0b0102cb0af7cb7b0ac5491b090e9c0b08cb2c9b085fc10b074aea2b05c7741b048e338b039b78eb0383d43b026ccd2b023471db0199cb9affee071affbd658afed4365afe817beafe2daa9afbe5b23afbbf7f0afaf90f4af9e123caf9bad37af8cab35af83aef9
| 7,99 => 0xb636778eb631dfedb62f8258b6291c1cb613ebd7b5ecc98eb5cda563b5b07032b5abada0b5a6817bb59e7646b589bab5b5804577b572a20ab571cb9bb56e87e4b567c060b555a34db542717bb5271431b5091988b4fffe32b4fd8c9eb4fa1e7cb4f881efb4e9b1deb4e69a15b4e63664b4d6d270b4d28e4cb4d1db50b4beca99b4baf8c9b4ab0aaab4651be4b44f12e5b440250fb42ef7beb42a57c1b41d557ab41747dcb4102a22b40200d6b3ecdf2ab3b88ddab3a471e7b386f684b35e281eb35a3433b344cfbfb3432bc7b3415323b33e3156b32c6121b314d1c4b2f7e0bab2c846a9b2be3692b2ab89c9b2844c61b27a1f1eb278a2c8b2773490b26bf5ad
| 7,100 => 0xbaf8495cbae287d3bae03d69bad38824bac50824bac2c249ba96dfa0ba7fa5b6ba75ec47ba2ed1f8ba273e03b9fb7b5db9e1d623b9ae6710b9a73db0b9a36832b9979265b997791db98bfe67b986685db97e6232b96f2582b9552f24b94436fdb944195db8e53075b8d5279db8987fe0b8854be8b85b2c78b8531572b833fcb6b816a413b7f9fe01b7f362f3b7efe388b7d7e2ecb7d29dd1b7bb5335b787c723b782e98db7677677b7636b3ab754687eb74084f4b7406d33b73e6418b7278ea3b71c6a77b6dd1b06b6d079a3b6cd9ce4b6b7f768b6abc414b6a0061cb69ee896b6979c12b69261cab6822660b67bd143b660eaedb65814ecb6513cd9b64c0ffd
| 7,101 => 0xbefa01b5bef4f2dfbee324eabed9a96fbec89453beafe358be97df8fbe8dffd9be7371f9be6ef31ebe335c26be305100be2fa91bbe2c0683be12a7d4bdf03f9ebdd99659bdaa684dbd9b182abd93f6bcbd9202ddbd47d60abd2a59b8bd29a6ecbd28a772bd27a343bd15a747bd0b2f03bcddc933bcc3accbbcc0dbf8bcbd3b56bc9d0a0abc824cadbc683407bc610b6fbc419f1abc3c8b5ebc3ab1bdbc24187abc22429dbc1fa13abc1b9608bc18b1fabbe6ac18bbe4e84fbbe4dfe7bbd6cd52bbb9c76cbbace5cebbabafbbbb9db562bb9901acbb9659bbbb8c7035bb801a14bb7e576dbb7238b9bb4c0035bb3aec83bb2b2db0bb2331d6bb023fd1bafb936b
| 7,102 => 0xc3825197c37119dac34c706cc34beed6c34afce7c33cc5fec334700fc3209a7ac3200043c30a0876c2fae8a7c2f47244c2f29a73c2c8593ac2aa6e4ac2a9e2b9c29b8e38c298b0ffc27c5025c26de090c26a829cc240a91fc22cac63c21668d3c211ed58c21070fdc2075924c1ded0eec1bcb37fc1ba101ec1af63ebc198da1bc19892bfc17f4946c1521f43c1469f1ac143c10ec13598b1c1337c70c12ef009c12d0677c0a128e9c09462b1c08ea8e8c083bd2dc05ae5fec04a57f2c040ab19c02543c4c02276e0c0006f1cbfe2cd0fbfd70c6ebfcd3978bfa19f6bbf959627bf72c04ebf3cd7cbbf384043bf216456bf19e5edbf166faebf0194e0beff1994
| 7,103 => 0xc89eb67ec86e1739c86251e4c83bdd82c7e637e2c7d69e3cc7b307e0c7878145c7790ff9c7614623c75a545bc74a69f1c74542c2c71796d5c7064cddc6fd3092c6f67081c6e578a8c6d08e94c6c8d679c6c11c2ac6bd25d4c6b8c9afc6aeeee3c6aee9f9c6a81724c648211dc60959b0c5c6a1ccc5c40c04c5a205f2c58f1de8c57cbd88c567a429c56799c0c5662014c557348fc5475508c52b4268c51724fbc4cd997ec49fef70c4968c13c49546ecc48cf245c48bf6f6c4822ba5c454fb9cc44d58c5c44cab1cc44a2a1cc4459d81c41ee89dc412ebe7c4076cedc3f83bb5c3f19720c3dac7d7c3d94c2cc3cd8293c3add423c3a59272c39324a4c3880c3c
| 7,104 => 0xcd0a79becd03b1bccd0022bdccee839eccd60151ccd5693eccc47f12ccba9f5cccb09406cca0eff6cc9d49b1cc77fb06cc6150cacc5bea3bcc5a373bcc478304cc422c77cc36ac9acbfee891cbea12b1cbe8b3cecbe531b6cba4017ecb7eee83cb4ffe60cb1b19aecb0fc1e2cafd95accae54b68cabd1f05cab9bb3ecaac0f4bca75b129ca599a3fca2ae480ca277314ca204129ca15ff12ca1572a8c9fffea1c9f3e3aac9e9f8eec9e90549c9dbe965c9d1309dc9c239cdc9c0eda6c9b876f6c9adfe47c98c3007c987950ec9857f38c97dee7dc96a4c63c95ebfe5c9593ec5c957db29c955d169c9402572c8f84e68c8de13d7c8db27ddc8d7c78ec8a459f2
| 7,105 => 0xd32c378ad31ea220d31bfc10d2fa3901d2cdc1afd2a9099cd2a12068d261b1f3d253132cd2489a7ad21bd432d21155e2d201a7bad1f6a8d7d1b8a459d1b0454dd1a45342d19581f1d1484aded1310e9ad1308d07d128077ed0e63cdcd0e4be35d0e25612d0dc36f8d0db71aed0c1d4d0d093c7d0d06b8fc6d0551163d028140fcff8e030cfd0f50dcfca45f9cfc91410cfbd7ffccf938b20cf912a68cf4e29adcf2e765fcef2e517cee53816cedf2edccebbeb1bceb0dca3ce9430d3ce90aa44ce61d8efce5df267ce5d3e45ce53effbce230107cdf9d8fbcdefa679cde6ec34cdd40dafcdbd8ab8cdb98664cdae096acd8aab2bcd683f28cd3dc007cd2dbf26
| 7,106 => 0xdb80d9b9db560086db4b6cb6db341791db325f99daef351fdac43209da8fa9ebda742287d9e356fcd9b9d108d9b03b8cd9a29b2ad9913a34d979fb9ad953ac16d95343e1d920744ed8b157efd8adaed4d8923afdd86912e4d8303c83d7f9e5c6d7c27f45d77f7b30d72b96d8d6fa77d8d6d23ac3d6a52939d6a216a7d6963945d68d93b0d653af03d63d2416d638999dd63842f8d631b3d6d5eceb20d5b2642fd5aebdbdd586770cd55f3906d55b237dd55657a7d54fb68fd53fd52cd4eff5bcd4a3100dd4686d24d4468438d40f9ae5d4083cb3d3fe8115d3ef8a53d3e821e8d3d7881ad3c21f29d3a68445d39dcf33d399e5a4d38e9142d36162bfd32cece3
| 7,107 => 0xe579e03fe5456af3e532f767e4e2d582e4c3fa0fe49465e7e469de73e428979be405c412e3ede827e3eaf0b3e3ea9df2e3e7a593e3d850e7e3b95098e3a360fae373892ee35c0741e2c95133e28ae90ce2803123e2780da9e267cc49e2230393e1d80962e1b54a3ae16d7934e15c10b5e156eddce149569ce1297d88e0e56a60e093ebf4e08bec01df3249d7dec8253fde9d4d29de4aa197de3bf3e4de3771a2de21deb2de13fafbddf9a72cddf1d77addec68c9ddab7ad7dd9a0f1fdd98b064dd5edbfedd4c1633dd15e2f2dce27df5dccbb847dc68357fdc157801dc043d2fdbe5568fdbe41d48dbe38579dbcb958cdbb86b19db9ee3a4db9a2abfdb84eb15
| 7,108 => 0xf01bd8b6f012253cf0078130efa72650ef7532f2eecf76e7ee6b0b6bee5fbc8bee47171aedd94b88edaeb502ed98dd97ed93b887ed930020ed1fb8f7ed11bd31ed07dd7bece0abc3ecd75d44eccc1bd6ecc65a0fecaa39deec5b58b1ec4926bcec27e900ec1772c4eb7c6c6beb600fb0eb260a9deb241f5feac784afea281c9ee9d44563e9d1118be9908f4be987cf58e95070c9e92ab90ee910f467e8b6d2d3e86efc06e832dea0e7f899f8e7e920dce7bfe317e7b8711ee79770c2e7863c30e761bb6ee7229897e6e9b639e6d86513e6d78fa0e6bdc327e6a67e32e69733b0e67b95bbe66cdc37e6604c6fe647972ee5f8bf78e5ec7682e5bf90f6e5804c8a
| 7,109 => 0xfd7ce5d7fca0847cfac73d53fac160a6fa5716aff9f46ccaf9c8fc78f9b98901f91b0d5ef8d6d7fcf8a88ff0f88f504af68bc7b8f6695835f652940ef505302af4b5a78ef3f87f4af3ea9a42f3a898bef38ee713f37f5b70f36705f0f363dbb2f3477720f25ab972f1d9ccb9f19b4916f183e618f0e6a004f0b6e024f08cfaa8f05cfd13
| 8,0 => 0x1823f5cd18088afc1799d6f61751cb1d170572b21681bc1f162d16bd14e094cd147ec10913fd4b2b138f9cbc136ba65f1336e61912d50540126e74a612344ea611d662b611aae4c01190f9e811717b1b10f0a17210b168181073bffe0fefbccc0faf93c90f74a0cb0ebf4d9a0dbf96df0cc94fdd0cc1cca80ca24ddb0c563a950b54616f0b374d8a0b35efdf09feca3f099e991a08f0699f08d95c8208aa7c5a08907df808065e620695a14a0668204a065218c50617f6c105a2c2c5059eaedc0555bcf904f3376104cf27f204a865bd047631bf03f720cb03118ff102842a9c01fb5f37015b50e1013fe61000d2938000d1f0a400cbeb660093376a003eace1
| 8,1 => 0x30a177262ff2d51a2f00fca22edac2b72dfb0ae72de508d72d8c0e342d6133f32cc67b172b8527382b62023a2b4765f52b095fae2b090c072a8ca5e629f3f66929f0cd8b29a46a39293d5c3b292e02732915db97287ef0eb285c9fa427bcab5027a978b426ec2aec26c04ebd267838b526386f6825bc51fe25ac055e259c221b24bbb19324476390239bea55238275a622df3f3621cc5ea321762b77214231262131c09a2111a5cf20f54f3b20ea4e8a20ae2334206aae871f63a2f21ef8d40e1edd7e481e1c5c4f1d0becce1cfacd2c1cdf625b1cdcc02b1bf8b88d1bbe6c9e1af5660d1aeadb591ad78d511ac198af1986398b1980779f1961a23818c8ad08
| 8,2 => 0x499cfe4148912ec4481db40c479f64d4476c2975475126514747e885466d6e9746147864453d133e45231c434521a86d44f84a884453f486440bec09437fa7764348f4ff433b24b14326b14341dbf33241a290a84168577d406de5fe40544d4840527b2d3fc87bd23fae446d3f554e3a3f0658293ec402313e721da03e699a6e3e2d290f3de1b9583d0232233bc3a0de3b6863173b53ac1d3a72d8c73a648f413a4853b13a402ce339fa9a1c39829a86396ba14438693cfe37c2b8ee37a74e1d3790814c36dba4b736a93b0c36650d3c351f0df6348124c33410d89433cd0639330c365532e914dd32c1410e32684adb31c889d831ad54f13149a7e130c6d377
| 8,3 => 0x67a59792677dacb2651d4e3d647700c9642e2bcd63d51afc636a59766286dc0d620ceae2619b701160eee89b604fe96a603c3832601ab0395efc6b8e5ea3116d5e195a8d5dfd3d625df25a1b5d3613835c7b26aa5c6978745c5fbbd95c0dcb005bf50f2f5b74f40d5af9431d5af4160e5a9b1fdb59480a4858064eed56ae13f9565419025602159d55f5d0ea545a3c8a543ed1b95434ebe4539156265374a95b5359555f52d1411e5215c7f751d956985086e23a5002656f4f713d244f2800d64eeb8f774eda25f34dfc4eb64df78eb34df4813a4de12b7d4d76a1094d6806234c35db1b4b569dcd4b2ed1a64b1a2c6e4b06ba194a2d35dc49ead5dc49b0fb2f
| 8,4 => 0x86e8af7385c9ba7285b74488852d66a884f55bfe84c77581845be9478435ba5284195572841790bf83932b9582d0122682c94e7d81aaf6fb80c572b7805be3d7802a73bb7f0343a87ebbc01e7ea56a6a7e97689e7dd3c4897db43c357d72bf777d3cac9a7b850c787a32fa97796b4991771686ff76f68a45769392597635234b75aa4c35757f303a7552bdfa75479d9a7428bfde73f34baa72f0721172e6ae82729169197259d67971f118cc71c08cfd71bcbafa70aa1e837059b98c70575cd5700b336f6f9e96d26f1046e66ef517be6e8873706d813f676cf3b8706c7e46326c37bcbb6b6697026b577bce6acf69926a8bd20968fc30ae68de6ce3686f01b9
| 8,5 => 0xc4822ba5c44cab1cc2075924c0966103bfd70c6ebf19e5edbed9a96fbe8dffd9bc18b1fabbe4e84fb9e1d623b7406d33b6abc414b613ebd7b5ecc98eb4e9b1deb44b58d5b3415323b2468419b1a97a14b12b9bf3b074aea2aebbb2f3ad7756d9ad359dc0ac4a1ed0ab1b2f2ca975617ca89e29e9a72b407da6fa5c8fa6cb3c61a605efcfa57361a1a4cc29c9a3cefca9a2859a80a18d4460a17dc3e6a066e5219f8cdec29dfd4c8b9d24f2aa9b23cf999af06ec1996c5a4098ac706695291f49932f154a92f0237992421c89920dcb1c91c7341891785f238eade5688ddf2beb8ce85fa18bf172198a76fbae8a4f30f48a043e0789dc116888647e35872dc5b7
| 8,6 => 0xf88f504af78d4600f37f5b70f183e618ee47171aed93b887ecc65a0fe80045ffe7863c30e6b188cfe373892ee267cc49de9d4d29d8b64af3d842122bd631b3d6d3a68445d38e9142d2365cc8d1310e9acc5a373bcc478304cbd407f1cb0fc1e2c981efb9c96a4c63c955d169c7878145c7614623c6fd3092c6d08e94c5662014
| 9,0 => 0xad359dc068de6ce35215c7f74f2800d64b569dcd3e699a6e
| _,_ => 0
def CV : Nat → Nat → Nat
| 3,0 => 0x320842020000032084202
| 4,0 => 0x6000000010010a0018d42104300000000008410f00000000c911900000001091090000030080204000003008020400000000c911900000000c81020018553080301000003008020400000001081080018d4208130000000000c911900000000c0104
| 5,0 => 0xc410800000000c410e0000000000000000000000000c000000000000d0018d52002300000000590820000000000c91190000000000018000000000001500151320c03010000000104100000000000000900150434c93000000000000004000000000000a00000000411000000000000004001885444130100000000000020014c4110130100000000000080018d540c930000000000c410e00000000411000000000000013000000000000800184544813000000000000009000000000000400181530843010018d42104300
| 5,1 => 0x5448420100151514c0300000000000000d000004044120100000000c4110000000000001400000001081080014d4250830000000514c0200000000000001000151304c030100000000c410c00000000c810200000000000140018c54481300000000000000600000000000080000000000018000000000000c0000000000018000005448420000000000c8103000855048430000000000021010000000108108000000000001600000000841020000000000002000000000000f000004308120f0014c421013000000000000016
| 5,2 => 0xc9119000000000000300000544802010000032084203000000010010a0018c4050030100000000000180018d50006301001482044130100000504842010000000000012000000000001800000001081080000000000007000000000000e0000000000019000000000000200000514c020000190514803000000000000006000000000000c00185421043000000000000004000004308120f00000000000180000000000006001915308430100181310c0300000000000000600149320c030100000001081080000000000013
| 5,3 => 0x190324c83000018d411013010018c404803010000000041100000000010010a000000010010a000000000000200151324c0300001905240230000000514c0200000000010010a00185320c4301000000000000a00190324c03000000000000013000000000000800151304c030100185320c43010000000000013000000010010a000000000000b00000000801040000050484200000000010c105000000000000600000544c020000149320c030100190324c03000000053101200000005148020100000531012030000000000004
| 5,4 => 0x13000000000001000000535082000000000000010000000010010500151304c0301000000000000000000531012030000032084202000000010010a001855308030100000000c9119000000000000c000000000000b000000000000d000000000000b0000020040205000000000000f0014d42508300000000000001200000324842000000054484201000005448120000000000c01040000000000007000000000000e000000000000b000000010010a0000000108108000000000001800000000000020000000000011
| 5,5 => 0x5048420100000000c91190000000108108000000000001100151320c030100190324c83000018c405003010000000000004000005310120000000001081080000000000004000000010810800000000c911900000000000000014c4210130000191300413010000053101203000000000000f000005110120300151324c03000000000108108000000000000c0000000000009000005348420000000514c0200000004308120f000000010810800000000c9119001894310830000151324c030000151324c030000190058c0300
| 5,6 => 0x108108000000000001400000540c9200000000000000400000000000040018d54080300000000000000e00000000000020000000000006000000000000d0000000000013000000000000d0000050504207000000000000800190324c030000000000000170000000000010000005304120000190324c0300000002004020500000000c8103000000010810800000540c520500000000c410c00000000000120000054041200000000000001000151320c030100000514c0200000005250c20000000531012030000030080204
| 5,7 => 0x18d540c930000181531013010000000000000000003008020400000000c410c0014d42508300000000008410f0000000000015000000000001800188534413010000000000007000000010810800000504842000018d540843000018454481300000000004110000000000000020018542104300000000000000b00000000c810f0000000000008000000000000c00000000000160019052402300000000000000900151430c030000000000c01040018d54040300000000010010a001845348130000000214812000000000000018
| 5,8 => 0x1815408430000000400802050000000000002000000000001400181411003000000000041100
| 6,0 => 0xf0000000000008000000000000500000000c810f000000000000e000000010010000000524c02000000053440200000000000000d000000000000800000534402000000000000013000000000000900000304c020100000000000090000041504201000000000000a000005350420100000000000130000001802201000000000000800000058c920000000000c410800000001001050000000000001000000010c105000000000000500151514c0300000000000000800000028062010000000000008000000000000e
| 6,1 => 0x200181310c030000000535082000000000000014000000000000f000005348420000000000c9119000000000a100000005100220000000514c02000000000000009000000010010a000000480a2000000000105101000000000000000000530412000018d421013000000000000010000005350820000000000000070000000000008000000000000b00190514c83010000000000008000000000000c0000000000008000000000000a000000000000800000001001010000000000009000000000001400000304c0201
| 6,2 => 0x610100000000000090000050105200000000000000900000000000050000000000005000000000000c00000000000020000000000009000000000000800181310c030000000000000090000000000004000000000000b0000000000007000000000000900190324c030000190514c8301000000010c1030000000000002000000000000a0000000000017000000000000d000005244020000000544402000000000000001000000000000200000000000150000000000005000000000000400000000000010000042508200
| 6,3 => 0xa0000000000010000000000000a000005100220000000544c0201000000000000800000304c0200000000000000400000324c82000000000000001000000000000b00000000000010000000000001000000000000a000005050c2010000000000017000000000000000000544c0200000000000a1000000053006201000000000001400181430c03000000000002101000000000000800000425082000000043504200000000000000b00000304c02010000000000008000000000000100000540c5201000000000000c
| 6,4 => 0x19130041301000005310120100191058c530100000000000080000000000005000000000000900000510812000000000000007000000000610100000000000090000000000002000000000001300000524c020000000510022000000000000004000000008410200000314c420000000515082010018154084301000000000001400000530412000000000000008000000000000700000544c0201000000008510100000000000030000000000008000000000001200000000000030000050504201000000000000c0000000000008
| 6,5 => 0x10010000000534022000000000000004000000010910100000540c5201000000000000a000000000000800000540c92000000051480200000000000001600000000000000000000000003000000000210100000544c420100000544c020000000540412000018c5050830100000001081080000000000008000000000001400000514c02000000042101200000000000000b000000000000300000544c4201000000004010000000000000040000000000018000000000001400000524c02000000000000006000000000000e
| 6,6 => 0x5150c201000000010810800000000000060018442508300000000000000b000000000000c00000000c8105000000000000300000000000090000040500201000000000000a000000000000a000000000000a0000000000000000000010010a0000054440200000000008110000000524c0200000000000000a000000000000c000000000000a00000000000090000053440200000000000000800000000000050000053508200000000000001300000500c9200000000000000a00181320c030100000504842000000000085100
| 6,7 => 0xd00000000000020000000104103000000000000d00000000000070000000108108000000000000b000005010d200000000000000b0000000000011000000000000b000000000000b00000000c810200000000000070000000000002000000000000000000504c82010000000108108000000000000a00000544c820000000544c8200000000000000200000314c0201000000010010a000000000000700000520412000000040441201000000010010a00000544c0201000000000000900000531012010000000000004
| 6,8 => 0x400000000c410c00000000000070000000101100000000000000000000304c0201000000000001200000000811000000053508200000000000000b0000043504200000000000001700000000000030018c40500301001885444130100000058c8201000005348420000000000000120000000000003000000010910900000000c410c0000000000009000000000000b00190314c03010000000000004000000000000c000000000000c000000000000700000000c8105000000000000500000000000080000040500201
| 6,9 => 0xf0000053101200000000000000a000000000000300000520c1200000000000000c00000544c02010000000012100000000000000c000000000000900000000c8103000000480e2010000000084100000000000000800000000000140000000000003000000000000e000000008010500000520122010000054484201000000000000400000000000060000000000009000000000000c000005000a200000000000000a00000000411010000054440200000000000000a00000000000130000000000010000000000000a
| 6,10 => 0x14000005448420000000028022000000000000003000000000000c00000000c4108000005250c200000000000000700000000000000000054002200000000000000700000000000030000000000002000000000000800000510c92000000000000009000000000000700000320c0201000000000610000000000000000000054085200000000000000a000000010910900181320c03010000053101201000000000000b000000000000800000504842010000000000000000005210d20100191058c9300000000000000a
| 6,11 => 0x104103000000000001900000000000140000000000015000000000000f000000000000a00000520c1201000000000000900000000c010000000000000150000053508200000000000000900000000c1100000000000000a00000535002010000000000005000000000000a000000000000100000000c410a00000000000170000000000004000000000001300000540c52010000000000008000000000000a000005108120000000000000080000000006101000000000000e000000000000c0000000000000000005050c201
| 6,12 => 0x540c9200000000000000700000000000000000000109109000000000000a00000000000050000000085101000000000000c0018c40500301000000000000700000000c410a00000000000010000000000003000000000000a00000304c02000014d425083000000000000000000000000000e00000000c8103000000000000d00000531012000000054402200000005048420000000001081080000000000017000000010810800000544c0200000000000000700151430c0301000000000000000000540c52010000000000011
| 6,13 => 0x100105000000000000e00000000000140000000000007000000010010a00185540c83010000000000007000000000000a000005444120100000540c520100000000000030000000100101000004350c20000000540c920000000000000070000000000000000000000000e00000000000050000000000000000000000000c0000021481200000000010010a000000000001400000314c420000000001081080000000000010000000000000400000000000000000053508200000000000000a000000000000f0000000000005
| 6,14 => 0x4000000000000a000000000000000000544812000000000080105000000000000a00000000000080000000000009000005344020000000540c9200000000000000d0000000000001000000000000700000514802000000000000017000000010910900000000000060018943108300000000000000a0018d059013010000000000002000000010c1090000000000007000000000000e000000000000000000000000080000000000008000000000000a000000010c103000000000001700000544c0200000000000000a
| 6,15 => 0x1011030000000000009000000000000d00000000000070000000000003000000000000c000000000000c00000000000080000000000015000000000000d000005108120100000000000100000000000014000000000000b00000000000070000053101200000000010c103000000010c1050000000000018000000000610100000000000070000000000000000000000000d000000000000b0019051402301000000000000c00000000c410000000504c82000000000000008000000000000e00000000000090000000000014
| 6,16 => 0x9000004150420100000544c020100000001081080000000000010000000000000000000540c120000000000000050000000000000000000000000e000000001210100000000c41100000000000013000000000001400000324c020000000404412010000030041201000000000000c000000010010a00000000c0100000005408520000000534842000000000104100000004150420000000000000090000000000003000000000000c0000002806201000000000000800000544c020000000524402000000053508200
| 6,17 => 0xc010000000510c120100000540c920000000540c5201000000000000d000000000000a0000000000000000005250c200000000000000a0000000000014001844044130100000058812000000053002200000000000000300000540412000000000000007000005048420000000304c0201000005408120000000544c020100000000000130000000000007000000000000b0000000000004000000000000900000510c920000000000c410c000000000000700000000c410a0000050412200000000000000a0000000000008
| 6,18 => 0xc0000000000005001915308030100185540803010000000000009000005040620100000434c82010000000000003000005050c2000000000000003000000000000b0000000000008000000004110100000001081080000000000009000000000000000000534802010000000000008000000000000500000000000000000000000007000000000000000000000000150000000002100000000000000a0000003802201000000000000b00000000000070000053041200000000000000c00000000000050000000000009
| 6,19 => 0x53101201000000000000d000000000000300000000000090000000000015001845348130000000001081080000000000008000000000000b00000000000080000000000008000000000000a00000000000090014d43104301000000000000a0000000000019000000000000b000000000000800000000c410e000000000000c00000000811000000000000003000000000000d0000000000008000000000000000000000000050000054085200000000000000700000000000080000000000003000000000000c0000000000016
| 6,20 => 0x200000000000090018d51002301000000000000d000000000000a0019153040301000000000001300000000021010000000000015000000000000a00000540c920000000304c0201000003008020400000500c5205000000000000e0000000081100000000000000b00000000000130000000000018000000000000500000540c9200000000000000c0000000000013000000000a100000002148420000000525042010018d540403010000050504201000000000000e000000000000d00000000000100000000000012
| 6,21 => 0x1500000000c510500000000000100000000109109000000000210000000000c9119000000000000800000000000080000053101201000000000001400000544842000000000000007000000000000a000000000000b0000000000016000000010810800000540c120000000000000030000050504201000000000001900000000c810200000504c4200000004250820000000000801050000052101201000000380620100000000000050000010440201000000008010000000510c12000000000000007000000000000b
| 6,22 => 0x8000005310120000000540c920000000000000090000004802201000000000000700000000000090000000000009000000000000e00184434c5301000000000000100000000000140000000000007000000000000100000000000090000000000002000000000000b000000000000200000001011070000054440200000000000000d0000000000003000000000000400000000000090000000000008000005310120000000540c920000000001041010000000000003000000000000c000000000000a0000000000003
| 6,23 => 0x81101000000000001300000000000050000000000014000000010010a000000000000d0000000000001000000000000000000000000050000000000007000000000001900000524c0200000000000000500000544c0200000005350420000000000c5105000005050c2010018d52002300000005350820000000540c1200000000000000c000000000000f000004350c20100000000000010000041504201000005048420000000000000000000000000000000000000000d000000000000800000000000070000000000014
| 6,24 => 0x5048420000000534842000000000000015000000000000000000504c8200000000000000900000000000080000041504201000000000000d00000524c0200000000000000e000000000000e00000058c9200000000000000a000000000000000190314c030100000000411010000000000010000000000000e000000000000a0000050085200001895310130000000514c020100000535042000000053084201000000000000e000000000000500000000000090000000105101000000000000800000000000130000000006100
| 6,25 => 0xa1000000052440200000000000000b000000000001400000540c9200000000000001500000514c0201000000000000c00000500c520000000001091090000003806201000000000000a00000510c9200000000000001300000540c9200000005310120000000531092000000000000014000000000000300000000c410800000000000110000000108108000000000000d000005150820000000415042010000000000014000000000000c0000053081201000000000000200000510c920000000000061010000000002101
| 6,26 => 0x2048020100000535082000018d54040300000005310120000000000000010000000000009000000000000a000000000e1010000000000007000000000000a000005048420000000000c410a00191500063010000000000009000000000000b000000000000f0000000000002000002048020000000000000090000000000010000000000000b000000000000b000000000000a00000534402000000000000011000005308120100000000000070000051508200000000000000a000000000001600000000000100000000000019
| 6,27 => 0x13000000000e10100000434c92000000000000014000000000000b000000000001500000000000040000000000008000000000000800000000000020000000000009000005250c20000000314c0201000000000000700000544c0201000000000000a0000000000008000000000000a000000000000c00151320c0301000000000000b000000000000a000005100a200000000000000a00000535002000000041504201000000000000000000000000150019052402300000000000000e00000515082000000000108108
| 6,28 => 0x53101200000000000000300000000000130014d43104301000000000000a00190324c0300000000000000a000000000000800000544c02000018c50508301000005448420000151304c0301000000000000a0000000000008000000000000d000000000000b0000000000007001804350130100000000000140000000000009000000000000800000000000150000000000014000000000000a000000008410e0000042508200000000000001300000000000150000054085200000000000000900000000c01000000000000003
| 6,29 => 0x800000000000010000051012201000000000000a000000000000d00000000000000000000080105000000000000f000000000000d00000505082010000050508200000000000000c000000000000a0000000000014000000000000900000000000020018d54040300000005040a20000000000000090000000000009000000000000a0018d05901300000000000000900000000000090000000000007000000584020000151320c03010019153080301000000000000000000544412010000000000005000000000000c
| 6,30 => 0x204802000000052402200000000000000800000000000080000000000014000000000000a0000000000011000000000000500000000000190000000000002000005000a20000000504842010000053041200000000000000800000000c5101000000000000a0000000000007000000000000500000544c020000000000c11000000000000007000000000000a00000000c810f00000524c02000018d540843010000000000017000000000000300000000000080000000000005000000000000a00151430c03000000000000003
| 6,31 => 0x18c05904301000000000000b00000000000090000053508200000000000000c00000000000090000000000016000000000000d00000000000080000052500200000005250c200000000000000b00000000000090000000000009000000010410300188434c93000000000000007000000000000200000524c020000000000c811000000000000090000000000009000000010010a0000000000002000005100e2000000000000008000000000000900151324c03000000054085200000000000000a000000000000b000000000000b
| 6,32 => 0xc000000000000400000000000140000000000008000000000000d0000000000007000000000000600000304c0201000000000000a0000053101201000000000000300000540c920000000535042010000002806200000000010010a000000000000a0000000000009000000010410300000524c0201000005308120100000000000140018d0590130000000000000180000054085200000005148020100000000000160000000000007000000000000f0000040441201000000010010500000000000040000050412200
| 6,33 => 0x304c02010000000000005000004208120000151430c0300000000010c105000005304120000000405002010000051508200000000000000c000000010c100000000010010a0000000000009000000000000200190304c03000000053504201000000000001400000000000100000050504201000000010c1050000052500200000000008410f001905240230000000500c520100191530803000000000000015000000000000000000510812000000000000017000000010810800000000000110000053101201000005110d201
| 6,34 => 0xe0000000000015000005350820000000000000070000000000007000000010c1090000000000001000000000000a000000010010a000005440e200000000000000b00000001081080000050406201000005310120000000000411010000000000009000000000000b00000000000140000000080104000000000001800000000c41080000050484200000000000000a000000000000c000000000000200000000000090000000000007000005250420000000000000140000053504201000000000000a0000000000001
| 6,35 => 0x70000000000014000000000000d00000000000060000000080104000000000000500000520c1201000000000000c000000010c1010000042508200000000000000a000000010010a0000054441201000000010010a0000000000000000000000001500000028062000000000000001000000000000200000000000000019053481300000000000210000000524c020000000048062010000042081200000000000000c0000000006101000000000000a00000544402000000000108108000000000000e0000000000015
| 6,36 => 0x700000000000050000000000018000000000000b000000004010000000000000140000000000003000005408520000000524c4200000000000000900000000000020014c435013010018d51002301000000000000a0000000000014000000000000a00000038062010000000000000000000000000800190514023010000000000013000000000e100000000000001700000000000080000000108108000000000000c000000000000c000000000000300000000000080000000000000000005350820000000544c0201
| 6,37 => 0x40000051480200000000000e10100000000000090000000000008000005050c201000000000000e0018d4210430000000504c82010000000104107000004150420100000000000030000000000015000000000000a0000053508200000000000000c000005048420100000544c02010000053484200000000000000a000000000000a0018853441301000000000000a00000000000180000000000002000000000000b00000304c02000000000000000000000010810800000001011010014c4210130000000000c8103
| 6,38 => 0x90000000000009000000000001400000510812000000000000001000000000001400000000000020000000000003000000000610100000000000000000053484201001915000a30000151324c030000000000c410c000000010c10000000504122000000051508201000000000001400188434c930000000000000060000000000005000000010910900000000c4101000004048020100000521012010018d42101300000000000000a0000000000008000000480a200000000000000b0014d431083000000000000000
| 6,39 => 0x21010000000000009000000000000c000000000000b000005310120000000000c410e0000052500200000000000000a000000000000700000544c0200000005110120100000531012010000000000014000005448420100150424c9300000000000000a000000000000b000000001210000000000000050019153080300000000000000400000540c5201000005240e2000000000084103000000000000c000000000000c0000000000012000000010c103000005010d201000000000000400000544c02010018805904301
| 6,40 => 0x7000005240e2000000054085201000000000000b0000000101107001845448130000188434c930000000000000080000000000015000000000001400000000000140000000108108000000000000d0000000000002000000000000000000525042000000050484201000000000001200000000000000000000000015000000000000a00000000000080019053481300000000000000900000544c02000000053484201000000000000700000524c0200000000000000d000000010d10100000000000140000050109200
| 6,41 => 0xd00000000000080000000000018000000000000200000505042000000000080104000000000000c000000000000e000000000000100000534842000000050484200000000000000900000000c4100000000000000300000544062010000052101200000000000000b00000000000070014c4110130100000000000030014d43108300000000000000000190514c83010000053101200000000000001400000000c51010000000000009000000000001100000524c020000000000000190000000000008000000000000a
| 6,42 => 0x13000000000000b000000000001500000324c8200000005350820000000324c020000000000000070000000000009000000000000000190534813000000000000008000000010c1030000000108108000000000001800185540c83010000000000009000000000001200000544022000000000000004000000010810800000000000090000000000002000005444120100000000000040000000000000000000000000800000000000020000020480201000000000001900000544802010000000000001000000000000d
| 6,43 => 0xc000000010810800000530412000000000000007000000000000300000058c02000000005841201000000000000b000000000a10100000000c8105000000000000300151314c0301000000000000a00000000000120000000000016001814110030000000001081080018c504063010000000000009000000000000e000000000000b00000544c520000000500c920000000531012010000001802201000000000000b000000000000d000004110120100000059012000000000000002000000008410f0000000000001
| 6,44 => 0x180000000000005000000380a20000000540852000000000000002000000000000c000005050c200000000000000a00000535042010000000000014000000000000a0000000000014000000000000800000500c52010000000000007000000010010a0000000000019000004350c20000000000411010014c41101301000000000000a0000000000001000000000000700000000811000000000000009000000000001900000540c92000018454481300000005041220000000000000070000041101201000000000000d
| 6,45 => 0xf000000000000e0000053484200000000000000c000000000001900000000000040000000000005000000000000700000531012000000000000002000000000000b0000000000019000000280220000000000000070000000104100000000000000e000000000000900000404802010000000000000000000000001900000540c9200000000000000600000535002010000000000000000000000000800000320842030000000000013000005210d2010000053101201000004210420000000000000050000000000007
| 6,46 => 0xc510500000000000080000053508200000000000001500000505042000000000000007000000000000a00000000000150018c544813000000000000014000005101220100000514c8201000005050c201000000000000900000514802010000051101201000000000000b0000000000002000000000000b0018454481300000000000000a000000010010a000000000000a00000000061010018c0590830000000000000170000000000003000005240e200000000000000a000000000000700000000000030000000000009
| 6,47 => 0xc00000001011010019053441301000000000000b0000052006201000000000000b00000000000090000000000003000000000000a0018954040300000000010010a0018c405003010000000000014000000000000d0000053508200000000000000a000000000000c000005444020100000000c4108000000000000500000000c51050018c544c03010000000000005000000000000300000000000030000000002100000000000000c000000000000b0000053440200000000008410300000000000000000000000008
| 6,48 => 0x5244020000181320c03010000000000008000005110120000000000000050000000000008000000000001800000540c8200000000000000800000521012000000000000018000000010910900000000061010010d5050c30100000534812000000000000014000000000000200000000c8102000000000000c000000000000a000000000001a00000304c020100000500c5201000000000000f00000000000070000053402200000005350420100000534842000000000000002000005444020000000000000070000000012100
| 6,49 => 0xc000005204120100000001001050000054085201000000000210000000544c8200000005250c20000000535002010000000000010000000000000a000000000000700000415042000000000000003000000000000a000000000000b0000050508201000000000000c000000000000a00000524c0200000000000000200000540c1200000000000000c0000000000009000000000000d0000041101201000000010810800000000000090018c05908300000000000000f000000000000e00000000000040000000000005
| 6,50 => 0x314c02010000000000019000000000000e000000000000a00000540c920000000544c02000000000000015001804350c3000000000000000000000000000900000001081080018c544c0301000000000000b000000010c103000005304120000185421043010000000000001000000010410300188544413010000050504200000005148020100151430c0301000000000000a0000053101200000000000000c0000000000008000000008110000000000000090000054441201000000000000d0000000000009000000000000d
| 6,51 => 0x2000000000a1000000000000019000005110d20100000000000090000000000015000000000000a000000000000f00000540c92000000000109109000005250c200000000000000e00000520c5200000000000000b000000000000200000000000140000051508201000000000000c0000000000002000005250c20000000000c910000000000000120000000000002000000000000c00000540c920000000000c410a00000544c020000000504c820000000520c1200000000000000a000000010010a000000000000a
| 6,52 => 0x80014c421013000000000000014000000000000a00000000000140000000000011000000000000c000000000000e0000000002101000000000000800181540c43000000000000009000000000001600000001081080000003802200000000000000a00000000000020000000000008000005408520000000000000050000000000009000000000000400000504842000000050504200000000000001400000000000060000053041200000000000000a0000000000005000000000001600000000000090000053481200
| 6,53 => 0x18c505043000000000101107000000000001800000000000010000000000015000000000000c0000054484201000000000000d000000000000900000534812000000000000003000000000000a0018d5404030100000000000090000000000000000000000000d000000000000a0000053484200000000000000300190514023010000000000001000000000000400000304c020000000540c520100000535082000000000000010000000000000b000000000000a000000000000c000000000000300000058812000000000000008
| 6,54 => 0x130000000000018000005348420000000000c111100000000000040000000084103000000010810800000000c5105000000000000a000005150c200000000000000800151430c030000000505042000000054441201000000000000e001804350130000000534812000000000000012000000000000a0000054484200000000000000b000000000000900000000c510500000000000000000000000003000000000000400000000000080018d54040300000000000000a000000000000000000000c5105000000000000e
| 6,55 => 0x190058c0300000000000000a000000000001900000530062010000000000018000000000000500000000401000000000000008000000000000800000000000150000000000007000000000000e00000001001050000052406200000000000000a000000000000000000544842010000000000008000000000000900000000000070000053441201000005408120000000544842000018d5408030000000000000020000000000007000000000000a000000000000a00000510c92000018854441301000000000000a00181540c4300
| 6,56 => 0x5210120100190534413010018c544413010000000000008000000000000d0000000101107000000000000a000000000000300000524c0200000000004010100000540c920000000544c82000000003802200000000000000200000000000070000041100200000000010010a000000000000a00000000c410800000540c520100000514c820100000000000080000000000014000000000000e00000544852000000000000010000000000000a00000000000070000004802201000005108120000000000000050000041100200
| 6,57 => 0x5408520000000000000100000000000017000000000000800000324842000018c50504300000000000000a00000531012010000000000000000000000000a0000000100105000000000001500000544802010000050504200000000000001800000531012010000053101201000000004110000000000000020000000000007000000000000900000514c0201001894310830000000000c410c00190524023000000053101201000000000000e000000000000b000000000000e000000000000b00185320c4301000000000000b
| 6,58 => 0x400000000000060000054085201000000000000d000000000000900000000c1101000000000000a000000000001400000000000060014c4210130000000544802010000000000008000005250c20000000000000040000000000005000000000000b00000001041010000053480201000000000000c000000000000800000540c920000000000000090000000104103000005010520100000000061010014c435013010018d54084301000000000000a0018c5040a30000000310c020000000000000010000021481200
| 6,59 => 0x40000053484200000000000000800000001041030000000000007000005444020000000000000020000043501201000000000001900000514802010000050484200000000000000800000000c410800000000000000000053440200000000010c109000000000000c0000000000019000000480620100000540c9200000000000000d000000000000a000000000e1000014c41101301000000000001500000304c02010000000040100000000010910900191530403010000000000014000000000000a0000000041101
| 6,60 => 0x200000524c42000000000000007000004350c2010000000000010000000000000d000000480a201000004110120100000000000080000051508201000005250c2000018c5040a300000000010c10300000058c1200000000000001500184434c5301000000000000b00000531012010018c505043000000000000003000000000000600000058802000000000000004000000000000d000000010410000184058c030000000000c11000000000000004000000010010a000000000000200000000000090000051109200
| 6,61 => 0x900000000c1111000000000000900000000c4108000000000000d000000000000a000000010010a0000000000009000000000000700000104402010000043504200000000000000a000000000000600000000000090000000000005000000010c105000004250820000000000000100000000000008000000590520100000544842000000000000008000001044020100000324c8201000000000000d0000050484201000000000000f0014c43501301000000000000f00000059002000000000000005
| 6,62 => 0x900000000000090000000006100000000000001500000000000070000000000001000005444120100000000000140000000000002000000010010a000005304120000000324c820000000000000020000000000009000000000000100000534812000000053504201000000000000700000000000040019153080300000000000000e0000000000007000000000000100000000000090000000000003000000000000a00000544c02000000000000014000002144120100000000c4110000000000000a000000010c103
| 6,63 => 0x1210100000544c02000000050508200000005100220000188434c93000000021484200000000000000200000000000020000000000015000000000000a000005150020100189431083000018c544c03000000000000002000000000000e000000000001000000000000070000000000015000000000000c000000000000a00000000000160000000000012000000000000400000001011070000000000005001885444130100000304c020100000530412010019150006301000000000000700000304c0201000000000000b
| 6,64 => 0xb000005250020100000000000010000000000000000000000a10000000000000080000043501201000000000000a000005448420100000000c410e000000000000a000000000000100000544c020100000544412010000000000008000000000000300000000000070000000000015000000000001400000000000000000000000014000000000000a000002148420100000540852010000000000016000005348420000000000000040000000000015000000000000a0000000000015000000000000a0000051081200
| 6,65 => 0x50000000000014000000000000800190058c0300000000000001900000524402000000000000008000000000000400000534842000000000000009000005150c20100000000000090000000000004000005050820100191058c9300000000000000d000000000000c000000000000100000314412000018d421013000000000000013000005210d200000005210d201000004350420000000000000140000054441201000000000001500000540c9200000000000001000000511092000000000000015000000000000c
| 6,66 => 0x53101200000000000000c0000050085200000000000001500000544c020100000324c0200000000000000a0000042101200000000000000a00000000000090000000000001000000000001900181540843000000054081200001915000a30000000000000120000053402200000005141220100000000000020000043504200000000000000b00151514c03000018d5408030000000314c020100000000801020000000000007000005444020000000524c4201000000010c10300000324c820000000000c51000000051081200
| 6,67 => 0x80018543104301000000000000700181430c03010000000000002000000000a100000000000000800000540c9200000000000000a00000534402000000000000009000000000000d00000540852000000000000003000000000001900000000000020014d52504301001804350130000000028062000000000000013000000000000a000000000000d00000001051010018c0590430100000514c020100000000000040000050484200000000000000800000534802000000042508200000000000000a0000002802201
| 6,68 => 0x544c0200000000000000000000514c02010000052041201000000000000d00000058402000000040500201000000010410300000000000080018454481300000000000000800000000000090000000000003000000000000c0018d5408030000000540c9200000000000000a0000000000007000000000000b00000540852000000000006100000000000000b00191530843010000000000007000000010c10500000000000030000000000018000000000000b00000000000070018c40441301000000000000a0000000000015
| 6,69 => 0x1700000000000140000000000004000000000000a000000000000a00000000000090000000000002000000000000200000000000000000000080104000000000000a000000000000a000000000000f000000000000a0018d411013010000000000000000000000000200000544c0200000000000000800000540c520100000000000000000053508200000000000000b00000000000030000054084200000000000000a00000000000140000052105200000000000000b00000000121000000000000004
| 6,70 => 0x150000054441201000005310120100190524c43000000000000016000000000000700000514c820000000000411010000000000002000000000000d00000544c0200000004210120000000000000150000000108108000000000000c0000000000002000000000001400000544c02010018c05908300000005110120000000000801050000000000000000000000000b000000000000a00000000c51000000000000010000000000000700000000000050000000000015000000000001800000000000020000050484200
| 6,71 => 0x14c435013000000000000001000000000000a00000058c02010000021484200000005301220000000000000070000000000009000000000001800000000801050000054041200000000010c1030000000000009000000000000000000514802010000000000003000000000000b000000000001200000000c410c000000480220000000058c4200000005250c200000000000000f000000000000c000000000000b0018c544c0300000000000000700000534812000000000000007000000000000a00000000000110000003802200
| 6,72 => 0x504c4200000005148020100000531012000000000000003000000000000500000000401000000000000014000000000000400000000000090000000000009000000000000c000005310120000000000000120000000000009000000000000e00000000c4110000000000000a000000000001600000544c02000000000000018000000000000a00000000000000000000000014000000000000d000005344020000000425082000000053440200000004150420000000000000010000051508200000000000000a000000010c105
| 6,73 => 0x180000053500201000000000000a00000000000140000050484200000000000000c000000000000000000000000030000000000008000000000000c00000001041030000000000009000000010910900000544c0201000000000000400000000000080000000104103000000000000a00000000000010000000000012000000000000e000000000000a000000010810800000000000120000000000007000000000000a000000000000000000000c910000000540c920000000000021000000000000010000000000000b
| 6,74 => 0x9000005010d20100000531012010000054085200000000010010a00000058c8200000004350c200000000000001200000524c0200000000000000400000544c02000000050484201000000000001200000540c92000000000000000000000000000c000000000000b0000000000008000000000001400000314c020100000001001050000000000003000002148420000000520c12010000005884200000000010c10300000540c5205000000000000b000000000001700000000c410c00000001091000000000000008
| 6,75 => 0x51081200000004050020100000038062000000000000014000000000000700000038062010018d05901301000000000000e000000000000e000000000000700000510812000000000000012000000000000a00000000000080000053402200000000008410f001854310430100000000000020000000000016000000000000500000504842010000000000008000000000000a00000544c120000191500063010000000000008000000000000500000524402000000000000001000000008110f00000530022010000000000004
| 6,76 => 0xa000000000000a0000000000001000000000000200000000c81020000000000010000000000000500000018022010000000000013000000000000900000001011030000000108108000000000000e000000000000e000000000000d000000000000600000000000150000000000014000000000000a000000000000700000001081080000054002200000000000000000000000000040000000000018000000004010400000001091090000000000008000000000000f000000000000e0000000100105000000000000a
| 6,77 => 0x5048420100150434c530100000540c1201000000000000200000544c020100000540c9200000000000000300000544c02010000000000008000000480e2000000000000008000000000a101000000000000a0000000002101000000000000b00000415042000000053101200000000008410f000000000000f00181411003000000000000007000005050c20100000000000140000000109109000000000000300149514c0300000000000000600000000000100000000000009001903248430000000000000160000000000012
| 6,78 => 0x5000000010010a000000000000c00000544c820100000540852000000000000005000005344020000000504c42000000000109101000000000001500000000000080000020040205000000000000200000320c02010000053040200000005050420100000000000090000000000019000000000000b000004350c20100000521012010000000000004000000000000f00000000000150000000000003000000000000300000000000050000042508200000000000000d000005348420000000000000040000000000008
| 6,79 => 0x1300000504062010000000000007000000000000d000000000000b000000000000b000000010010a0000000000009000000000000700000535042010000053504201000000010010a000000000000c000001044020000000535042000000000000008000000000000c0014c43501300000000000000900000544c8200000000000000100000504c820100000058c520000000544c420000190324c03000000000041101000000000000a000000000001900000000021000018c544c030100000000000070000050484200
| 6,80 => 0x21484200000000000000900000000000190000000000010000000000000700000028022010000000000008000000000000c00000000000150000000000008000000000000e0000000000001000000000000900000510c120100000510c1201000000000000c000000010010a0000000000005000000000000e00000530412000000041504201000004350c200000000000001300000000000010000000000014000000000000b000000000000000000000000030000000000001000000000000700000524c4200000000380a201
| 6,81 => 0x324c82010000000104107000000000000d000000000001100000000000100000000000009000000000000b00000000000090000000000003000000000000a0000000000009000000000000c0000000000009000000480a2000000054406201000000000000800000000061000000053504201000000000001600000000000070000000000015000000000000200000544c8200000005148020100000000c410a000000000000b000000000000700000320c0201000000000000d0000000000008000000010c1050000000000008
| 6,82 => 0x53508200000000000e10100000544c02010000000000019000000000000900000000000100000000000003000000000000200000000c410c0000000084103000000000000700000304c0201000000000001400000000000080000002802200000000000000a00000540c12010018553080301000000000000a000000380a20000000000000090000000000019000000000000a000000000000a0000000000009000000000000a00000514c02010000053480200000000010010a00000000000000018c544c03000000000000008
| 6,83 => 0x53081201000000480a20100000544c4200000000000a100000000000000a0000052402200000000010910900000320c4201000000000001400000504c4200000000000000b0000020480201000000000000a000000000000200000510c12000000000000002000000000000a00000000000150000000041101000000000000a0000050484200000000380220000000000000080000021484200000005348120000000000841020000000000002000000010c10300000001011010000000000004000000480e20000000520c5205
| 6,84 => 0x500000000000120000000000003000000000000b000000008410f000000000000c00000540c920000000544c020000000000000070000000000007000000000000a0000000000000000000000000e00000000000030000000006100000000000000000000000000030000000000008000000000000e0000054441201000000000000e000000010c10500000000000190018d54084300000000000000800000524c0200000000000e10100000540c12000000053101200000000000001700000504062010000052440200
| 6,85 => 0xb000005400220100000058c820000000000000070000000080105000000000000900185320c430100189540c4300000000000000d00000000c8110000000000210000000000c8105000005241220000000504842010000000101107000000480220000000000000070000053484200000000001210100000544c020100000544842010000000000008000000000000e0000000000013000005300620000000000000090000000000014000000000000300000304c020100000540c9200000000000000b0000021484200
| 6,86 => 0x54484200000000010010a000005448420000000000000150000000000003000005200220000000000000070000053101203000000000000700000534802010000000000008000000000a1000014c435013010000000104103000000000000a000000000000e0000000012100000005408520000000058c42010018154084300000000000000c000000000000e000000000000f000000000e10000000000000030000000000000000000000000300000544c0200000000480e20000000425082000000054085200000000000000b
| 6,87 => 0xc0000000000007000000000e10000000000000050000000000017000000000000a0000000000005000000000000b00000000c8100000000000000c000000000000e0000000000000000000000001000000524062000018c05904301000000000000a000005110120100000000000090000000000010000005101220000000540c92000000000000015000000000001900000000841030000000041100000000000000d000000000000f0000054480200000000000000c0014d4310830000000324c82010000053101200
| 6,88 => 0xb000005250c200000000000001500000411012010018154084300000004350c200000000000001700000000000080000000000008000000000000900000000000030000000000015000000000000a000000000000a0014d5250430100000000000160000000000003000000000001000000000000080000054440200000000000000400000000000000000000000001000000000000a00000000000170000000000009000000000000a000000000000e00000000c8103000005250c200000005350820000181540c4301
| 6,89 => 0x53504201000005244020000000000000070000000000014000000000000300000540c520100000000000120000000000012000005244120000000534402000000000000007000000000000100145304c030000000000c11000014c4350130000000000000010000000000009000000000000b000000000000c000000000000d00000000000010000000000011000000000001000000000c4108000000000000a000000010c1050000054402200000000000000c00000000c8100000000000000b00000000000090000000000014
| 6,90 => 0x54085200000000000000f0000000000015000000000001600000000c81050018d540c530100000028062010000000000004000000010c10300000000000000000000000009000000000000400000540c9200000000000001000000000000180000000085100001815408430000000524c020000000535082000000000000017000000000000a000000000000900000540c920000000001011070000000085101000000000000b000000000001500000540c52000000005904200000005140a200000000000000a000000000000d
| 6,91 => 0xa00000000000030000000000001000000000000c00000000000140000000108108000000010010a00000415042010000054480201000000010c10500000000411010000000000007000000000000900000515002010018d54084301000000000000800000000000080000000000001000005050c2010000054440200000000008510000000000000050000051480201000005310120000000000000150000000000000000000000000b00000000000110000000000016000000010410300000000000090000000000009
| 6,92 => 0x51109200000000000001700150434c5301000000010c10500000000000010000053508200000000004110000000500122000000000000008000000000000a000005050420100190524c430000000524c0200000000000000c000000000000a00000000021000000054041201000000000000a0000000000001000000000000300000520c52010000053504201000000000000b001494210430000000000000090000000000019000000000000a0000000000008000000010410300000000c410a00000000000080000000000003
| 6,93 => 0x500000000c81100000000000005000000000000e00000000000030000005905201000000000000900000000000170000041504200000005250020000000000000050000000000009000000000000800000540c5201000000000000d000000000610100000540c9200000005000a200000000000000d000000000000a000000000000100000304c0201000000000000a00000000000120000000000002000000000000b00000000c410c00000530812000000052402200000005340220000000000000020018c40500300
| 6,94 => 0x12000000000001500000001091090000000000004000000000000f000000000000f0000000000009000000000000a000004050020100000540c5205000000000000900000000c81000000000000015000000000000a000005250c20000000000411000018d5408430000000540c5205000000000000a000000000000300000000000180000000000007000000000000200000000000080000053504200000000000000b00000000c410c000000000000b000000380a20000000520c520100000524c02000000000000003
| 6,95 => 0x18d540c5301000000000000100151430c03000000000000004000005348420100181310c03000000000000013000000000000f000000000000d00000544c8200000000000000f00000505042000018d540403000000053041200000000000000b000000000000e000000000000e00000000000030000000000009000005350820000000304c020000000000000080000053504201000000380620000000544c0201000000000000200000524c0200000000004110100000324c8200000000000000d00000000000020000000000000
| 6,96 => 0x5110920000000544c420100000000000170000000000003000000000000800000304c0200000000000000a000000000000b000000000001500000001081080000000000006000003248420000000324c8200000000000000800000000000150000000000002000000000001500000000000150000053508200000000000000800181430c0301000000000000200189531013000000054480201000000000000e0000000000014000000000000c00000534802000000000000002000000000001900000000000140000000108108
| 6,97 => 0x108108000000000000a0000050406201000000004010500000530842000000000000004000000000000d00000000000000000053508200000000000000a0018454481300000000000000a00000324c8200000000000000b0019052402300000000000000700000059042000000000000009000004208120000000000c8103001814110030000000000000150000054480201000000000000700000411002000000000000004000005350420100000525002000000000000000000005150c20100000000000190000000000012
| 6,98 => 0x19000000000000e0000000000004000000000000200000000000080000000000005000000000000a00000540c52010000000006101000000280220000181430c0300000005408520000000001011010000000000017000000000000a000005350020100000000000150018c405003000000000000009000000000000e000000010c10300000314c02010000000000008000000000000f000000000000400000544c02000000000000009000000000000c0000000084102000000000000200000000000050000000000014
| 6,99 => 0xe000000000001700000001091000000000000009000000000001300000214842000000053484200000005110d200000000000000c00000000000040000000000015000000000000500000000000140000000000004000000000000e0000053081201000000010c1090000000000014000000000001400000000000080000041101201000000000000a00000544842010000000000008000000000000400181540c430000000058c42010000053101201000005350420100000000c8101000000000000e000000000000a
| 6,100 => 0xb00000000000090018d059013000000000109101000005350820000191530803000000000000000000000000000700000000000000000052406200000000000000b0000000000014000000000000500000531012010018d540c930000000000c81020018c424c930000000000000000000000000007000000000000400000048022010018043501300000000000000f000000000000c0000000000009000000000000e000000000000500000000000090000000000017000000000000900000000000130000000000006
| 6,101 => 0x200000048022000000000000006000000000000a0000000000001000000000000a0000000000007000005304120000000544c4201000000000000a00000000801040000000000009000005348420100000535082000000000000003000000000000c00000000000050000000000000000000000000a000000000000a00000000c410c000000000000c000000010110000000544c0201000000000000b00190524023000000050508200000005210d200000000000000b000000000001300000000000020000000000005
| 6,102 => 0x7000000000000e000000000001700000000000120000000000017000000000000b000000000000100150434c9300000000000000f000000010c1030000000080101000000000000900000000000050000000000014000005250c200000000000000d000005150c2010000003806200000000000000300000430c020000000304c02010000005901201000000000e100000000000000a000004350c2000000050504201000005344020000000000000180000000000009000000000000700000324c020000188434c9300
| 6,103 => 0xd000000000000300000000801040000000000005000000000000a0000000000008000000000000d000005210520100000544c0200000000380a200000000000000e00191058c5301000000000000c000005348020100000544c02010018c40500300000000000000800000000000030000000000009000000010c103000000000000c000000000000c000000000000a00000000000000000053101201000000000000d0000000000004000000000000d00000000000090000000000003000000000000800000324c8200
| 6,104 => 0x2000000000001000000000000120014d52504301000005010d200000000008410f000000000001100181540843000000000000007000005048420000000540c5201000000000000d00000000000090000001802200000000000000a0000000006101000000000001700000544c8200000000000000a00000000000140018d059013010000000000010000000000001600000304c020000000000000180000000000003000000000000a000005310120000000540c9200000000000001400000000000090000000000010
| 6,105 => 0x170000000000014000000010010a00000000c41080000000000010000000000000e000005040a20000000544c0201000000000000a00000531012000000000108108000000000000b000005140e20100000000000070000000000009000000000000900000425082000000000101107000000000000b00000000000180000000000014000000000000700000524402000018454481300000000000000200000000000030000000000004000004350c2010000053484200000000000000c00000001041030000053101200
| 6,106 => 0x15000000000000a000000000000a000000000000b0000053504201000000000000800000304c020000000000c41100000002802201000005244020000000544842000000000000007000000000000c00000000000090000000000003000000000000800000000000070000053481200000000000000b00000210802000000000000019000000000000b000000000000300000531012010000000000002000000000000b0000042508200000000000000e000000000000a00000411012010000000000009000000010010a
| 6,107 => 0x101100000000000000b000000010010a00000314c420000000000000010000000000019001915000a30000000001081080000000000001000000000000a000000000000d0000054484200000005444020100000000000000000052041201000000000000800000028022010000000000003000000000000a0000000000007000000000000900000000801050000000000005000000000000900000504842000000000000014000000000000900000000000140000030041201000000010c10000000000000090000053012201
| 6,108 => 0x10c1050000000000005000000000000400000525042000000000000019000000010c10300000514c020100000000c110000000058c12000000000000007000000000000500000000000050000053484200001845348130000000505082000000053504201000000000000c000000000001400000000000190000000000008000005040a20000000000000020000000000005000000008410300000304c020000000324c8200000000000000e000000000001500000000121000000000000009000000000000c000000000000f
| 6,109 => 0x811000000000000014000000000000200000520c520100000000000010000000000018000000000000b000000000000a000000000000a000000000000b0000000000008000000380a20000000000000080010d5050c30100000531012000000000000004001915308030100000540c9200000000000e10100000000000010000000084100000000000001400000028022000000000000002000000010010a0000000000009000000000000a0000053508200000000000000a000000010010a00000000000070000054484200
| 6,110 => 0x500c5200000005110920000000001011000000000000000000000000000c000000010c105000000000000a0000000000009000000000000c00000510812000018d54040300000000000000800000514c820000000000000080000000000007000000000000f000000000000b00000000000040018d421043000000000080105000000000000500191500063010000053508200000000000000a00000058802000000000000005000005310120100191530403000000000000009000000000000700000000000120018c05908300
| 6,111 => 0x151514c03000018d05901301000005250c200000000000000a000000000000a0000000000010000000004110100000000000080000000000015000000004010500151304c030100000000c91190000000000011000000000000b00000048022000000053085200000000000000d000000000000b00000000c4108000000000000b0000000000008000004350c2010000000000003000005310120000181430c0301000000000000a00000000000010000000000000000005110d200000000000001500000000000040000000000009
| 6,112 => 0x900000000000080000000000012000000000000500000304c02000000054040200000000000000900000544c02010000053002200000000000000c0000000000007000000000000500181540c4300000000000000800000524402000000000000009000005340a20000000000811000000000000000000000000000e0018c05904301000005310120000000540c92000000041504201000000000000400000000000020000000000007000000010010a000000010810800000000000030000000104103000000000000d
| 6,113 => 0x18c544c030000000544c020100151320c03010000000000010000000010810000000000c51050000000000007000000000000c00000000000040018c5050830100000000000090000000000005000000000000000188059043010000000000017000000000000a000000000001000000000000180000054440200000005150020000000000000070000054480201000000004110000000534022000000000000008000000000000d000000000000a00000000801000000000000012000000000001200000000000140000000000007
| 6,114 => 0xe0000051480201000005000620000000000000090000000000009000000000000a000000000000a0000000000007000000000000900000530412000000000000000000000000001400000544842000000004806200000000010810800000000000090019150006301000000000000a000005140e201000000000000d0000000000002000000000000300000000000100014c42101300000000010010a00000504c820100000000000020000000000007000005408520000000544c8200000000000000f0000053101201
| 6,115 => 0x21484200000000000000600000534812000000000000009000000000000a000000000000d000000000000c00000000000140000000109109000000000000c00000504c8200000000000000f0000000000006000005348020000000000000150000000000002000000000000500000000c410c000000000000d000000000000c0000000000002000000000001300000324c82010000000104103000005404120000000000000150000000000018000000000000900000000000000000000080100000000000000a000005050c201
| 6,116 => 0x4010500000000000000000005901200000000000e100000000000000a0000000000006000000480e200000005404120100000000000070000000000003000000000000a000000000000a0000000000008000000000000100000000000180000000000014000000000000a0000000000014000000380220100000000000160000000101107000000000000d000000380a20100000000000020000000000012000000000000c000000000000700000544c02000000051508200000000008410000000058c420100000514c0200
| 6,117 => 0x19000000008110f000000000001400000540c920000000520022000000000000009000000000000e0000000084102000000000e100000005050420700190514c8301000000000000c0000053041200000000000000d000000000000a00000000000140000000000008000000000000900000000000000000000000009000005050820000000544c0200000000000000d000000000000700181431043010000002802200000000000000a00000018022000000000000015000000000000a0000000000005000000000000c
| 6,118 => 0x140000004802201000005444020000000000c410c00000000000180000000000003000000010c10300000000000030000053484200000000010c1050000000104100000000000000d00000000000030000053480200000005344020000000000000080014c435013000018c544c03010000000000012000000008510100000000000030000000000000000000000000d0000000000007000004350c200000000000000000000000000050018c544413010000000000014000000590920000000000000190000000000009
| 6,119 => 0x53041200000000000000500000540c920000000435012000018c544813000000053101200000000000000e0000000000008000000000001500189540c93000000000000010000000010010a000000000000a0000000000006000000000000d000000000000000000000841000000000000005000000000001400000000000090000004806200000004050020100000000000190000000040100000005050c201000000000000000000514802010000000080105000000000000a000000000000a00000058c9200000000000000a
| 6,120 => 0x530412010000000002101000000000000a000000010410000000000000170000053101200000000000001200000001011070000000000005000000010c1050000000000002000000000000a000000000000500000000000080014c411013010000000000011000000000000a00000000000140000051101201000000000000900000000841000000053440200000000010010a0000000000008000000000001400000000000030000000000010000000000000c000000000000900000058c42000000000000004000000000000a
| 6,121 => 0x53480200000000000000800000001081080000052440200000000000000d000000000000d0000000000015000000000000b000000000000700000000000080000000000008000000000000f000000000610000000314c42010000000000008000000000000800000304c020100190534413010000000000002000000000000a00000000000040000000000002000000000000900000000000090000053440200000000000000b0000000081100000000000000b000000000000000000434c820100000544c02000000000000003
| 6,122 => 0x510c92000000021484200000000000000d00151524c0300000000010c1050000000000002000000010c105000005348420000000540c9200000000000000e0000042508200000000000001400181310c0300000000000000600151324c03000000042500200000000000000f000000010010a000000000000500000000000030000053105201000000000000a000000000000900000524412000000051480201000000000000900000000000010000000000005000000000000e000000000001800000000000070000053101200
| 6,123 => 0x5348020000000000000020000000000009000005350420100188059043010000051081200000000000001600000001001000000020480200000000000000e00000544c0201000000010410000000000000020000000000001001885444130100000000c8105000000000000900000001011000000000000002000000000000500000000000150000054085201000000000000d00000531012000000000000004000000000000d000000010410300000000000090000002802200000000000000d0018141100300000000000000c
| 6,124 => 0xa00000504122000000050484200000000000000d00000000000070000000101107000000000000f00000544c02000000000000008000000000000b0000000000003000000000000a00000000000050000000000007001905348130000000000000070000000000018000000000000300000405002010000000000007000000000000a0000000000014000000010910900000000061010000000000000000005300620100000514c0201000000000a100000000480a2000000000000002000005250c2010000000000003
| 6,125 => 0xa000000000000f00000544802010000000000013000005344020000000000000020000000000019000005150c2000000000002100000005348520000181430c030000000000000000000000000003000000000001200000000000000000000000019000005408120000181430c0300000000000000e000000000000f000000000000000000000000170000000000009000000000000d00000000000080000000000009000004250820000000534842000000000000019000000000000a0000000000004000000000000a
| 6,126 => 0x70000000000014000000010c1050000000000007000000000000800000314c0201000000000000c000005250c20000151304c0301000000000000b000000380220000000304c020000181540843000000050484200000000000001300000000851010000000000013000005110920000000058c020100190058c0301000000000000800000000000110000000000014000000000000700190534813000014c32481300000000000001500000000000110000000000000000000000000b0000003806200000000010010a
| 6,127 => 0x1000000000000300000505042010000000000008000000000000b00000434c9200000000000000400151304c03000000000000003000000000000f00000000811010000000000007000000000000c000005100a200000000000001000000000000090000000000003000000000000c000000000000d000000000000900000000000080018d4210130000184544813000000000012100000000000000a000000000000800181430c03010000000000008000000010010a000000000000d00000000c410e0000000084100
| 6,128 => 0x1812108030000000514c8201000000000000b00000544842000000000000014000000000000c00000531012010000000000008000000590c200000000008410e00000544c120000000514c0200000000000000a0000000000007000000000000b00000544c020000000525002000000000000000000000000000e000000000000f0000000000015000000010010a0000000000000000000000000100000000000040000000000007000000000000a0000020480200000000000000c000000000000c00000028062000000000000010
| 6,129 => 0x50504201000000000000e0000021484200000000000000c00000544c0200000000000000a0018d41101301000000000e10000000304c020100184058c0300000005110d200000000000000e000000000000a0000000000009000000010c105000000000000800000000000030000000000002000000000000700000000000070000000000000000000000000a000000000610000000000000150000000000004000000000000f0000000000005000000000000a000000000000b000000380a200000000000000a0000000000005
| 6,130 => 0x800000058c020000000000000090000000000003000000000000e000000000210000000310c12010000000000005000000000000a000000010010a000000000000a0000000000014000005048420000000000c410c00151324c030000000000000070000000000013000005148020100000514c82010000000000014000000000000000184058c03000000000002100000000000001700000000000030000053504201000000000000c000000000000b000000000000b000004110120100000001081080000042508200
| 6,131 => 0x120000000000008000000000000500000531012000000000000002000000000000c00000000000000000000104103000000000000c00000544c0200000000000000200000000c411000000058812000000052441200000000000001100000310c12010000052440200000000010410000000000c510000000000000090000052440200000000000000300000531012000000050105201001915304030000000000000090000050504200000000000000800000514c8201000000000001500000000c91010000000000001
| 6,132 => 0x8000000000000c0000005880200000000000000900000000000020000000000008000000000e10000000000000150000000000002000000000210000000000000090000053101200000000004010000000000000090000000000009001905344130100000000000010000052012200000000000000d000000000000f000000000001800000000000160000000041100000000000000b000000000000500000505042010000000000011000000000000a000000000000b000000000000900000000000070000000000000
| 7,0 => 0x900000000000070000000084100000005210d2000000000000009000000000000500000535042010000000000003000000000000c000005040a20000000000000080000000000000000000000000900000000000070000000000014000000010810000000421042010000000000003000000000000800000000411010000000000013000000000000a000000004110000000000000040000000000009000000000001600000514802010000000000009000000000000c00000324c820000000000000050000000109100
| 7,1 => 0x4000000000000e0000000080100000000000e10000000000000050000000104100000000010010100000000c8101000000000000700000544c020000000000000020000050412200000000000000e000000000a1000000000000019000000010d1010000000100101000000000e10000000000c410100000411002000000052504201000000000000c000000010d1000000000000003000000000000b00000000000170000000000003000000000000e00000520c1200000000000610000000540842010000000002100
| 7,2 => 0x90000000100101000000000000a00000000000040000000000008000000000210000000544c02000000000000009000000000001000000000000190000000109100000000000000c00000001011000000000108100000000000000a0000000006100000000000000b0000000000004000000000000800000000c11000000000104100000000000000a0000000000005000000000000700000058c5201000005110d20000000000000050000000000007000000000000b00000058c8201000000000a1000000000000005
| 7,3 => 0x10c1090000000000005000000000000300000001081000000000000007000000000001100000000000030000000002101000000000000600000000000090000000104101000000000000a00000001051010000052412200000000000000100000028062000000020480200000000000000e00000000000160000000000003000000000000e0000000000008000000000000500000540c9200000000000000c0000000000003000000000000a000000000a100000000000000b00000000000080000000000007000000000000a
| 7,4 => 0x430c020000000000000110000000000003000000000000a0000000002101000000000000300000000000000000000000005000000000000c00000000c1101000000000000d00000000811000000000000018000000000001900000000000070000000000010000000000001000000000000060000052006201000000000a1000000052041201000000000000e00000000000140000000000012000000000e101000000000001600000058c8200000000000000a000000000000f000000000000a000000000000c00000000c5100
| 7,5 => 0x900000000c810000000544c02000000000000011000005408020100000540c1201000005210d200000000000000e0000000000018000000000000a0000032484200000000000000a000000000000e000000000000e000000000000900000000000050000000000009000000000000a000000010d101000000000000b0000000104101000000000000700000000801000000000000004000000000000c00000000000090000000000009000000000000500000000c0101000000008410000000520122010000000000001
| 7,6 => 0xc00000000000000000000101101000005200220000000001011000000000000012000000000000a0000000000009000000000000a000000000610100000324c8200000000000000f00000000000000000000012101000005010920000000000000170000000000004000000000000b00000000000050000000000002000000000000c00000000c4100000000010c103000000000000f0000043501201000000000000000000000000190000000000008000000000000100000000000050000000000004000000000000a
| 7,7 => 0x300000000000050000000000002000000000000200000000c910000000000000030000000080101000000000000a000000000001900000000000000000000000003000000010c100000000000000e000000000001700000000c0100000000000000c000005448020000000000000080000000109100000000000000a0000000000016000000588020100000530022010000042101200000000000001400000058812000000000000009000000004010000000000000080000054484200000000000000100000000c0100
| 7,8 => 0xa00000000000040000000000011000005200e2000000000000009000000000000c00000000c0101000000000000600000001051010000000000003000000000000c000000000210000000000c91010000000000009000000000000800000000401000000000000017000000000000100000320c02010000000000007000000004010100000000811000000000000002000000000610100000000000080000000000004000000000000c000000000000500000434c5201000000000000800000000061010000000012101
| 7,9 => 0x6000005348420100000000000030000000000002000005440e2000000000000005000000000000900000000021000000000000001000000000000500000000c8100000000000000800000000000050000052101200000000000000e0000000012101000000000000a0000000000001000000000000a000000000001200000540c9200000000001210100000000000090000000084100000000000000700000000000090000000040101000004210120000000544c0200000000000000900000000851010000000000018
| 7,10 => 0x8010500000534412010000000000001000000001210100000000c0101000000000000500000000c110100000000000050000000012101000000000000a000000000000a0000052440200000000000000a000000000000000000000000000000000012101000000000000700000000000050000000000007000000000000a000000000000e00000000c510100000000811000000000000014000000000000400000000000090000000000009000000000000a0000000104100000000000e100000000000000800000430c0200
| 7,11 => 0xa00000000000030000053504201000000000000e000000000000c000000000000a00000000c110100000000c11000000000000007000005310120100000324c0200000000000000c000000000000e00000028062000000000000002000000000001000000324c820000000000000160000000000010000000000001200000000c8101000000000000500000000000090000000000001000000000000900000504062010000000000008000000000000a000000010c101000000000000500000544022000000000000019
| 7,12 => 0xc41080000000000000000000000000a0000000000005000000000000c000000000000e000000000210000000000000000000000002100000000000000700000000000050000000000000000000000a10000000210802000000000000003000000000000c000000000000c0000000041100000000000000d0000000000003000000000e1000000000000008000000000000a00000540c0201000000000000000000324c82000000000000000000005301220100000000000160000000108100000000000000a0000000104103
| 7,13 => 0xa000000000000200000000000070000000084101000000000000500000000000020000000000008000000000001100000544c02000000000002101000000000000a00000058c0200000005150c201000000004110100000000000030000000000004000000004010000000524c4200000000010810000000000021010000000000003000001044020100000000000020000000000005000000000000a0000000000008000000000000300000000000070000000000010000000000a10000000048022010000000101100
| 7,14 => 0x81100000000010110100000000000190000000000010000000000000900000000c11010000000101100000000000000c000000000000900000000000000000000002100000000004110000000000000020000052040201000000000000d000000000000300000000c11010000000000005000000000a10000000000000100000000000003000000000001900000000000070000000000003000000000000c000000000000a000000000000e00000544c8201000000000000800000000000010000000000003000000000000b
| 7,15 => 0x80000000000000000000000000a000000000e101000005001220100000000c410800000000000080000000000002000000000000a0000000006101000000001210100000000000030000000000008000000000000a00000000c410800000540c920000000000000050000041101201000000000000a0000000101100000000000000a00000520c520100000540062010000000000005000000000000a00000544c92000000000000005000000010c1000000000000016000000000000000000000021010000000000003
| 7,16 => 0xa000000000000f0000000000009000005448420100000535082000000000085100000000000000a0000000080100000000000000400000001001010000000000013000000000000800000000061000000053002201000000000000f000000000e1010000000006101000000000000700000000000190000000000008000000000000f000000000000d0000000000008000005048420000000000000010000000000007000000000000700000000000030000000000008000000000001900000430c02000000000000000
| 7,17 => 0xc810000000544c0200000000000000800000000000090000000000011000000000000a0000000000001000000000000a00000000000030000005840200000000000000700000540c82010000000000009000000000e10000000000000020000000000009000000000000d0000000000014000000010910000000000000000000000101101000000000000300000511092000000000000000000000000000a00000000061010000000000005000000000000300000000000070000000000019000000000000f0000000000002
| 7,18 => 0x3000000000000000000000000030000000000009000000010d101000000000000500000544c0200000000000000700000000000070000000000007000000000000a000000000000c0000000101101000000000000c000005240e20000000000000080000021080200000000010d101000000000000300000000061010000000000004000000000000a000000000000f000000000000e00000000000050000053484200000000000000800000544412010000000080101000000000000500000324c82000000000000009
| 7,19 => 0x500000000c1100000000000000e00000540c9200000000000000a000000000000a0000000000008000000000000f0000000000013000000000000a0000000002101000000000000a000000008110000000514c82010000000101100000000000000a000005050420000000000000040000000000005000000000a10000000000000050000050109200000000000000a00000058c5201000005440e2010000000000006000000000000b000000000000e00000000000100000053101200000000000000d0000000000009
| 7,20 => 0x9000000008010000000000121000000000041101000000010c100000000000000b0000000000009000000000000a0000000000001000000000000a00000544c12000000000000009000000000000100000000000090000000000007000000000000000000000000090000000000005000000010d1010000000000004000000008110100000001081000000000000003000000000000f0000000000008000000000000e0000000000005000000000000f00000000c0101000000000000900000535082000000000041101
| 7,21 => 0xb0000000000009000000000000f000000000000a0000000000007000000000000c000000000000a00000000000020000000000004000005200e200000000000000a0000000000009000000010d100000000000000100000000c110100000000000110000000080102000000000000a000000000e10000000000000020000000000005000000000000900000000000070000000012100000000010d101000000000000b00000000000040000000000005000000000000800000000401010000000000009000000000e100
| 7,22 => 0x8010500000000000080000053508200000000000000e000000000e10100000000021010000000105101000000000000a000000010d10000000000121000000000000001000000000000c0000000000002000000000000300000000000180000052101200000000000000f0000000000005000000001210000000000000070000000000017000000000000500000000000040000000000000000000000000f000000000000a0000000000007000005408020000000434c8201000000001210000000320c42010000052006201
| 7,23 => 0x534022010000000000005000000000e10100000000000010000000000009000000010410100000514c02010000000109100000000000000900000000000020000052440200000000000000a000000000000e00000324c0200000000000000a000000000000a00000210802000000000000005000000000000f00000304c0201000000000000b00000000c51010000000000006000000000000500000000000140000000000009000000000000000000540c820000000000000050000000000007000000000000a0000000000010
| 7,24 => 0xa000000000a100000000000000e0000005901201000000000000f0000000006101000000000a10000000324c8200000000010110000000000411010000000006101000000000000a000000000000c000000000000800000000000000000000000018000005010d2010000000000003000000584020000000000000040000000109109000000000000f0000000081100000000000210100000000c41010000054402200000000010510000000000000070000000000008000000008410000000000000180000000000019
| 7,25 => 0x110000000108100000000010410000000000021010000000105101000000000000e0000000000004000000000000800000001081000000000000003000000000610000000421042000000000000003000000000001900000000000050000000000014000000000000800000544c8200000000008410000000000000000000000000001000000000000c000000000e100000000010010000000000000020000000000007000000000e1010000000000014000000000000900000000c11010000000041101000000000000c
| 7,26 => 0x2000000008110000000058c0200000000000000c0000000000003000000000000c000000000000f0000000000007000000004010100000000c11000000000000018000000000e100000000004010100000531052010000000000008000000000000c0000000000009000000000e1010000053406201000000000000800000500c9200000000000000a000000010c10000000000c510000000000c0100000000000e101000000000000c0000000109100000000000000500000000811000000000000017000000000000e
| 7,27 => 0xa000000000000200000000000070000000101101000000000000c0000000000002000000000000a000000000000100000520c1200000000000000000000000021000000000000005000000000000a00000000c0105000000000000700000000c5100000000000000900000000c010000000504c820000000000000090000000000007000000000000f000000010d10100000000000090000000000013000000010010000000000000090000000002100000000000000d0000000000008000000000a1010000000000009
| 7,28 => 0xe10100000520c1200000000000000e0000000101100000000000000300000000c0100000000010410000000544c920000000000c01010000000000003000000008410300000000c510100000000000050000000000007000000010d10000000000000010000000000008000000008110000000000c410c000000000e101000000000001200000000c5101000000000000e000000000000e000000000000a000000000000900000000c91000000000000005000000000000a0000053508200000000000000a00000000c9100
| 7,29 => 0x425082000000000000007000000000000e00000000000050000000000008000000000000e000000000000a00000000000000000000012101000000000000a000000000000a00000000000080000000006100000000000610000000324c820000000544c02010000000000019000000010d100000000000e100000000000000100000000000090000000000003000000000000c000000000a1000000000000005000000000000900000000c81050000005840200000000000000a000000000610100000000121010000050406201
| 7,30 => 0x210100000000c8100000000000000a00000000000080000000000013000000000000a00000000000070000000000000000000001210100000000000030000000000004000000000000900000505082010000000000009000000000000200000540c520100000000000190000000084101000000000000f0000000101101000000000000f000005250420000000501052010000000000007000000000000a0000000000007000000000000a000000000000a0000000000012000000000000500000000000050000000000019
| 7,31 => 0x300000000000190000000000003000000000000a0000000000002000000001210100000501092000000000040100000001044020100000000000000000000000003000000000000900000000c01000000000000010000000000000600000000000000000000000008000000010d1010000000041101000000000001200000000021010000000000007000000000000c0000000000007000000000a101000000000a1010000000081100000000000000a0000000000005000000000000900000001091090000000104100
| 7,32 => 0x700000000000190000000081100000005344020000000000000110000000000009000000000000e000005240e200000000000000f00000000000040000000081100000005100e20100000000000080000000000000000000000e101000000000a100000000000000c000000000000100000000000000000000000000000000004110100000524c0200000005240e2000000000041101000005348420000000000000060000000000002000000000000d0000000000005000000001210000000000c1100000000010d101
| 7,33 => 0x80000000000001000000000610100000000000110000000000008000000010010000000000000070000000000005000000000000a0000000000005000000000e100000000000e101000000000000300000000000050000000000006000000000000100000000c810100000000c9100000000000000e000000000000000000000000070000051101201000000480e2010000000000005000000000000800000000000050000000000008000000000000c00000000000070000000000008000000010c10000000000c4101
| 7,34 => 0x1041000000000012100000000000e1000000000000019000000000000300000000000080000053109200000000000000a000000010910000000000061000000000006101000000000000000000000000090000000000007000000000000c000000000000a00000000c11000000000000011000005440220100000000c5101000000000e100000000000000e000000010d10000000000000050000000000008000000000000a000000000000200000000000000000000100101000000000000a0000000041101000000000000b
| 7,35 => 0x19000000000000200000505042010000000000001000000000610000000000c810000000000000180000000000003000000000000a0000000084103000000000000400000540c82010000000000012000000000001800000540812000000000000004000000000000900000000801010000000000018000000000000e000000010110700000000021000000000000009000000000001000000314c0201000005108120000000000000070000000000008000000000000200000000411010000000000005000000000000a
| 7,36 => 0x7000000000e101000000008110000000000121000000000000003000000000001900000000c41010000042101200000000000001100000000c1101000000590d20100000540c82000000053006201000000008010000000204802000000000000008000000000000900000000c1101000000000000e0000005908200000000000000c000000000000c00000500c5201000005250420000000000c410e0000000000002000005201220000000001011010000000000008000000000001400000000000030000000000018
| 7,37 => 0x8000000000000a00000000121000000000000008000000000000100000000000080000054040200000000000000a000000010c10000000001011010000000041101000000000001400000000c5101000005440e201000000000000a0000000000008000000000000700000000000030000000000007000000000000a0000000000003000000000000300000534402000000000000000000000000000c0000000000008000000000000c000000000000a00000421042010000000000002000000000000300000058c0201
| 7,38 => 0xc0101000000001210100000504122010000000040101000000000000f0000005905201000000000000900000000c1101000000000000300000000000090000000000005000005100a20000000000000050000000000005000000000000a00000544c8200000000000000700000000c110100000421042000000000081100000000000000c0000000000014000000000001600000544c52010000000000011000000010010000000000000090000000000004000000001210100000000411010000000000000000000000000a
| 7,39 => 0x504c8200000004350120000000000000130000000000005000000000000a000005308420000000059082000000000000004000000000000700000058c52010000000000019000000000000100000544402000000000000004000005050c2010000000105101000000000000800000000000050000000104101000000000000f0000000002100000000000001900000000c8100000000000000f00000000851000000000000008000004350c201000000010d1010000000104100000000000000200000000000030000000002101
| 7,40 => 0xa000000000000300000000000090000000000008000000000000c000000000000e0000000000005000000000000900000000c810500000304c0201000000010810300000000c9100000000000000c000000000000e00000000c510100000000401010000051081200000000008110000000000c91000000000000017000000000000c0000000000013000005250420000000310c12010000000000007000000000210000000000000080000000006100000000000000700000310c0200000000000001600000000c1100
| 7,41 => 0x10000000105100000000000001100000000000010000000000008000000000001100000000000030000000000000000000000e100000000010d1000000000000001000000000000900000000000010000000000007000000000001200000000000050000000000005000000000000a00000000000070000000000004000000000001200000000000090000000105101000000000000a000000000000a00000000c51010000052440200000000000000c000000000000c000000000000100000000000070000000000003
| 7,42 => 0x54040200000000000001400000000000070000000000004000000000000a00000000000190000000000018000000000000100000000000020000000000004000000000000c00000000000020000000000009000000000000800000000000020000000000009000000000e1010000000000018000000000000c0000000000000000005110d201000000000000e0000000006101000000010110100000000000090000000000009000000000000b0000000000001000000000000c000000000001000000000000080000000041101
| 7,43 => 0xc00000510c1201000000000a101000000000000700000000000000000000000011000000000000200000000000020000000108100000000000000900000000000070000000000002000000000000300000000000070000000000005000000000000c000000000000a0000000000008000000001210100000000000130000000000008000000000000c000000000000f000000000a100000000010010000000000000090000000109100000000000a1000000000000009000000000000300000000000050000000108100
| 7,44 => 0x21000000000006101000000000000600000000000050000000000009000000010110100000000841010000000000003000000000000c0000000101101000000010d1000000000000005000000000000800000544c02000000000000008000005108120000000000000090000000000017000000000a1000000000000009000000010d10000000000121010000000000007000000000000a00000059012000000000000000000000000000a00000001011010000000105100000005010d2000000000000019000000000000e
| 7,45 => 0x12100000000000000000000000c91000000000105101000005010520100000514122010000042508200000005110d200000000000000a00000430c0201000000000000c000000000000c000000000e1000000000000001000005040e201000004350120100000000000050000050412200000000000001500000544c02010000000000002000000590420100000000c410100000000000020000000000005000000000000b0000000000001000000000000100000540c42010000000000003000000000e1000000054440200
| 7,46 => 0x540812000000000000003000000000e10100000058c4201000000008010100000000000020000000000019000000000000e000000000000a000000000e100000000000610100000000801010000000000001000000000000300000000c0100000000000000a00000000000060000000104100000000000000300000001091000000000000004000000000000e00000505082010000000108100000000008010000000038022010000000000003000000000000300000000000030000000000001000000000000a00000000c8101
| 7,47 => 0x90000000000009000000000000a00000000000030000000000008000000010c1000000000000003000000000000a00000000000050000000000003000000004110100000000c8100000000380a201000000000000c000000000000a000000000000e0000000000008000000000000800000540402000000041101201000000000000800000434c520100000314c4201000000000000c00000000021010000000000018000000000210100000000000070000000108108000000000001300000001041010000000000003
| 7,48 => 0x5110120100000000000080000000000008000000000000a0000000000005000000000000c00000000000080000000000009000000000001300000059042010000000081100000000000000200000000000020000000000005000000000000b000000000000a000000000e101000000000000e000000000000a0000000000003000005340a2000000000000000000000010d1000000000000016000000000000f00000000000050000000000005000005100e2010000000000001000000000000c0000000000012000000010c109
| 7,49 => 0x411010000000000004000000000000900000058c8201000005210d200000000000000300000000000190000054440200000000000000a00000000841000000000080100000000000000d0000000000000000000000000300000544c020100000000000170000000000012000000000000500000000c51010000000105101000000000000500000530802010000051002201000000000000a00000000000090000000000009000000008110000000000c0101000000000000300000504c4201000000000000d0000000000009
| 7,50 => 0x9000000000000400000000000060000000081100000000000000a0000000000003000000000000a000000000000f000005148020100000000000100000000040100000000000000b000000000000400000000000020000000080101000000000000a000000000000a0000000000010000000000000900000544c82000000000000009000000000a10000000000841010000054402201000005010d200000000000000e0000000000001000005444020100000000000110000000000009000000000000d000000000000b
| 7,51 => 0x19000000000000500000000c81010000000080100000000480e20000000000c410c000000000000a00000058c820100000000000020000000000011000000000000a00000500c520100000000000080000000000005000000000000e000000000a10000000000000080000000000002000000010d10100000000c410100000000000070000000000007000000000000a00000505082000000000000008000000000000b000000000000a000000000000c000000000000d000000000a100000000010d101000000000000c
| 7,52 => 0x800000000000050000000000003000000000000b000000000000a0000000000001000000000e10100000000c510500000000000010000000000008000000010d10000000000000020000000000007000000000610100000058c02010000000000005000000000000a00000000811010000000000007000000000000a000000001210100000000c8100000000000e10000000000000090000000000005000000000000900000000000040000053012200000000000000a0000000002100000000000000200000310c0200
| 7,53 => 0x900000544c5201000000000000c000000000e101000000000000e000000000000c0000000000018000000000a1000000000000004000000000000c0000000041101000000000e100000000000000a000000000000800000000c91000000000000009000000000000a00000000c51010000000000019000000000000e0000000000007000000000000400000000c51050000000000008000000480e2000000000000004000000000000c000000000000e00000430c020000000000000010000000000004000000000000a
| 7,54 => 0xc00000000000160000000000008000000000000a0000000000011000000000000f00000000121010000043504200000000000000c000000000000e00000324c82000000000006101000000000000900000000000050000000000000000000000000000000000000030000000000002000000000000a000000000000900000000121010000000000009000005010d20000000000411010000000000005000000000000400000000121010000000085100000000000000a000000000001200000000000110000000000007
| 7,55 => 0xc0000000000012000000000000000000000c110000000000000190000052040200000005404120100000510022000000053101201000000000000e000000000000100000000c01010000000000008000000000e100000000000a1000000000000004000000010c10100000000c4100000000000000f000000010c100000000000000500000000000030000000000002000000000000800000000841000000000100100000000000000a00000000061010000000000009000000010d100000000000000f0000000000003
| 7,56 => 0xc00000000000020000000000008000000000000f000000000000e0000000000009000000000000800000000c51010000000000007000000000000e000000000000e00000000000080000000000002000000004110100000544c020000000000000020000000000007000000000000900000000000080000000000008000000000000c00000000c0100000000000000800000000801000000000000008000000000000a00000000000050000000000009000000000000a00000540412010000000000017000000000000a
| 7,57 => 0x85101000000000000b000000000000e000000000000e000000000e100000000000000a0000000080101000000000000e00000000000070000000109100000000000000c000000000000a000000000000a00000000000080000000000011000000480e200000000000a101000000000000800000001091000000005909200000000000000d000000000000c00000000000110000053412200000000010d100000000000000a0000053402200000005140e2010000000000008000000000000100000000c51010000000000001
| 7,58 => 0x7000000000000100000000c9100000000000000c000000000000500000544c42010000000000009000000000000a000000000000700000000801000000000000004000000001210100000000000040000000000008000000000000e00000000000110000000041101000000008110000000000000010000000006101000000000000c000000000000d00000500062010000000040101000000000000300000000000090000050484200000000000000e000000000000800000000841000000000002101000004350c200
| 7,59 => 0xe1010000000000006000000000000a000000000001000000000061000000000000008000000000000e0000000000003000000000000500000000021000000000000004000000008410000000000000050000000000008000000000000c00000525002000000000000008000000010410000000001051010000000000009000000000000c000000000a1000000000084100000000001210100000000c41000000000000005000000000000400000058c92000000000000010000000000001700000000000030000000000013
| 7,60 => 0x434c92000000000000003000000000000500000000000080000000000008000000001210000000000000080000053101201000000000000d00000000000030000000000001000000010c10000000000121000000000000009000005110d20000000000000000000053105201000000010c1010000000000006000000000000e0000000000013000000000000800000000000130000000000007000000000001700000000000030000000000005000000000000f00000000c510100000504c820000000001051000000000108101
| 7,61 => 0xc0000000000000000000000000400000000000070000000000009000000000000600000000801000000000000007000000480e20000000000000020000000000002000000000000c000000000000e000005108120000000000841000000000000009000000000000000000000c8103000000000001000000000c91000000000012100000000000000f00000000000030000000000007000000000000300000430c0201000000000000000000540c420100000000000070000000000007000005200220100000000c0101
| 7,62 => 0x9000000010410100000000061010000000040100000000000610100000000801010000000000007000000000000b000000000000800000544c8201000000000000500000540842000000000000004000000000000800000000000030000000000009000000000210000000000000080000000000002000005100e201000000000000f00000000000080000000000005000000000e1010000000000009000000000000f0000000000002000000001210000000000000110000000000009000000000e1000000000108101
| 7,63 => 0x30000000002101000000000000700000000000080000000002100000000000000f00000000000060000000000016000004350c200000000000000c00000000c11010000000000009000000010d101000000000610000000535082010000000101101000005348420100000314c420100000000021010000000000005000000000e101000000000e1010000000080101000000000000000000000c1100000000000000c00000059092000000000000017000000480a201000000000210100000000000100000000101101
| 7,64 => 0xc51010000000000018000000000001900000000c010000000000000040000000000010000004350120000000504c4201000000000000c00000000000080000005904201000000000000e000000008010000000000000080000000000003000000010c1000000000000008000000000000f000000000000200000000c51050000000000008000000000000500000000000050000000000007000000001210100000000000190000000000007000000000000500000000c1101000000000000200000000841020000000000003
| 7,65 => 0x800000058c42000000000000014000000000000500000000000070000000000009000000000000c00000000000070000000000005000000000001700000000c010100000404412010000000000019000000000000c00000000000030000000000008000000000a1000000000000016000000000001900000000000050000000101100000000010810000000048022010000021080200000000000e101000000000000c0000003802200000000010810100000504c82010000000000003000000000000700000000c5100
| 7,66 => 0x400000000c0100000000000000d000000000000200000000c8100000005348120000000544c1201000000000000500000000c9100000000004110100000000000160000000081100000000000a10000000000000040000000000007000000000000700000000000040000000000008000000000000c000000000000c00000000000040000000000003000000000000a000000000000e00000000000050000000000009000000000000c0000000081100000000000000f000000000001000000000000050000000000009
| 7,67 => 0xe000005041220000000000c01010000053012200000000000000f0000000000008000000000000d000000000000c000000000000c00000000841010000000000009000004350c200000000000e100000000010810000000000000070000000108101000000000000100000000000040000000000008000000000e10000000000000020000000000007000000000000900000510022000000000000009000000010d101000000000000e000000000000800000314c4201000000000000c00000059092000000000000009
| 7,68 => 0x900000000000070000000000007000000000000900000000000010000000000007000000010c101000000000000900000000000000000000000008000000000000800000000000080000000109100000000000210000000000000090000000040100000005341220000000058c120100000534022000000000000003000000000000800000000000090000000000011000000000000200000000000050000002806201000005448020100000000000040000000000003000000000610100000000000030000000000002
| 7,69 => 0x100100000000000000300000000000060000000000003000000001210100000000c81000000000041101000000000000200000324c8200000005350820000000000c110100000000061010000000000004000000000000e000000000000700000000000020000000084101000000000000c00000000000030000000000019000000000000700000520412010000005840200000005048420000000320c42010000000000017000000010910000000000000020000000000000000000000000700000000000080000000000008
| 7,70 => 0x9000000000000500000058c42000000000000007000000000000800000000c9100000000000001900000001041010000000000009000000000000c00000514c0201000000000000400000000000070000000000006000000000000d000000000a1000000000002100000000000000000000000c91000000000000012000005400a200000000000000200000000c01000000000101100000000000000c00000000000030000000000009000000000000500000000c4100000000000000b00000038022000000000000008
| 7,71 => 0xf000000000000a000000000000900000000c4108000000000000e000000000e100000000000000b00000058802010000000000007000000000210000000001091000000000000000000000000a1010000000006101000000010810000000000c11000000000000007000000000000e0000000000008000000004110000000000021010000000000012000000000000000000000c0101000000008010400000434c9200000000000001700000540412010000000000003000000000000a00000504842010000000000008
| 7,72 => 0x10000000000210100000000000050000000002100000000000e1010000000108100000000000000400000531052010000000000004000000008510000000000c4101000004350c200000000000000400000000000080000053006201000000000001200000000000070000000109100000000000000900000001081000000000080101000000010810000000000000140000000081100000000000000800000000000090000000000002000000000000c0000003802201000000000000c00000000000030000005884200
| 7,73 => 0x1200000001001010000000000001000000000000c000000000e1000000043501200000000000000a0000000000007000000010c109000000000610000000000401010000000000019000005310120000000534802010000000000002000005408420000000000000090000000000016000000000000e000000010d10000000000000090000054480201000000000000f000000000000300000000000070000000000008000000000000a00000000000050000000012100000000000000c00000000c91010000000000011
| 7,74 => 0x21010000000000004000000000000400000000000110000000000005000005210d2010000000000007000000000000200000058c420000000000000050000000000006000000000000500000000000090000000101100000000000001400000000000070000000000005000000000001500000540c520100000000000070000000000008000000000000e0000000000007000000000000d0000003802200000000000000e00000000121010000000000007000000000000c0000000000001000000004010000000544c4201
| 7,75 => 0x801000000000000003000000000000900000000c5100000000000000f00000000000050000000000008000000000001900000000000000000000000008000000000000b0000052002201000000008010000000304c020100000000000090000000000008000000000001200000320c0201000000000000a000000000000a000000000000500000000000090000000000004000000000000c0000002802201000000000210100000000000030000000000012000000000000300000000c510100000000c110000000434c9200
| 7,76 => 0x7000000010d10000000000000040000000000005000005210520100000520c12010000000000002000000000000f000005341220100000000000090000053402201000000000000a000000000000100000000c410000000058c8200000000000000500000000000080000000000019000000000e101000000010110100000000000040000000084100000000000000700000000000020000000002101000005344020000000001081010000000002101000000000e100000000010410100000000000020000000081100
| 7,77 => 0xc01050000000000007000000000001200000000401000000000012100000000000e1010000053481200000000000000c00000000121000000000041101000000000001400000000c110000000000061010000000002100000000000000500000510c12010000000000008000000000000800000000c010500000535042000000000101101000000000000b0000000000008000000000000e000000000000a0000000000008000000000000700000000000080000000000005000000000a10100000000021010000000000004
| 7,78 => 0x90000053012200000000008410000000531012000000000000001000000000e10100000000c01010000000108108000000001210100000000000070000000000010000000001210100000000c410c0000000000009000000000610100000411012010000000000009000000000000d00000000000060000000002100000000010510100000000000070000000081100000000000000200000001041010000000000005000000000000a000000000000400000000021000000000000007000000000000e0000053504201
| 7,79 => 0x61010000000109100000000000000c00000001081000000000000006000000000000a0000000000009000000000000a000000000000a0000000000003000000010510000000000000080000000006101000000000000d00000000000160000000000009000000000e100000000000000c000000000000a00000000000040000000100101000000000e1000000000000009000000000000a0000000000012000000000001800000000000030000000000009000000000000a00000000121010000000000003000000000000a
| 7,80 => 0x5400220100000304c020100000000000120000000000004000000000e100000000000000a00000000c9100000000000a1000000052012201000005400a2000000000000012000000000000900000530402000000000101101000000000000200000000c1101000000000e100000000000000300000000841000000000000008000000000000300000000061010000000000008000000000000500000001051010000054441201000000000000800000000c0100000000000001900000000c110000000000000180000000000018
| 7,81 => 0xd00000000000080000000000003000000000000d0000000000017000000000000300000000000020000000104100000000000000900000000000070000000000009000000010c101000000000000a00000000061000000000000008000000000000c00000000000090000000000008000004050020000000514c8201000000000000c00000000000090000000000008000000000000e000000000a101000000000000b00000314c420100000001041010000001802201000000000000400000000000030000000000001
| 7,82 => 0x5000000010410100000000000000000000000001000000000000300000000411010000000000008000000010d101000000000000a0000000000004000000000001300000000000050000000012100000000000000800000000c0101000000000000900000000121010000050412201000000000000800000544c42000000000000006000000000000e00000000c910000000000000010000000000003000000000000e00000000c010100000000000070000000000005000000010110100000000000050000053101200
| 7,83 => 0x600000000c4101000000000000500000000000080000000000000000000000000d00000000000100000053081200000000000000c00000000000070000000109100000005048420100000540c0200000000000000a000000000000e000000000000300000000000060000000000008000000000001900000434c8201000000008410300000000c9101000000000000000000544812000000000012101000000000000a000000010510100000000c8100000000000000a000000000000900000000061010000053504200
| 7,84 => 0x700000540c42000000000000011000000000000c0000000000008000000000000e00000000c510100000000000080000000000003000000000000e00000000000090000000000009000000000000800000000000190000000000009000000000000c000000000000b000000000000d0000000101100000000000000a000000000000a00000000000030000000000003000004210120000000000000070000000000015000000000000800000000000090000000000003000000000000c00000000000070000000084100
| 7,85 => 0xe10000000000000090000000000003000000000000800000000000040000000000004000000000000700000000c0100000000000000a0000000000003000000000000c000000000000b000000000000900000000c1101000000000000000000058802010000000000003000000008110000000000000080000000108100000000000000f000000000001100000000000010000000000002000000000000a000000000000a000005404020000000510c9200000005344120100000000411000000005901201000000010d100
| 7,86 => 0xa00000000061000000054440200000000000000b00000000000080000000000009000000000000500000000021000000000104100000000000000700000000000000000000040101000000010c10000000000c81010000000000003000000000000c0000000100101000000000000100000000000070000000000004000000001210000000000000190000000000008000000000000a00000000000140000053012201000000001210100000000841000000000000007000000010c1000000000000009000000000000a
| 7,87 => 0x8000000000000a000000000000c000000000001900000000c9100000000000000300000001081000000000000003000005400e200000005344020100000000000030000000000018000000000000a000000000000d0000005840201000000000001100000000000080000000000007000000000000d0000000000003000000008010000000000c1101000000000e101000000000000800000000000020000000000005000000000000a0000020480200000000000000a000000590d20000000544802010000000000016
| 7,88 => 0x10d100000000000000600000000021010000000000013000000000000c00000520c52010000054006201000000000000a0000000000007000000000000800000000c0101000000000000c0000000040100000000000000300000000000090000000000005000005340620100000535002000000000012100000000000000a000000000000c0000000000007000000000000a0000000000008000000000000f000000000000a0000000000008000000000000c000000000000e0000000000003000000000000c000000000000e
| 7,89 => 0xa0000000000006000000000000a0000000000009000000000000a000000000000f00000000c0104000000000000a000000010d100000000000000f000000000000500000000c01000000000000011000000000000900000000000050000000000003000000010d100000000000000500000000841010000000000005000000000000b000000000000500000000000070000000000004000000000610100000000000020000000000001000005300a2000000000000008000000000000300000430c0201000000000a100
| 7,90 => 0x5000000000000c00000000000050000052101201000000000210000000001041000000000000009000005210520100000000000080000000109101000000000000e0000053412201000000000000a00000000851000000053402201000000010d1010000000000008000000000210100000000c1100000000000210000000314c4201000000000210100000000c0104000000000000e000000000000900000415042010000000000009000000000000a00000000000030000000000007000000000000e0000000002101
| 7,91 => 0x70000054440201000000000001100000000000040000000000012000000480e2010000000012101000000590420000000535042010000005901200000000000000a000000000000f000000000000b000000000000700000000c11000000000041101000000000000800000530402000000054441201000000000210100000000000170000000000018000000000000300000000000020000000000008000000000000a00000514802010000000000004000000000000e000000010d1010000000000009000000010c100
| 7,92 => 0xc000000004110100000000000050000000000009000000000000300000000000050000000000009000000000000a000000000000c0000000000004000000000000c0000000000005000000000001800000000c01010000000109100000000000000a00000000000030000000000007000000010d100000000000000c0000000000005000000000000e0000000000002000005348420100000000000020000000000005000000000e1000000000000002000000000000c000000000e101000000004110000000000c1100
| 7,93 => 0x5300a20000000000000110000000006100000000000000d000000000000c000000000000a00000000000010000000105101000000000000a0000000000004000000000000e0000000000004000000000a100000000000000c00000000c11010000053504200000000000000a0000000002100000000000000d00000000000120000000000003000000000000c00000000000010000000000008000000000000c000000000610100000000000190000000000009000000000000f00000000c51010000000000007
| 7,94 => 0xc000000000000c00000000c110000000000000020000000000002000000000000e000000000000d000000000000e000000000000c0000000000008000000010810000000001051010000052012201000000000000c000000000000e000005340a2000000000002100000000000000e0000000081100000000000610100000000021000000000000009000000000000d000000000000d00000544c02000000000000007000000000000a00000000000140000053500200000000000000c000000590c201000000000000c
| 7,95 => 0xc000000004010000000524122000000000000001000000000000a00000000000100000000100100000000008410000000510c92000000000006101000000000e100000000000000a000000000a100000000000000c000000000000a0000000012101000000000000a000000000000c000000010c100000000000000c000000000000700000000000010000005904200000000000000800000000000130000000006101000000000000c000000000000900000000000090000000104101000000000000c0000000040101
| 7,96 => 0x100000000000019000000010d100000000010410000000000c0100000005348420000000038062010000000012100000000000000900000504c8200000005000620100000059052010000051402201000000000210100000058c82000000053101200000000000000900000000000090000000000015000000000000100000000000030000000041101000000010d100000000000e10100000000000090000000101101000005440e20000000000000030000000000005000000000000e00000000000020000000000003
| 7,97 => 0x21010000000000009000000000000c000000590d2000000000000003000000000000900000000000010000000000010000000000000d0000000000009000000000000a000000000000700000000c51000000000000016000000000000800000540c5201000000001210100000000c01010000000012101000000000000c0000051109200000000000210000000001091000000000000011000000000a10100000000061000000000002100000004350c2010000000000005000000000000700000000021000000000041100
| 7,98 => 0x9000000000000f00000000000160000000000007000000000000a00000544842000000000000019000000000001000000001051010000000002100000000000000200000520022000000000000008000000010c10000000000000050000000000009000000000001400000000021000000000000008000000000e100000000000e100000000000000000000000000050000000002101000000000000200000000000070000000000009000005300a200000000000000a000004250820000000000000020000000000007
| 7,99 => 0x4000000000000a000000000a101000000000000900000038062000000000000007000000000000c0000000000009000000000e101000000000000500000058c12010000000000009000000000210100000000c51000000053441201000000000000400000000c51010000000000000000000000000900000000c0101000000000a1010000054480200000000000000700000000121000000000000004000000000000300000000c1100000000000000c000000000000a0000000000010000000000000a0000000041101
| 7,100 => 0x1000000000000b000000000000b0000000000014000000000000700000000811000000000000009000000010d10100000001011010000000000008000000000000b0000000101101000005308420100000000021000000053012201000000010d1000000000000009000000000000900000001001010000053402200000000000e101000000000000c0000000006101000000004010000000000000080000054002201000000000001000000000000070000000000006000000008010000000000000090000000000008
| 7,101 => 0x81101000005050c2010000000000001000000000000600000000000080000000041100000000010d1010000000000008000004350c201000000000000d00000000000080000000006101000000000000700000000000070000000080103000000000e1010000000000005000000000000900000000000070000000000005000000000e10000000000061010000000012100000000000000a00000000000090000000000012000000000000b000000000001400000000c81000000000000009000000000000e000000000000f
| 7,102 => 0x5909200000000000000b0000000080101000000000000b00000520c5201000000000000500000304c02000000054006201000000000000a000000000001100000000000080000000000019000005200e2010000000000002000000000000e000000000000a00000000000050000043108200000000000000c000000000000a0000000002100000000000000f000000010110000000511092000000000000012000000000001900000000000030000000000002000000000a1010000000000008000000000e101000000000000a
| 7,103 => 0x15000000000000200000000c510100000001091000000000000005000000000000a00000000c1101000000000000300000000000080000000000009000000380220100000000c4100000000000210100000000000050000000000009000000000000e0000000108100000000010110300000000021010000000002101000000000000e000000000000e000005100e2000000000000009000000480220100000000000180000000000001000004350c2000000000000003000000000000700000435012010000000000010
| 7,104 => 0x520c1200000000000610000000038062000000000000009000000000000900000000c91000000000084100000000000001800000314c420100000434c52010000000000003000000000000c000000000000e000000000000900000000000020000041504201000000000000a000000000210000000000c0100000000000000a000000000000a000000000000f000000010c1000000000002101000000000e10100000544c0200000000000000a000000000000900000000000180000000000000000000000000400000000c1101
| 7,105 => 0x590d2010000000000002000000000a10000000000c010100000000000040000000000003000000010d1010000000000018000000000e101000000000000d00000000000030000054441201000000000000c0000000000019000000000000b0000000000013000000000e10000000000c410a00000544c0200000000000000300000000000080000000000009000000000000300000000000010000000002101000000000000c0000000000007000000000000a00000000061010000000000007000000000000e000000010d100
| 7,106 => 0x70000000000011000000000001300000000c5101000000000a10000000000c510100000000c810300000304c02000000000105101000000000000c0000052412200000000008510000000000000030000000000014000000000000c000000010510100000000061000000000000010000000000000a000000000000a00000000000190000051109200000000000000a000000000000a0000000084101000000000000a00000001091000000000000019000000000000700000000c91010000000000007000000000000a
| 7,107 => 0xa0000000000001000000000000e0000000000019000000000000800000000000050000000000006000000000000000000304c0201000000000000a000000000000e0000000000008000000000000d00000000801030000000084100000000000000c000000000210000000000000070000000000013000000000000a00000000c11010000000104107000000000a10000000058c82000000000006101000000000000300000000c910000000425082000000000000000000000000000300000000000090000000081100
| 7,108 => 0xc51010000000105101000005210d200000000010d10000000000000170000043104201000000000000f0000000000000000000004110100000000c510100000531012000000000000004000000000000900000000c4101000000000000c00000000c410000000000121000000003806200000000000000e00000405002000000000100100000000000000d0000000000009000000000000d000000000000900000000c11000000000000008000000000000a0000000000007000000000000900000000000110000000000007
| 7,109 => 0x20000000006101000000000000300000544c0201000000000000f00000000000000000000000008000000000210000000511012000000000000000000000380220000000000000020000000000007000000000000c000000010c100000000000000700000000000070000000000009000000000000800000000000170000053480200000000000000e000000000000e000000000000900000000000030000000081100000000010410000000000c810500000000c0100000000000000800000000c91000000000000004
| 7,110 => 0x100000531012010000054080201000000000610100000000841000000000000002000000000000e00000000000020000000000009000000000000d000000000e101000000000000a0000000041101000000590c20000000540c420100000001041000000050508200000000000000a000000000000b000000000000a000000000000700000000c1101000000000000500000520c1201000000000000b0000000000003000000000000100000058c42000000000000004000000000000e00000000000020000000081100
| 7,111 => 0xc81050000000000009000000000000700000058802010000000000002000000000000a000000010410100000510c1201000000000a10100000000000090000000000000000000000000300000000000020000021080200000000000000900000000c010100000000000160000000012100000000000000e00000000c4100000000000e10000000001001010000000000007000000010010000000000000030000000080100000005240220000000001001010000000000008000000000a10000000000000190000000000007
| 7,112 => 0xc9100000000000000900000000000040000000000010000000000610100000000000080000000000003000000000000a000000000000c00000000000030000000000000000000000000f00000001001010000000000008000000000000500000000000000000004806201000000380a20000000000801000000000000011000000001210000000000000030000053480200000000000000900000000000080000000040101000000000000a00000000c010100000000000030000000100101000005001220000000544c0201
| 7,113 => 0x80000000000000000000000000500000058c4201000000000000f0000000000013000000000000e0000000084100000000000000a000000004110100000000000020000000000000000000000000e000000000000300000000000060000000000009000000000000b00000001051010000000000009000000010c1000000051412201000000000000c000005344120100000000851010000000006101000000000000c000000000000a000000000000d00000000c41010000000000004000000000a1000000000100101
| 7,114 => 0xc00000000000070000000000008000000000001800000028022010000000000010000000590c200000000010c100000000000000800000425082000000000000008000000010d101000000380a201000000000000c000000000000e000000000610100000000c110000000000000070000000000010000000000000800000000000050000000002100000000000000700000000000080000000000006000000000000c000000000a100000000000e1010000000081101000000000001000000000411010000000000008
| 7,115 => 0x9000000000000f00000530802010000000000016000000000210100000000c0101000005100220100000000000160000053440201000000000001900000000000050000000012100000000000000500000514802010000041504201000000000000700000000000070000000000009000000000000f000000000000c00000000000090000000000002000000008110000000000c810100000001011010000000000005000000000001900000058c12000000000000003000000000000100000000c81010000000000001
| 7,116 => 0x90000000000003000000000000e000000000000900000000c510100000000000090000000000005000005440a2000000000000001000000000000200000000000000000000000016000000000000200000000021000000000000008000000000000400000000000090000050504201000000004010100000000000090000000012100000000000000f000000000000e00000000121000000000000005000000000001400000000c81000000000041101000000000000800000000c8100000000000000c00000000c9100
| 7,117 => 0xe00000535082010000000000005000000000000f000000000000e0000000000001000000380a20000000000000090000000000011000005000a200000000000000a000000000000c000000000000900000524c020000000000841000000000000005000000000000b00000000411010000000000001000005148020100000000121010000000000014000000000000b00000000c81010000053101200000000000000e000000000000c0000000000011000000000000f000000000000400000000c91000000052500200
| 7,118 => 0x80000000000004000000000e10000000000000090000000000009000000000000f000000010d10000000000c1100000000000000200000520022000000000000005000000010910000000000000070000053101200000000000210000000000811000000000101101000000000e100000000000000a00000000000010000000000002000000000000b000000000001900000000061010000000000009000000000000b00000000000080000053508200000000000000c0000000000000000005050c2000000000000009
| 7,119 => 0x10810100000000000120000000000009000000380620000000000021000000000081100000005210120000000000c1101000005150820100000000c91000000000000000000000000000200000000c010100000000c11000000000000012000000000000a000000480220000000531012000000000000003000000590c200000000000000a00000000000080000000100100000000000000a0000000000008000000590d201000000000000800000000061010000000000000000005010d200000000000000a000000000000a
| 7,120 => 0x2100000000000a10000000000c510100000058c1200000000010510000000000c91000000000000009000000000000b00000000c910000000000000120000042508200000000000a100000000010d1000000000000001000000000000800000000000070000000000015000000000000a000000008010500000000021000000005841201000000000000000000000c91000000000000003000000000000c0000003806201000000000000900000531092000000000000019000000000000a00000000000030000000000007
| 7,121 => 0x200000000000000000040500201000000000000900000000000020000000108108000000380a2000000000101101000005304120100000000c81000000000000003000000010d100000000000000700000540c0201000000000000700000000000070000000000001000000000000e00000000000040000000000011000000000000500000000000040000000000019000000000000a0000000000002000000000000a000000001210000000000000100000000000017000000000000200000000c81000000000109100
| 7,122 => 0x4110100000000000080000000000005000000000000e000000000000c0000000000008000005050c200000000000000a0000000000003000000010c1010000000041100000000000000c00000000000170000000000008000000000000d00000028062010000000012101000000000000f00000000021010000000000003000000000000300000000801000000000000003000000000000300000000c51010000054081200000000000000200000000000030000000000008000000000000b00000514c82010000000000009
| 7,123 => 0xa0000004802200000000010d10000000000000060000000000008000000000001200000000c51010000000085100000000000000b000000000000e0000000000007000000000000a00000434c8201000000000000a000000000000300000000000070000000000005000000000000a00000304c0200000000000e1000000000081100000000000610100000001011010000000080100000000000000c0000000012100000000000000700000000000070000000000007000000010110000000000000070000000002100
| 7,124 => 0x42508200000005010d2010000000000017000000000a10000000000c810000000000c110100000000000050000000000010000000000000a0000000000003000000000000800000000000080000000000010000000000000c00000540c52010000000100100000000000000c00000000000110000000108101000000000000e00000000000030000000002100000000000000200000000000050000000000001000000000e10100000058c1200000005310120100000530842000000053040201000000000000e00000000c8103
| 7,125 => 0x500000000411010000000002101000000000000900000544c820000000000841000000000000003000000000000900000000c110000000544c0201000000000001700000535002010000000000010000000000000c000000000e10000000000021000000000104100000000001210000000510c1201000000000a101000000000000f00000001041010000000000006000000010410000000000000040000000000002000000010c105000000000000a0000005901201000000000000a00000000000040000000000000
| 7,126 => 0xe000000008510100000000000020000000000019000005141220100000540c0200000000001210000000000000050000000084100000000000e1000000000000004000000000a100000000000000a00000524c0200000000000001200000000000010000000000007000000000000900000000000030000000000003000000000e10100000000c81000000000101101000005300620100000000c11000000000000003000000000000a000005050c2000000000000004000000000000a00000000000010000000000003
| 7,127 => 0x1800000304c02000000000000005000000000000a00000000c91000000000000005000000000000300000000000060000000000013000000000000800000000c810000000000841020000000002100000000000000c00000058c420100000544c8201000000000000a000000000000e0000000000002000000000000200000000000000000000000013000000000000900000000000020000000000005000000480220000000000000050000000101101000005050c201000000000000b00000530812000000052006201
| 7,128 => 0x10810100000540c5201000000010010000000000000090000000000001000000000000c000000000000c00000000000130000000000018000000008010100000000021010000000002101000000000001300000000000090000042508200000000000000a00000540c4200000005050420000000000000040000000000002000000000000e000000000210000000531012010000053406201000000000e100000000380a201000000000000500000000c9100000000000000a0000000000004000000010c1030000000000008
| 7,129 => 0x140000000080103000000000e1000000000000008000000000000a00000000c5100000000000000a00000544c1200000005308020100000001091000000000000004000000010810000000000000130000053109200000004150420100000001091000000000000017000000000000900000000c4100000005110d20000000000000070000000002101000000000000a0000000100100000000001210000000000c01010000000000005000000000000a000000010110000000000c110100000000c91000000000000011
| 7,130 => 0xc51010000000109101000005148020100000000000190000000000002000000008410000000000000000000051480201000000000000a0000000000009000000000210000000000000000000000000014000000000000700000000021010000000000005000000000000a0000000000003000000000000700000000841000000000104100000000000000e0000000000005000000000000100000000000090000000000003000000000610000000000000110000000000019000000008010200000059082010000002806201
| 7,131 => 0x3000000000000c000000000000500000510122010000053500200000000000000a00000000000090000000000012000000010d1010000000000009000000004110100000000c410100000000411010000000000019000000000001200000000000050000000000008000000000000a00000000000030000000000000000000000000e0000054081200000000000000000000000000030000000000007000005050c20000000000c1100000000010d1010000000000008000000000000700000000401000000000012101
| 7,132 => 0xb00000431082000000000000012000005000e2010000000000000000000000000c000004350c2010000000000008000000000001400000000021000000000000002000000000000800000000121000000000012101000005300a200000000000000a0000000012101000000000000c000004350c201000000000000a0000000000005000005210d20000000000000060000000000000000000000000800000000000020000000000003000000000000500000000000050000000000008000000000000a00000304c0200
| 7,133 => 0xa000000008410000000000000190000000012100000000000000900000001051010000053006201000000000a1010000000000008000000000000500000000121000000000000004000000000000a00000431042010000000000008000000000e10000000534842010000000000003000000000000300000000c810000000000000000000000101100000005404020100000000000090000000006100000000000a101000000000000500000000c1100000000000000c000000000000900000000000010000000000005
| 7,134 => 0x2000000000001900000000000090000000109100000000010510100000430c020000000000000070000000104101000000000000800000001011010000000000003000000000210000000514c0201000000000000700000000000110000000000005000000000000a000000000000900000000000090000053508200000000010010100000000000120000000041101000000000000a000000000000700000000c1100000000000000300000304c0201000000000000c000000000001200000000000090000000000014
| 7,135 => 0x3000000010d100000000000000600000000021000000000002100000000000000a000005404120100000000021000000000109109000000010010100000324c82000000000000019000000000000e000000000000c0000000000007000000010110100000000c110000000000811000000000006101000000000000a0000000000009000000000000500000000c4101000000588120000000000000010000000000004000000000000100000000000080000000000005000000000000a0000000000008000000000000e
| 7,136 => 0x1210100000000801010000000000008000000000000900000000000070000000000009000000010810000000000c51010000050508200000000000001900000000000010000000000002000000000000c0000000000010000000000000d0000000000003000000000000e00000001051010000051012201000000000000a00000531052010000053484200000000000000e000000000000300000001051000000000000015000000000000e00000000851000000000000019000005200e201000000010d101000000000000b
| 7,137 => 0xb0000000081100000000000000e000005041220000000000000070000000000007000004110020000000000c01010000000000018000000000000a000000008510000000000c01000000000108100000000000000a0000000000009000000000000c00000000000020000000000005000000010d100000000000000200000000411000000052440200000000000210100000000000050000000000003000000000000b00000544c020000000000c910000000000000070000000000008000000000000c000000000000a
| 7,138 => 0x210000000540c920000000304c020000000540c9200000000000000500000058812000000000000008000000000e101000000000000a0000000000000000005110920000000000c410a0000000000003000005308020000000000000020000000000019000000000000a000000008010000000001011010000000000003000000000000300000000121010000000000003000000000000a00000000000070000000108100000000000000c000000000001800000000c8101000000000000c000000000000c000000000000c
| 7,139 => 0x9000000590d2010000000000002000000000000700000500c92000000000000009000000000000900000000000000000000000011000000000000400000000000080000000000007000000000000400000000c81010000000000002000000000000a000000000000a000000000000100000000000050000000012100000000000001200000544c82010000000000005000000000a10000000524c02000000005840201000000000a101000000000000a0000000006100000000000000e00000000000010000000000009
| 7,140 => 0x8000000000000b000000000e101000000000000c0000000000008000000004110000000000021000000000000009000000000000c0000000000007000000000000d000000010410100000038022010000000012100000000000000a00000000000040000000101100000000008410000000540c9200000000010510100000000000080000000000007000000000000800000405002000000000104101000000000000500000000c0100000000000000c000000010d100000000000001900000000000140000000000009
| 7,141 => 0x8000000000000c0000005881200000000000610100000000000120000000000003000000000000500000000000030000000000009000000004110000000000021000000000000009000000010910000000000000070000000000007000000000000a0000000000005000000000000a00000000000030000000000009000000000001300000000000090000000000009000000000e100000000000e10000000000000090000000000008000000000000a0000000002101000000000000200000000061000000000000007
| 7,142 => 0xa0000000000007000000000000200000210802000000000000010000000000000e0000000000017000000000000b00000000c510100000540c9200000000000000700000540c92000000000000009000000000000c00000000000070000042104201000000000e100000000000000700000000000090000000000007000005310120000000530802000000000000008000000000a10000000000c51010000000000007000000000000a00000000061010000000000008000000000000900000000000080000000000004
| 7,143 => 0x104100000000000000e000000010410100000534802000000040500201000000000000900000000c8101000000000000c00000405002010000000000009000000000000900000504122010000000000003000000010010100000000000070000000000009000000000000a00000000000040000000000008000000000000a000000001210100000001051010000000000003000000000000c00000000000080000000000009000000000000200000405002000000000000014000000000000200000000000080000000000005
| 7,144 => 0x7000004350c2000000000109100000000000000c000000000000300000000c810000000000411010000051402201000000000000800000544c0200000000000a100000000000000c0000000012100000000000000c000000000000c000005210520100000000000070000000000008000000000000c000000000000d000000000000a000000000000a0000052012200000000000000a000005040e20000000000401000000000000005000000010c100000000590c201000000000000900000520022010000000000000
| 7,145 => 0x109100000000000001600000544802010000000108100000005408020000000000000190000000000003000000480620100000000000070000000000006000000000001800000534812000000050012201000000000000400000000000050000000000008000000000000500000540c9200000000000000a00000000000020000000012101000000000000a000005000e200000000000000600000000000140000000000002000000000000c0000000000007000000000000a000000000000c00000531012000000053080200
| 7,146 => 0x11000000000000f000000000000a0000000000000000000000000a0000000012100000000000001900000000c01050000000105101000000000000d00000000c81010000000012100000000000000800000000801000000053105201000000000a1000000000000008000000000000a0000000000005000000000e10100000000021010000000012101000000000000700000000000090000000000007000000000000a00000324c820000000000000080000000000007000000000000000000038062010000000006101
| 7,147 => 0x8110000000000121010000000041101000000000000e00000000000090000000000017000000000000800000000c0100000000000a1000000000000009000000000000a00000000000020000000000007000000000e1000000000000004000000000000a000000000000e0000000000012000000000000f000000000000500000000c1100000000000000e0000000041101000000010c10000000000c110000000000c91010000000000014000000000000500000000000130000000000012000000010d1010000000000007
| 7,148 => 0xc01010000000101103000000000000c0000051500201000005000e20000000540c9200000000000000f00000544062010000000000001000000010d100000000000000d000000000000c000000000000300000504c420000000540c9200000000000000a00000048062000000000081101000000000000a000000000000b0000000000009000000000000900000000000010000000000007000000010d1000000000000007000000000000a0000000000009000000000000a0000000000005000000000000a0000052012200
| 7,149 => 0x10c101000000000000c00000544812000000000000002000000010d1010000000000005000000000000500000540842010000000000005000005050c201000000001210000000000000000000000000005000000000000a000000000000e00000000000000000000041101000000000001800000000401010000000000001000000000000500000000000000000052402200000000000000e000000000000c0000054080200000000000000a0000000000008000000000000c0000000002100000000000000a000000000000e
| 7,150 => 0x100000000012101000000000000500000000c81000000000000003000000000210000000000000080000052012200000000000210000000000000070000000002101000000000000a000000000000300000000000030000000000013000000000000c0000000081100000000010d100000000380a2000000000000007000005000a2000000000000019000000000000f00000000000000000000104100000005200e201000005348020100000000000060000050012200000000010510000000000841010000000006100
| 7,151 => 0x10c1000000050508201000000000000300000000000050000050504201000000000000c0000003806201000000000000a000005000e200000000000000a00000000c01010000000000013000005350820100000058802000000000000011000000000000e000000010110100000000000150000041504201000000000000c000000000a10000000000000070000000000010000004350c200000000000000a00000000000170000000084101000000000000a000000000000a000000000a10000000000000030000043504200
| 7,152 => 0xe00000324c82000000053508200000000000e1000000000000009000000000000700000000000050000000000003000000000000900000000000190000000000009000000000000700000000000080000042104201000000000000a000000000000e0000000000001000000000000a00000000c9101000000000000700000000000070000000000014000000000000800000000000090000000104101000000000000900000000000100000000101100000000000000a00000540802000000000012100000000000000a
| 7,153 => 0x540c02010000000000005000000000000a000000000000800000000c51000000000000003000000000000800000304c02010000050412201000000000000b0000000000008000000000000500000000000080000000100101000000000000c0000000000007000000000000e0000000000017000005250020000000058402000000000000008000005440a2000000000000004000000000000e0000000040100000000000000e00000000000070000000000009000000000000a000000000000000000000000130000000080100
| 7,154 => 0x4350c200000000000000a000000000000c000000000000a000000000e101000000000e100000000000000800000000000090000000000007000000010d1010000000000003000000000610000000540c5201000000008010400000540c520100000000000090000000000003000000010810000000000000020000000000002000000000000a000000000000e0000001802201000005050c20000000001041010000053041201000000000a100000005150c20100000304c0200000000000000800000000000090000054002201
| 7,155 => 0x1700000000000090000000000019000000010010a000000000210100000000000000000000000002000000000001800000000c0101000000000000f0000000000004000005101220000000001091000000000000014000000010810000000000c81000000000100105000000000210000000000000000000000000004000000000000c000000000000b000000000001100000000c01000000005880200000000010c10100000000000060000000012100000000000a100000000010c10000000028062010000000000011
| 7,156 => 0x6101000000000000a00000000000000000000041100000000010810800000000c4100000000000000300000001001000000000000003000000000210000000000c81000000000000008000000000e101000000000000300000000021010000000000008000000000000100000324c8200000004350c201000000000000b000000000000700000000000080000000000012000000000000000000000000070000000012101000000000001000000000000040000000000009000000000001000000000000090000000104101
| 7,157 => 0xf000005040e20000000000000050000000000001000000000000300000530062010000000000007000000000a10000000001011010000005880200000000000000c000000000000400000000000040000000000009000000000000f0000000000003000000000000e000000000a101000000000e1010000052504201000000000000f000000000a100000000010410300000535002010000000000010000000000000e0000054040200000000000000a000000000000600000000000030000000105101000000000000c
| 7,158 => 0x70000000000009000000000210100000001011010000051012200000000000000400000000811000000000000003000000000000a000000000000a000000000610100000000000090000000000004000000000000c000000000000c000000000000800000001001000000000000007000000000000000000000000180000053480201000005444020000000000021000000000000008000000010910000000544c12010000000105101000000000000900000000000170000000105101000000000000c0000053440200
| 7,159 => 0x12100000000000001300000000000120000000000005000000000210100000000000080000052504200000000000000500000000000010000000002100000000000000d0000000104100000000000000f0000000000002000000000a10000000018022000000000006100000000010c10500000000000030000000002100000000000001300000000c01000000040500200000000000000a000005210d201000000010410000000000121010000000000003000000000000000000314c42010000000002101000005050c201
| 7,160 => 0x59012000000000000015000000001210000000000000070000000101100000000010d100000000000a100000000000000d00000000121000000000105100000000480a200000000000000a00000000411010000000000004000000001210000000514c020000000000000070000000000000000000000000900000000061000000000000003000000000000800000000c910000000000c8101000000000000c000000000000a0000000000005000000000000d000000000000900000000c51000000000000010000000000000a
| 7,161 => 0x4010000000001001010000000000003000000000000c0000000080100000000000000c0000051508201000000000000a000000000000300000000c910100000001041000000000000002000000480620000000018022000000000000000000000000000b000000000000900000000c410100000000000020000000000002000000000000a000000000000c00000000000050000000000008000000000a101000000000000a0000000000013000000008110000000000c1100000000000000000000000401000000051012200
| 7,162 => 0x540802010000000000014000000010410000000540c52010000000101101000000000a100000004210120000000104402010000000000001000000000000c0000000000002000000000000a0000000000003000000480a2000000000006100000000000000900000000c110100000000c110000000000000020000053484201000005110120000000000c01010000000000003000000000000b0000000100100000000000000600000000000010000000000008000000010c10100000544c120000000000000070000005841201
| 7,163 => 0x1800000000c5100000000000e1010000000000005000000000000a0000000000008000000000001000000000000050000000000006000000000000f000000000000d000000000000a000000588020100000000000090000000041101000000000000900000000000050000000000011000000000000800000000c110100000000000030000000041101000000000610100000000841000000052040201000000000001300000000000020000000012101000000000000800000000c110000000000000080000000101101
| 7,164 => 0x7000000000000a000000000000200000324c82000000000000009000000010d101000000010d101000000480e20000000000000030000000000008000000000000a0000000000010000000000000a0000000000009000000000000e00000000061000000053101201000005304020100000000c01010000002802200000000000000c000005250c20000000000000090000000000008000000000000a00000000000040000000000004000000000000900000000000030000000000002000000000000b0000054084200
| 7,165 => 0xd00000000c11010000000040105000000000000400000320c020100000514c0200000000000000700000000000040000000000000000000000a100000000000610100000001091000000000012100000000000a1000000000000007000000000000200000000000040000000000002000000000000e000000000000c000000010d10100000000c5101000000000000300000000c9100000000000001200000001091000000000000011000000000000700000000c8100000000000e10000000000000080000000000007
| 7,166 => 0xc11000000000041101000000010510100000000401010000000000007000000000000800000000000050000000101101000000000000a0000000000000000000001210100000000c1100000000000001800000000000000000000000003000000000a1010000000100101000000010d10000000001011000000000000001000000000000c00000058c52010000000108100000000000000e00000000c81010000000040105000000000000000000000411000000002802201000000000000c000000000000a00000000c9100
| 7,167 => 0x3000000000000c0000000000000000000000000a000000000e100000005250c2000000054002200000000010d10000000000c81010000000000005000000000000b000000000000900000000c0101000000000000a0000000000017000000000000400000210802000000000002101000000000000400000000000120000000000010000005010d200000000000000c00000000000010000053440201000000000e100000000000e10100000000000080000000000005000000000000800000000c11000000000000003
| 7,168 => 0xc410a0000000000004000000000000c0000000000004000000010c100000000000000800000000c51010000000012100000000000000800000000841000000000000004000004350c20000000000000090000000000004000000000000f000000000210000000504c820100000540c520100000000000050000000000008000000000210000000059092000000000002100000000000000300000000000080000000000014000004110120100000000c81000000000000008000000280220000000000000190000000000003
| 7,169 => 0x3000005340a200000000000000c000000000e101000000000000a0000000000002000000010110100000000000190000000000007000000000000c0000000000003000000000000800000000c510500000000000070000000000003000000000000300000000000070000000000002000000000000700000000000080000000000007000000000001300000000c8101000000000a101000000000a10000000000c11000000000000008000000010810100000000801010000000000008000000000000c0000053080200
| 7,170 => 0x7000004350c201000000000a10100000028022000000000000003000000000000700000514c8201000005250c2000000054002200000000000000a0000000000004000000000e101000000000000d0000000108100000000000a100000000000000e0000051012201000000000000e00000000000050000000000010000000000000c0000000000000000004350c20000000000000040000000101100000000000000f0000000000014000000000000c0000000040101000000000001900000000000170000000000008
| 7,171 => 0x500000000000190000000000005000000000e1000000000000006000000000000e000000000e10000000000c1101000000000000200000000c510100000304c0200000000000000800000000000100000000108100000000000001800000000000090000000000007000000000000900000504062010000000040101000005000e20100000000c4101000000000000300000000401000000042104201000000010c1030000000000003000005440e201000000000000a0000000000003000000000a101000000010010a
| 7,172 => 0x6100000004350c20000000435012000000000000012000000000000300000000c11010000054080201000000000000f000000000000c0000051402201000000000000b00000001011010000000000003000000000001400000000c1100000000000000c000000000610000000000c1101000000000a100000000010810000000434c820100000001091000000000000019000000000000a0000000100100000000000000400000000000150000000000016000000000000400000000000190000000000008000000000000f
| 7,173 => 0xa101000000000000500000304c0201000000000000c0000000000002000000000000200000000c5101000000000000c00000320c4201000000000000300000000000020000000000008000000000000a00000000000170000000000009000005448420100000058c420000000000c1100000000000000e0000005880201000005000620100000000000070000000000011000000000000500000000000050000000000006000005001220100000059012010000000000002000000380220000000000021010000000000003
| 7,174 => 0xd00000504c420000000000000190000000101101000004350c20000000000000080000000080100000000000000e00000510c120000000000c410800000540c820100000000000070000000000013000000000000400000001001010000000000002000000000000f00000000c91010000000000003000005250420100000000811000000000000004000000000000b000000000000c0000000000009000000000000300000000c8100000000000a100000000000e101000000000000300000000000030000000000004
| 7,175 => 0x544062010000000000019000004350c200000000000000800000000c4100000000000000a000000000000c000000000000e000000000000e000000000610000000000000060000000105101000000000000c000005400620100000000c4101000000010c10100000000000100000000000005000000000000500000000000010000000000008000000000000300000000c910000000000021000000002802201000000000000c0000053508201000000000001000000534062010000000012100000000000a1000000000000005
| 7,176 => 0x170000000000008000000000000e00000000c5101000000000000700000000000030000041101201000000000610000000000c41010000004806200000000000e100000005000a20000000000c810000000544c0201000005408420100000000000010000000000006000000584020100000000811010000000000003000000000000a00000000c1100000000000000c0000000041101000000000000a0000000040101000000000000e00000515002010000000000003000000000000900000000000080000000080100
| 7,177 => 0x5400e20100000000121000000000006101000000000e10100000001081010000000000009000000000000900000531012000000000000008000000000000a00000000c4101000000000000a000000000000a00000000c51010000000000010000000000000300000504c420000000000000080000000000015000000000000f00000000000080000000000007000000000000b000000000000f000000000001300000001051010000000000002000000000610100000000c91000000000000018000000000000c000000010c100
| 7,178 => 0x5100a2000000000000005000000000000300000514c8201000000000000100000000000010000000000004000000000000500000000c9100000000000000200000000000030000000085101000000000000000000000000050000000104100000000000000b0000000000007000000000a1000000000012100000000000000a0000000000005000000000000600000000000100000000000003000000000000b000000000a100000000000000300000000000140000000000000000000000000e00000001081010000000000002
| 7,179 => 0x8000000000000a00000000c8100000000000000900000504c42000000000000007000000000000a00000000c1100000000000000e00000000000070000000000005000000000000400000000c1100000000000000a0000000000009000000000000f00000000000090000000080101000005040e20100000000000110000000081101000000000000a000000000000000000000000050000000000012000000000000600000000000070000000000001000000000000000000000000070000000000002000000000000a
| 7,180 => 0x120000000000009000000000000c000000000000a000000008110000000000000080000000000003000000010d1000000000000002000000590c200000000000000c0000000080100000000000000200000510022010000000000005000000000000a0000000000003000000010d10000000000000080000052040200000000000000300000000c910000000000811000000000000007000000000000700000000000170000000000001000000000000600000058c920000000000c510100000535082000000000000005
| 7,181 => 0xc510100000000000040000000081100000000000000a000000000000500000000c8100000000000000e00000000c510100000000000080000000000001000000000000200000000411010000000000001000000000000e000005400e20000000000c41010000000000005000000000000c0000000041101000000000e10100000000c110100000000000110000000000009000000000000c000005100e2010000000000002000000000a1010000000000002000000000000a0000000000015000000000e1010000000041101
| 7,182 => 0x500000000000070000000000007000000000000200000000000080000000000005000000000000900000059002000000053406201000000000000b000000000000a0000000006101000000000e1000000000104100000000000000c000000000000f000000000000400000000121000000000000002000000000000e0000000000005000000000000f00000001081010000000000005000000000000a0000000000005000000000000200000000000020000020480200000000000001900000059082010000000000003
| 7,183 => 0x80100000000000210000000000000010000000000009000000000000a0000000000003000000000000c0000000012100000000000000a000000000000f00000520c520100000000000020000000000008000000000000200000001011010000000006101000005040a200000000000000a00000544c5201000000000000c000000000000300000000000090000000000008000000000000700000530842000000000000008000000000000800000544c1201000000000000000000000c810000000000000080000000000003
| 7,184 => 0xc0000000000009000000000000e0000000000000000000000000a000000000000a0000000000005000005448420000000000000110000000000009000000000000300000000000090000000000002000000000000b000000000000c0000000000005000000008510000000505042010000052040200000005440e2000000003802200000000000000800000000000090000000000013000000000a1000000000000009000000008110000000504842010000000000005000000000000a000000000000400000540c4200
| 7,185 => 0x108101000000000000e000000000000c000000010c10000000000000070000000000007000005300a20000000524c420000000000000070000052101201000000000000400000000121010000000000008000000000000800000000c9100000000000000a0000000000019000000000000c000000010910000000000000040000000000004000000000000e000000000000f00000000000090000000000009000000000610000000000c0100000005040a20000000000000090000000006101000000000e10000000000c8100
| 7,186 => 0xc0000052402200000000000000a0000000000009000000000210100000000811000000000000007000000000001400000000c1101000000001210100000018022010000000000009000000000000e000000000000d000000000000a000000000a10000000000000090000000000009000000000000c000000010d100000000000e10000000514c0200000000000000a000000000000800000540c420100000001001010000000000008000000000e1000000000000008000000000000a00000000000040000000041101
| 7,187 => 0xe10000000001011000000000100101000000000000a00000504c4201000000000000300000000c1100000000000000e00000000021000000000002100000000010810000000000c110100000000000050000000000019000000010c1000000000000004000000000000a000000000000a0000000000010000000000000c000000000a10000000000811000000000000019000000000a1000000000000000000000000000d000000000000200000001011010000000000005000000000000b00000001041010000000000001
| 7,188 => 0xa0000000000003000000010c10100000521012000000000000009000000000000e0000000000009000000000610100000000c910100000000000060000000006100000000000000c00000000c51000000000000004000000008110000000000c410100000000000050000000000009000000000e1010000000101100000000000000700000000000000000000000009000000000000900000000000090000000000008000000000000e000000000000e0000000000007000000000000e00000530812000000000000011
| 7,189 => 0x1900000000c0101000000000001200000000c0101000000000000000000535082010000000000009000000000000c0000000000008000000000000700000000000080000000080100000000000000300000000000140000000000007000000000000a000000000e10100000304c02000000000000009000000000000100000000000000000000000012000000000000100000511092000000052440200000000590420000000000000090000000000003000000010d100000000000000700000000000070000000000009
| 7,190 => 0xc1100000000004110100000000000190000000000008000000000000a00000000c01000000000084101000000000210000000000000170000000000011000000000000200000058c0200000000010110000000000c81010000000104101000000000000a000000000000300000018022010000000000004000000000000a000000000000400000000000080000000000008000000001210100000500c92000000020480200000000000000200000000000120000053500200000000000000700000000000170000000000009
| 7,191 => 0x5000000000e10000000530412010000052440200000000000000a000000000000900000540c0201000000010d100000000008410100000000811000000000109100000000000000700000000000000000000000002000000000000500000000000080000000000008000000000000500000000021010000000000001000000010d101000000010110100000000c9100000000000000a00000000000090000000000006000005200e20000000000000160000053002201000000000000400000000061000000000081100
| 7,192 => 0x70000000000003000000000001000000001051000000052002201000000010110000000000061010000000000003000000000000200000000000160000000000014000000000000900000000021010000000105101000000000000f000005050420000000514c020000000000000090000000000003000000000e100000005348420000000000000050000000000004000000000e10100000504c82010000000000010000000000000a0000000000009000000010d101000000010910000000000000020000000080105
| 7,193 => 0xa000000000000e000000000a100000000000e101000000000000300000520402010000000000009000000000000300000000c1101000000000000a000000000000300000000c9100000005244020000000544c92000000000000008000000000000f000000000000c0000000000009000000000000c00000000000090000000000008000000000000a0000000000006000000000001700000001051010000000012101000000000000e00000544842010000000000002000005200e20000000000000030000000000003
| 7,194 => 0x400000000000080000000000003000000000000c0000000104101000000000000b000000000000e00000000000090000053480201000000010510100000001011000000002806200000000000000400000000000090000000000009000000000000500000000000050000000000009000000000000a000000000001700000000c5101000000001210000000000000090000000109100000000000000300000540402000000053002200000000010c1000000053500201000000000a100000000000000e000000000000c
| 7,195 => 0x800000000c8101000000010c1010000000109100000000590c2000000000000007000000000000a000000000000a00000000121000000000000019000000000000300000000000070000000105101000000590820000000000000090000000104101000000000000a0000000000007000000380620000000000000080000000000005000000584020000000544c9200000000000000200000000000040000000000018000000010c100000000008010100000000000070000042104200000000000000c0000000000011
| 7,196 => 0x800000000000020000000000009000000380a20000000000000020000000000008000000010d10000000000000030000000000002000000000000200000000c410a0000000000009000000000000000000000021010000000104101000005350820100000000121000000000080100000005200620100000510c1200000000000000800000001091010000000000007000000004110100000540c820000000524022000000054040201000000000000a000000000000e0000053504201000000000000e0000000000008
| 7,197 => 0x320c020100000504c8200000000000000000000000000070000000000007000000000000c0000053480200000005400e2010000000000003000000000000200000540c120000000000000030000000006100000000000000d0000000000000000000000000300000000121000000000000009000000008110000000000121000000000000009000000000000c0000000000009000000000e100000000000610100000000000040000000100100000000000000e0000000000005000000000000300000000000080000000000005
| 7,198 => 0x40101000000000210100000000000090000000000007000000000000900000000000050000000104101000000000000f00000059052010000005900201000000010d1010000000000012000005250c200000000000000a000000000000d0000000000003000000000001600000000000070000000084100000000010d100000000480e20000000000000100000053041201000000000000400000000000010000000000019000000000000c0000000000005000000008110000000000c91010000000000012
| 7,199 => 0x21010000000000009000005100a200000000010c10000000000021000000000101100000000000000000000000000090000052105201000000000000700000000c410e00000534022010000000000005000000000e10000000104402010000000000018000000008110000000504c8200000000000a1000000000012101000000000001200000000000020000000000007000000000a100000000000000500000000000070000000000003000000000000e000005050c200000000000000800000001041010000052012201
| 7,200 => 0xc0000051081200000000001210000000000000010000000000004000005348020100000000401010000000000008000000000000600000000000050000000002100000000000001100000000c01000000000100101000000000000b000000000000a000000000000a000000000000300000000021000000000101101000004250820000000000c11000000005881200000000000000300000000000030000053500201000000000000e000000000000d000000000a100000000000000e000000000000300000000c5101
| 7,201 => 0x10d1000000000000013000000000001400000000000020000000000008000000010910100000000000070000000000004000000000000c0000000012100000000000000900000000c01000000000000001000000000000c0000000000004000000000000a00000000000070000000000003000000000000c0000000040101000000000000a00000000c1100000005440e20100000000000030000000000011000005000a200000005210d20100000000000140000000000017000000000000200000000000080000053440201
| 7,202 => 0x8000000000000800000000000140000000000010000000000000a000000000000c00000000000000000000000005000000000000a00000000021010000000000009000000000000a000000000a1000000000002100000000000000a0000000000009000000000000c00000304c0201000000000001500000000c510100000324c82000000000000004000000000000e00000531092000000000000011000000000000900000544022010000000084101000000000000c000000000000800000000000020000000000007
| 7,203 => 0x500062010000054006201000000000000700000000c8100000000000a10100000000000190000000000002000000000000300000000000190000000000003000000000000300000000000080000000000009000005440e2000000000000014000000000000e00000000021010000052101201000000000000c000000000e1010000000000005000000000000c0000000000002000000000210000000000000100000000000009000005301220100000001081000000000041100000000000000300000000811000000000000002
| 7,204 => 0x104101000000000000700000510022000000051101201000000000a100000005040e20000000000061000000000000009000000000000a00000000000170000000000001000000004110100000304c020000000001001000000053504201000000000000f0000000000008000000000a10000000000000070000000101100000000000000a0000000080100000000000000c00000505082010000000000005000000000000c000000000000900000544c0201000000000e1000000000000007000000000000900000520c5201
| 7,205 => 0x101101000000000000700000500c5201000000000000c0000053508200000000008510000000058812000000000000007000005408420100000000401010000053440201000000010910000000000811010000000000008000000000000a000000000000800000000000080000000109100000005341220000000000c8101000000000000600000431082000000054406201000000000000500000000000180000000000018000000010010100000000000010000000000008000000000001500000000000020000000000008
| 7,206 => 0x1011010000000000001000000000000c00000000c0101000000000000700000000000020000000084101000000590020000000000000030000000081100000000000000c0000000000007000000000610000000000000140000000041101000000000001400000501092000000000002101000000000000c000000000000800000001001010000000000003000000000000900000544c02000000000012100000000000e100000000000001300000058c02010000000000002000000000000200000000000160000000104101
| 7,207 => 0xc000000000000e0000000000002000000000000800000000021000000000000007000000000000100000000c1101000000000000800000000000090000000080101000005040e2010000000000007000000000e101000000000000a0000000006100000000008010100000000000080000000101100000000000000d000000000a100000000000000700000531012000000053002201000005308020000000000c51010000053402200000000000000c000000000000900000540c120100000000000010000000108108
| 7,208 => 0xc5101000000000000c0000000081100000000000000e000000000000100000000000050000000080100000000000000200000000000040000000000018000000000000400000000000110000000000009000000000000a000005000620100000000000070000000000016000000000000e000000000000c00000000021010000000000009000000000000000000000000020000000000002000000010910000000000c11010000000000013000000000000d0000050508200000000000000c000000000000700000058c0200
| 7,209 => 0x180000000000003000000000000800000520122000000000000007000004050020000000000000020000000000003000000000000a0000000000015000000000000e00000000c91000000000000008000000010910000000000c51010000000000003000000000000700000000841000000000000005000000000210000000000000180000000000008000000010c1000000053484200000000000000c0000000000005000000000000c00000420812000000000000005000000000210100000001051010000000006101
| 7,210 => 0x90000000000005000000000e10000000404c120100000000c91000000000000004000000000e1010000000000009000000000000400000505042010000000108100000000000000100000000000080000000000002000000008110000000000000020000000000002000000000000f000000000000a0000000000007000000000e1000000000084100000000000000300000540842010000053012200000000000000d000000008110100000411002000000000000000000004350c2000000000101101000000000000a
| 7,211 => 0x58c420100000000000190000000002101000000000000300000000000020000000080101000005400a200000000000e100000000000000900000000021000000000000003000005040e201000000000000a000000000001700000000000010000000000019000000000000f00000544c0201000000000000100000000c9100000000010d10000000000000090000000000002000000000000900000000000010000000000011000000000000800000530122000000000000009000000000210000000000000040000000000014
| 7,212 => 0xc000000000000400000000c8100000000000210100000000000090000000109100000000000000c000000010410000000000000060000000000019000000000000e000000000e100000000000000a000000000000800000000000090000000000005000000000000c00000058802000000000000003000000001210100000000000010000000000004000000000000b0000000100105000000000000f0000000000010000000000a100000000380a2010000000000002000000000000000000000000010000000000008
| 7,213 => 0x5000000000000c000000000000c00000510c9200000000000e1010000000000001000000000000200000000121010000000000003000000000000300000505042010000000000001000000000000600000000401010000000000007000000000000a000000000000a0000000000004000000000000c0000000000001000000000000a000000000000200000000000050000000080105000000000000a0000000000003000000000000a000000000000f0000003806200000000000000d00000000000190000000000005
| 7,214 => 0x70000000000003000000000e10100000000000000000000000009000000000001000000000c410000000520c120000000510c92000000000000008000000000000800000000000030000000000011000000000001000000038022010000000012100000000000000000000001091000000000000003000000010810100000000c5100000000000000f000000000000a000000000000300000000000050000000000009000000000000e000000000e100000000000000c000000000210000000000000080000000000002
| 7,215 => 0x53105201000000000000200000000000010000000084100000000000000200000000000080000000000002000000280220000000000000070000000104100000000000000800000058c8200000000000000800000000000080000000080100000000000000f000000000000a0000052012201000004350420000000000000020000053504201000000010c10000000000000090000000000009000000000000a0000000000003000000008110000000405002000000000000001000000000000f00000000000100000000108101
| 7,216 => 0x90000000000009000000000000c0000000105101000000000000b00000000061000000000000019000000000000c0000054084200000000001210000000000000070000000105101000000000001700000000000030000000006100000000008010000000000000110000000000011000000010010a00000058c82000000000000008000005344120100000000c8101000005140e2010000000000003000000000000e000000000000200000540c420000000000121010000000000005000000000000e0000000000009
| 7,217 => 0xf000000000000d000000000000e000000008010000000000000070000000000007000000000000000000000000090000000000000000000000000300000000c91000000000000003000000010410100000000c010100000000000020000000000009000000000000800000000c410c000000000001100000000000060000000000001000000000000c0000000000007000000000000a000000000000700000000000080000000000003000005444120100000001041000000000000010000000000000a0000000000008
| 7,218 => 0x8510000000504c42010000000000003000000000001700000000000050000020480200000000000000c000000000000800000000c510000000540c12010000000000000000000000000a000000590d201000000000000800000000000090000000000018000000000000e00000000c01010000000006100000000010010000000000c410100000000000130000000081100000000000000900000000000080000000041101000000000000200000000411000000000000008000000000000a0000000000009000000000000a
| 7,219 => 0x3
| 8,0 => 0xc000000000000100000000000050000000000001000000010c1000000000081100000000000000000000000000040000000002101000000000000100000000000080000000000004000000000000400000000c8100000000000000100000000000090000000000001000000000000500000000000020000000000005000000010110100000000c0101000000000000e000000010410100000001091000000000108100000000010d101000000000000500000000c410100000000000000000000000008
| 8,1 => 0x1051010000000104101000000000000100000000000110000000041101000000000000000000000000080000000012100000000010d100000000000e101000000010c1000000000000000000000000000000000000000020000000000001000000000000e00000000000040000000084101000000010d1000000000000009000000008110000000000c910000000000000070000000040101000000010c100000000010410000000000c8101000000010d1000000000012100000000010c100000000000000c0000000000005
| 8,2 => 0xe1000000000108101000000008010000000000000090000000000008000000004110100000000401000000000000004000000000000100000000000050000000012101000000000e100000000008010000000000c41010000000000009000000000000000000000c51010000000000001000000000000a0000000109100000000010810000000000801000000000000001000000000000e000000001210100000000000000000000100100000000000000c00000000c81010000000108101000000000000700000000c9100
| 8,3 => 0x1000000010d100000000000000a00000000841000000000000003000000000000c000000000000a0000000000008000000000000800000000000030000000000004000000010d1010000000084100000000000000400000000c41000000000000001000000000000800000000c5101000000000000100000000000010000000000008000000000a10100000000000010000000000008000000000e10000000000000000000000000000000000010c101000000000e101000000001210100000000000000000000000001
| 8,4 => 0x12101000000000000f0000000000003000000000000200000000000010000000000001000000000000000000000401010000000100101000000000000100000001081010000000000000000000000000a00000000000070000000105101000000010410100000000000000000000101101000000000000800000000000090000000000003000000000000e0000000000001000000000000c000000000000e000000000000e000000000210100000000801010000000084100000000000000000000000841010000000101100
| 8,5 => 0x20000000000001000000000a101000000000000000000000000190000000000002000000000210100000000021000000000000000000000000000900000000c8100000000000000e0000000000011000000000000a00000000000000000000002100000000000e1000000000000008000000000000000000000000030000000101101000000000000e000000000000c0000000000008000000000000a00000000c11010000000002100000000000000000000000000050000000000002000000000e1010000000000001
| 8,6 => 0x200000000000000000000000000000000000000200000000000030000000002100000000000000c00000000c1100000000000000700000000000010000000000000000000001210000000000c11000000000000003000000000000c000000000000000000000121000000000000005000000000000e000000000000800000001001000000000000003000000000000000000000841000000000000000000000000000000000000000030000000012100000000010010000000000000110000000081100000000000000e
| 8,7 => 0xe100000000000000200000000000080000000108100000000008410100000000000080000000000001000000000000200000000021000000000006101000000000000a00000000000000000000000009000000000000000000000000000000000000009000000000000000000001041000000000000003000000000210100000001091000000000000000000000010810000000000000030000000000009000000000000100000000c810000000000021000000000000000000000000000000000000021000000000000000
| 8,8 => 0x200000000061000000000104101000000000a100000000000000000000000000040000000000000000000010c1000000000006100000000000a100000000000000800000000841000000000002101000000000000e00000000000000000000000000000000000000c000000010d10000000000000010000000084101000000000a1000000000105101000000000e101000000000610100000000000010000000000008000000000000c000000010c1000000000104101000000000000000000000000010000000000004
| 8,9 => 0x300000000000000000000000008000000000e10100000000000080000000000003000000010010100000000000190000000000003000000000000e00000000000000000000000003000000000e100000000000000700000000121010000000104100000000000a100000000000000a00000000801000000000006100000000000000a000000000000a00000000000000000000000000000000000a10000000000000010000000000001000000000a100000000000000000000000c010100000000021000000000000008
| 8,10 => 0x20000000000000000000000e101000000000000a0000000000000000000000210000000000c110100000000000010000000000003000000001210100000000061010000000000001000000008010000000000000050000000000000000000000000e0000000000000000000000000a0000000006101000000000000000000000c81010000000000004000000000000300000000000010000000084100000000000000c000000000000a0000000000004000000000e10000000000c110100000000000190000000000000
| 8,11 => 0x411010000000000005000000010010100000000c4100000000000000e000000000000800000000000080000000000003000000000000a00000000000050000000000001000000010010100000000c1100000000000210000000001011000000000000007000000000000000000000000010000000000007000000001210000000001001000000000000000000000001210000000000000080000000000000000000000001100000000c91000000000000000000000000000e000000000000900000000811000000000000008
| 8,12 => 0x100000000000080000000000001000000000000000000001041010000000000001000000000000100000000000030000000040100000000000000a0000000000009000000000000900000000061000000000000001000000000000c000000000a1000000000000000000000000000000000000c910000000000c510100000000000030000000000000000000000000c00000000000010000000000000000000000000400000000c1101000000000000a0000000108101000000010110000000000c0101
| 9,0 => 0x10000000000000000000000000000000000000000000000000001
| _,_ => 0
def chAt (s i : Nat) := fld (CH s (i/64)) 32 (i%64)
def cidxH (s h : Nat) := bsr (chAt s) h 15 0 (CN s)
def chkCut (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_D26 roots_D26 8 s ws hint
  | 1 => checkCutEntry dom_D20 roots_D20 8 s ws hint
  | 2 => checkCutEntry dom_D6 roots_D6 5 s ws hint
  | 3 => checkCutEntry dom_D18 roots_D18 6 s ws hint
  | 4 => checkCutEntry dom_D14 roots_D14 5 s ws hint
  | 5 => checkCutEntry dom_D24 roots_D24 6 s ws hint
  | 6 => checkCutEntry dom_D9 roots_D9 4 s ws hint
  | 7 => checkCutEntry dom_D21 roots_D21 6 s ws hint
  | 8 => checkCutEntry dom_D22 roots_D22 6 s ws hint
  | 9 => checkCutEntry dom_D27 roots_D27 6 s ws hint
  | 10 => checkCutEntry dom_D16 roots_D16 6 s ws hint
  | 11 => checkCutEntry dom_D25 roots_D25 5 s ws hint
  | 12 => checkCutEntry dom_D11 roots_D11 5 s ws hint
  | 13 => checkCutEntry dom_D19 roots_D19 5 s ws hint
  | 14 => checkCutEntry dom_D3 roots_D3 5 s ws hint
  | 15 => checkCutEntry dom_D13 roots_D13 5 s ws hint
  | 16 => checkCutEntry dom_D5 roots_D5 5 s ws hint
  | 17 => checkCutEntry dom_D7 roots_D7 5 s ws hint
  | 18 => checkCutEntry dom_D1 roots_D1 5 s ws hint
  | 19 => checkCutEntry dom_D12 roots_D12 4 s ws hint
  | 20 => checkCutEntry dom_D17 roots_D17 5 s ws hint
  | 21 => checkCutEntry dom_D23 roots_D23 5 s ws hint
  | 22 => checkCutEntry dom_D0 roots_D0 4 s ws hint
  | 23 => checkCutEntry dom_D10 roots_D10 5 s ws hint
  | 24 => checkCutEntry dom_D4 roots_D4 4 s ws hint
  | 25 => checkCutEntry dom_D15 roots_D15 5 s ws hint
  | 26 => checkCutEntry dom_D2 roots_D2 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && chkCut s ws (fld (CV s (i/32)) 52 (i%32))
def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a, 3), (0xcc00cc00cc00cc, 6), (0xffff0000, 16)]]
def ori (zs : List Nat) := pickMin 1 zs symsG zs (hk 1 zs)
def Z (s : Nat) := bar dom_63 (goal_63 &&& dom_63) pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 1 pool6G cutHitH s
theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
theorem z5_0 : ∀ i, 0 ≤ i → i < 36 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 36 0 = true)
theorem z5_36 : ∀ i, 36 ≤ i → i < 40 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 36 = true)
theorem z5 : ∀ i, 0 ≤ i → i < 40 → Z 5 i = true := (range_split z5_0 z5_36)
theorem z6_0 : ∀ i, 0 ≤ i → i < 36 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 36 0 = true)
theorem z6_36 : ∀ i, 36 ≤ i → i < 72 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 36 36 = true)
theorem z6_72 : ∀ i, 72 ≤ i → i < 108 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 36 72 = true)
theorem z6_108 : ∀ i, 108 ≤ i → i < 144 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 36 108 = true)
theorem z6_144 : ∀ i, 144 ≤ i → i < 180 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 36 144 = true)
theorem z6_180 : ∀ i, 180 ≤ i → i < 216 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 36 180 = true)
theorem z6_216 : ∀ i, 216 ≤ i → i < 252 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 36 216 = true)
theorem z6_252 : ∀ i, 252 ≤ i → i < 288 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 36 252 = true)
theorem z6_288 : ∀ i, 288 ≤ i → i < 324 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 36 288 = true)
theorem z6_324 : ∀ i, 324 ≤ i → i < 339 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 324 = true)
theorem z6 : ∀ i, 0 ≤ i → i < 339 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_36) (range_split z6_72 (range_split z6_108 z6_144))) (range_split (range_split z6_180 z6_216) (range_split z6_252 (range_split z6_288 z6_324))))
theorem z7_0 : ∀ i, 0 ≤ i → i < 36 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 36 0 = true)
theorem z7_36 : ∀ i, 36 ≤ i → i < 72 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 36 36 = true)
theorem z7_72 : ∀ i, 72 ≤ i → i < 108 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 36 72 = true)
theorem z7_108 : ∀ i, 108 ≤ i → i < 144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 36 108 = true)
theorem z7_144 : ∀ i, 144 ≤ i → i < 180 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 36 144 = true)
theorem z7_180 : ∀ i, 180 ≤ i → i < 216 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 36 180 = true)
theorem z7_216 : ∀ i, 216 ≤ i → i < 252 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 36 216 = true)
theorem z7_252 : ∀ i, 252 ≤ i → i < 288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 36 252 = true)
theorem z7_288 : ∀ i, 288 ≤ i → i < 324 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 36 288 = true)
theorem z7_324 : ∀ i, 324 ≤ i → i < 360 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 36 324 = true)
theorem z7_360 : ∀ i, 360 ≤ i → i < 396 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 36 360 = true)
theorem z7_396 : ∀ i, 396 ≤ i → i < 432 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 36 396 = true)
theorem z7_432 : ∀ i, 432 ≤ i → i < 468 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 36 432 = true)
theorem z7_468 : ∀ i, 468 ≤ i → i < 504 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 36 468 = true)
theorem z7_504 : ∀ i, 504 ≤ i → i < 540 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 36 504 = true)
theorem z7_540 : ∀ i, 540 ≤ i → i < 576 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 36 540 = true)
theorem z7_576 : ∀ i, 576 ≤ i → i < 612 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 36 576 = true)
theorem z7_612 : ∀ i, 612 ≤ i → i < 648 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 36 612 = true)
theorem z7_648 : ∀ i, 648 ≤ i → i < 684 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 36 648 = true)
theorem z7_684 : ∀ i, 684 ≤ i → i < 720 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 36 684 = true)
theorem z7_720 : ∀ i, 720 ≤ i → i < 756 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 36 720 = true)
theorem z7_756 : ∀ i, 756 ≤ i → i < 792 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 36 756 = true)
theorem z7_792 : ∀ i, 792 ≤ i → i < 828 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 36 792 = true)
theorem z7_828 : ∀ i, 828 ≤ i → i < 864 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 36 828 = true)
theorem z7_864 : ∀ i, 864 ≤ i → i < 900 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 36 864 = true)
theorem z7_900 : ∀ i, 900 ≤ i → i < 936 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 36 900 = true)
theorem z7_936 : ∀ i, 936 ≤ i → i < 972 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 36 936 = true)
theorem z7_972 : ∀ i, 972 ≤ i → i < 974 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 972 = true)
theorem z7 : ∀ i, 0 ≤ i → i < 974 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_36 z7_72)) (range_split (range_split z7_108 z7_144) (range_split z7_180 z7_216))) (range_split (range_split z7_252 (range_split z7_288 z7_324)) (range_split (range_split z7_360 z7_396) (range_split z7_432 z7_468)))) (range_split (range_split (range_split z7_504 (range_split z7_540 z7_576)) (range_split (range_split z7_612 z7_648) (range_split z7_684 z7_720))) (range_split (range_split z7_756 (range_split z7_792 z7_828)) (range_split (range_split z7_864 z7_900) (range_split z7_936 z7_972)))))
theorem z8_0 : ∀ i, 0 ≤ i → i < 36 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 36 0 = true)
theorem z8_36 : ∀ i, 36 ≤ i → i < 72 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 36 36 = true)
theorem z8_72 : ∀ i, 72 ≤ i → i < 108 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 36 72 = true)
theorem z8_108 : ∀ i, 108 ≤ i → i < 144 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 36 108 = true)
theorem z8_144 : ∀ i, 144 ≤ i → i < 180 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 36 144 = true)
theorem z8_180 : ∀ i, 180 ≤ i → i < 216 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 36 180 = true)
theorem z8_216 : ∀ i, 216 ≤ i → i < 252 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 36 216 = true)
theorem z8_252 : ∀ i, 252 ≤ i → i < 288 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 36 252 = true)
theorem z8_288 : ∀ i, 288 ≤ i → i < 299 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 11 288 = true)
theorem z8 : ∀ i, 0 ≤ i → i < 299 → Z 8 i = true := (range_split (range_split (range_split z8_0 z8_36) (range_split z8_72 z8_108)) (range_split (range_split z8_144 z8_180) (range_split z8_216 (range_split z8_252 z8_288))))
theorem z9 : ∀ i, 0 ≤ i → i < 19 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 19 0 = true)
theorem z10 : ∀ i, 0 ≤ i → i < 1 → Z 10 i = true := span_ok (by decide +kernel : span (Z 10) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChk : span (fun s => scr dom_63 (goal_63 &&& dom_63) s pool6G xsM || cutHitH s (hk 1 (ori xsM)) (ori xsM) || found SS NN (fun s zs => idxH s (hk 1 zs)) s (ori xsM)) 6 5 = true := by decide +kernel
theorem propFail : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noCircuit : Lower dom_63 roots_63 goal_63 11 := by
  refine dag_noCircuit dom_63 goal_63 roots_63 11 10 5 pairsG r1sG r2sG mpG SD SS NN htAt idxH symsG 1 pool6G cutHitH (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by omega) (by omega) rfl rfl (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) ?_ ?_ rootChk propFail
  · intro s j; exact genWiresD_eq 9 426 wireAt p1At p2At r1sG r2sG wdok _ _
  · intro u ys h; unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold chkCut at hc
    split at hc
    · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_D26 _ hc
    · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_D20 _ hc
    · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_D6 _ hc
    · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_D18 _ hc
    · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_D14 _ hc
    · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_D24 _ hc
    · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_D9 _ hc
    · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_D21 _ hc
    · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_D22 _ hc
    · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_D27 _ hc
    · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_D16 _ hc
    · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_D25 _ hc
    · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_D11 _ hc
    · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_D19 _ hc
    · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_D3 _ hc
    · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_D13 _ hc
    · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_D5 _ hc
    · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_D7 _ hc
    · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_D1 _ hc
    · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_D12 _ hc
    · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_D17 _ hc
    · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_D23 _ hc
    · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_D0 _ hc
    · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_D10 _ hc
    · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_D4 _ hc
    · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_D15 _ hc
    · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_D2 _ hc
    · contradiction
  · intro s hs; interval_cases s
    · exact fun _ h => (Nat.not_lt_zero _ h).elim
    · exact fun _ h => (Nat.not_lt_zero _ h).elim
    · exact fun _ h => (Nat.not_lt_zero _ h).elim
    · exact fun i hi => z3 i (Nat.zero_le i) hi
    · exact fun i hi => z4 i (Nat.zero_le i) hi
    · exact fun i hi => z5 i (Nat.zero_le i) hi
    · exact fun i hi => z6 i (Nat.zero_le i) hi
    · exact fun i hi => z7 i (Nat.zero_le i) hi
    · exact fun i hi => z8 i (Nat.zero_le i) hi
    · exact fun i hi => z9 i (Nat.zero_le i) hi
    · exact fun i hi => z10 i (Nat.zero_le i) hi
end S_63
theorem low_63 : Lower dom_63 roots_63 goal_63 11 := S_63.noCircuit

def pt6 (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val
theorem roots_63_bits : ∀ r : Fin 64, roots_63.map (·.testBit r.val) = List.ofFn (pt6 r.val) := by decide +kernel
theorem dom_63_lt : ∀ r : Fin 64, dom_63.testBit r.val = true := by decide +kernel
theorem lower_to_circuit6 (f : (Fin 6 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 64, T.testBit r.val = f (pt6 r.val))
    (hncT : ¬ IsConst dom_63 T)
    (hlow : Lower dom_63 roots_63 T lb) :
    ∀ t : ℕ, HasCircuitSize 6 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_63, Avail mask256 roots_63 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_63 hfan 0 roots_63 roots_63 rfl hsup0
  set out := (execN C.gates roots_63).getD C.output 0
  have hout : out &&& dom_63 = T &&& dom_63 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    by_cases hlt : r < 64
    · rw [dom_63_lt ⟨r, hlt⟩, Bool.and_true, Bool.and_true]
      have h1 := execN_bit C.gates roots_63 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [roots_63_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates roots_63).map (·.testBit r)).getD C.output false = out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_63)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (pt6 r)).trans (hT ⟨r, hlt⟩).symm)
    · have hd : dom_63.testBit r = false := by
        apply Nat.testBit_lt_two_pow
        have h64 : dom_63 < 2 ^ 64 := by decide
        exact lt_of_lt_of_le h64 (Nat.pow_le_pow_right (by omega) (by omega))
      rw [hd, Bool.and_false, Bool.and_false]
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_63).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_63 &&& mask256 = dom_63 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_63 = T &&& dom_63 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63, hout]
  have hnc_m : ¬ IsConst dom_63 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hws63 : ∀ w ∈ ws, Avail dom_63 roots_63 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_63 roots_63 0 roots_63 from rfl) hws63
  have hL := hlow q next hq (avail_of_eq houtm hav_q)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 11]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17213013828516759552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (17213013828516759552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17213013828516759552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (17213013828516759552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 11 hT6 (by unfold IsConst; decide) low_63

end PEqualNP.Outside.V_meta_78312__k11_aux

theorem PEqualNP.Outside.V_meta_78312__k11 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17213013828516759552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
    ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17213013828516759552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_78312__k11_aux.upper, PEqualNP.Outside.V_meta_78312__k11_aux.lower⟩
