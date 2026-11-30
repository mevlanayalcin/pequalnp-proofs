import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_93856__k8

lemma lLC {α:Type _} {a : α} {l:List α}:(a::l).length=l.length+1:=List.length_cons
lemma lLA {α:Type _} {l1 l2:List α}:(l1++l2).length=l1.length+l2.length:=List.length_append
lemma fUN {α:Type _} [DecidableEq α] {β : α->Sort _} {f:∀ a,β a} {a b : α} {v : β a} (h:b≠a):Function.update f a v b=f b:=Function.update_of_ne h v f
lemma fUS {α:Type _} [DecidableEq α] {β : α->Sort _} {f:∀ a,β a} {a : α} {v : β a}:Function.update f a v a=v:=Function.update_self a v f
lemma nAA (a b d:Nat):a+b+d=a+(b+d):=Nat.add_assoc a b d
lemma lMMp {α β γ:Type _} {g : β->γ} {f : α->β} {l:List α}:(l.map f).map g=l.map (g ∘ f):=List.map_map
lemma lGD {α:Type _} (l:List α) (d : α) {i:Nat} (h:l.length<=i):l.getD i d=d:=List.getD_eq_default l d h
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev BFn (n : ℕ) := (Fin n → Bool) → Bool
def q3 (gs:List Gate) (w:List Bool):List Bool :=
 gs.foldl (fun w g => w++[g.op.eval (g.inputs.map fun i => w.getD i false)]) w
lemma zd (gs gs':List Gate) (w:List Bool) :
   q3 (gs++gs') w=q3 gs' (q3 gs w):=by
 simp [q3,List.foldl_append]
lemma y1 (gs:List Gate):∀ w:List Bool,
   ∃ t:List Bool,q3 gs w=w++t/\t.length=gs.length:=by
 induction gs with
 | nil => intro w;exact ⟨[],by simp [q3],rfl⟩
 | cons g gs ih =>
   intro w
   obtain ⟨t,ht,hl⟩:=ih (w++[g.op.eval (g.inputs.map fun i => w.getD i false)])
   refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false)::t,?_,by simp [hl]⟩
   have:q3 (g::gs) w
       = q3 gs (w++[g.op.eval (g.inputs.map fun i => w.getD i false)]):=rfl
   rw [this,ht];simp
lemma qu (gs:List Gate) (w:List Bool) :
   (q3 gs w).length=w.length+gs.length:=by
 obtain ⟨t,ht,hl⟩:=y1 gs w
 rw [ht];simp [hl]
def Ok (g:Gate):Prop :=
 g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
lemma q8 {α:Type} (L:List α) (S d : α) (j : ℕ) (h:j≠L.length) :
   (L++[S]).getD j d=L.getD j d:=by
 by_cases hj:j < L.length
 . exact List.getD_append _ _ _ _ hj
 . rw [lGD _ _ (by simp;omega),lGD _ _ (by omega)]
lemma z0 {α:Type} (L:List α) (S d : α):(L++[S]).getD L.length d=S:=by
 simp
lemma z2 {α:Type} (L:List α) (S d : α) (k : ℕ) (h:L.length=k) :
   (L++[S]).getD k d=S:=by
 subst h;simp
def yb {n : ℕ} (L:List (Finset (Fin n))) (g:Gate):Finset (Fin n) :=
 (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅
lemma q71 {n : ℕ} (l:List ℕ) (F : ℕ->Finset (Fin n)) (i:Fin n) :
   i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l,i ∈ F a:=by
 induction l with
 | nil => simp
 | cons b l ih => simp [ih]
lemma kf {n : ℕ} (L:List (Finset (Fin n))) (g:Gate) (i:Fin n) :
   i ∈ yb L g ↔ ∃ a ∈ g.inputs,i ∈ L.getD a ∅ :=
 q71 _ _ _
def zb {n : ℕ} (gs:List Gate) (L:List (Finset (Fin n))):List (Finset (Fin n)) :=
 gs.foldl (fun L g => L++[yb L g]) L
def qr (n : ℕ):List (Finset (Fin n)):=List.ofFn fun i:Fin n => {i}
def q207 {n : ℕ} (x y:Fin n->Bool) (L:List (Finset (Fin n))) (w w':List Bool):Prop :=
 L.length=w.length/\w.length=w'.length /\
   ∀ j : ℕ,(∀ i ∈ L.getD j ∅,x i=y i)->w.getD j false=w'.getD j false
lemma k6 {n : ℕ} (x y:Fin n->Bool) (gs:List Gate) :
   ∀ (L:List (Finset (Fin n))) (w w':List Bool),q207 x y L w w' ->
     q207 x y (zb gs L) (q3 gs w) (q3 gs w'):=by
 induction gs with
 | nil => intro L w w' h;exact h
 | cons g gs ih =>
   intro L w w' h
   obtain ⟨h1,h2,h3⟩:=h
   apply ih (L++[yb L g])
     (w++[g.op.eval (g.inputs.map fun i => w.getD i false)])
     (w'++[g.op.eval (g.inputs.map fun i => w'.getD i false)])
   refine ⟨by simp [h1],by simp [h2],?_⟩
   intro j hj
   by_cases hjl:j=L.length
   . subst hjl
     rw [z0] at hj
     rw [h1,z0,h2,z0]
     congr 1
     apply List.map_congr_left
     intro a ha
     exact h3 a (fun i hi => hj i ((kf L g i).2 ⟨a,ha,hi⟩))
   . rw [q8 _ _ _ _ hjl] at hj
     rw [q8 _ _ _ _ (by omega),q8 _ _ _ _ (by omega)]
     exact h3 j hj
lemma j4 {n : ℕ} (x y:Fin n->Bool) :
   q207 x y (qr n) (List.ofFn x) (List.ofFn y):=by
 refine ⟨by simp [qr],by simp,?_⟩
 intro j hj
 by_cases hjn:j < n
 . have hx:x ⟨j,hjn⟩=y ⟨j,hjn⟩:=hj _ (by simp [qr,hjn])
   simp [hjn,hx]
 . rw [lGD _ _ (by simp;omega),lGD _ _ (by simp;omega)]
def vg (g:Gate):Gate :=
 match g.op with
 | GateOp.not => ⟨GateOp.not,g.inputs.take 1⟩
 | _ => g
lemma q107 (g:Gate) (F : ℕ->Bool) :
   (vg g).op.eval ((vg g).inputs.map F)=g.op.eval (g.inputs.map F):=by
 obtain ⟨op,inputs⟩:=g
 cases op <;> simp only [vg]
 cases inputs <;> simp [GateOp.eval]
def NOk (g:Gate):Prop:=Ok g/\(g.op=GateOp.not->g.inputs.length<=1)
lemma q45 (g:Gate) (h:Ok g):NOk (vg g):=by
 obtain ⟨op,inputs⟩:=g
 obtain ⟨hop,hlen⟩:=h
 rcases hop with h | h | h
 . have:op=GateOp.and:=h
   subst this;exact ⟨⟨Or.inl rfl,hlen⟩,by simp [vg]⟩
 . have:op=GateOp.or:=h
   subst this;exact ⟨⟨Or.inr (Or.inl rfl),hlen⟩,by simp [vg]⟩
 . have:op=GateOp.not:=h
   subst this
   refine ⟨⟨Or.inr (Or.inr rfl),?_⟩,fun _ => ?_⟩ <;> simp [vg]
lemma jd (gs:List Gate):∀ w:List Bool,
   q3 (gs.map vg) w=q3 gs w:=by
 induction gs with
 | nil => intro w;rfl
 | cons g gs ih =>
   intro w
   have s1:q3 ((g::gs).map vg) w=q3 (gs.map vg)
       (w++[(vg g).op.eval ((vg g).inputs.map fun i => w.getD i false)]):=rfl
   have s2:q3 (g::gs) w
       = q3 gs (w++[g.op.eval (g.inputs.map fun i => w.getD i false)]):=rfl
   rw [s1,s2,q107,ih]
abbrev Stat:=Sum Bool ℕ
def ze (w:List Bool):Stat->Bool
 | Sum.inl c => c
 | Sum.inr j => w.getD j false
def qn (m : ℕ):Stat->Prop
 | Sum.inl _ => True
 | Sum.inr j => j < m
def wr (m : ℕ):List Stat->Option Gate × Stat
 | [] => (none,Sum.inl true)
 | Sum.inl c::_ => (none,Sum.inl (!c))
 | Sum.inr j::_ => (some ⟨GateOp.not,[j]⟩,Sum.inr m)
def ko (m : ℕ):List Stat->Option Gate × Stat
 | [] => (none,Sum.inl true)
 | [Sum.inl c] => (none,Sum.inl c)
 | [Sum.inr j] => (none,Sum.inr j)
 | [Sum.inl c,Sum.inl d] => (none,Sum.inl (c&&d))
 | [Sum.inl c,Sum.inr j] => (none,bif c then Sum.inr j else Sum.inl false)
 | [Sum.inr j,Sum.inl c] => (none,bif c then Sum.inr j else Sum.inl false)
 | [Sum.inr j,Sum.inr k] => (some ⟨GateOp.and,[j,k]⟩,Sum.inr m)
 | _ => (none,Sum.inl false)
def ji (m : ℕ):List Stat->Option Gate × Stat
 | [] => (none,Sum.inl false)
 | [Sum.inl c] => (none,Sum.inl c)
 | [Sum.inr j] => (none,Sum.inr j)
 | [Sum.inl c,Sum.inl d] => (none,Sum.inl (c||d))
 | [Sum.inl c,Sum.inr j] => (none,bif c then Sum.inl true else Sum.inr j)
 | [Sum.inr j,Sum.inl c] => (none,bif c then Sum.inl true else Sum.inr j)
 | [Sum.inr j,Sum.inr k] => (some ⟨GateOp.or,[j,k]⟩,Sum.inr m)
 | _ => (none,Sum.inl false)
def qg (op:GateOp) (m : ℕ) (ins:List Stat):Option Gate × Stat :=
 match op with
 | GateOp.and => ko m ins
 | GateOp.or => ji m ins
 | GateOp.not => wr m ins
 | _ => (none,Sum.inl false)
lemma q151 (op:GateOp) (m : ℕ) (ins:List Stat) :
   ∀ g ∈ (qg op m ins).1,Ok g:=by
 intro g hg
 cases op <;> simp only [qg] at hg
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp_all [ko, Ok]
   subst g
   simp
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp_all [ji, Ok]
   subst g
   simp
 . rcases ins with _ | ⟨a,l⟩ <;> (try cases a) <;>
     simp_all [wr, Ok]
   subst g
   simp
 . simp at hg
 . simp at hg
lemma jh (op:GateOp) (m : ℕ) (ins:List Stat)
   (hop:op=GateOp.and\/op=GateOp.or\/op=GateOp.not) (hlen:ins.length<=2)
   (hnot:op=GateOp.not->ins.length<=1) (hc:∃ c,Sum.inl c ∈ ins) :
   (qg op m ins).1=none:=by
 obtain ⟨c,hc⟩:=hc
 rcases hop with rfl | rfl | rfl
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp_all [qg,ko]
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp_all [qg,ji]
 . have:=hnot rfl
   rcases ins with _ | ⟨a,_ | ⟨b,l⟩⟩ <;> (try cases a) <;> simp_all [qg,wr]
lemma kn (op:GateOp) (hop:op=GateOp.and\/op=GateOp.or\/op=GateOp.not)
   (w:List Bool) (ins:List Stat) (hlen:ins.length<=2)
   (hv:∀ s ∈ ins,qn w.length s) :
   qn (w.length+(qg op w.length ins).1.toList.length) (qg op w.length ins).2 /\
   ze (q3 (qg op w.length ins).1.toList w) (qg op w.length ins).2
     = op.eval (ins.map (ze w)):=by
 rcases hop with rfl | rfl | rfl
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩
   . simp [qg,ko,qn,ze,GateOp.eval]
   . cases a <;> simp_all [qg,ko,qn,ze,GateOp.eval,q3]
   . cases a <;> cases b <;> (rename_i c e; cases c) <;> cases e <;>
       simp_all [qg,ko,qn,ze,GateOp.eval,q3]
   . simp at hlen
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩
   . simp [qg,ji,qn,ze,GateOp.eval]
   . cases a <;> simp_all [qg,ji,qn,ze,GateOp.eval,q3]
   . cases a <;> cases b <;> (rename_i c e; cases c) <;> cases e <;>
       simp_all [qg,ji,qn,ze,GateOp.eval,q3]
   . simp at hlen
 . rcases ins with _ | ⟨a,l⟩
   . simp [qg,wr,qn,ze,GateOp.eval]
   . cases a <;> simp_all [qg,wr,qn,ze,GateOp.eval,q3]
def qa (n : ℕ) (acc:List Stat × List Gate) (g:Gate):List Stat × List Gate :=
 (acc.1++[(qg g.op (n+acc.2.length)
     (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
   acc.2++(qg g.op (n+acc.2.length)
     (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)
def elim (n : ℕ) (gs:List Gate) (acc:List Stat × List Gate):List Stat × List Gate :=
 gs.foldl (qa n) acc
lemma k4 (n : ℕ) (g:Gate) (gs:List Gate) (acc:List Stat × List Gate) :
   elim n (g::gs) acc=elim n gs (qa n acc g):=rfl
lemma jz (n : ℕ) (pre post:List Gate) (acc:List Stat × List Gate) :
   elim n (pre++post) acc=elim n post (elim n pre acc):=by
 simp [elim,List.foldl_append]
lemma q50 (n : ℕ) (gs:List Gate):∀ acc:List Stat × List Gate,
   (elim n gs acc).1.length=acc.1.length+gs.length:=by
 induction gs with
 | nil => intro acc;rfl
 | cons g gs ih =>
   intro acc
   rw [k4,ih]
   simp only [qa,lLA,lLC,List.length_nil]
   omega
lemma wy (n k : ℕ) (d:Stat) (gs:List Gate):∀ acc:List Stat × List Gate,
   k < acc.1.length->(elim n gs acc).1.getD k d=acc.1.getD k d:=by
 induction gs with
 | nil => intro acc _;rfl
 | cons g gs ih =>
   intro acc hk
   rw [k4,ih (qa n acc g) (by simp [qa];omega)]
   exact q8 _ _ _ _ (by omega)
lemma y2 {α:Type} (o:Option α):o.toList.length<=1:=by
 cases o <;> simp
lemma q156 (n : ℕ) (gs:List Gate):∀ acc:List Stat × List Gate,
   (∀ g ∈ acc.2,Ok g)->∀ g ∈ (elim n gs acc).2,Ok g:=by
 induction gs with
 | nil => intro acc h;exact h
 | cons g gs ih =>
   intro acc h
   apply ih (qa n acc g)
   intro g' hg'
   rcases List.mem_append.1 hg' with h1 | h1
   . exact h g' h1
   . exact q151 _ _ _ g' (by simpa using h1)
lemma q29 (n : ℕ) (gs:List Gate):∀ acc:List Stat × List Gate,
   (elim n gs acc).2.length<=acc.2.length+gs.length:=by
 induction gs with
 | nil => intro acc;simp [elim]
 | cons g gs ih =>
   intro acc
   have h1:=ih (qa n acc g)
   have h2:(qa n acc g).2.length<=acc.2.length+1:=by
     simp only [qa,lLA]
     have:=y2 (qg g.op (n+acc.2.length)
       (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
     omega
   rw [k4,lLC];omega
lemma zt (n k : ℕ) (gs:List Gate):∀ acc:List Stat × List Gate,
   (∀ g ∈ gs,NOk g)->k < acc.1.length->(∃ c,acc.1.getD k (Sum.inl false)=Sum.inl c) ->
   (∃ g ∈ gs,k ∈ g.inputs)->(elim n gs acc).2.length+1<=acc.2.length+gs.length:=by
 induction gs with
 | nil => intro acc _ _ _ h;obtain ⟨g,hg,_⟩:=h;simp at hg
 | cons g gs ih =>
   intro acc hok hk hc hex
   rw [k4,lLC]
   by_cases hkg:k ∈ g.inputs
   . obtain ⟨c,hc⟩:=hc
     have hnok:=hok g List.mem_cons_self
     have hnone:(qg g.op (n+acc.2.length)
         (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1=none:=by
       apply jh
       . exact hnok.1.1
       . simpa using hnok.1.2
       . intro h;simpa using hnok.2 h
       . exact ⟨c,List.mem_map.2 ⟨k,hkg,hc⟩⟩
     have h2:(qa n acc g).2.length=acc.2.length:=by
       show (acc.2++(qg g.op (n+acc.2.length)
         (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length=_
       rw [hnone];simp
     have:=q29 n gs (qa n acc g)
     omega
   . have hex':∃ g' ∈ gs,k ∈ g'.inputs:=by
       obtain ⟨g',hg',hk'⟩:=hex
       rcases List.mem_cons.1 hg' with rfl | h
       . exact absurd hk' hkg
       . exact ⟨g',h,hk'⟩
     have h1:=ih (qa n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
       (by simp [qa];omega)
       (by
         obtain ⟨c,hc⟩:=hc
         refine ⟨c,?_⟩
         simp only [qa]
         rw [q8 _ _ _ _ (by omega)];exact hc)
       hex'
     have h2:(qa n acc g).2.length<=acc.2.length+1:=by
       simp only [qa,lLA]
       have:=y2 (qg g.op (n+acc.2.length)
         (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
       omega
     omega
lemma km {m m' : ℕ} (h:m<=m'):∀ s:Stat,qn m s->qn m' s
 | Sum.inl _,_ => trivial
 | Sum.inr _,hj => lt_of_lt_of_le hj h
lemma jg (w t:List Bool):∀ s:Stat,qn w.length s ->
   ze (w++t) s=ze w s
 | Sum.inl _,_ => rfl
 | Sum.inr _,hj => List.getD_append _ _ _ _ hj
def Inv (n : ℕ) (y:List Bool) (w:List Bool) (acc:List Stat × List Gate):Prop :=
 acc.1.length=w.length/\∀ i : ℕ,
   qn (n+acc.2.length) (acc.1.getD i (Sum.inl false)) /\
   ze (q3 acc.2 y) (acc.1.getD i (Sum.inl false))=w.getD i false
lemma j7 (n : ℕ) (y:List Bool) (hy:y.length=n) (gs:List Gate) :
   ∀ (w:List Bool) (acc:List Stat × List Gate),(∀ g ∈ gs,Ok g)->Inv n y w acc ->
     Inv n y (q3 gs w) (elim n gs acc):=by
 induction gs with
 | nil => intro w acc _ h;exact h
 | cons g gs ih =>
   intro w acc hok h
   apply ih (w++[g.op.eval (g.inputs.map fun i => w.getD i false)]) (qa n acc g)
     (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
   obtain ⟨hl,hi⟩:=h
   set w':=q3 acc.2 y with hw'
   have lw':w'.length=n+acc.2.length:=by rw [hw',qu,hy]
   set ins:=g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
   have hgok:=hok g List.mem_cons_self
   have hs:=kn g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
     (by
       intro s hs
       obtain ⟨a,_,rfl⟩:=List.mem_map.1 hs
       rw [lw'];exact (hi a).1)
   rw [lw'] at hs
   set r:=qg g.op (n+acc.2.length) ins with hr
   have hvals:ins.map (ze w')=g.inputs.map fun i => w.getD i false:=by
     rw [hins,lMMp]
     apply List.map_congr_left
     intro a _
     exact (hi a).2
   have hnew:q3 (acc.2++r.1.toList) y=q3 r.1.toList w':=by
     rw [zd]
   obtain ⟨t,ht,_⟩:=y1 r.1.toList w'
   refine ⟨by simp [qa,hl],?_⟩
   intro i
   show qn (n+(acc.2++r.1.toList).length) ((acc.1++[r.2]).getD i (Sum.inl false)) /\
     ze (q3 (acc.2++r.1.toList) y) ((acc.1++[r.2]).getD i (Sum.inl false))=_
   rw [hnew,lLA,← nAA]
   by_cases hil:i=acc.1.length
   . subst hil
     rw [z0,hl,z0]
     exact ⟨hs.1,by rw [hs.2,hvals]⟩
   . rw [q8 _ _ _ _ hil,q8 _ _ _ _ (by omega)]
     refine ⟨km (by omega) _ (hi i).1,?_⟩
     rw [ht,jg _ _ _ (by rw [lw'];exact (hi i).1)]
     exact (hi i).2
def qd (n : ℕ) (b:Bool):List Stat :=
 List.ofFn (fun i:Fin n => Sum.inr (i : ℕ))++[Sum.inl b]
lemma kp (n : ℕ) (b:Bool) :
   (qd n b).getD n (Sum.inl false)=Sum.inl b :=
 z2 _ _ _ _ (by simp)
lemma q159 (n : ℕ) (b:Bool) (y:Fin n->Bool) :
   Inv n (List.ofFn y) (List.ofFn y++[b]) (qd n b,[]):=by
 refine ⟨by simp [qd],?_⟩
 intro i
 have l1:(List.ofFn (fun i:Fin n => (Sum.inr (i : ℕ):Stat))).length=n:=by simp
 have l2:(List.ofFn y).length=n:=by simp
 by_cases hin:i=n
 . subst hin
   simp only [qd]
   rw [z2 _ _ _ _ l1,z2 _ _ _ _ l2]
   exact ⟨trivial,rfl⟩
 . simp only [qd]
   rw [q8 _ _ _ _ (by omega),q8 _ _ _ _ (by omega)]
   by_cases hlt:i < n
   . simp [hlt,qn,ze,q3]
   . rw [lGD _ _ (by omega),lGD _ _ (by omega)]
     exact ⟨trivial,rfl⟩
lemma q134 (n : ℕ) (y:Fin n->Bool) (b:Bool) :
   List.ofFn (Fin.snoc y b:Fin (n+1)->Bool)=List.ofFn y++[b]:=by
 rw [List.ofFn_succ']
 simp
lemma jr (n : ℕ) (gs:List Gate):∀ L:List (Finset (Fin (n+1))),
   (∀ g ∈ gs,n ∉ g.inputs)->(∀ j : ℕ,j≠n->Fin.last n ∉ L.getD j ∅) ->
   ∀ j : ℕ,j≠n->Fin.last n ∉ (zb gs L).getD j ∅:=by
 induction gs with
 | nil => intro L _ h;exact h
 | cons g gs ih =>
   intro L hno h
   apply ih (L++[yb L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
   intro j hj
   by_cases hjl:j=L.length
   . subst hjl
     rw [z0]
     intro hmem
     obtain ⟨a,ha,hia⟩:=(kf L g _).1 hmem
     exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
   . rw [q8 _ _ _ _ hjl];exact h j hj
lemma q74 (m j : ℕ) (h:j < m) :
   (qr m).getD j ∅={⟨j,h⟩}:=by
 simp [qr,h]
lemma yi (n : ℕ):∀ j : ℕ,j≠n ->
   Fin.last n ∉ (qr (n+1)).getD j ∅:=by
 intro j hj
 by_cases hlt:j < n+1
 . have e:(qr (n+1)).getD j ∅={⟨j,hlt⟩}:=q74 (n+1) j hlt
   rw [e,Finset.mem_singleton]
   intro e'
   exact hj (by have:=congrArg Fin.val e';simpa using this.symm)
 . rw [lGD _ _ (by simp [qr];omega)];simp
lemma q115 (n : ℕ) (f:(Fin (n+1)->Bool)->Bool) (b:Bool) (s : ℕ)
   (hdep:∃ x:Fin (n+1)->Bool,f (Function.update x (Fin.last n) (!x (Fin.last n)))≠f x)
   (hnc:∃ y y':Fin n->Bool,f (Fin.snoc y b)≠f (Fin.snoc y' b))
   (h:HasCircuitSize (n+1) f s) :
   ∃ s',s'+1<=s/\HasCircuitSize n (fun y:Fin n->Bool => f (Fin.snoc y b)) s':=by
 obtain ⟨C,ok,hsz,hev⟩:=h
 have hsz':C.gates.length<=s:=hsz
 set gs:=C.gates.map vg with hgs
 have hnok:∀ g ∈ gs,NOk g:=by
   intro g hg
   obtain ⟨g0,hg0,rfl⟩:=List.mem_map.1 hg
   exact q45 g0 (ok g0 hg0)
 have hevg:∀ x:Fin (n+1)->Bool,(q3 gs (List.ofFn x)).getD C.output false=f x:=by
   intro x
   rw [hgs,jd,← hev x];rfl
 set acc:=elim n gs (qd n b,[]) with hacc
 have hinv:∀ y:Fin n->Bool,
     Inv n (List.ofFn y) (q3 gs (List.ofFn (Fin.snoc y b:Fin (n+1)->Bool))) acc:=by
   intro y
   rw [q134]
   exact j7 n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (q159 n b y)
 have hval:∀ y:Fin n->Bool,
     ze (q3 acc.2 (List.ofFn y)) (acc.1.getD C.output (Sum.inl false))
       = f (Fin.snoc y b):=by
   intro y
   rw [((hinv y).2 C.output).2,hevg]
 cases hst:acc.1.getD C.output (Sum.inl false) with
 | inl c =>
   exfalso
   obtain ⟨y,y',hne⟩:=hnc
   apply hne
   rw [← hval y,← hval y',hst];rfl
 | inr j =>
   have hlen:acc.2.length+1<=s:=by
     by_cases hread:∃ g ∈ gs,n ∈ g.inputs
     . have:=zt n n gs (qd n b,[]) hnok (by simp [qd])
         ⟨b,z2 _ _ _ _ (by simp)⟩ hread
       rw [← hacc] at this
       have hl:gs.length=C.gates.length:=by simp [hgs]
       simp only [List.length_nil,zero_add] at this
       omega
     . exfalso
       push Not at hread
       have hout:C.output≠n:=by
         intro e
         rw [e,hacc,wy n n _ gs _ (by simp [qd])] at hst
         have hb:(qd n b).getD n (Sum.inl false)=Sum.inl b :=
           z2 _ _ _ _ (by simp)
         rw [show ((qd n b,([]:List Gate))).1=qd n b from rfl,hb] at hst
         cases hst
       obtain ⟨x,hx⟩:=hdep
       apply hx
       have hns:=jr n gs (qr (n+1)) hread (yi n) C.output hout
       have hag:=(k6 (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
         (j4 _ _)).2.2 C.output (by
           intro k hk
           have:k≠Fin.last n:=fun e => hns (e ▸ hk)
           simp [fUN this])
       rw [← hevg,← hevg]
       exact hag
   refine ⟨acc.2.length,hlen,⟨acc.2,j⟩,q156 n gs _ (by simp),le_refl _,?_⟩
   intro y
   have:=hval y
   rw [hst] at this
   exact this

def wmap (n m : ℕ) (π:Fin n->Fin m) (w : ℕ) : ℕ :=
 if h:w < n then (π ⟨w,h⟩ : ℕ) else w - n+m
def jt (n m : ℕ) (π:Fin n->Fin m) (g:Gate):Gate :=
 ⟨g.op,g.inputs.map (wmap n m π)⟩
def q174 (n m : ℕ) (π:Fin n->Fin m) (C:Circuit):Circuit :=
 ⟨C.gates.map (jt n m π),wmap n m π C.output⟩
def step (w:List Bool) (g:Gate):List Bool :=
 w++[g.op.eval (g.inputs.map fun i => w.getD i false)]
def Rel (n m : ℕ) (π:Fin n->Fin m) (W W':List Bool):Prop :=
 n<=W.length/\W'.length+n=W.length+m /\
   ∀ w : ℕ,W'.getD (wmap n m π w) false=W.getD w false
lemma q182 (n m : ℕ) (π:Fin n->Fin m) (W W':List Bool) (g:Gate)
   (h:Rel n m π W W'):Rel n m π (step W g) (step W' (jt n m π g)):=by
 obtain ⟨h1,h2,h3⟩:=h
 have hv:(jt n m π g).op.eval
     ((jt n m π g).inputs.map fun i => W'.getD i false)
     = g.op.eval (g.inputs.map fun i => W.getD i false):=by
   simp only [jt,lMMp]
   congr 1
   apply List.map_congr_left
   intro a _
   exact h3 a
 refine ⟨by simp [step];omega,by simp [step];omega,?_⟩
 intro w
 simp only [step,hv]
 rcases Nat.lt_trichotomy w W.length with hw | hw | hw
 . have hlt:wmap n m π w < W'.length:=by
     unfold wmap
     split
     . have:=(π ⟨w,by assumption⟩).2;omega
     . omega
   rw [List.getD_append _ _ _ _ hlt,List.getD_append _ _ _ _ hw]
   exact h3 w
 . have he:wmap n m π w=W'.length:=by
     unfold wmap
     split
     . omega
     . omega
   rw [he,hw,z0,z0]
 . have hge:W'.length+1<=wmap n m π w:=by
     unfold wmap
     split
     . omega
     . omega
   rw [lGD _ _ (by simp;omega),lGD _ _ (by simp;omega)]
lemma q184 (n m : ℕ) (π:Fin n->Fin m) (gs:List Gate) :
   ∀ W W':List Bool,Rel n m π W W' ->
     Rel n m π (gs.foldl step W) ((gs.map (jt n m π)).foldl step W'):=by
 induction gs with
 | nil => intro W W' h;exact h
 | cons g gs ih =>
   intro W W' h
   exact ih _ _ (q182 n m π W W' g h)
lemma q183 (n m : ℕ) (π:Fin n->Fin m) (x:Fin m->Bool) :
   Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x):=by
 refine ⟨by simp,by simp;omega,?_⟩
 intro w
 unfold wmap
 split
 . rename_i hw
   rw [List.getD_eq_getElem _ _ (by simp),List.getD_eq_getElem _ _ (by simpa using hw)]
   simp
 . rename_i hw
   rw [lGD _ _ (by simp),lGD _ _ (by simp;omega)]
lemma yn {n m : ℕ} (π:Fin n->Fin m) (h:(Fin n->Bool)->Bool) (s : ℕ)
   (hc:HasCircuitSize n h s):HasCircuitSize m (fun x => h (x ∘ π)) s:=by
 obtain ⟨C,ok,hsz,hev⟩:=hc
 refine ⟨q174 n m π C,?_,?_,?_⟩
 . intro g hg
   obtain ⟨g0,hg0,rfl⟩:=List.mem_map.1 hg
   exact ⟨(ok g0 hg0).1,by simpa [jt] using (ok g0 hg0).2⟩
 . simpa [q174,Circuit.size] using hsz
 . intro x
   show _=h (x ∘ π)
   rw [← hev (x ∘ π)]
   have:=(q184 n m π C.gates _ _ (q183 n m π x)).2.2 C.output
   exact this
lemma ks (n : ℕ) (p:Fin (n+1)) (x:Fin (n+1)->Bool) (b:Bool) :
   (Fin.snoc (fun j:Fin n => x (Equiv.swap p (Fin.last n) j.castSucc)) b :
       Fin (n+1)->Bool) ∘ (Equiv.swap p (Fin.last n))
     = Function.update x p b:=by
 funext j
 simp only [Function.comp_apply]
 by_cases hj:j=p
 . subst hj
   rw [Equiv.swap_apply_left,Fin.snoc_last,fUS]
 . have hl:Equiv.swap p (Fin.last n) j≠Fin.last n:=by
     intro e
     apply hj
     have:=congrArg (Equiv.swap p (Fin.last n)) e
     rwa [Equiv.swap_apply_self,Equiv.swap_apply_right] at this
   obtain ⟨t,ht⟩:=Fin.exists_castSucc_eq.2 hl
   rw [← ht,Fin.snoc_castSucc,ht,Equiv.swap_apply_self,fUN hj]
lemma q70 (n : ℕ) (f:(Fin (n+1)->Bool)->Bool) (p:Fin (n+1)) (b:Bool) (s : ℕ)
   (hdep:∃ x:Fin (n+1)->Bool,f (Function.update x p (!x p))≠f x)
   (hnc:∃ x y:Fin (n+1)->Bool,
     f (Function.update x p b)≠f (Function.update y p b))
   (h:HasCircuitSize (n+1) f s) :
   ∃ s' : ℕ,s'+1<=s /\
     HasCircuitSize (n+1) (fun x => f (Function.update x p b)) s':=by
 set σ:Equiv.Perm (Fin (n+1)):=Equiv.swap p (Fin.last n) with hσ
 have hg:HasCircuitSize (n+1) (fun x => f (x ∘ σ)) s:=yn (⇑σ) f s h
 have hss:∀ x:Fin (n+1)->Bool,(x ∘ σ) ∘ σ=x:=by
   intro x;funext j;simp [hσ,Equiv.swap_apply_self]
 have hsl : σ.symm (Fin.last n)=p:=by
   rw [hσ,Equiv.symm_swap,Equiv.swap_apply_right]
 have hdep':∃ x:Fin (n+1)->Bool,
     (fun x => f (x ∘ σ)) (Function.update x (Fin.last n) (!x (Fin.last n)))
       ≠ (fun x => f (x ∘ σ)) x:=by
   obtain ⟨x0,hx0⟩:=hdep
   refine ⟨x0 ∘ σ,?_⟩
   simp only
   rw [Function.update_comp_equiv,hsl,hss]
   have:(x0 ∘ ⇑σ) (Fin.last n)=x0 p:=by simp [hσ,Equiv.swap_apply_right]
   rw [this];exact hx0
 have hnc':∃ y y':Fin n->Bool,
     (fun x => f (x ∘ σ)) (Fin.snoc y b)≠(fun x => f (x ∘ σ)) (Fin.snoc y' b):=by
   obtain ⟨x,y,hxy⟩:=hnc
   refine ⟨fun j => x (σ j.castSucc),fun j => y (σ j.castSucc),?_⟩
   simp only
   rw [ks,ks]
   exact hxy
 obtain ⟨s',hs,h'⟩:=q115 n _ b s hdep' hnc' hg
 refine ⟨s',hs,?_⟩
 have h'':=yn (fun j:Fin n => σ j.castSucc) _ s' h'
 have e:(fun x:Fin (n+1)->Bool =>
     (fun y:Fin n->Bool => (fun x => f (x ∘ σ)) (Fin.snoc y b))
       (x ∘ fun j:Fin n => σ j.castSucc))
     = fun x => f (Function.update x p b):=by
   funext x
   simp only
   exact congrArg f (ks n p x b)
 rw [e] at h''
 exact h''

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def f7 (x : Fin 7 → Bool) : Bool := (392264618091186870967490460455767 : ℕ).testBit (tableIndex x)
def f7_1 (x : Fin 7 → Bool) : Bool := f7 (Function.update x (4 : Fin 7) true)
def f7_2 (x : Fin 7 → Bool) : Bool := f7_1 (Function.update x (5 : Fin 7) true)
def f7_3 (x : Fin 7 → Bool) : Bool := f7_2 (Function.update x (6 : Fin 7) false)
def f4 (x : Fin 4 → Bool) : Bool := (4951 : ℕ).testBit (tableIndex x)

def rmap (i : Fin 7) : Fin 4 :=
  if i = 0 then 0 else if i = 1 then 1 else if i = 2 then 2 else 3

def asg {n : ℕ} (a : ℕ) (i : Fin n) : Bool := a.testBit i.val

def C : Circuit := ⟨[⟨GateOp.and, [0, 2]⟩, ⟨GateOp.and, [4, 5]⟩, ⟨GateOp.and, [6, 8]⟩, ⟨GateOp.or, [9, 7]⟩, ⟨GateOp.or, [3, 0]⟩, ⟨GateOp.and, [1, 11]⟩, ⟨GateOp.or, [10, 12]⟩, ⟨GateOp.not, [13]⟩], 14⟩

lemma upper : HasCircuitSize 7 f7 8 := by
  refine ⟨C, by simp [C, FanInTwo], by decide, ?_⟩
  decide +kernel

def rows4 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
def gg4 (r : ℕ) : Bool := (4951 : ℕ).testBit r
def F4 : List (List ℕ) := enc2 4 4 gg4 rows4

def kw : List Nat := [
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002724e09b80000000000000000000001360000009a800000000000000000000013400000000000000000000000000000000000000000000000000000002660000013200000000000000000001312604bc00000000000000000000009712d0004b000000000000000000004ac9512900000000000000000000000004a000000000000000000000000012724c000928000000000000000000092123000488000002424808f91e0000008e800000000000000000000000000000000000000000000000000000000000000000000238000000000000000000000000000000000000000000000008d91a000000000000000000011900000000000000000000002300000000022e0000000000000000000000000000000000008b000000000000000000000000022a000000000004500000022600000000000448000000004448810f000438868000000008610b0000000000021400000109210000000000000000000020e41800105000000000000004100010320440480000000000000000000000000000000000000000000000000003fc0000000000000000000000000000003f87e8fc0000000000000000000000000000000001f63e800000000000000001f2000000001f03dc00000000000000f61ea3d000000000000798f20003c4000000003c0778ee1da3b0758000003a800000000000000e91d000000000000000000e71cc394720e3000388708e01be0000000000000000000000000000001bc0000000000000000000000000000dd000370000000000006d8001b40000000000000000000000000000001b2000000d800035c00000000358000000003546a0d31a4000000001a2000000000000006800019e338668cc000000658ca000324000000000000000000000000000000000000000000000000000000000000000000000000000006400018e0000000000000000000000000000000000000000000000000000000318628c418630860800000000000c00002fc00000000000000000000005f00017a2f0000bb00000000000000000000ba00000000000000000000001720005c0b7000000000000000000000016c2d45a0b3164000588000000005800015e2b8568ac00000000000000000558aa1522a0538a614a29051800144000508a013e2780000013a0000009c00026c4d0991300000000012e0004b00012a250498921222404788e0000000008d11822c450000000000000000000000000000000000000000000000000000000000000000448000000000000000000000000000000000000000000000011021c430850002100000000020c0008200000000000000000408001001fc3f07d0000000000000000000000000000000000f8000000000f6000000000001e83c8000f01dc000000000003b0000001d43a073000000390710e01bc3706d0d8000000000d61a8348680ce198000000ca190318620c21802f8000bc0002e85c0b61682c85800015c000560aa15029800000000000000000000000000000000000000000000000a414400050000000000000000000000000013c0004e09a1300000000012c0000009400000000092000240000000000000000011c000000000002304508810c000000841042003f07c0001e8000780ec1d0390000e01b83606a0d0198000640c40003005e0000002e0000b41602b0540001480005009c130250000901182204200000000000000000000000000000000000000000000000000000000000002000007c000000000000f00003a00000000000000000000000000001c036000000000000680c8000000600000002e0580a81402600000000024000000000000000880002003c0700d01802c0500901001c0300500800c01001,
0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000141000000000000000000000000000000000000000000000000000000028100000000000000000000000000000000000000000000000000000005009fc0027e4fa9f0000004f60013d2794f09dc002764ea00000000000000000000009d139800000000000004e49c40000000000000000000000002704de9b936a6c4d69a800000000000000000000000000000000134a684ce00133265000990000000000000000000000131a624c29812fa5e4ba9712da5a4b29612ba564aa95129a524a2941278000000000000000093926a4c49692924a4848e91922a4448690920a40000000000000008fd1f23d4788ec000004740011ca3846e8d91aa34466000002324628c117a2e45a8b115a2a4520000022844e8991280000089111a224420000022043e8790e8000008710da1a00000000000000000000000000000000000000000000000000000000000010c800000000000000000000000000000000218000000000000000010b80000000000000000858000000000000000042a0000000000000000000428000000000000010980000000000000000848000000000000000042284107a0e0000000020d000000000000000000020c0000000000000000105a0a0000000020941081d032050008100000040680900800000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000ff8000007f8fe9fc000000fd80000000000000000000001fa000000fc800000000fc1f7000000000000007d8000000007d400000000000000000007d0001f3000000f91f1000000001f0000000f7800000000f71ed0007b0f58003d47a4f400000079c000003cc000000003ca790f180000078800000000784f01df000000ef000000000ee9dc00076c00000000768001d93b00000000000000000000000000000000000000000000000000000000000001d7000758000000000000000000000000000000000ea8003a874ce90003a274000000000000e79ce39a000001cc000000001cb394724001c800000000000000000000000000000000000071ce31c5000000001c400070c001c2000704e01bf37c000001bd3786ec001ba3726e0db9b636a6d0d99b23626c0000000006bcd71ad3586acd51a9000000d41a734c694d21a3344000001a1340000cf99e33a0000000033866ccd00000000000000000000000000000000000000000000000000000000003320000019832e000000000000000000000000000000000000cb0000000000019532864c000000000000019200000000191000000c818f31c0000000000000000000000000c6800000000c6000316628c4800000620c3986000614c2183000000c1181300000bf97e2fa000000000005f0bd97a2f25e0001772ec5d4ba0002e6000b9000000000b89700005bcb716d0000000016c2d6000b5000000000b49682ce000b30002ca000b2000000000000000000000000000000000000000000000000000000000000000000163000000000000000000000000000000000000000b1000000000000002c258000000000000af95e0000000015d0000000015c00000000000000000000000000000000000056c00000000568ac800000000ac15700000000000000558aa954000000001532a4000000002a2540a794e29a5300014b29452400000000520a3800000000a300028a000a214300000000000284000a0800000000a013f0004f8000000000000013d2784ec9d000,
0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050ca15422830000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
]

noncomputable def kk : List Nat := unpack 11 kw

def pw : List Nat := [
0x119c83c66a0d1a482c68d16281474a600400000c9f00743884d0f00061fc798a008824adc018a13e027cf1cb81652cc4eb182acc4ca400800000c9f41d03305808c1301a420020052964340a90b02801d0e10f43bc7d190a53bd2b8490a3510ed5483ae51aea94580061e6ad8a106832ad800005296024a280327d0600941402104c06000628c3d8880620ead4008392d20dcb40000740f22354a686ad00294104e4fc1313b0644f41980028850a264475669341e97b48c0262683648a93121a4b4829291fa4949288800752628d20a1ab2006284fe09f3b7308604af12028d443bf52aea9458001486a5588031427c04f9db9702c25788f146a21daa90754a2c000a434eac0018a13d027cedcb41472bc470a3510ec5473aa516000521a555e00c509e813e76e5a0a295e23451a88762a39d528b000290d1aae0041acec06d340e506537712b33101caf3bc2913786f53af254bbaa517eed432b2540002bf870b386bd5696a0788fe23824274014a1a492829149fa4227a900a2a21001d49a123f5580252390348a409219014824011f8ff00092196d68556008369c90d66c24507f9021b838a7f6f82aa5a1eb70e2f65f9f91489bc37a9df76a19592a0774a4dd8a8e0006bcbaaaa0041b4dd86b3612083a4810da1c53fb7c1552d0f5b7f15f2dcf78a44de1bd4efbb50cac9503b251eec54700035e5cd548020d66fc369ad90a1da3f0660e29fdbd8a1966799c00b59707c85226f0dea77dda86564a81daa9075ca34001af2e2aa00106b39e1b4d348f1071f02f0714fede44dcb13c4e2862cc23fc2913786f53beed432b2540efd4abac518000d796f54e9c3a9a2b2f29878fa314f4028d6a7a4eaa853baa24f2a8d39aa50e29fc5226ff0ea713fa9ff76a19592a0000ac0d7a7c54ca90000704e6a94031794ba5dd2c1754a85cd2897149e5bd277875385ed4f0000e09cd520020da728359b1b1c45ac290d0e29fdbe0aa9687adc38bd97e7e45226f0dea77dda86564a81dd293762a38001af4f2a8c0106d3781acd8d86223614860714fedf0554b43d6dfc57cb73de2913786f53beed432b2540ec947bb151c000d7a77544008359c00da6bac4913b0442438a7f6f6286599e67002d65c1f21489bc37a9df76a19592a076aa41d728d0006bd3aaa1016ac5372af4daab5362ab4d6aa5352a74d26b938ab5515eed43787538001592a044de1d4e0004fea7d12f87538000bda9e449e1d4e0000dea74039a914a69d3c1a54ee68d3b4b43d62900189f3b96cc902ac016aad4daa9534a9d4c8a14057414c2af4666ad192b146a6b51a71e456acd1b9af46dd49161b1512ec5470a3510ea945ab5514f254b800f0ea70039a71486953b9a34ed2d0f58a400627cee1a94d16cc8f9af46c6b51a1ab465c7915f52458285015d0530a9d4caa95346c544bb151c28d443aa517eed433c952e003c3aab53601cd289c3469da599e614800c4f9dc35299cd3a65b66478d7a3635a8d0d5a32e3c8afa922c14280ae829854ea64d8a8975ca3451a88754a2fdda86792a5c00787552a68f14b012c290019a200e27cee1a94cc69d321a54c76cc8e9af46c6b51a1ab465c7915f52458285015d0530eb1460a35106c544baa517eed433c952e003c3aa753202d5693c5564ed5493a54e4e559a375628d557a33e3c8afa922c56aa2800787ba0a610ce2850e001e4a974318a143800784a590be2850e001dfa9542d8a143800778a510ae2850e001dd2934298a143800772a4909e2850e001db2914258a14380076aa4108e2850e001d928f4218a143800762a390662850e001d728d4178a143800758a3104e2850e001d528b455eed4300056aa2914fbb50c000d8a89451eed43000146a210d7bb50c0031428741b8890231429d89507006436d20bd62741fc791583a43edf0db629421d491606e446ec0f578645a28913e1b40b8750361f40f8850462b414003dda86,
0x10651902903d5a0f254bbb151c0038f93b142b54031730ee5d4429710d85bc35c8538323ce8c813661b0011794c4df4955b93d2e04985bd3e2e2c9c5c73fa5ed4f06f53be1d4e3bf52aac9503b5520ec5470002ec2853e86a0e0b50031794c41c53f9755545cd549715505bd53a7c54cac5371ae00e6a4529a71486944e1a312d2d0f5cb33cd2c4f10a45a45dd181ab4645ed4f787539eed431b1512ec5473ae51aeb146000e3e6b169807352ac4d3ab034aabcd1aae35e9bcd8a89f76a19592a00006a8d60a45a4014a082c27e0ac001422744f0a24495a201cd4ab134eac0d2aaf346ab8d7a6f14ab10d6ac26ac655a698668a5c22d84b8a00f6240293568c98814400c86cd8a89f76a19592a00000f78f93b5a0014a083527e0d22617b2769c81e2ce27ab2d208eb47e3a81da2028a884a1ab2ea68d00000906c6b452348629541678112100120b94820ead5890e962039ea7172a985ba2582f8920ac9f005282102282cd698b31232c0a94ad1a70b668c27da209968424e5d1f396478e581df95c76c4f003142806660c96c066a322c388eacc9d83289a5dc1c001076880a2a214928880394e286acba9a342160508681561c50609abd21e05a0c14f76ca45d728d758a31d528b146a21e4a970000241b1ad148d218a13c078b380d41f2b44200231a1ec41c0c556315074abc5308ac607a14000b550c213f07e000049442844288610e2780e49d34f48ed36282cd56ac4073906009530b71090331241641c2ac50002b191ea4fc1fd55307144c100729c42c0a10d02ac38a0c1357a43c0b41829e000049446285089e039274d1523b4c5980041c97707a9ce260330000d81d3484804f56580313e76c529fe1427d65789398630e5e0b9358b21ab9936a0631a4976abe3eeac0f8aa23b12100948ab2520a4107a5a9a69816865a2a5ac049288a238258a20fa2a0468b41311fa40146a21d528b77ea55dca92001d48d531448c4f41baca006284fe0a53e427cedcc21892e459caf1266b164356328d24bb55e1f9544768a3510efd4abb5520ea945800354c522d837684d3122ac900e6a5589a7560695579a355c6bd378a558a6c544fbb50cac950000354c51a41ac590021088e141e381068df41637800212a68b1c0210904241c1000021c4308543058c6d4360029021bc359b12ec01ac290f2f2989be0aa0e29fcbaaaa2e6aa4b8aa82dea9d3e2a65629b8d7007356298d1896962788d289c966798d38a43522965a1eb0dea74bda9ef0ea73dda86362a25d8a8e75ca35d628c0006b052b48628b14d306c0051f03186b3805d8035892285e53138016ade44d8714fe5d5551735525c55416f54e9f1532b14dc6b8039ab1312e0f91a312d2c4f11a51392ccf31a71486a452cb43d61bd4e97b53de1d4e7bb50c6c544bb151ceb946bac518ed5480006986b052b11588014a085527e1509e853000510a113a8c8b0c018a13f827cefcc21892c44c8a54fc28d443bf52aeb14600007ad5da21ad58402108a3e41e8f506a3c4168ed09a1e001c780410d582025228e5486391208e347e3880024848d52d6000528209c9f82627a094001442844ea23abf368df4955842216e4f3b48150ac9503b151c000d6a7d0da27e5aabe0084340790b01c424069070180008741357a0108680f2160388480d20e032091400080000193fa2eaec04aba63c2e98b0ab97c7da5b1ec13c00c509e896829d8a2b914a77909a1e21e87403a1c95c24b8fa32774a4dd928f146a21d8a8e754a2c0030f356af00421119c83c66a0d19882c6580042545d5d80421605c8681c21204c8381283654e1195c8325400010e62ac5d8f8095747f0500039843084f9df64458658897010add88ab584e07a0980c20cae003a1ce3e8c8529de95c249dfa95146a21d628c754a2c0030f356c515c80421a03c8580e824adc0494f21204e0cab621e8778fa32000c3cd5b1420cae004211,
0x1702e19c43954fa5dd8b06b5ec8e506008210011058da20e075088d9a5257a1295da4e56d9088263e202469cc916722c8118b1c45daa1916a46362c04a8ac12086ac1e3eb7509ae021eb7c0003970ce213e9770d60200290a41c5057a9ba9041d43500262c3c4369bcaa45fac31120dea740003948f1383837e4fa5dda5af400a5041d93d072515730002844e89f44f5e6bbc4f9db0125065789161eaf1d528b826b8800323356bc91c20a0104180220d1b04240d2111ba83c6a90b02f48cacc1f2b14bcb151f2a506ca880400000d7831b0f6c9c443180f0c5c3ab140df21ce24933ab210dfc83375200d806a0041b4de17600ce3c63b83170e005ab7f15edf0551755545cd549715505bd539ae00e6a4529a71486944e1a312d31cffcbb3e92e0f94b73df2d0f5cb33cd2c4f10a45a46ad7790d583c7d6ea135c043d6f8075bc1bd4e97b53c6c544bc252ced948bb5520ec947bb151ceb946bac518001919acb0f62ecb9780e0278042f100841c0f10903242c0a4262bf070aa41829243d6f8006464318ab19006bc00210703c4240c90b029098afc1c2a9060a480200001577318162c5c5631414cc4c4f3111312e0f94b73df2d0f5cb33cd2c4f10a4006284fe4c21844356090f5be01d6f3b5520ec947bb151ceb946bac51828d443bf52bc7d6e800646278041ab5de0108481121605c8381082e51a0d95182a50887adf0004318831262c0157700735e254d4a7934e9e0d2a773469da579de148b495391d5524795591f55a482d9123362a25d528b564a80001ac6ee6a9768020da7443599d91c2163d85a0dea74003777141c0baaec58c4341190b04443d6f800860bad5f93b0485157300028511d75037628ac8a12b388cad2a5ae8aa25e226977070007a9ae128ab981dae50000f0d68a46860d9a42e959e0215bb151dec3873246581c7d6ec135c49257380035a2901b348aa152d74222ea6b84002495ce887a9ae100051573220ea6b840003b5cab1d09ae00014d1722bb426b80005175c6af487adf00104d7122be3eb74007535c287b8fadd00084d7021de3eb740010f5be8738fadd00001d6f003142804529eb9983265a8a86c066da49790700041badcaa23b44f9db48802657893486911a1ab407ab6d20a4347e90a2683427cb6a23abf276b5ab42aba96b0124a2228a8841da20ea68d196165358b4d23a2f2868b80321b146a21e4a97762a39d528b001c7d6e80314a7f850a0198630e660c96ae649b0199ad0aad9616500c86e322c38b61349f2da13e76e57893686ad01da2088eafca2a212868b89dad6a96b0123a2f49288ba9a34358b4c1eadb146a21dfa95792a5dd528b001c7c1badc00627cf60a13d12dc56cb4152d2cc03482f62953f1ac5a71341a44e0744f96d0a3510ec947bb151c0038f83d5b60149e83e2820d6281858985ec1e00106e6641c99b6c2325a68b46922a666a019727c25a9e8140b641da20ad0aad9616500c86d24a228c8b0ca2a21ea68d0d62d32868b89dad6792a5ddaa90762a380071f27cb68029410904f41745732112cba352176d184fcbe3ed2c8f189e0062953f03c5b050d17145443d4d1a1ac5a64ed6b3ba526eb9468a35100038f93e140b64008373020e4b8c5107d1281713c00a5056bb4c166d1c504b83e52ccf30a400627cedcaf126d0d5a03b44152d6024745e9251144757e51510f534686b16994345c4ed6b3b5520eb9468a3510ea945800e3e4f85003c5b002522a4848691d20a4647eab1a1ab407688223abf28a884a1a2e276b5aa5ac048e8bd24a22ea68d0d62d3001c7c1e1415ae0041b9920725b1ab0c368a26a611fe96278852003142b544f9db95e24da1ab407ab422d84b8900a623824076882a5ac048e8bd24a22ea68d0d62d377ea55d628c146a21d528b001c7c9dad60020dccc8392eed8464b4915333500cb53d00ed10568556cb0b2806436925117534686b169c4c,
0x1142dfc57cb73dee005acb83e4e1c5ecbf3f2e286297600c5d5551735525bd539715505e5310714fe9f1532b14dc6b8039a914a69c524b43d66944e4b33cc68c4b4b13c46ad7ecc23fc2917d13f60319161c495f201d6f71f5bb04d7106f53a515733bf52aeb1463ae51aec5471b1513eed437875385ed4f3ba526ed5483b251e000d6142274c89840fdabc64d232ca06c0041c9718940b89e005282c19a42c827ec06322c368e42ec19ae6f6285a9917b1e729c38bd97e7e5ab119b2474c1e96f892be5a2908b0269dbc89b0d8008359cf714316478862ec018baaaa2e6aa4b7aa72e2aa0bca620e29fd3e2a65629b8d7007352294d38a49687acd289c966798d1896962788d5afd9847f8522faea6b841dae528ab99dfa95758a31d728d762a38d8a89f76a1bc3a9c2f6a7837a9d774a4c001ac2844e99131460e0041c98d06e5d62b04889a0d41dae5000d481e349282c180083931a0dcc0c560911442014000a4f58203b5ca515730002844e89f3466a40f1a6b050020dcc08392e31441f44a05c0ed7280068c0f1a693d6088e10500820c011068d62120669015583855086ac1e3eb7509ae021eb7c0000800642907210632c0c04a45490905232495cfd4d708000788f921246282c084348e3a6c8d802111a883c6990b029470a54182920080031459164c8c8055dcd24bab5732443560836002024a083d2dec5c3ab0f0b8c4431b130d4d14844833771eccfc7d34d1fcd6d8134e1b00106b5fe0e57f45b09b1341a3775dade44db7b142dfc57cb73dee286297600c5d5551735525bd539715505e5310714fe9f1532b14dc6b8039a914a69c524b43d66944e4b33cc68c4b4b13c46ad7ecc23fc2917d0075bdc7d6e83b5cb04d7106f53aefd4abac518eb946bb151c6c544fbb50de1d4e17b53cec9478003591962413f6028e506008210011058db20e07a9516084c57c86ac1e3eb7509ae021eb7c0000800642907210646c00008372ea0f4ce34821ed808e584363670ec37c154e50654cc4069f1532b14dc6b8039a914a69c524b43d66944e4b33cc68c4b4b13c46ad7ecc23fc2917d44d0680e57f03b5caefd4abac518eb946bb151c6c544fbb50cf254b8003591949f86b5febedad19669c621a517c35c01cd48a534e2925a1eb34a272599e634625a589e2356bf6611fe148bea2703a8a41122f05077ea55d628c75ca35d8a8e362a24001ac27e0e57f2fc00130cd5afd5e4c88608009866ad7e2f10125999108665822e471cf93075c350022ec018369d6b14456c31122f298acb11b4f8a99ca0ca71e31dc50c50e29fcbaaaa2e6aa4b8aa82dea9d58a6e9847fa639ff99880c4f9db95e778522fa860bac37a9d2f6a7bc3a9cf76a19d528b792a5de129677ea54001ac696d3dad9af5f60000196300a591968c899a8045000313e76c0494195e24587abc354b4a09ae2754a2c51a88792a5e9a2e4860bac03ade000290d62fa5a24f4151455cc000a113a892be4029410a24f421c5f32d14cc435b18cd3c5b9ac00e6bd7b9a914a69c521a513868c4b4c73ff2ecfa4b43d72ccf34b13c46ad791455cc6c544bc252ced948bb151ceb946bac518000a113a07291d9193e14abe0029410944f41745932312cb8b55230d1c85d9139d60cd706c0041ad7b3171e554cbeb4b5e85d8031794c49f153394194e245fb8717ae005ab7f15edf05537b142de44d8714fe5d5551735525c55416f54eac53744f5e72c4f14b33cd2d0f5cb73df2e0f94bf3f3304fd4cc4065157306f53a5ed4f787539eed433c952eef14a3ba526ed5483b251eec5473ae51aeb1460002844e81ca476464f8529af5ee422c09a56885b63e063a983a1882ee6261aa3f9acb0442da31718940b89e005282bd5078d521605e8f95283654402000006bc086ac10125998c0786281bd9608b9086fe401b093075ca2ae600eb7b8fadd860bac001422740e523b2327cde1bd37d,
0x151aec5471b1513eed437875385ed4f3b251e000d6142646c4c0210b0364240d41f2b0c6c7ba4662241c0ec252ba010000035e0435608092ccc84413180f0c5037b2c117234e648437f200d84983ae1a80106d39d6408c35432355cc4b7c154e005acb83e4e245fcc13f4e50654cc4065d8031755545cd5496f54e5c5541794c41c53fa7c54cac5371ae00e6a4529a71492d0f59a51392ccf31a312d2c4f11ab5fb308ff0a45f51602493a61cd3d8810f5be01d6f71f5bb0c17586f53aefd4abac518eb946bb151c6c544fbb50de1d4e17b53cf254bbbc528ed5480003585099183962401085a81212a0087adfe3eb7400142276430832466225761201d00800083004006bc085a81212a0086ac1642209238f601259a469cc6361ed8c0786442198a06f65822ec811890e712421bf91c73e401b093075eab18a6a864435002070004369c606e61ec51156f82a9c00b59707c9c18b89767d1c48bf9827e9c50c572832a662032ec018baaaa2e6aa4b7aa72e2aa0bca620e29fd3e2a65629b8d7007352294d38a49687acd289c966798d1896962788d5afd9847f8522fa8a610a2c04907ac3c9d30e00eb7887adfe3eb76182eb0dea741dae577ea55d628c75ca35d8a8e362a27dda86f0ea70bda9e792a5dde29476ca45daa900006b0a134f620bedad19869c62da517f35c01cd48a534e2925a1eb34a272599e634625a589e2356bf6611fe148bea278388a610a2f84f77ea55d628c75ca35d8a8e362a24001ac2760f587aadb3a472bf1066c2671a116a078c36322c30e29fd3e2a65629b8d7007352294d38a49687acd289c966798d1896962788d5afd9847f8522fa88eba8a2ae677ea55d628c75ca35d8a8e362a27dda860006b0a113a61c0041caf806e5d52330248691d1fa4589a0d4a000527ac31a611469043ec41c0b086c4350020da72ac71176a4c2c38a7f6f82a9c00b59707c9c38bd97e7e53e2a65629b8d7007352294d38a49687acd289c966798d1896962788d5afd9847f8522fa27ec06322c3892be591308076b97a9ae128ab9837a9d77ea55d628c75ca35d8a8e362a27dda86774a4ddaa900006b0a113a078c3404a431f291479d5a31e91d7c5543080e00083730290520a3f48115c23c5107c9257383b5cbd4d7080014a5089d13e6460f1a9b4d27ac30775502ec919650360020e4c4452086d3c8a93c00b62ce314160c1b0013485901ace03156136248a34d6141c53fb8016b2e0f93831712ecfa27c54cac5371ae00e6a4529a71492d0f59a51392ccf31a312d2c4f11ab5fb308ff0a45f44fd80c645871257cb22611d4d7083b5ca5157306f53aefd4abac518eb946bb151c6c544fbb50ced948bb5520000d61422740f1a930b5f6d68cbb4a2fb5887f5521e090804a451f491d7c55b31cd38c40380020dcc0a414828fd204520871441f13c00a5058334821f610d886a0041b4d7582216d19828714fedec50b7c1549f1532b14dc6b8039a914a69c524b43d66944e4b33cc68c4b4b13c46ad7ecc23fc2917d13f60319161c495f2c89842495ce0ed72f535c25157306f53aefd4abac518eb946bb151c6c544fbb50c000d61422740f1a934d61400001af000abb886ac10125058c07862e1d58785c6261aa421c29066ee3d99f8fe6b4360020d6702c4914622b11bbaed6f6285bf8af96e7bdc00b59707c8bb0062eaaa8b9aa92dea9cb8aa82f298838a7f4f8a9958a6e35c01cd48a534e2925a1eb34a272599e634625a589e2356bf6611fe148be803adee3eb7609ae20dea75dfa95758a31d728d762a38d8a89f76a1bc3a9c2f6a79daa90764a3c001ac646c55a630960683c6990b029470a5418292c5183a111af480aab180f1210e1589228d35828020000157710d582024a083d2ded4c8bb170eac3c2e3110c6d1c85b130d4d148458f39520cddc7b33f1f4d358335d1fcd6d8134e1b00106b39f23c433775dade44db7b,
0x148292921a4b2f6a7ba9ae1564a80d631677ea55daa90762a3851a88492b9c001434fac80031774e85d43f9730e85c43316f0bc9ec8230f05122ce5c8337d1fcd7c7d3535f8834472d6e1899b7e258de893b7824ad0849dc23ef6e8f6db63c96d0f04ae3b65e53e83c49a91804a454988fd24a4149490d2587063c5ed4f2b25406b18b3ba526ec947bae51aeb1463aa517d4d70a495ce000a1a7d13ec7c4cb452e12c0efc4805a27801b106382858db14564d2454cb563a1b00106b6325e5310a54fc0f126a460129152623f492905252434966b18b3ac51828d447535c21bd4ef87538925738002869f43831e00627d5f0a13d028d441ac62cec5470001489f436cb563a4e2e39fb71474a610c4b24469ab1958b613991b00422351078d32160528e14a8305240100000ac69898318965d1a309f96478c4f003142c6c52a7e0129ec1e24d48c02522a4c47e92520a4a48692c360020d6c64bca62564a81dfa95358c5803ade75ca3451a88f0ea7037a9dea6b8524ae700050d3e870620c558e1b39001c1be92a2ecb52dc9e90d8009592a0762a3837a9d0009f43806a62a2858db1741a34084811a3651e0b9460000218831500ac498d00000abb801af062e0f18882d6441398c04189e602249708b465628185628ac9a50ad688265ab8c469a2d1a48a996c7ba581e19867f25c9f096a7a05000313e772dd92cb6a496d99226fe6e5bc9a36ee676418738fa17e3d8582e0018bb8696260c62597468c428ba8682e619cb7865b046ae3f1aa6f449edb31814a9f886ac10129ec1e24d48c02522a4c47e92520a4a48692c03adeea6b84d6316764a3dd628c77ea55daa90762a3851a88754a2d592a02f6a7924ae7e3eb74001434fa5e035b1924ade4d25b43c360483cb1132d14b844805ac418ba0d1a042408d1b28f05ca300400000d78313062c882731808312cba45a32b140c2b14564d184fb57188d345a3491532c8f2cc33f92e4f84b53d02800189f3c82953f10d5820253d83c49a91804a454988fd24a4149490d25ab2540eb1461ac62c01d6f7535c2eb946bbf52aed5483b151c28d442495cfc7d6e8002869f435db663035108008a3853507a3a8320508500441633c83810a3250e0a94221ab0509ae0e3eb7487adf0000218a805210831883173391902b360238cb045d9c3b1260eb86a0041b58a83c49a91804a4549890d25a414948fd249426285d8031794c49f1533941941c53f9755545cd549715505bd53ab14dc6b8039ab5fa6a4529a71486944e1a312d33101cc23fd2d0f5cb33cd2c4f10a45f41bd4ef535c29257397b53de1d4e7bb50c6c544bc952eefd4abb151ceb946bac518000d63162e712c18347216c4c3558335d1fcd6b7b1425d8031755545cd5496f54e5c5541794c41c53fa7c54cac5371ae00e6a4529a71492d0f59a51392ccf31a312d2c4f11ab5fb308ff0a45f40f126a460129152623f492905252434965098a7535c292573bbf52aeb1463ae51aec5471b1513eed437875385ed4f0003581b58a80106e6481c96c6ac465a2908b2474ec09a70d8008359cf91e21991b1307ac3e2d84b8900a49d30e6f226dc50c52ec018baaaa2e6aa4b7aa72e2aa0bca620e29fd3e2a65629b8d7007352294d38a49687acd289c966798d1896962788d5afd9847f8522fa076b9437a9d77ea55d628c75ca35d8a8e362a27dda86f0ea70bda9e0006b0a13142ed54477348590c54a551d1a88418024662283c6e10b03e41c0f52a2c1098af8020000157710d582024a0b170eac3c2e3110c6c4c354833771eccfc7d34d1fcd686c0041ace8593232d5cc90360020e5893775dade44db7b142dfc57cb73dee286297600c5d5551735525bd539715505e5310714fe9f1532b14dc6b8039a914a69c524b43d66944e4b33cc68c4b4b13c46ad7ecc23fc2917d45b0960f58793a61c01d6f71f5bb04d7106f53a0ed72bbf52aeb1463ae,
0x16724a9be1b3b7279c360029682a43599d690ba41b9676ec489a109314a7781eb2cb64772571db8f615e4006b564a81d8a8e0dea7438b36358c5a23b2b754a2c0016f13ece15207166c00139b3700c5d43f9730e85c43316f0bc5e42ec8b39720cdf47f35f1f4d4c7b344e1899b7e258de893b7824add891342127708fbdba3db6d8f25b43c16c8ee4ae3b6278018a566a2859a1776665ed4f2b25406b18b3ba526ec947bae51aeb1463aa51628d440000e2cd80316f0e45e4321750c25cc301710bf208dec7c350dfc96b7924d6ec95db5248d2c57345134ac13d4b73df2c4f11776665ed4f2b25406b18b3b251eeb1460000e22959a8062de20cb88762f21c4ba86e2e61b6471d490870e401b77164e1c09306fa4a9a48a9b8e7f6de9f1b727a65a9e82eecccbda9e564a80d631677ea55daa90762a3800071142cd1990000e25dd9980527612c9e83e2820d49f8348b4656281858985edab8c469a2d1a48a9078cc2619fc9727c25a9e814000c52b3113ecb451a88762a39daa9077ea54d631628ab98a1b2a0001c4bbb3256ec382db150e11e8d0c81370ddc91b7c2536cc90db8250d2054343128ac13d4b43d72bcef0094f9c7d6ec135c4ac9501ac62cec5473aa5160003897714acc555d69332cb045836003260ed039334e549eb61193745014cd40292573c6465e0ed72ab25406b18b3c952e00038977078285982c3276148a1b2a28ab980046465e399232c0492b9c0030ea96cb8732465815295a03d658c3c2e47b344dd8913421276c8ee4ae3b692573c476560ed72ab25406b18b3aa5160003897713ecb4029410904fc1d13d05c4ec14c5732113cc044b2e9124b83441332c0efb4613f2c8f1b4a15b2d8f63521772f8fb143654515733ba5266b18b3b251eeb946bac5180004f83d658ba8a1b2a00111d95b2948c02522a4c48692d20a4a47e92524ae7ea6b84001436544aadc9e76f86de5a0a99021bda42b262a52a8e8d4420c01078dc21607e9516084c57d9132800400002aee62e0f1898316220b6279808965d2249706942b5a309f6882665b1ec96478e581df2ec0184f0032e6a10b8a832dea08baa85142c88bca750e0c9d3eb2021ab0404a7b14a9f81e24de3eb7451a882f6a79d628c75ca35d928f00eb7ba9ae1358c59d8a8e564a800014348eca4fddc62713086238a3a8d58cac8f10d16c2709e0062953f03c49a91804a454988fd24a4149490d258a16445d80317550a5cd421715065bd411794ea9f59007064eefd4aab25406b18b7535c25ed4f0a351092573800286c89940062e6a10b8a832dea08baa852f29853d00a4f2c993ab254eec90bbb234e6a913eb202f6a7ba9ae1f0ea713fa9f00050c3832700c5cd421715065bd411794c05d52b9776469f59017b53dd4d70f87538000a18704f2c980316f5045e52f1754aa5cd291714a05dd91a7d6405ed4f7535c3e1d4e0002861c13ab2500c5c54196f5045e52f9754ac5cd299776469f59017b53dd4d70f87538000a18704eec900527b4b89e52da774b49d52ca735489fd4ff875380013e0702eec8cf2db724f2cc4fb7b35ed1cba47e0d512818b12634c459097600c5cd421715065bd4117550a5e53aa7d640010000035e0c6020c5030ad345a4b93e0c51593491532d4f410d5820253db2209d168ca83c49a91804a454988fd24a4149490d25b5718930cfe3ae51aac9501ac62c5ed4f7535c2efd4aa495cfc7d6ebb151ced5480075bc000a18a10e2c88f0db524b2c44cb79352d14b847c0c71201683c49a91804a454988fd24a4149490d2597600c5d5429735085bd411715065e53aa7d640eb1462b25406b18b7535c25ed4f2495ce000a18a10e2c45908062ee9d0b78832e21d8ba86e2e61b53d90e91c752421c39006dd8a2b2b0a43dc59387024c1be92a6922a6e39fdb7a7c6dc9e996a7a05000313ec7cbca7d0e0c7852a7e0789352300948a9311fa49,
0x191e746429c162ac6c3600272a4f5c59387024c035b48ba280ae39fdb7a7c487adf00eb7a182eba68b90bb3454f8d1838b360dea75592a0792a5ddfa9576aa40000a1696c149d84927e0ea2c99189e5f01c00106e64a2db496ac30daa8be6a62f1a60b36962b9a38a007a9fa611fe9827ea5f9f99707ca5b9ef966798a1b2a076b94d631677ea55de294774a4ddaa90764a3dd728d000295a530527e1349d84b07a9f9a38a0966799a60b39707c9a98bc97e7e4a1b2a774a4cd631676aa41d728d0002962db49244ddccf5b23bb5fc82caf126d0cb38360020f5a3839334d8464ccd402ac9503aa5169f1a31ac62d11d9583b5cb19197bc952e000358a16900149d84b27a0f8a083527e0d22d1958a06162617b6922a65a9e869a2d25c9f06ae312619fc286ca8a2ae677ea54d631676aa41d8a8e0002841eb476461c59b17668a0013e34600c5ed4f16f6825c5a11796805cda1975688000bb34500a4ec2593d07c5041a93f069168cac5030b130bd83c5d20dcb3b421272b8eedb3244ddd7638b270d5c6234d168d2454dc73fb30cfe4b93e12d4f40a067e2959f143654515731ac62d11d95baa516ac95007166cefd4abb5520ec5470002ead100293f0685042413d05c4ec14c4c2f715cc844b2e9124b803c5d20dcb3b52176d184fb44132d0849cbe3f12c8f2cb03c32b8eedc32676dc93db524b6cc9138738edecd5379346ddcce86a0041b4e0b81260d24548a53d76f4f8cb53d02819ec8b0fd2103bc7f0cf1f43047b0b250d951455cc6b18b447656ee949bae51aeb1463aa516ac95006f53a1c59b3b151ced5480002e6d0c0293d07c5042413f0744ec14c5030b15cc844f301124b803c5d20dcb3b52176d2856b44132d0849cbe3f12d8f74b03c32b8eedc32676ec965b524b6cc9138738edfcdcb79346ddcce86a0041b4d9b4d168df4953491532e4f85b93d32d4f40a06762959d48b0fb20c39c800d91f42fc7b0b050d951455cc6b18b447656ee949bb251eeb1463aa516ac95006f53a1c59b3b5520ec5470002e2d080293b0965042413f0744f41745a32b15cc844f30112cba03c5d20dcb3b52176d2856b4613ed0849cbe3f12d8f74b23cb2b8eedc32676ec965b724f6cc9138738edfcdcb7b354ddcce86a0041b4d9b57188df495349152294f5cc33f96e4f4cb53d02819cc8b0f920c394800d71fc32c7b0ae50d951455cc6b18b447656ee949bb251eeb946baa516ac95006f53a1c59b3b151cefd4a8002ded040527d4c49ed30a794c09dd2fa754bc9cd9ba7f53fe1d4e07166c000bcb404017409eccc192e50ecb603341b0010380021acce8372cedd8913421260f5965b23b92b8ed89e0062959f4981151ec2d3c952eac9501ac62d1919786f53a1c59b03b5cb11d95baa51628d440001405d59f8020d66c0369cd6f84a5c4935b704a2e29346aa2f9a40a85609ea609fa9687ae4086e91820437a9d0e2cd9592a0358c59de294762a380017514acf80106b39e1b4ddb8a26edfc96dc626d6ec95b56186d2c572b04f5308ff4b73de2900189f67923c424820e81bd4e87166cac9501ac62cefd4abb251e28d440001405cd9ea00ba04f6660c9728765b019a0d80081c0010d66741b9676ec489a109307acb2d91dc95c76e3d859930225e4a97564a80d63168c8cbc37a9d0e2cd81dae588ecadd528b0005cc4fb3c254df0d9db93ce1b0014b41521acceb485d20dcb3b76244d084983d6596c8ee4ae3b6278018a56752003647b0b0ac9503b151c1bd4e87166c6b18b447656ea9458a351000050171676008359bf0da715c012f7064cade12eb7e4c5a78b76982cd5827a9767d25c1f290a1da4307a0dea7438b36564a80d631676ca45daa900005c452b3a0041ace786d34ce289bb7924d7189b5b5248d5861b45134ac13d4c23fd2c4f10a400627d9c48f1071f02f06f53a1c59b2b25406b18b3bf52aeb1460a35100005016f,
0x102305db49086d8001b680421eb7c85b6a21adac83b68000421b6015830d9c0010d6d60520c36700042db5148010d798936600105db4ab561cd5d8ab6400eb798836500041db414f010d798ab64001061b38692ecd163f363000c49b30622ecd163e362000c41b28702ecd1640b61000c55b21aa6f4d4c353600011f9b19a36f0d48353600011f1b11b2b08d64353606fad7c004816c200838b360dea7436b5d0001a9b012a564a82dcb5c000df5af80000eb7802b5b006d68000086bcc7452b4a4f8d1a5a3580001b5ae9e713cd31d8a8e968d60005b96b85028bae3826b8987357000015ad93e826b898735700000dad1104f8d19a4356001611ac8a9358c59a43560012d1ac32ea94d540030e6aeba5a1351358c5852b4a07ad401bb54000d21ab2b4076b9623b2b07ad41a1351001529aa96788ecada13510000ddaa127564a82db34f000de9a9925564a82da34e000de1a9093358c5a5734d000d09a8b2c13cd300003d6a0791d728d13cd30005b669e781d628c13cd30005b469c76dd528b13cd30004ae69a00c52b4a146a2050b4b000279a60042120648681521607c8381e83855a0c14f84c5840400000658c0296465a231918876321e64c9d9
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem refuted4 : ¬ FormulaSat F4 :=
  checkW_sound F4 kk 11 pw (by decide +kernel)

theorem tab4 : ∀ r < 16, tableIndex (fun i : Fin 4 => r.testBit i) = r := by decide +kernel

theorem lower4 : ∀ s : ℕ, HasCircuitSize 4 f4 s → 5 ≤ s := by
  intro s hs
  by_contra hlt
  obtain ⟨D, hD, hsz, hrv⟩ := hs
  have hv := valid_ofCirc 4 4 gg4 (· ∈ rows4) D hD (by have h0 : D.gates.length ≤ s := hsz; omega) (fun r hm => by
    have h16 : r < 16 := by clear hD hsz hrv hlt; revert r; decide
    show D.eval (List.ofFn fun i : Fin 4 => r.testBit i) = _
    rw [hrv _]
    unfold f4 gg4
    rw [tab4 r h16])
  obtain ⟨M, hM, hnf, hlx⟩ := exists_nf2 ⟨_, hv⟩
  exact refuted4 ⟨val 4 4 M, enc2_sat (by decide) hM hnf hlx⟩

lemma vec4 (x : Fin 4 → Bool) : x = ![x 0, x 1, x 2, x 3] := by
  funext i; fin_cases i <;> rfl
lemma eqFour {f g : (Fin 4 → Bool) → Bool}
    (h : ∀ a b c d : Bool, f ![a, b, c, d] = g ![a, b, c, d]) : f = g := by
  funext x; rw [vec4 x]; exact h (x 0) (x 1) (x 2) (x 3)

theorem lower : ∀ t : ℕ, HasCircuitSize 7 f7 t → 8 ≤ t := by
  intro t ht
  obtain ⟨s1, hs1, h1⟩ := q70 6 f7 (4 : Fin 7) true t
    ⟨asg 96, by decide⟩ ⟨asg 3, asg 0, by decide⟩ ht
  obtain ⟨s2, hs2, h2⟩ := q70 6 f7_1 (5 : Fin 7) true s1
    ⟨asg 64, by decide⟩ ⟨asg 3, asg 0, by decide⟩ h1
  obtain ⟨s3, hs3, h3⟩ := q70 6 f7_2 (6 : Fin 7) false s2
    ⟨asg 0, by decide⟩ ⟨asg 3, asg 0, by decide⟩ h2
  have h4s := yn rmap f7_3 s3 h3
  have eq4 : (fun y : Fin 4 → Bool => f7_3 (y ∘ rmap)) = f4 := eqFour (by decide)
  rw [eq4] at h4s
  have h4 := lower4 s3 h4s
  omega

end PEqualNP.Outside.V_meta_93856__k8

theorem PEqualNP.Outside.V_meta_93856__k8 :
    PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (392264618091186870967490460455767 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
    ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (392264618091186870967490460455767 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_93856__k8.upper, PEqualNP.Outside.V_meta_93856__k8.lower⟩
