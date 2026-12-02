import YesMetaZFC.Logic.Arithmetic.Effective.PA
import YesMetaZFC.Logic.Arithmetic.Effective.NumericProof
import YesMetaZFC.Logic.Arithmetic.Recursive.Oracle
import YesMetaZFC.Model.Arithmetic.Standard
import YesMetaZFC.Model.Henkin.StrongCompleteness
import YesMetaZFC.Model.Henkin.SyntaxNatCoding

/-! # 用有界反证树选择完全算术理论 -/
namespace YesMetaZFC.Model.Arithmetic.PA.Scott
open Logic FirstOrder Logic.Arithmetic Logic.Arithmetic.Effective
open Logic.Arithmetic.NatPairing (pair_l)
open Logic.Arithmetic.PrimitiveRecursive (fst_l snd_l fst_pair_l snd_pair_l pack_l pack_congr_m entry_l entry_pack_l all_l all_iff_l)
set_option autoImplicit false
variable {F : Type} {d : F → List sort_m} (C : Symbols F)
local notation "σ" => sig_m d

abbrev Stream (d : F → List sort_m) := Nat → Option (Sentence (sig_m d))
def stream_d (f : Stream d) : Theory σ := fun p => ∃ i, f i = some p

/-- oracle 的第 i 位决定是否把第 i 枚闭句加入公理流。 -/
def oracle_l (X : Nat → Bool) : Stream d := fun i =>
  if X i then some (sentence_l C i) else none

private def fin_d {k : Nat} (a : Fin k → Option (Sentence σ)) : Theory σ :=
  fun p => ∃ i, a i = some p

private def fin_ax {k : Nat} (a : Fin k → Option (Sentence σ)) : Axioms (fin_d a) := fun i =>
  if h : i < k then
    (a ⟨i,h⟩).attach.map (fun p => ⟨p.val,⟨⟨i,h⟩,p.property⟩⟩)
  else none

private theorem fin_covers {k : Nat} (a : Fin k → Option (Sentence σ)) : (fin_ax a).Covers := by
  rintro p ⟨⟨i,h⟩,e⟩
  have out := Option.attach_eq_some (a ⟨i,h⟩) ⟨p,e⟩
  exact ⟨i,⟨⟨i,h⟩,e⟩,by simp [fin_ax,h,out]⟩

private def ax_union {T U : Theory σ} (ax : Axioms T) (ay : Axioms U) : Axioms (T.union U) := fun n =>
  if n = 0 then none else
  match tag_l n with
  | 0 => (ax (data_l n)).map (fun p => ⟨p.val,.inl p.property⟩)
  | 1 => (ay (data_l n)).map (fun p => ⟨p.val,.inr p.property⟩)
  | _+2 => none

private theorem union_covers {T U : Theory σ} {ax : Axioms T} {ay : Axioms U}
    (hx : ax.Covers) (hy : ay.Covers) : (ax_union ax ay).Covers := by
  rintro p (hp|hp)
  · obtain ⟨i,_,e⟩ := hx hp
    exact ⟨node_l 0 i,.inl hp,by simp [ax_union,e]⟩
  · obtain ⟨i,_,e⟩ := hy hp
    exact ⟨node_l 1 i,.inr hp,by simp [ax_union,e]⟩

private def sign_l (i : Nat) (b : Bool) : Sentence σ :=
  if b then sentence_l C i else .neg (sentence_l C i)

private def signs (l : List Bool) : Fin l.length → Option (Sentence σ) :=
  fun i => some (sign_l C i l[i.val])

private def stage_d {k : Nat} (a : Fin k → Option (Sentence σ)) (l : List Bool) : Theory σ :=
  (fin_d a).union (fin_d (signs C l))

private def checked_l {k : Nat} (a : Fin k → Option (Sentence σ)) (l : List Bool) (i : Nat) : Bool :=
  refute C (stage_d C a l) (ax_union (fin_ax a) (fin_ax (signs C l))) i

/-- 初段长度控制可读的公理与决策数，节点长度另行控制反证编号。 -/
def tree_test_m (f : Stream d) (l : List Bool) : Bool :=
  (List.range (l.length+1)).all fun k => (List.range l.length).all fun i =>
    !(checked_l C (fun j : Fin k => f j) (l.take k) i)

private theorem tree_test_iff (f : Stream d) (l : List Bool) :
    tree_test_m C f l = true ↔ ∀ k ≤ l.length, ∀ i < l.length,
      checked_l C (fun j : Fin k => f j) (l.take k) i = false := by
  simp [tree_test_m,List.all_eq_true,Nat.lt_succ_iff]

theorem tree_prefix_m (f : Stream d) {l : List Bool}
    (h : tree_test_m C f l = true) (k : Nat) : tree_test_m C f (l.take k) = true := by
  apply (tree_test_iff C f _).mpr
  intro j hj i hi
  have hl : (l.take k).length ≤ l.length := by rw [List.length_take]; exact Nat.min_le_right _ _
  have jk : j ≤ k := Nat.le_trans hj (by rw [List.length_take]; exact Nat.min_le_left _ _)
  simpa only [List.take_take,Nat.min_eq_left jk,Nat.min_eq_right jk] using
    (tree_test_iff C f _).mp h j (Nat.le_trans hj hl) i (Nat.lt_of_lt_of_le hi hl)

/-- 长度为 n 的节点只读取公理流的前 n 项，包括以某一实数为 oracle 的实例。 -/
theorem tree_agree_m {f g : Stream d} (l : List Bool) (e : ∀ i < l.length, f i = g i) :
    tree_test_m C f l = tree_test_m C g l := by
  have eq : (tree_test_m C f l = true) ↔ (tree_test_m C g l = true) := by
    rw [tree_test_iff,tree_test_iff]
    exact forall_congr' fun k => forall_congr' fun hk =>
      by rw [show (fun j : Fin k => f j) = (fun j : Fin k => g j) from
        funext fun j => e j (Nat.lt_of_lt_of_le j.isLt hk)]
  cases v : tree_test_m C f l <;> cases w : tree_test_m C g l <;> simp_all

theorem oracle_bound_m {X Y : Nat → Bool} (l : List Bool) (h : ∀ i < l.length, X i = Y i) :
    tree_test_m C (oracle_l (d := d) C X) l = tree_test_m C (oracle_l (d := d) C Y) l :=
  tree_agree_m C l (fun i hi => by simp only [oracle_l,h i hi])

def path_l (r : Nat → Bool) (n : Nat) : List Bool := List.ofFn (fun i : Fin n => r i)

@[simp] theorem path_length (r : Nat → Bool) (n : Nat) : (path_l r n).length = n := by simp [path_l]

@[simp] theorem path_bit (r : Nat → Bool) {n i : Nat} (hi : i < (path_l r n).length) :
    (path_l r n)[i] = r i := by simp [path_l]

theorem path_take (r : Nat → Bool) {k n : Nat} (h : k ≤ n) : (path_l r n).take k = path_l r k := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left h]
  · intro i _ _; simp [List.getElem_take]

/-- 首字段记录长度，后字段记录从左到右的位序列。 -/
def bits_code_l (l : List Bool) : Nat :=
  pair_l l.length (pack_l (fun i => if l[i]?.getD false then 1 else 0) l.length)

def bits_read_l (n : Nat) : List Bool :=
  path_l (fun i => decide (entry_l (snd_l n) i = 1)) (fst_l n)

@[simp] theorem bits_roundtrip_m (l : List Bool) : bits_read_l (bits_code_l l) = l := by
  simp only [bits_read_l,bits_code_l,fst_pair_l,snd_pair_l]
  apply List.ext_getElem
  · exact path_length _ _
  · intro i h₁ h₂
    rw [path_bit _ h₁,entry_pack_l _ h₂]
    cases e : l[i] <;> simp [List.getElem?_eq_getElem h₂,e]

/-- 自然数上的树谓词。重编码检验保证节点码唯一。 -/
def tree_nat_m (f : Stream d) (n : Nat) : Bool :=
  decide (bits_code_l (bits_read_l n) = n) && tree_test_m C f (bits_read_l n)

@[simp] theorem tree_nat_code_m (f : Stream d) (l : List Bool) :
    tree_nat_m C f (bits_code_l l) = tree_test_m C f l := by
  simp [tree_nat_m]

theorem tree_nat_oracle_m {X Y : Nat → Bool} (n : Nat) (h : ∀ i < fst_l n, X i = Y i) :
    tree_nat_m C (oracle_l (d := d) C X) n = tree_nat_m C (oracle_l (d := d) C Y) n := by
  unfold tree_nat_m
  rw [oracle_bound_m C (bits_read_l n) (fun i hi => h i (by simpa [bits_read_l] using hi))]

private theorem tree_of_model (f : Stream d)
    (M : Structure.{0,0,0,0} σ) (hM : Theory.Models M (stream_d f)) :
    ∃ r : Nat → Bool, ∀ n, tree_test_m C f (path_l r n) = true := by
  classical
  let r (i : Nat) : Bool := if (sentence_l C i).TrueIn M then true else false
  refine ⟨r,fun n => (tree_test_iff C f _).mpr ?_⟩
  intro k hk i _
  rw [path_length] at hk
  rw [path_take r hk]
  let a : Fin k → Option (Sentence σ) := fun j => f j
  have model : Theory.Models M (stage_d C a (path_l r k)) := by
    rintro p (⟨j,ej⟩ | ⟨j,ej⟩)
    · exact hM p ⟨j,ej⟩
    · have e : sign_l C j (r j) = p := by simpa [signs] using ej
      rw [← e]
      by_cases b : (sentence_l C j).TrueIn M
      · rw [show r j = true from if_pos b]
        exact b
      · rw [show r j = false from if_neg b]
        exact b
  cases e : checked_l C a (path_l r k) i
  · rfl
  · exact False.elim ((refute_sound C _ e).sound model Env.empty (fun _ h => (List.not_mem_nil h).elim))

include C in
theorem model_m {T : Theory σ} (hT : Derives.Consistent T (free := []) []) :
    ∃ M : Structure.{0,0,0,0} σ, Theory.Models M T := by
  let coding : Automation.SyntaxNatCoding.SymbolCoding σ := {
    sort := ⟨fun _ => 0,by intro a b _; cases a; cases b; rfl⟩
    function := ⟨C.code,fun a b h => Option.some.inj (by simpa only [C.roundtrip] using congrArg C.read h)⟩
    relation := ⟨(fun a => nomatch a),(fun a => nomatch a)⟩ }
  exact (Completeness.consistent_iff_exists_model (Automation.SyntaxNatCoding.schedule coding)).mp hT

/-- 一致性保证二叉树的每一层有节点。只在这个存在性证明中选取模型。 -/
theorem tree_infinite_m (f : Stream d) (hT : Derives.Consistent (stream_d f) (free := []) []) :
    ∀ n, ∃ l : List Bool, l.length = n ∧ tree_test_m C f l = true := by
  obtain ⟨M,hM⟩ := model_m C hT
  obtain ⟨r,hr⟩ := tree_of_model C f M hM
  exact fun n => ⟨path_l r n,path_length r n,hr n⟩

def limit_d (f : Stream d) (r : Nat → Bool) : Theory σ :=
  (stream_d f).union (fun p => ∃ i, sign_l C i (r i) = p)

private theorem limit_support (f : Stream d) (r : Nat → Bool) (l : List (Sentence σ))
    (hl : ∀ p ∈ l, limit_d C f r p) :
    ∃ k, ∀ p ∈ l, stage_d C (fun j : Fin k => f j) (path_l r k) p := by
  have grow {a b : Nat} (e : a ≤ b) {p : Sentence σ} :
      stage_d C (fun j : Fin a => f j) (path_l r a) p →
      stage_d C (fun j : Fin b => f j) (path_l r b) p := by
    rintro (⟨j,hj⟩|⟨j,hj⟩)
    · exact .inl ⟨⟨j,Nat.lt_of_lt_of_le j.isLt e⟩,hj⟩
    · have lt : j.val < (path_l r b).length := by
        simpa using Nat.lt_of_lt_of_le (by simpa using j.isLt) e
      exact .inr ⟨⟨j,lt⟩,by simpa [signs] using hj⟩
  induction l with
  | nil => exact ⟨0,fun _ h => (List.not_mem_nil h).elim⟩
  | cons a l ih =>
    obtain ⟨k,hk⟩ := ih (fun p hp => hl p (List.mem_cons_of_mem _ hp))
    have a_stage : ∃ n, stage_d C (fun j : Fin n => f j) (path_l r n) a := by
      rcases hl a List.mem_cons_self with ⟨j,eq⟩ | ⟨j,eq⟩
      · exact ⟨j+1,.inl ⟨⟨j,Nat.lt_succ_self j⟩,eq⟩⟩
      · exact ⟨j+1,.inr ⟨⟨j,by simp⟩,by simpa [signs] using eq⟩⟩
    obtain ⟨n,hn⟩ := a_stage
    refine ⟨max n k,fun p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · exact grow (Nat.le_max_left n k) hn
    · exact grow (Nat.le_max_right n k) (hk p hp)

/-- 分支不能产生反证。有限支持固定在一层，反证编号由更长的节点检查。 -/
theorem limit_consistent_m (f : Stream d) {r : Nat → Bool}
    (hr : ∀ n, tree_test_m C f (path_l r n) = true) :
    Derives.Consistent (limit_d C f r) (free := []) [] := by
  intro hc
  obtain ⟨w⟩ := Derives.finiteTheorySupport hc
  obtain ⟨k,hk⟩ := limit_support C f r w.sentences w.subset
  obtain ⟨i,hi⟩ := refute_complete C (union_covers (fin_covers (fun j : Fin k => f j))
    (fin_covers (signs C (path_l r k)))) (w.derivation.theory_weaken (fun hp => hk _ hp))
  let n := max k (i+1)
  have kn : k ≤ n := Nat.le_max_left _ _
  have in' : i < n := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)
  have chk := (tree_test_iff C f _).mp (hr n) k (by simpa using kn) i (by simpa using in')
  rw [path_take r kn] at chk
  exact Bool.noConfusion (hi.symm.trans chk)

/-- 分支直接给出理论的闭句判定码，同时保证完全性和演绎闭包。 -/
theorem complete_m (f : Stream d) {r : Nat → Bool}
    (hr : ∀ n, tree_test_m C f (path_l r n) = true) :
    ∃ U : Theory σ, U.Extends (stream_d f) ∧ Derives.Consistent U (free := []) [] ∧
      (∀ p, Derives U [] p ↔ U p) ∧ (∀ p, U p ∨ U (.neg p)) ∧
      (∀ i, U (sentence_l C i) ↔ r i = true) := by
  let U := limit_d C f r
  have hU : Derives.Consistent U (free := []) [] := limit_consistent_m C f hr
  have yes {i : Nat} (h : r i = true) : U (sentence_l C i) := .inr ⟨i,by simp [sign_l,h]⟩
  have no {i : Nat} (h : r i = false) : U (.neg (sentence_l C i)) := .inr ⟨i,by simp [sign_l,h]⟩
  have dec (p : Sentence σ) : U p ∨ U (.neg p) := by
    cases e : r (fm_code C p)
    · exact .inr (by simpa using no e)
    · exact .inl (by simpa using yes e)
  refine ⟨U,(fun h => .inl h),hU,?_,dec,?_⟩
  · intro p
    exact ⟨fun hp => (dec p).resolve_right (fun hn => hU (Derives.neg_elim hp (Derives.theory_axiom hn))),
      Derives.theory_axiom⟩
  · intro i
    refine ⟨fun hp => ?_,yes⟩
    cases e : r i
    · exact (hU (Derives.neg_elim (Derives.theory_axiom hp) (Derives.theory_axiom (no e)))).elim
    · rfl

def pa_stream_l (n : Nat) : Option (Sentence signature_m) := (pa_ax_m n).map Subtype.val

theorem pa_stream_m (p : Sentence signature_m) :
    stream_d (d := signature_m.funcDomain) pa_stream_l p ↔ PA.theory_m p := by
  constructor
  · rintro ⟨i,e⟩
    cases h : pa_ax_m i with
    | none => simp [pa_stream_l,h] at e
    | some x =>
      have ep : x.val = p := by simpa [pa_stream_l,h] using e
      exact ep ▸ x.property
  · intro h
    obtain ⟨i,_,e⟩ := pa_covers_m h
    exact ⟨i,by simp [pa_stream_l,e]⟩

theorem pa_tree_infinite_m : ∀ n, ∃ l : List Bool,
    l.length = n ∧ tree_test_m (d := signature_m.funcDomain) arith_m pa_stream_l l = true :=
  tree_infinite_m arith_m pa_stream_l (fun h => pa_consistent_m (h.theory_weaken (fun hp => (pa_stream_m _).mp hp)))

section Numeric
open Logic.Arithmetic.Recursive Prog
variable {C}
variable (hC : SymbolRec C d)

private def sentence_p (i : Prog) : Prog :=
  let v := parse_p hC (lit 2) (lit 0) (lit 0) (lit 0) i
  .branch v (v.sub (lit 1)) (node (lit 0) (lit 0))

@[simp] private theorem sentence_val (r : Nat → Nat) (e : Nat) (i : Prog) :
    (sentence_p hC i).value r e = fm_code C (sentence_l (d := d) C (i.value r e)) := by
  let n := i.value r e
  have q : decode_l hC (n+1) (state_l 2 0 0 0 n) = opt_l (fm_code C) (fm_at (d := d) C [] [] n) :=
    (decode_eq_m hC (n+1)).2.2 [] [] n
  simp [sentence_p,Prog.value,← show n = i.value r e from rfl,q,sentence_l]
  cases fm_at (d := d) C [] [] n <;> simp [opt_l,fm_code]

theorem sentence_rec_m (h : SymbolRec C d) : Rec_d (fun i => fm_code C (sentence_l (d := d) C i)) := by
  have e (i : Nat) : (sentence_p h (var 0)).compute 1 i = fm_code C (sentence_l (d := d) C i) := by
    rw [Prog.compute_step]
    simp
  simpa only [e,id] using (sentence_p h (var 0)).compute_rec (.const_m 1) .id_m

variable {g : Nat → Nat} (hg : Rec_d g)

-- 公理数据依次为前缀长度、oracle 应答和分支位。标签 0 读原公理，标签 1 读闭句的正负决策。
private def ax_p : Prog :=
  let x := var 0
  let a := x.left
  let k := a.left
  let n := x.right
  let i := n.data
  let p := sentence_p hC i
  let read := ((a.right.left.field i).pair i).app g hg
  let sign := .branch ((a.right.right.field i).eq (lit 1)) p.someP (node (lit 3) p).someP
  n.guardP ((i.lt k).guardP (switch n.tag [read,sign]))

private def ax_num (z : Nat) : Nat := (ax_p hC hg).compute 1 z
private theorem ax_rec : Rec_d (ax_num hC hg) := (ax_p hC hg).compute_rec (.const_m 1) .id_m

private def safe_l (z : Nat) : Nat :=
  let x := fst_l z
  let n := fst_l (fst_l x)
  let a := snd_l (fst_l x)
  let k := snd_l x
  let i := snd_l z
  if proof_l hC (ax_rec hC hg) (pair_l k (pair_l a (snd_l n))) 0 (i+1) i = node_l 0 0+1 then 0 else 1

private theorem safe_rec : Rec_d (safe_l hC hg) := by
  unfold safe_l
  have l : Rec_d fst_l := .prim_m .left
  have r : Rec_d snd_l := .prim_m .right
  exact Rec_d.if_eq_m
    (proof_rec hC (ax_rec hC hg) (l.snd_m.pair_m (l.fst_m.snd_m.pair_m l.fst_m.fst_m.snd_m))
      (.const_m 0) (r.add_m (.const_m 1)) r)
    (.const_m _) (.const_m 0) (.const_m 1)

private def norm_l (n : Nat) : Nat := pair_l (fst_l n)
  (pack_l (fun i => if entry_l (snd_l n) i=1 then 1 else 0) (fst_l n))

private theorem norm_rec : Rec_d norm_l := by
  unfold norm_l
  have l : Rec_d fst_l := .prim_m .left
  have r : Rec_d snd_l := .prim_m .right
  have p : Rec_d (fun z => if entry_l (fst_l z) (snd_l z) = 1 then 1 else 0) :=
    Rec_d.eq_m (l.entry_m r) (.const_m 1)
  simpa only [fst_pair_l,snd_pair_l] using l.pair_m (p.pack_m r l)

/-- 输入打包节点和应答表。先核对节点码，再对每个前缀检查有界反证。 -/
private def tree_num (z : Nat) : Nat :=
  let n := fst_l z
  let j := fst_l n
  if norm_l n = n then
    if all_l (fun x => all_l (safe_l hC hg) x (fst_l (fst_l (fst_l x)))) z (j+1) = 1 then 1 else 0
  else 0

private theorem tree_num_rec : Rec_d (tree_num hC hg) := by
  unfold tree_num
  have l : Rec_d fst_l := .prim_m .left
  have a := (safe_rec hC hg).all_m Rec_d.id_m l.fst_m.fst_m
  have b := a.all_m Rec_d.id_m (l.fst_m.add_m (.const_m 1))
  exact Rec_d.if_eq_m (norm_rec.comp_m l) l (b.eq_m (.const_m 1)) (.const_m 0)

private theorem norm_eq (n : Nat) : norm_l n = bits_code_l (bits_read_l n) := by
  unfold norm_l bits_code_l
  simp only [bits_read_l,path_length]
  apply congrArg (pair_l (fst_l n))
  apply pack_congr_m
  intro i hi
  have hin : i < (bits_read_l n).length := by simpa [bits_read_l] using hi
  change (if entry_l (snd_l n) i = 1 then 1 else 0) =
    (if (bits_read_l n)[i]?.getD false then 1 else 0)
  simp only [List.getElem?_eq_getElem hin,Option.getD_some]
  simp [bits_read_l]

private theorem opt_map_m {α β : Type} (f : β → Nat) (g : α → β) (p : Option α) :
    opt_l f (p.map g) = opt_l (f ∘ g) p := by cases p <;> rfl

private theorem opt_attach_m {α : Type} (f : α → Nat) (p : Option α) :
    opt_l (fun a : {x // p = some x} => f a.val) p.attach = opt_l f p := by cases p <;> rfl

-- 取数值码时擦除有限公理的成员证明。
private theorem fin_ax_code {k : Nat} (a : Fin k → Option (Sentence σ)) (i : Nat) :
    opt_l (fun p : {p : Sentence σ // fin_d a p} => fm_code C p.val) (fin_ax a i) =
      if h : i < k then opt_l (fm_code C) (a ⟨i,h⟩) else 0 := by
  by_cases h : i < k
  · simp only [fin_ax,dif_pos h,opt_map_m,Function.comp_def,opt_attach_m]
  · simp [fin_ax,h,opt_l]

private theorem ax_union_code {T U : Theory σ} (a : Axioms T) (b : Axioms U) (n : Nat) :
    opt_l (fun p : {p : Sentence σ // T.union U p} => fm_code C p.val) (ax_union a b n) =
      if n = 0 then 0 else match tag_l n with
      | 0 => opt_l (fun p : {p : Sentence σ // T p} => fm_code C p.val) (a (data_l n))
      | 1 => opt_l (fun p : {p : Sentence σ // U p} => fm_code C p.val) (b (data_l n))
      | _+2 => 0 := by
  by_cases e : n = 0
  · simp [ax_union,e,opt_l]
  · match h : tag_l n with
    | 0 | 1 => simp only [ax_union,if_neg e,h,opt_map_m,Function.comp_def]
    | _+2 => simp [ax_union,e,h,opt_l]

private theorem ax_num_eq (X : Nat → Bool) (f : Stream d)
    (hf : ∀ i, g (pair_l (Oracle.bit_l X i) i) = opt_l (fm_code C) (f i)) (n a k : Nat) (hk : k ≤ fst_l n)
    (ha : ∀ j < fst_l n, entry_l a j = Oracle.bit_l X j) (z : Nat) :
    ax_num hC hg (pair_l (pair_l k (pair_l a (snd_l n))) z) =
      opt_l (fun p => fm_code C p.val)
      (ax_union (fin_ax (fun j : Fin k => f j)) (fin_ax (signs C ((bits_read_l n).take k))) z) := by
  have len : ((bits_read_l n).take k).length = k := by simp [bits_read_l,Nat.min_eq_left hk]
  have bit (i : Nat) (hi : i < ((bits_read_l n).take k).length) :
      ((bits_read_l n).take k)[i] = decide (entry_l (snd_l n) i=1) := by
    simp [List.getElem_take,bits_read_l]
  rw [ax_union_code]
  unfold ax_num
  rw [Prog.compute_step]
  by_cases ez : z=0
  · simp [ax_p,ez]
  · match et : tag_l z with
    | 0 =>
      simp only [if_neg ez,fin_ax_code]
      by_cases h : data_l z < k
      · rw [dif_pos h]
        simp [ax_p,ez,et,h,ha _ (Nat.lt_of_lt_of_le h hk),hf]
      · simp [ax_p,ez,h]
    | 1 =>
      simp only [if_neg ez,fin_ax_code]
      by_cases h : data_l z < k
      · have hj : data_l z < ((bits_read_l n).take k).length := len.symm ▸ h
        rw [dif_pos hj]
        by_cases e : entry_l (snd_l n) (data_l z)=1 <;>
          simp [ax_p,Prog.value,ez,et,h,signs,sign_l,bit _ hj,e,opt_l,fm_code]
      · have hj : ¬ data_l z < ((bits_read_l n).take k).length := len.symm ▸ h
        rw [dif_neg hj]
        simp [ax_p,ez,h]
    | j+2 =>
      by_cases h : data_l z < k <;> simp [ax_p,ez,et,h]

private theorem safe_eq (X : Nat → Bool) (f : Stream d)
    (hf : ∀ i, g (pair_l (Oracle.bit_l X i) i) = opt_l (fm_code C) (f i)) (n a k i : Nat) (hk : k ≤ fst_l n)
    (ha : ∀ j < fst_l n, entry_l a j = Oracle.bit_l X j) :
    safe_l hC hg (pair_l (pair_l (pair_l n a) k) i) = 1 ↔
      checked_l C (fun j : Fin k => f j) ((bits_read_l n).take k) i = false := by
  let b : Fin k → Option (Sentence σ) := fun j => f j
  let l := (bits_read_l n).take k
  let ax := ax_union (fin_ax b) (fin_ax (signs C l))
  have e := proof_eq_m hC ax (ax_rec hC hg) (pair_l k (pair_l a (snd_l n)))
    (ax_num_eq hC hg X f hf n a k hk ha) (i+1) [] i
  simp only [safe_l,fst_pair_l,snd_pair_l,List.length_nil] at e ⊢
  change (if proof_l hC (ax_rec hC hg) (pair_l k (pair_l a (snd_l n))) 0 (i+1) i = node_l 0 0+1 then 0 else 1) = 1 ↔
    refute C (stage_d C b l) ax i = false
  rw [e]
  let code (p : Checked (stage_d C b l) []) := fm_code C p.1
  have test (q : Option (Checked (stage_d C b l) [])) :
      (if opt_l code q = node_l 0 0+1 then 0 else 1 : Nat) = 1 ↔
        (q.map (fun p => decide (code p = node_l 0 0))).getD false = false := by
    cases q with
    | none => simp [opt_l]
    | some p => by_cases z : code p = node_l 0 0 <;> simp [opt_l,z]
  exact test (proof_read C ax [] (i+1) i)

/-- 有限应答表上的普通递归程序与原二叉树判定器逐个节点相同。 -/
private theorem tree_num_eq (X : Nat → Bool) (f : Stream d)
    (hf : ∀ i, g (pair_l (Oracle.bit_l X i) i) = opt_l (fm_code C) (f i)) (n a : Nat)
    (ha : ∀ j < fst_l n, entry_l a j = Oracle.bit_l X j) :
    tree_num hC hg (pair_l n a) = Oracle.bit_l (tree_nat_m C f) n := by
  have core : all_l (fun x => all_l (safe_l hC hg) x (fst_l (fst_l (fst_l x)))) (pair_l n a) (fst_l n+1) = 1 ↔
      tree_test_m C f (bits_read_l n) = true := by
    simp only [all_iff_l,fst_pair_l,Nat.lt_succ_iff,tree_test_iff,bits_read_l,path_length]
    exact forall_congr' fun k => forall_congr' fun hk => forall_congr' fun i => forall_congr' fun _ =>
      safe_eq hC hg X f hf n a k i hk ha
  by_cases e : norm_l n = n <;> simp [tree_num,tree_nat_m,Oracle.bit_l,← norm_eq,e,core]

/-- 流在地址 `i` 用递归译码器处理 oracle 的第 `i` 位。树只读取节点长度以内的地址。 -/
theorem tree_stream_rec_m (h : SymbolRec C d) (X : Nat → Bool) (f : Stream d) {j : Nat → Nat} (hj : Rec_d j)
    (hf : ∀ i, j (pair_l (Oracle.bit_l X i) i) = opt_l (fm_code C) (f i)) :
    Oracle.Rec_d X (Oracle.bit_l (tree_nat_m C f)) :=
  Oracle.bounded_m X (tree_num_rec h hj) .left (tree_num_eq h hj X f hf)

theorem tree_oracle_rec_m (h : SymbolRec C d) (X : Nat → Bool) :
    Oracle.Rec_d X (Oracle.bit_l (tree_nat_m C (oracle_l (d := d) C X))) := by
  have p : Rec_d fst_l := .prim_m .left
  have q : Rec_d snd_l := .prim_m .right
  refine tree_stream_rec_m h X _ (p.if_eq_m (.const_m 1) (((sentence_rec_m h).comp_m q).add_m (.const_m 1))
    (.const_m 0)) (fun i => ?_)
  cases e : X i <;> simp [Oracle.bit_l,oracle_l,e,opt_l]

end Numeric

/-- Scott 集的图灵理想与二叉树路径条件。树节点统一使用上面的自然数码。 -/
structure Scott_d (S : (Nat → Bool) → Prop) : Prop where
  inhabited_m : ∃ X, S X
  join_m : ∀ X Y, S X → S Y → S (fun i => if i % 2 = 0 then X (i/2) else Y (i/2))
  down_m : ∀ X Y, S X → Logic.Arithmetic.Recursive.Oracle.Rec_d X
    (Logic.Arithmetic.Recursive.Oracle.bit_l Y) → S Y
  path_m : ∀ T, S T → (∀ l, T (bits_code_l l) = true → ∀ k, T (bits_code_l (l.take k)) = true) →
    (∀ n, ∃ l : List Bool, l.length = n ∧ T (bits_code_l l) = true) →
    ∃ r, S r ∧ ∀ n, T (bits_code_l (path_l r n)) = true

private theorem scott_tree_m {S : (Nat → Bool) → Prop} (hS : Scott_d S) (f : Stream d)
    (ht : S (tree_nat_m C f)) (hc : Derives.Consistent (stream_d f) (free := []) []) :
    ∃ (r : Nat → Bool) (U : Theory σ), S r ∧ U.Extends (stream_d f) ∧
      Derives.Consistent U (free := []) [] ∧ (∀ p, Derives U [] p ↔ U p) ∧
      (∀ p, U p ∨ U (.neg p)) ∧ (∀ i, U (sentence_l C i) ↔ r i = true) := by
  let T := tree_nat_m C f
  have pref (l : List Bool) (e : T (bits_code_l l) = true) (k : Nat) : T (bits_code_l (l.take k)) = true := by
    simpa [T] using tree_prefix_m C f (by simpa [T] using e) k
  have inf (n : Nat) : ∃ l : List Bool, l.length = n ∧ T (bits_code_l l) = true := by
    obtain ⟨l,e,hl⟩ := tree_infinite_m C f hc n
    exact ⟨l,e,by simpa [T] using hl⟩
  obtain ⟨r,hr,hp⟩ := hS.path_m T ht pref inf
  obtain ⟨U,hU⟩ := complete_m C f (r := r) (fun n => by simpa [T] using hp n)
  exact ⟨r,U,hr,hU⟩

/-- 对可由 oracle 逐项读出的公理流，有效完备化给出集内的完全一致扩张。 -/
theorem scott_stream_m (hC : SymbolRec C d) {S : (Nat → Bool) → Prop} (hS : Scott_d S)
    {X : Nat → Bool} (hx : S X) (f : Stream d) {g : Nat → Nat} (hg : Logic.Arithmetic.Recursive.Rec_d g)
    (hf : ∀ i, g (pair_l (Logic.Arithmetic.Recursive.Oracle.bit_l X i) i) = opt_l (fm_code C) (f i))
    (hc : Derives.Consistent (stream_d f) (free := []) []) :
    ∃ (r : Nat → Bool) (U : Theory σ), S r ∧ U.Extends (stream_d f) ∧
      Derives.Consistent U (free := []) [] ∧ (∀ p, Derives U [] p ↔ U p) ∧
      (∀ p, U p ∨ U (.neg p)) ∧ (∀ i, U (sentence_l C i) ↔ r i = true) :=
  scott_tree_m C hS f (hS.down_m X _ hx (tree_stream_rec_m hC X f hg hf)) hc

/-- 若 Scott 集中的 `X` 编码一致公理集，则该集中有一个完全一致扩张的逐闭句判定码。 -/
theorem scott_complete_m (hC : SymbolRec C d) {S : (Nat → Bool) → Prop} (hS : Scott_d S)
    {X : Nat → Bool} (hx : S X) (hc : Derives.Consistent (stream_d (oracle_l (d := d) C X)) (free := []) []) :
    ∃ (r : Nat → Bool) (U : Theory σ), S r ∧ U.Extends (stream_d (oracle_l C X)) ∧
      Derives.Consistent U (free := []) [] ∧ (∀ p, Derives U [] p ↔ U p) ∧
      (∀ p, U p ∨ U (.neg p)) ∧ (∀ i, U (sentence_l C i) ↔ r i = true) :=
  scott_tree_m C hS _ (hS.down_m X _ hx (tree_oracle_rec_m hC X)) hc

end YesMetaZFC.Model.Arithmetic.PA.Scott
