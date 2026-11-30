import YesMetaZFC.SetTheory.Descriptive.Coding.RootedEdge
import YesMetaZFC.SetTheory.Descriptive.Coding.RootedIndex

/-! # 同一编号上的实际单实任务码 -/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

/-- 每个输出是六槽传递壳的规范二值关系码，零号槽读取原任务。 -/
structure Rc_task_code_d (I : kpair_convention_l.Interpretation M)
    (ω o c d e E D b y j : M.Domain) : Prop where
  data : ∃ (s : Fin 6 → M.Domain) (S F T R : M.Domain),
    s 0 = j ∧ Rc_shell_d (M := M) o c d e b s ∧ Wt_seq_d I s S ∧ Rc_labels_d E S F ∧
      Wc_iso_d D R T F ∧ M.IsSetRelationOn I R D ∧ Rc_bits_d I ω D R y
  read : Rc_read_d I ω y j

variable (z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP z)

/-- 零号参数的单条 Kuratowski 边就是指定值的一元参数列。 -/
theorem rc_singleton_seq_l {o b v p : M.Domain} (empty : Num_d 0 o)
    (vob : KPair_d M v o b) (ps : M.IsSingletonOf p v) : Wt_seq_d I (fun _ : Fin 1 => b) p := by
  refine ⟨fun x hx => ⟨o,b,((ps x).mp hx).symm ▸ vob⟩,fun i a => ⟨?_,?_⟩⟩
  · rintro ⟨x,pair,xp⟩
    have eq := kpair_injective_l M (((ps x).mp xp).symm ▸ vob) pair
    exact ⟨0,eq.1 ▸ empty,eq.2⟩
  · rintro ⟨i₀,hi,rfl⟩
    have eq : i₀.val = 0 := by have := i₀.isLt; omega
    have ei := num_unique_l z.1 empty (eq ▸ hi)
    exact ⟨v,ei ▸ vob,(ps v).mpr rfl⟩

theorem rc_task_code_l {ω V o c d e n E D b : M.Domain} (hw : M.IsOmega ω) (r : V_d I ω V)
    (ow : M.mem o ω) (empty : Num_d 0 o) (cV : M.mem c V) (hd : M.IsSingletonOf d o)
    (he : M.IsSingletonOf e c) (ix : Rc_index_d I ω V n E D) (real : Fn0_d ω ω b) :
    ∃ p j y, Wt_seq_d I (fun _ : Fin 1 => b) p ∧ KPair_d M j c p ∧
      Rc_task_code_d I ω o c d e E D b y j := by
  obtain ⟨s,p,T,sh,param,task,inj,out,tr,cover⟩ := rc_shell_exists_l z hw r ow cV hd he real
  obtain ⟨S,F,ss,labels,bi⟩ := ix.graph_l z inj out cover
  let ρ : Env M 1 := ⟨fun _ => F,fun _ => F⟩
  let φ : BinarySchema 1 := {code := closedₛ set[3] ⟪∃ a b,
    ⌜rd_entry0_m⌝ₚ(⌜(.bound 1 : Term 3)⌝ₛ,a,⌜(.bound 2 : Term 3)⌝ₛ) ∧
    ⌜rd_entry0_m⌝ₚ(⌜(.newest : Term 3)⌝ₛ,b,⌜(.bound 2 : Term 3)⌝ₛ) ∧ a ∈ b⟫ }
  have sat i j : φ.denote ρ i j ↔ ∃ a b, Rd_entry_d i a F ∧ Rd_entry_d j b F ∧ M.mem a b := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      Formula.satisfies_mem_iff,rd_entry0_sat_l z.1]
    rfl
  obtain ⟨R,rel,edge⟩ := ZF.exists_setRelationOn_of_denote z I φ ρ D
  have mem i j a b (ia : Rd_entry_d i a F) (jb : Rd_entry_d j b F) :
      Rd_entry_d i j R ↔ M.mem a b := by
    refine ⟨?_,fun ab => (edge i j).mpr ⟨bi.1.1.input_mem_of_pairMember ia,
      bi.1.1.input_mem_of_pairMember jb,(sat i j).mpr ⟨a,b,ia,jb,ab⟩⟩⟩
    intro ij
    obtain ⟨a',b',ia',jb',ab⟩ := (sat i j).mp ((edge i j).mp ij).2.2
    exact (bi.1.1.1.2 i _ _ ia' ia) ▸ (bi.1.1.1.2 j _ _ jb' jb) ▸ ab
  have irr i (ii : Rd_entry_d i i R) : False := by
    obtain ⟨x,_,ix⟩ := bi.1.1.2.2 i (rel.2 i i ii).1
    exact KP.mem_irrefl_d (ZF.modelsKP z) x ((mem i i x x ix ix).mp ii)
  obtain ⟨y,bits,read⟩ := rc_bits_exists_l z hw (ix.sub_l z hw) rel irr
  have iso : Wc_iso_d D R T F := ⟨tr,fn0_of_function_l (ZF.modelsKP z) bi.1.1,bi.2,
    fun i _ j _ x _ => bi.1.2 i j x,fun i _ j _ a _ b _ => mem i j a b⟩
  have root : Rd_entry_d o (s 0) F := labels o _ |>.mpr (.inr ((ss.entries o _).mpr ⟨0,empty,rfl⟩))
  obtain ⟨v,ps,vob⟩ := param
  exact ⟨p,s 0,y,rc_singleton_seq_l z empty vob ps,task,⟨s,S,F,T,R,rfl,sh,ss,labels,iso,rel,bits⟩,
    ⟨bits.1,o,D,R,T,F,ow,empty,read,iso,root⟩⟩

/-- 改变输入时，仅指向实数节点的边可能变化。固定边按下标精确匹配。
    可能变化的边已经延迟到它所读取的输入坐标之后。 -/
theorem Rc_task_code_d.prefix_l {ω V o c d e n E D b b' y y' j j' h : M.Domain}
    (hw : M.IsOmega ω) (rh : V_d I ω V) (hh : M.mem h ω)
    (oV : M.mem o V) (cV : M.mem c V) (dV : M.mem d V) (eV : M.mem e V)
    (ix : Rc_index_d I ω V n E D) (fb : Fn0_d ω ω b) (fb' : Fn0_d ω ω b')
    (xb : Rc_task_code_d I ω o c d e E D b y j) (xb' : Rc_task_code_d I ω o c d e E D b' y' j')
    (agree : ∀ i, M.mem i h → ∀ v, Rd_entry_d i v b ↔ Rd_entry_d i v b') :
    ∀ k, M.mem k h → ∀ v, Rd_entry_d k v y ↔ Rd_entry_d k v y' := by
  let kp := ZF.modelsKP z
  let ord := hw.isOrdinal kp
  obtain ⟨s,S,F,T,R,_,sh,ss,lab,iso,rel,bits⟩ := xb.data
  obtain ⟨s',S',F',T',R',_,sh',ss',lab',iso',rel',bits'⟩ := xb'.data
  let W := Sum M.Domain (Fin 6)
  let val (s : Fin 6 → M.Domain) : W → M.Domain := Sum.elim id s
  let idx (i : M.Domain) : W → Prop := Sum.elim (fun a => Rd_entry_d a i E) (fun k => Num_d k.val i)
  have code (i : M.Domain) (iD : M.mem i D) : ∃ a, idx i a := by
    rcases (ix.domain i).mp iD with ixn | ⟨a,ha⟩
    · obtain ⟨k,kn⟩ := (wt_num_members_l z.1 ix.slots i).mp ixn
      exact ⟨.inr k,kn⟩
    · exact ⟨.inl a,ha⟩
  have row {s : Fin 6 → M.Domain} {S F : M.Domain} (q : Wt_seq_d I s S) (l : Rc_labels_d E S F)
      (i : M.Domain) (a : W) (ia : idx i a) : Rd_entry_d i (val s a) F := by
    cases a with
    | inl a => exact (l i a).mpr (.inl ia)
    | inr k => exact (l i (s k)).mpr (.inr ((q.entries i _).mpr ⟨k,ia,rfl⟩))
  have fixed {i a : M.Domain} (ia : idx i (.inl a)) : M.mem a V := ix.fixed.1.input_mem_of_pairMember ia
  have inj {s : Fin 6 → M.Domain} {S F T R : M.Domain} (q : Wt_seq_d I s S) (l : Rc_labels_d E S F)
      (is : Wc_iso_d D R T F) : Function.Injective s := by
    intro k m eq
    obtain ⟨u,hu⟩ := num_exists_l kp k.val
    obtain ⟨v,hv⟩ := num_exists_l kp m.val
    have uF := row q l u (.inr k) hu
    have vF := row q l v (.inr m) hv
    have ⟨uD,aT⟩ := is.function.bound_l uF
    have vD := (is.function.bound_l vF).1
    have uv := is.injective u uD v vD (s k) aT uF (eq.symm ▸ vF)
    exact Fin.ext (num_injective_l kp hu (uv.symm ▸ hv))
  have out {s : Fin 6 → M.Domain} {b : M.Domain} (r : Rc_shell_d (M := M) o c d e b s)
      (f : Fn0_d ω ω b) : ∀ k, ¬ M.mem (s k) V :=
    Fin.reverseInduction (r.real ▸ (rc_real_rank_l z hw rh f).2)
      (fun i ih mem => ih (v_transitive_l I rh _ mem _ ((r.row i _).mpr (.inl rfl))))
  have anchor k {a : M.Domain} (eq : rc_anchor_l (M := M) o c d e k = some a) : M.mem a V :=
    rc_anchor_mem_l oV cV dV eV k eq
  have change_row {b b' a i : M.Domain} (f : Fn0_d ω ω b) (f' : Fn0_d ω ω b')
      (eq : ∀ k, M.mem k h → ∀ v, Rd_entry_d k v b → Rd_entry_d k v b')
      (ai : Rd_entry_d a i E) (ih : M.mem i h) (ab : M.mem a b) : M.mem a b' := by
    obtain ⟨k,v,pair⟩ := (fn0_function_l kp f).1.1 a ab
    have kv : Rd_entry_d k v b := ⟨a,pair,ab⟩
    have ⟨kw,vw⟩ := f.bound_l kv
    have kh := ordinal_down_l kp (ord.mem kw) (ord.mem hh) (ix.delay a i k v ai kw vw pair) ih
    obtain ⟨p,pair',pb⟩ := eq k kh v kv
    exact (kpair_unique_l M z.1 pair pair').symm ▸ pb
  have compare (i j : M.Domain) (ih : M.mem i h) (a t : W) (ai : idx i a) (tj : idx j t) :
      M.mem (val s a) (val s t) ↔ M.mem (val s' a) (val s' t) := by
    cases a with
    | inl a =>
      cases t with
      | inl _ => rfl
      | inr k =>
        refine Fin.lastCases ?_ (fun k => ?_) k
        · change M.mem a (s (Fin.last 5)) ↔ M.mem a (s' (Fin.last 5))
          rw [sh.real,sh'.real]
          exact ⟨change_row fb fb' (fun k kh v => (agree k kh v).mp) ai ih,
            change_row fb' fb (fun k kh v => (agree k kh v).mpr) ai ih⟩
        · change M.mem a (s k.castSucc) ↔ M.mem a (s' k.castSucc)
          rw [sh.row,sh'.row]
          have no {t : Fin 6 → M.Domain} (nh : ¬ M.mem (t k.succ) V) (e : a = t k.succ) : False :=
            nh (e ▸ fixed ai)
          exact ⟨fun h => .inr (h.resolve_left (no (out sh fb _))),
            fun h => .inr (h.resolve_left (no (out sh' fb' _)))⟩
    | inr k =>
      cases t with
      | inl a =>
        exact iff_of_false (fun m => out sh fb k (v_transitive_l I rh a (fixed tj) _ m))
          (fun m => out sh' fb' k (v_transitive_l I rh a (fixed tj) _ m))
      | inr m =>
        refine Fin.lastCases ?_ (fun m => ?_) m
        · change M.mem (s k) (s (Fin.last 5)) ↔ M.mem (s' k) (s' (Fin.last 5))
          rw [sh.real,sh'.real]
          exact iff_of_false (fun h => out sh fb k ((rc_real_rank_l z hw rh fb).1 _ h))
            (fun h => out sh' fb' k ((rc_real_rank_l z hw rh fb').1 _ h))
        · change M.mem (s k) (s m.castSucc) ↔ M.mem (s' k) (s' m.castSucc)
          rw [sh.row,sh'.row]
          have kl (h : s k = s m.succ) : k = m.succ := inj ss lab iso h
          have kl' (h : s' k = s' m.succ) : k = m.succ := inj ss' lab' iso' h
          exact ⟨fun h => .inl (congrArg s' (kl (h.resolve_right fun e => out sh fb k (anchor m e)))),
            fun h => .inl (congrArg s (kl' (h.resolve_right fun e => out sh' fb' k (anchor m e))))⟩
  apply bits.prefix_l z hw hh (ix.sub_l z hw) bits'
  intro i ih k
  have transfer (iD : M.mem i D) (kD : M.mem k D) : Rd_entry_d i k R ↔ Rd_entry_d i k R' := by
    obtain ⟨a,ia⟩ := code i iD
    obtain ⟨t,kt⟩ := code k kD
    have ia₀ := row ss lab i a ia
    have kt₀ := row ss lab k t kt
    have ia₁ := row ss' lab' i a ia
    have kt₁ := row ss' lab' k t kt
    have h₀ := iso.member i iD k kD _ (iso.function.bound_l ia₀).2 _ (iso.function.bound_l kt₀).2 ia₀ kt₀
    have h₁ := iso'.member i iD k kD _ (iso'.function.bound_l ia₁).2 _ (iso'.function.bound_l kt₁).2 ia₁ kt₁
    exact h₀.trans ((compare i k ih a t ia kt).trans h₁.symm)
  exact ⟨fun h => (transfer (rel.2 _ _ h).1 (rel.2 _ _ h).2).mp h,
    fun h => (transfer (rel'.2 _ _ h).1 (rel'.2 _ _ h).2).mpr h⟩

end YesMetaZFC.SetTheory.Descriptive
