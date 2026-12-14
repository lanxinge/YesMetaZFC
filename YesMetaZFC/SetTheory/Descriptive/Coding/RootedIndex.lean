import YesMetaZFC.SetTheory.CumulativeOmega
import YesMetaZFC.SetTheory.Ord.Code.NaturalBound
import YesMetaZFC.SetTheory.Descriptive.Coding.RootedShell

section _merged_0_RootedNumbering
/-! # 为带根成员图预留编号并延迟实数读位 -/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

private set_predicate Rc_clock_d / rc_clock_m (ω o a k) in M using (Extensional M) :=
  ⟪(k ∈ ω ∧ ∃ v ∈ ω, kpair0_sat_l(a,k,v)) ∨
    (Formula.satisfies_extensionalEq_iff_eq(k,o) ∧ ¬ (∃ i ∈ ω, ∃ v ∈ ω, kpair0_sat_l(a,i,v)))⟫

variable (I : kpair_convention_l.Interpretation M) in
private set_predicate Rc_number_d / rc_number_m (ω o s f a y) in M using I, (Extensional M) :=
  ⟪∃ k v p, Rc_clock_d(ω,o,a,k) ∧ rd_entry0_sat_l(a,v,f) ∧ oc_pair_sat_l(k,v,p) ∧ oc_pair_sat_l(s,p,y)⟫

/-- 自然数有序对的第一坐标不超过其新编号，且所有新编号都避开预留初段。 -/
theoremₛ rc_delayed_number_l (z : M.Models ZF) {ω V o s} (hw : M.IsOmega ω)
    (ow : M.mem o ω) (sw : M.mem s ω)
    (small : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP z)) V ω) :
    let I := kp_pair_l (ZF.modelsKP z)
    ∃ e, M.IsSetInjectionFromTo I e V ω ∧
      (∀ a y, Rd_entry_d a y e → M.MemberSubset s y) ∧
      ∀ a y k v, Rd_entry_d a y e → M.mem k ω → M.mem v ω → KPair_d M a k v → M.MemberSubset k y := by
  let I := kp_pair_l (ZF.modelsKP z)
  let kp := ZF.modelsKP z
  let ord := hw.isOrdinal kp
  obtain_dep ⟨f,inj⟩ := small
  have ckω {a k} (h : Rc_clock_d ω o a k) : M.mem k ω := h.elim And.left (fun h => h.1.symm ▸ ow)
  have clock a : ∃ k, Rc_clock_d ω o a k := by
    classical
    by_cases h : ∃ k, M.mem k ω ∧ ∃ v, M.mem v ω ∧ KPair_d M a k v
    · obtain_dep ⟨k,kw,v,vw,kv⟩ := h
      exact ⟨k,.inl ⟨kw,v,vw,kv⟩⟩
    · exact ⟨o,.inr ⟨rfl,h⟩⟩
  have ck_eq {a k l} (h : Rc_clock_d ω o a k) (g : Rc_clock_d ω o a l) : k = l := by
    rcases h with ⟨kw,u,uw,ku⟩ | ⟨rfl,none⟩ <;> rcases g with ⟨lw,v,vw,lv⟩ | ⟨rfl,none'⟩
    · exact (kpair_injective_l M ku lv).1
    · exact (none' ⟨k,kw,u,uw,ku⟩).elim
    · exact (none ⟨l,lw,v,vw,lv⟩).elim
    · rfl
  have inject a b y (_ : M.mem a V) (_ : M.mem b V) (h : Rc_number_d I ω o s f a y) (g : Rc_number_d I ω o s f b y) : a = b := by
    obtain_dep ⟨k,v,p,_,av,hp,hy⟩ := h
    obtain_dep ⟨l,w,q,_,bw,hq,hy'⟩ := g
    have eq := (oc_pair_injective_l I z hy hy').2
    subst q
    exact inj.2 a b v av ((oc_pair_injective_l I z hp hq).2.symm ▸ bw)
  obtainₛ e, ef, graph := ⟪a ∈ V ↦ y ∈ ω | Rc_number_d(ω, o, s, f, a, y)⟫ using I
  case total =>
    intro a aV
    obtain_dep ⟨k,ck⟩ := clock a
    obtain_dep ⟨v,vw,av⟩ := inj.1.2.2 a aV
    have kw := ckω ck
    obtain_dep ⟨p,hp⟩ := oc_pair_exists_l I z (ord.mem kw) (ord.mem vw)
    obtain_dep ⟨y,hy⟩ := oc_pair_exists_l I z (ord.mem sw) (ord.mem (oc_pair_natural_l I z hw kw vw hp))
    exact ⟨y,⟨k,v,p,ck,av,hp,hy⟩⟩
  case unique =>
    intro a _ y y' h g
    obtain_dep ⟨k,v,p,ck,av,hp,hy⟩ := h
    obtain_dep ⟨l,w,q,cl,aw,hq,hy'⟩ := g
    have el := ck_eq ck cl
    have ew := inj.1.1.2 a v w av aw
    subst l w
    have eq := oc_pair_unique_l I z hp hq
    subst q
    balance [oc_pair_unique_l]
  case bound =>
    intro a y _ h
    obtain_dep ⟨k,v,p,ck,av,hp,hy⟩ := h
    balance [oc_pair_natural_l, ckω, inj.1.output_mem_of_pairMember]
  have ei a b y (ay : Rd_entry_d a y e) (by₀ : Rd_entry_d b y e) : a = b := by
    obtain_dep ⟨aV,h⟩ := (graph a y).mp ay
    obtain_dep ⟨bV,g⟩ := (graph b y).mp by₀
    balance [inject]
  refine ⟨e,⟨ef,ei⟩,?_,?_⟩
  · intro a y ay
    obtain_dep ⟨k,v,p,ck,av,hp,hy⟩ := ((graph a y).mp ay).2
    balance [oc_pair_left_bound_l, oc_pair_natural_l, ckω, inj.1.output_mem_of_pairMember]
  · intro a y k v ay kw vw pair
    obtain_dep ⟨l,w,p,cl,aw,hp,hy⟩ := ((graph a y).mp ay).2
    have eq := ck_eq (.inl ⟨kw,v,vw,pair⟩) cl
    subst l
    have ww := inj.1.output_mem_of_pairMember aw
    exact fun x hx => oc_pair_right_bound_l I z hw sw (oc_pair_natural_l I z hw kw ww hp) hy x
      (oc_pair_left_bound_l I z hw kw ww hp x hx)

end YesMetaZFC.SetTheory.Descriptive
end _merged_0_RootedNumbering

section _merged_1_RootedIndex
/-! # 单实任务与原有限秩层共用一个实际编号域 -/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

structure Rc_index_d (I : kpair_convention_l.Interpretation M) (ω V n E D : M.Domain) : Prop where
  slots : Num_d 6 n
  fixed : M.IsSetInjectionFromTo I E V ω
  reserve : ∀ a i, Rd_entry_d a i E → M.MemberSubset n i
  delay : ∀ a i k v, Rd_entry_d a i E → M.mem k ω → M.mem v ω → KPair_d M a k v → M.MemberSubset k i
  domain : ∀ i, M.mem i D ↔ M.mem i n ∨ ∃ a, Rd_entry_d a i E

variable (z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP z)

theoremₛ rc_index_exists_l (CM : M.Models ZFC) {ω V o} (hw : M.IsOmega ω)
    (r : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω V) (ow : M.mem o ω) :
    ∃ n E D, Rc_index_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω V n E D := by
  let z := ZFC.models_zf_l CM
  let kp := ZF.modelsKP z
  obtain_dep ⟨n,hn⟩ := num_exists_l kp 6
  obtain_dep ⟨E,ef,res,delay⟩ := rc_delayed_number_l z hw ow (num_mem_l z.1 hw hn) (ZFC.v_omega_countable_l CM hw r)
  obtainₛ A, range := ⟪ranₛ(E)⟫
  obtainₛ D, un := ⟪n ∪ A⟫
  exact_pack ⟨n,E,D,hn,ef,res,delay,fun i => (un i).trans (or_congr_right (range i))⟩

theoremₛ Rc_index_d.sub_l {ω V n E D} (h : Rc_index_d I ω V n E D) (hw) :
    M.MemberSubset D ω := fun i hi => ((h.domain i).mp hi).elim
      (fun ix => (hw.isOrdinal (ZF.modelsKP z)).transitive _ (num_mem_l z.1 hw h.slots) _ ix)
      (fun ⟨_,ai⟩ => h.fixed.1.output_mem_of_pairMember ai)

/-- 编号读表是固定注入的逆向边与预留的六个槽的并。 -/
set_predicate Rc_labels_d / rc_labels_m (E S F) in M using (Extensional M) :=
  ⟪∀ i x, rd_entry0_sat_l(i,x,F) ↔ rd_entry0_sat_l(x,i,E) ∨ rd_entry0_sat_l(i,x,S)⟫

/-- 两个部分的定义域互斥，值域也互斥。实际读表双射到整个传递壳。 -/
theoremₛ Rc_index_d.graph_l {ω V n E D T : M.Domain} (h)
    {s : Fin 6 → M.Domain} (inj : Function.Injective s) (out : ∀ i, ¬ M.mem (s i) V)
    (cover : ∀ x, M.mem x T ↔ M.mem x V ∨ ∃ i, s i = x) :
    ∃ S F, Wt_seq_d I s S ∧ Rc_labels_d E S F ∧ M.IsSetBijectionFromTo I F D T := by
  let kp := ZF.modelsKP z
  obtain_dep ⟨S,ss⟩ := wt_seq_exists_l I kp s
  have ty i x (hx : Rd_entry_d x i E ∨ Rd_entry_d i x S) : M.mem i D ∧ M.mem x T := by
    rcases hx with hx | hx
    · exact ⟨(h.domain i).mpr (.inr ⟨x,hx⟩),(cover x).mpr (.inl (h.fixed.1.input_mem_of_pairMember hx))⟩
    · obtain_dep ⟨k,kn,eq⟩ := (ss.entries i x).mp hx
      exact ⟨(h.domain i).mpr (.inl (num_lt_l z.1 kn h.slots k.isLt)),(cover x).mpr (.inr ⟨k,eq⟩)⟩
  have disj {i x y} (hx : Rd_entry_d x i E) (hy : Rd_entry_d i y S) : False := by
    obtain_dep ⟨k,kn,_⟩ := (ss.entries i y).mp hy
    balance [KP.mem_irrefl_d, h.reserve, num_lt_l, z.1, h.slots, k.isLt]
  obtainₛ F, fn, edges := ⟪i ∈ D ↦ x ∈ T | Rd_entry_d(x, i, E) ∨ Rd_entry_d(i, x, S)⟫ using I
  case total =>
    intro i hi
    rcases (h.domain i).mp hi with hi | ⟨a,ha⟩
    · obtain_dep ⟨k,kn⟩ := (wt_num_members_l z.1 h.slots i).mp hi
      exact ⟨s k,(.inr ((ss.entries i _).mpr ⟨k,kn,rfl⟩))⟩
    · exact ⟨a,(.inl ha)⟩
  case unique =>
    intro i _ x y hx hy
    rcases hx with xE | xS <;> rcases hy with yE | yS
    · balance [h.fixed.2]
    · exact (disj xE yS).elim
    · exact (disj yE xS).elim
    · obtain ⟨k,kn,rfl⟩ := (ss.entries i x).mp xS
      obtain ⟨l,ln,rfl⟩ := (ss.entries i y).mp yS
      exact congrArg s (Fin.ext (num_injective_l kp kn ln))
  have read i x : Rd_entry_d i x F ↔ Rd_entry_d x i E ∨ Rd_entry_d i x S :=
    (edges i x).trans ⟨fun hx => hx.2,fun hx => ⟨(ty i x hx).1,hx⟩⟩
  refine_pack ⟨S,F,ss,read,⟨fn,?_⟩,?_⟩
  · intro i j x ix jx
    rcases (read i x).mp ix with xE | xS <;> rcases (read j x).mp jx with yE | yS
    · balance [h.fixed.1.1.2 x]
    · obtain ⟨k,_,rfl⟩ := (ss.entries j x).mp yS
      exact (out k (h.fixed.1.input_mem_of_pairMember xE)).elim
    · obtain ⟨k,_,rfl⟩ := (ss.entries i x).mp xS
      exact (out k (h.fixed.1.input_mem_of_pairMember yE)).elim
    · obtain_dep ⟨k,kn,eq⟩ := (ss.entries i x).mp xS
      obtain_dep ⟨l,ln,eq'⟩ := (ss.entries j x).mp yS
      have kl := inj (eq.trans eq'.symm)
      exact num_unique_l z.1 kn (kl.symm ▸ ln)
  · intro x hx
    rcases (cover x).mp hx with xV | ⟨k,rfl⟩
    · obtain_dep ⟨i,_,ix⟩ := h.fixed.1.2.2 x xV
      exact ⟨i,(ty i x (.inl ix)).1,(read i x).mpr (.inl ix)⟩
    · obtain_dep ⟨i,kn⟩ := num_exists_l kp k.val
      have ix := (ss.entries i _).mpr ⟨k,kn,rfl⟩
      exact ⟨i,(ty i _ (.inr ix)).1,(read i _).mpr (.inr ix)⟩

end YesMetaZFC.SetTheory.Descriptive
end _merged_1_RootedIndex
