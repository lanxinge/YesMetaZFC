import YesMetaZFC.SetTheory.Descriptive.Coding.RootedTask
import YesMetaZFC.SetTheory.Descriptive.Topology.Space

/-! # 地面实数域上的根编码函数 -/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

private noncomputable def rc_slot_m (k : Nat) {n : Nat} (S a : Term n) : Formula 1 n :=
  .existsE (.conj (num_m k .newest) (rd_entry0_m .newest a.weaken S.weaken))

@[simp] private theorem rc_slot_closed_l (k : Nat) {n : Nat} (S a : Term n)
    (hS : S.freeSupport = []) (ha : a.freeSupport = []) : (rc_slot_m k S a).FreeClosed := by
  exact ⟨num_closed_l _ _ rfl,rd_entry0_m_freeClosed _ _ _ rfl (by simpa using ha) (by simpa using hS)⟩

private theorem rc_slot_sat_l (h : Extensional M) (k : Nat) {n : Nat} (ρ : Env M n) (S a : Term n) :
    Formula.satisfies ρ (rc_slot_m k S a) ↔
    ∃ i, Num_d k i ∧ Rd_entry_d i (a.eval ρ) (S.eval ρ) := by
  simp only [rc_slot_m,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,num_sat_l,rd_entry0_sat_l h,
    Definitional.Term.eval_weaken,Definitional.Term.eval_newest]

private theorem rc_pair_sat_l (h : Extensional M) {n : Nat} (ρ : Env M n) (a b c : Term n) :
    Formula.satisfies ρ (Formula.isUnorderedPair a b c) ↔
    ∀ x, M.mem x (a.eval ρ) ↔ x = b.eval ρ ∨ x = c.eval ρ := by
  simp only [Formula.isUnorderedPair,Formula.satisfies_forall_iff,Formula.satisfies_iff_iff,
    Formula.satisfies_mem_iff,Formula.satisfies_disj_iff,Formula.satisfies_extensionalEq_iff_eq h,
    Definitional.Term.eval_newest,Definitional.Term.eval_weaken]

section
variable (z : M.Models ZF)

private theorem rc_slot0_l (h : Extensional M) {n} (ρ : Env M n) (S a : Term n) :
    Formula.satisfies ρ (rc_slot_m 0 S a) ↔ ∃ k, Num_d 0 k ∧ Rd_entry_d k (a.eval ρ) (S.eval ρ) :=
  rc_slot_sat_l h 0 ρ S a
private theorem rc_slot1_l (h : Extensional M) {n} (ρ : Env M n) (S a : Term n) :
    Formula.satisfies ρ (rc_slot_m 1 S a) ↔ ∃ k, Num_d 1 k ∧ Rd_entry_d k (a.eval ρ) (S.eval ρ) :=
  rc_slot_sat_l h 1 ρ S a
private theorem rc_slot2_l (h : Extensional M) {n} (ρ : Env M n) (S a : Term n) :
    Formula.satisfies ρ (rc_slot_m 2 S a) ↔ ∃ k, Num_d 2 k ∧ Rd_entry_d k (a.eval ρ) (S.eval ρ) :=
  rc_slot_sat_l h 2 ρ S a
private theorem rc_slot3_l (h : Extensional M) {n} (ρ : Env M n) (S a : Term n) :
    Formula.satisfies ρ (rc_slot_m 3 S a) ↔ ∃ k, Num_d 3 k ∧ Rd_entry_d k (a.eval ρ) (S.eval ρ) :=
  rc_slot_sat_l h 3 ρ S a
private theorem rc_slot4_l (h : Extensional M) {n} (ρ : Env M n) (S a : Term n) :
    Formula.satisfies ρ (rc_slot_m 4 S a) ↔ ∃ k, Num_d 4 k ∧ Rd_entry_d k (a.eval ρ) (S.eval ρ) :=
  rc_slot_sat_l h 4 ρ S a
private theorem rc_slot5_l (h : Extensional M) {n} (ρ : Env M n) (S a : Term n) :
    Formula.satisfies ρ (rc_slot_m 5 S a) ↔ ∃ k, Num_d 5 k ∧ Rd_entry_d k (a.eval ρ) (S.eval ρ) :=
  rc_slot_sat_l h 5 ρ S a

private set_predicate Rc_six_d / rc_six_m (n o c d e b S T j) in M using z.1 :=
  ⟪fn0_sat_l(n,T,S) ∧ ∃ w p v t,
    rc_slot0_l(S,j) ∧ rc_slot1_l(S,w) ∧ rc_slot2_l(S,p) ∧ rc_slot3_l(S,v) ∧ rc_slot4_l(S,t) ∧ rc_slot5_l(S,b) ∧
    rc_pair_sat_l(j,w,e) ∧ rc_pair_sat_l(w,p,c) ∧ Formula.satisfies_isSingleton_iff(p,v) ∧
    rc_pair_sat_l(v,t,d) ∧ rc_pair_sat_l(t,b,o)⟫

set_predicate Rc_map_code_d / rc_map_code_m (ω n o c d e E D b y) in M using z.1, (kp_pair_l (ZF.modelsKP z)) :=
  ⟪∃ S F T R j, rc_six_sat_l(n,o,c,d,e,b,S,T,j) ∧ rc_labels_sat_l(E,S,F) ∧
    wc_iso_sat_l(D,R,T,F) ∧ Formula.satisfies_isRelation_iff(R) ∧
    (∀ i k, rd_entry0_sat_l(i,k,R) → i ∈ D ∧ k ∈ D) ∧
    rc_bits_sat_l(ω,D,R,y) ∧ rc_read_sat_l(ω,y,j)⟫

end

variable (z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP z)

private theorem rc_six_iff_l {n o c d e b S T j : M.Domain} (hn : Num_d 6 n) :
    Rc_six_d n o c d e b S T j ↔ Fn0_d n T S ∧ ∃ s : Fin 6 → M.Domain,
      s 0 = j ∧ Rc_shell_d (M := M) o c d e b s ∧ Wt_seq_d I s S := by
  let kp := ZF.modelsKP z
  constructor
  · rintro ⟨fn,w,p,v,t,j₀,w₀,p₀,v₀,t₀,b₀,hj,hw,hp,hv,ht⟩
    let s : Fin 6 → M.Domain := Fin.cases j (Fin.cases w (Fin.cases p (Fin.cases v (Fin.cases t (fun _ => b)))))
    have sh : Rc_shell_d (M := M) o c d e b s := ⟨rfl,fun i =>
      Fin.cases (fun x => (hj x).trans (or_congr_right ⟨fun h => congrArg some h.symm,fun h => (Option.some.inj h).symm⟩))
        (Fin.cases (fun x => (hw x).trans (or_congr_right ⟨fun h => congrArg some h.symm,fun h => (Option.some.inj h).symm⟩))
          (Fin.cases (fun x => (hp x).trans ⟨Or.inl,fun h => h.elim id (fun h => nomatch h)⟩)
            (Fin.cases (fun x => (hv x).trans (or_congr_right ⟨fun h => congrArg some h.symm,fun h => (Option.some.inj h).symm⟩))
              (Fin.cases (fun x => (ht x).trans (or_congr_right ⟨fun h => congrArg some h.symm,fun h => (Option.some.inj h).symm⟩)) (fun i => Fin.elim0 i))))) i⟩
    have slot (i : Fin 6) : ∃ k, Num_d i.val k ∧ Rd_entry_d k (s i) S :=
      Fin.cases j₀ (Fin.cases w₀ (Fin.cases p₀ (Fin.cases v₀ (Fin.cases t₀ (Fin.cases b₀ (fun i => Fin.elim0 i)))))) i
    have actual i k (ik : Num_d i.val k) : Rd_entry_d k (s i) S := by
      obtain_dep ⟨l,il,edge⟩ := slot i
      exact num_unique_l z.1 il ik ▸ edge
    have f := fn0_function_l kp fn
    refine_pack ⟨fn,s,rfl,sh,f.1.1,fun k x => ⟨?_,?_⟩⟩
    · intro h
      obtain_dep ⟨i,ik⟩ := (wt_num_members_l z.1 hn k).mp (f.input_mem_of_pairMember h)
      exact ⟨i,ik,f.1.2 k _ x (actual i k ik) h⟩
    · rintro ⟨i,ik,rfl⟩
      exact actual i k ik
  · rintro ⟨fn,s,rfl,sh,ss⟩
    have slot (i : Fin 6) : ∃ k, Num_d i.val k ∧ Rd_entry_d k (s i) S := by
      obtain_dep ⟨k,ik⟩ := num_exists_l kp i.val
      exact ⟨k,ik,(ss.entries k _).mpr ⟨i,ik,rfl⟩⟩
    refine_pack ⟨fn,s 1,s 2,s 3,s 4,slot 0,slot 1,slot 2,slot 3,slot 4,sh.real ▸ slot 5,?_,?_,?_,?_,?_⟩
    all_goals intro x
    · exact (sh.row 0 x).trans (or_congr_right ⟨fun h => (Option.some.inj h).symm,fun h => congrArg some h.symm⟩)
    · exact (sh.row 1 x).trans (or_congr_right ⟨fun h => (Option.some.inj h).symm,fun h => congrArg some h.symm⟩)
    · exact (sh.row 2 x).trans ⟨fun h => h.elim id (fun h => nomatch h),Or.inl⟩
    · exact (sh.row 3 x).trans (or_congr_right ⟨fun h => (Option.some.inj h).symm,fun h => congrArg some h.symm⟩)
    · refine (sh.row 4 x).trans ?_
      rw [show s (Fin.succ (4 : Fin 5)) = b from sh.real]
      exact or_congr_right ⟨fun h => (Option.some.inj h).symm,fun h => congrArg some h.symm⟩

theorem rc_map_code_iff_l {ω n o c d e E D b y : M.Domain} (hn : Num_d 6 n) :
    Rc_map_code_d z ω n o c d e E D b y ↔ ∃ j, Rc_task_code_d I ω o c d e E D b y j := by
  constructor
  · rintro ⟨S,F,T,R,j,six,lab,iso,rr,rel,bits,read⟩
    obtain_dep ⟨_,s,hj,sh,ss⟩ := (rc_six_iff_l z hn).mp six
    exact ⟨j,⟨s,S,F,T,R,hj,sh,ss,lab,iso,⟨rr,rel⟩,bits⟩,read⟩
  · rintro ⟨j,⟨s,S,F,T,R,hj,sh,ss,lab,iso,rel,bits⟩,read⟩
    have inside (i : Fin 6) : M.mem (s i) T := by
      obtain_dep ⟨k,ik⟩ := num_exists_l (ZF.modelsKP z) i.val
      exact (iso.function.bound_l ((lab k _).mpr (.inr ((ss.entries k _).mpr ⟨i,ik,rfl⟩)))).2
    have fn := fn0_of_function_l (ZF.modelsKP z) (ss.function_l I (ZF.modelsKP z) hn inside)
    exact_pack ⟨S,F,T,R,j,(rc_six_iff_l z hn).mpr ⟨fn,s,hj,sh,ss⟩,lab,iso,rel.1,rel.2,bits,read⟩

/-- 共用固定编号的根编码在整个原 Baire 空间上是实际函数，且保持同长前缀。 -/
theorem rc_task_map_l {ω B V o c d e n E D : M.Domain} (space : Baire_d I ω B) (r : V_d I ω V)
    (ow : M.mem o ω) (empty : Num_d 0 o) (cV : M.mem c V) (hd : M.IsSingletonOf d o)
    (he : M.IsSingletonOf e c) (ix : Rc_index_d I ω V n E D) :
    ∃ g, M.IsSetFunctionFromTo I g B B ∧
      (∀ b y, Rd_entry_d b y g ↔ M.mem b B ∧ ∃ j, Rc_task_code_d I ω o c d e E D b y j) ∧
      ∀ b b' y y', Rd_entry_d b y g → Rd_entry_d b' y' g → ∀ h, M.mem h ω →
        (∀ i, M.mem i h → ∀ v, Rd_entry_d i v b ↔ Rd_entry_d i v b') →
         ∀ i, M.mem i h → ∀ v, Rd_entry_d i v y ↔ Rd_entry_d i v y' := by
  let kp := ZF.modelsKP z
  let hw := space.1
  have lim : M.IsLimitOrdinal ω := ⟨hw.isOrdinal kp,⟨o,ow⟩,fun a aw => by
    obtain_dep ⟨t,ht,tw⟩ := hw.1.2 a aw
    exact ⟨t,tw,ht.predecessor_mem⟩⟩
  have oV := ZF.v_ordinal_mem_l I z r ow
  have single {s v : M.Domain} (sv : M.IsSingletonOf s v) (vV : M.mem v V) : M.mem s V :=
    ZF.v_doubleton_mem_l z I lim r vV vV (fun x => (sv x).trans ⟨Or.inl,fun h => h.elim id id⟩)
  have dV := single hd oV
  have eV := single he cV
  let ρ : Env M 8 := ⟨fun i => [ω,n,o,c,d,e,E,D].get i,fun _ => o⟩
  let φ : BinarySchema 8 := {
    code := closedₛ rc_map_code_m (.bound 2) (.bound 3) (.bound 4) (.bound 5)
      (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 1) .newest}
  have sat b y : φ.denote ρ b y ↔ ∃ j, Rc_task_code_d I ω o c d e E D b y j := by
    apply (BinarySchema.read_open _ _ ρ b y).trans
    exact (rc_map_code_sat_l (z := z) z ..).trans (rc_map_code_iff_l z ix.slots)
  have base {b : M.Domain} (hb : M.mem b B) := fn0_of_function_l kp ((space.2 b).mp hb)
  have unique b y y' (bB : M.mem b B) (hy : φ.denote ρ b y) (hy' : φ.denote ρ b y') : y = y' := by
    obtain ⟨j,by₀⟩ := (sat b y).mp hy
    obtain ⟨j',by₁⟩ := (sat b y').mp hy'
    have f := fn0_function_l kp by₀.read.1.1
    have f' := fn0_function_l kp by₁.read.1.1
    refine Structure.IsSetRelation.eq_of_pairMember_iff z.1 f.1.1 f'.1.1 fun i v => ?_
    have use (iw : M.mem i ω) : Rd_entry_d i v y ↔ Rd_entry_d i v y' := by
      obtain_dep ⟨h,ih,hw⟩ := space.1.1.2 i iw
      exact by₀.prefix_l z space.1 r hw oV cV dV eV ix (base bB) (base bB) by₁
        (fun _ _ _ => Iff.rfl) i ih.predecessor_mem v
    exact ⟨fun h => (use (f.input_mem_of_pairMember h)).mp h,fun h => (use (f'.input_mem_of_pairMember h)).mpr h⟩
  obtain_dep ⟨g,fn,graph⟩ := ZF.exists_setFunctionFromTo_of_denote z I φ ρ (source := B) (target := B)
    (fun b bB => by
      obtain_dep ⟨_,j,y,_,_,code⟩ := rc_task_code_l z hw r ow empty cV hd he ix (base bB)
      exact ⟨y,(sat b y).mpr ⟨j,code⟩⟩)
    (fun b bB y y' h h' => unique b y y' bB h h')
    (fun b y _ h => by
      obtain_dep ⟨_,code⟩ := (sat b y).mp h
      exact (space.2 y).mpr (fn0_function_l kp code.read.1.1))
  have read b y := (graph b y).trans (and_congr_right fun _ => sat b y)
  refine ⟨g,fn,read,fun b b' y y' h h' s sw agree => ?_⟩
  obtain_dep ⟨u,_,p⟩ := (read b y).mp h
  obtain_dep ⟨v,_,q⟩ := (read b' y').mp h'
  exact p.prefix_l z hw r sw oV cV dV eV ix (base u) (base v) q agree

end YesMetaZFC.SetTheory.Descriptive
