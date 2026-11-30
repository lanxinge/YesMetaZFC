import YesMetaZFC.SetTheory.Descriptive.Coding.RootedShell
import YesMetaZFC.SetTheory.Descriptive.Coding.RootedNumbering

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
local notation "I" => kp_pair_l (ZF.modelsKP z)

theorem rc_index_exists_l (CM : M.Models ZFC) {ω V o : M.Domain} (hw : M.IsOmega ω)
    (r : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω V) (ow : M.mem o ω) :
    ∃ n E D, Rc_index_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω V n E D := by
  let z := ZFC.models_zf_l CM
  let kp := ZF.modelsKP z
  obtain ⟨n,hn⟩ := num_exists_l kp 6
  obtain ⟨E,ef,res,delay⟩ := rc_delayed_number_l z hw ow (num_mem_l z.1 hw hn) (ZFC.v_omega_countable_l CM hw r)
  obtain ⟨A,range⟩ := ZF.exists_range_of_setFunction z (kp_pair_l kp) ef.1.1 ef.1.2.1
  obtain ⟨D,un⟩ := KP.exists_unionOfTwo kp n A
  exact ⟨n,E,D,hn,ef,res,delay,fun i => (un i).trans (or_congr_right (range i))⟩

theorem Rc_index_d.sub_l {ω V n E D : M.Domain} (h : Rc_index_d I ω V n E D) (hw : M.IsOmega ω) :
    M.MemberSubset D ω := fun i hi => ((h.domain i).mp hi).elim
      (fun ix => (hw.isOrdinal (ZF.modelsKP z)).transitive _ (num_mem_l z.1 hw h.slots) _ ix)
      (fun ⟨_,ai⟩ => h.fixed.1.output_mem_of_pairMember ai)

/-- 编号读表是固定注入的逆向边与预留的六个槽的并。 -/
set_predicate Rc_labels_d / rc_labels_m (E S F) in M using (Extensional M) :=
  ⟪∀ i x, rd_entry0_sat_l(i,x,F) ↔ rd_entry0_sat_l(x,i,E) ∨ rd_entry0_sat_l(i,x,S)⟫

/-- 两个部分的定义域互斥，值域也互斥。实际读表双射到整个传递壳。 -/
theorem Rc_index_d.graph_l {ω V n E D T : M.Domain} (h : Rc_index_d I ω V n E D)
    {s : Fin 6 → M.Domain} (inj : Function.Injective s) (out : ∀ i, ¬ M.mem (s i) V)
    (cover : ∀ x, M.mem x T ↔ M.mem x V ∨ ∃ i, s i = x) :
    ∃ S F, Wt_seq_d I s S ∧ Rc_labels_d E S F ∧ M.IsSetBijectionFromTo I F D T := by
  let kp := ZF.modelsKP z
  obtain ⟨S,ss⟩ := wt_seq_exists_l I kp s
  let ρ : Env M 2 := ⟨Fin.cases E (fun _ => S),fun _ => E⟩
  let φ : BinarySchema 2 := {code := closedₛ .disj (rd_entry0_m .newest (.bound 1) (.bound 2)) (rd_entry0_m (.bound 1) .newest (.bound 3))}
  have sat i x : φ.denote ρ i x ↔ Rd_entry_d x i E ∨ Rd_entry_d i x S := by
    simp only [φ,schema_eval,Formula.satisfies_disj_iff,rd_entry0_sat_l z.1]
    rfl
  have ty i x (hx : Rd_entry_d x i E ∨ Rd_entry_d i x S) : M.mem i D ∧ M.mem x T := by
    rcases hx with hx | hx
    · exact ⟨(h.domain i).mpr (.inr ⟨x,hx⟩),(cover x).mpr (.inl (h.fixed.1.input_mem_of_pairMember hx))⟩
    · obtain ⟨k,kn,eq⟩ := (ss.entries i x).mp hx
      exact ⟨(h.domain i).mpr (.inl (num_lt_l z.1 kn h.slots k.isLt)),(cover x).mpr (.inr ⟨k,eq⟩)⟩
  have disj {i x y} (hx : Rd_entry_d x i E) (hy : Rd_entry_d i y S) : False := by
    obtain ⟨k,kn,_⟩ := (ss.entries i y).mp hy
    exact KP.mem_irrefl_d kp i (h.reserve x i hx i (num_lt_l z.1 kn h.slots k.isLt))
  obtain ⟨F,fn,edges⟩ := ZF.exists_setFunctionFromTo_of_denote z I φ ρ (source := D) (target := T)
    (fun i hi => by
      rcases (h.domain i).mp hi with hi | ⟨a,ha⟩
      · obtain ⟨k,kn⟩ := (wt_num_members_l z.1 h.slots i).mp hi
        exact ⟨s k,(sat i _).mpr (.inr ((ss.entries i _).mpr ⟨k,kn,rfl⟩))⟩
      · exact ⟨a,(sat i a).mpr (.inl ha)⟩)
    (fun i _ x y hx hy => by
      rcases (sat i x).mp hx with xE | xS <;> rcases (sat i y).mp hy with yE | yS
      · exact h.fixed.2 x y i xE yE
      · exact (disj xE yS).elim
      · exact (disj yE xS).elim
      · obtain ⟨k,kn,rfl⟩ := (ss.entries i x).mp xS
        obtain ⟨l,ln,rfl⟩ := (ss.entries i y).mp yS
        exact congrArg s (Fin.ext (num_injective_l kp kn ln)))
    (fun i x _ hx => (ty i x ((sat i x).mp hx)).2)
  have read i x : Rd_entry_d i x F ↔ Rd_entry_d x i E ∨ Rd_entry_d i x S :=
    (edges i x).trans ⟨fun hx => (sat i x).mp hx.2,fun hx => ⟨(ty i x hx).1,(sat i x).mpr hx⟩⟩
  refine ⟨S,F,ss,read,⟨fn,?_⟩,?_⟩
  · intro i j x ix jx
    rcases (read i x).mp ix with xE | xS <;> rcases (read j x).mp jx with yE | yS
    · exact h.fixed.1.1.2 x i j xE yE
    · obtain ⟨k,_,rfl⟩ := (ss.entries j x).mp yS
      exact (out k (h.fixed.1.input_mem_of_pairMember xE)).elim
    · obtain ⟨k,_,rfl⟩ := (ss.entries i x).mp xS
      exact (out k (h.fixed.1.input_mem_of_pairMember yE)).elim
    · obtain ⟨k,kn,eq⟩ := (ss.entries i x).mp xS
      obtain ⟨l,ln,eq'⟩ := (ss.entries j x).mp yS
      have kl := inj (eq.trans eq'.symm)
      exact num_unique_l z.1 kn (kl.symm ▸ ln)
  · intro x hx
    rcases (cover x).mp hx with xV | ⟨k,rfl⟩
    · obtain ⟨i,_,ix⟩ := h.fixed.1.2.2 x xV
      exact ⟨i,(ty i x (.inl ix)).1,(read i x).mpr (.inl ix)⟩
    · obtain ⟨i,kn⟩ := num_exists_l kp k.val
      have ix := (ss.entries i _).mpr ⟨k,kn,rfl⟩
      exact ⟨i,(ty i _ (.inr ix)).1,(read i _).mpr (.inr ix)⟩

end YesMetaZFC.SetTheory.Descriptive
