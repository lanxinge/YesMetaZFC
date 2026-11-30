import YesMetaZFC.Model.SetTheory.Embedding.FiniteTruthTable

/-! # 同一张真值表上的有界 Tarski 检验 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

variable (hE : Extensional M) in
set_predicate Sft_at_d / sft_at_m (C T F r f) in M using hE :=
  ⟪∃ a ∈ C, kpair0_sat_l(a,F,r) ∧ rd_entry0_sat_l(a,f,T)⟫

theorem sft_at_delta_l {m} (C T F r f : Term m) : (sft_at_m C T F r f).IsDelta0 :=
  .existsMem _ (.conj (kpair0_delta_l ..) (rd_entry0_delta_l ..))

variable (hE : Extensional M) (k : Nat) in
set_predicate Sft_arg_d / sft_arg_m (b X R J C T F f i j) in M using hE, k :=
  ⟪if (k == 0) then (∃ x ∈ X, ∃ y ∈ X, rd_entry0_sat_l(i,x,f) ∧ rd_entry0_sat_l(j,y,f) ∧ rd_entry0_sat_l(x,y,R))
    else if (k == 1) then (∃ x ∈ X, rd_entry0_sat_l(i,x,f) ∧ rd_entry0_sat_l(j,x,f))
    else if (k == 2) then ¬ (Sft_at_d(C,T,F,i,f) ∨ Sft_at_d(C,T,F,j,f))
    else ∃ x ∈ X, ∃ g ∈ J, Se_update0_d(b,X,f,i,x,g) ∧ Sft_at_d(C,T,F,j,g)⟫

theorem sft_arg_delta_l (k : Nat) {m} (b X R J C T F f i j : Term m) :
    (sft_arg_m k b X R J C T F f i j).IsDelta0 := by
  rcases k with _ | (_ | (_ | k))
  · exact fv_arg_delta_l 0 b X R J C T f i j
  · exact fv_arg_delta_l 1 b X R J C T f i j
  · exact .neg (.disj (sft_at_delta_l ..) (sft_at_delta_l ..))
  · exact .existsMem _ (.existsMem _ (.conj (se_update0_delta_l ..) (sft_at_delta_l ..)))

variable (kp : M.Models KP) (k : Nat) in
set_predicate Sft_case_d / sft_case_m (b X R J C T F r c f) in M using kp, kp.1, k :=
  ⟪∀ i ∈ b, ∀ j ∈ b, sop0_sat_l(c,i,j) →
    (Sft_at_d(C,T,F,r,f) ↔ sft_arg_sat_l(b,X,R,J,C,T,F,f,i,j))⟫

theorem sft_case_delta_l (k : Nat) {m} (b X R J C T F r c f : Term m) :
    (sft_case_m k b X R J C T F r c f).IsDelta0 :=
  .forallMem _ (.forallMem _ (.imp (sop0_delta_l ..) (.iff (sft_at_delta_l ..) (sft_arg_delta_l ..))))

variable (kp : M.Models KP) in
set_predicate Sft_chart_d / sft_chart_m (b n L F X R J C T) in M using kp, kp.1 :=
  ⟪∀ r ∈ n, ∀ c ∈ L, ∀ f ∈ J, rd_entry0_sat_l(r,c,F) → Fn0_d(b,X,f) →
    sft_case_sat_l[0] (b,X,R,J,C,T,F,r,c,f) ∧ sft_case_sat_l[1] (b,X,R,J,C,T,F,r,c,f) ∧
    sft_case_sat_l[2] (b,X,R,J,C,T,F,r,c,f) ∧ sft_case_sat_l[3] (b,X,R,J,C,T,F,r,c,f)⟫

theorem sft_chart_delta_l {m} (b n L F X R J C T : Term m) :
    (sft_chart_m b n L F X R J C T).IsDelta0 :=
  .forallMem _ (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (.imp (fn0_delta_l ..)
    (.conj (sft_case_delta_l ..) (.conj (sft_case_delta_l ..)
      (.conj (sft_case_delta_l ..) (sft_case_delta_l ..))))))))

variable (Z : M.Models ZF)
local notation "kp" => ZF.modelsKP Z
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- 真实总表在每一行读取原内部求值。 -/
theorem sft_at_truth_l {ω X R C J T b n F E r f : M.Domain}
    (codes : Scode_d I ω C) (space : Fseq_space_d I ω X J)
    (table : ∀ a s, Rd_entry_d a s T ↔ M.mem a C ∧ M.mem s J ∧ Sft_query_d I ω X R a s)
    (hF : Sfm_d I ω n F) (bω : M.mem b ω) (bound : Sbound_d I F b)
    (hE : M.IsFunctionSpace I E b X) (hr : M.mem r n) (hf : M.mem f E) :
    Sft_at_d C T F r f ↔ Ssat_d I X R E F n r f := by
  obtain ⟨a,ha⟩ := (I).total F r
  have code : Sformula_d I ω a n F r := ⟨ha,hF,hr⟩
  refine ⟨?_,fun h => ⟨a,(codes a).mpr ⟨n,F,r,code⟩,ha,(table a f).mpr
    ⟨(codes a).mpr ⟨n,F,r,code⟩,(space f).mpr ⟨b,bω,(hE f).mp hf⟩,
      (sft_query_l Z code bω bound hE hf).mpr h⟩⟩⟩
  rintro ⟨a',_,ha',h⟩
  have eq := kpair_unique_l M Z.1 ha ha'
  subst a'
  exact (sft_query_l Z code bω bound hE hf).mp ((table a f).mp h).2.2

/-- 真实总表通过四条有界递归方程。 -/
theorem sft_chart_l {ω b n L F X R J C T : M.Domain} (hw : M.IsOmega ω)
    (p : Fb_program_d kp ω b n L F) (codes : Scode_d I ω C) (space : Fseq_space_d I ω X J)
    (table : ∀ a s, Rd_entry_d a s T ↔ M.mem a C ∧ M.mem s J ∧ Sft_query_d I ω X R a s) :
    Sft_chart_d kp b n L F X R J C T := by
  obtain ⟨prog,bound⟩ := p.read_l Z hw
  obtain ⟨E,hE⟩ := ZF.exists_functionSpace Z I b X
  obtain ⟨H,ev⟩ := seval_exists_l I Z X R E F prog.2.1.1
  have atRow {r f} (hr : M.mem r n) (hf : Fn0_d b X f) :=
    sft_at_truth_l Z codes space table prog p.1 bound hE hr ((hE f).mpr (fn0_function_l kp hf))
  intro r hr c _ f _ rc hf
  have hfe := (hE f).mpr (fn0_function_l kp hf)
  have prev {s} (hs : M.mem s r) := prog.2.1.1.transitive r hr s hs
  refine ⟨?_,?_,?_,?_⟩
  · intro i _ j _ hs
    refine (atRow hr hf).trans ((ssat_op_l I Z prog ev rc 0 hs f).trans ?_)
    exact ⟨fun ⟨_,x,y,ix,jy,xy⟩ => ⟨x,(hf.bound_l ix).2,y,(hf.bound_l jy).2,ix,jy,xy⟩,
      fun ⟨x,_,y,_,ix,jy,xy⟩ => ⟨hfe,x,y,ix,jy,xy⟩⟩
  · intro i _ j _ hs
    refine (atRow hr hf).trans ((ssat_op_l I Z prog ev rc 1 hs f).trans ?_)
    exact ⟨fun ⟨_,x,ix,jx⟩ => ⟨x,(hf.bound_l ix).2,ix,jx⟩,
      fun ⟨x,_,ix,jx⟩ => ⟨hfe,x,ix,jx⟩⟩
  · intro i _ j _ hs
    obtain ⟨hi,hj⟩ := (prog.2.2 r c rc).refs_l I kp hs
    exact (atRow hr hf).trans ((ssat_nor_l I Z prog ev rc hs hfe).trans
      (not_congr (or_congr (atRow (prev hi) hf).symm (atRow (prev hj) hf).symm)))
  · intro i hi j _ hs
    have hj := (prog.2.2 r c rc).refs_l I kp hs |>.2
    refine (atRow hr hf).trans ((ssat_exists_l I Z prog ev rc hs hfe).trans ⟨?_,?_⟩)
    · rintro ⟨x,g,hx,hg,ht⟩
      have up := (se_update0_l kp hf hi hx).mpr hg
      exact ⟨x,hx,g,(space g).mpr ⟨b,p.1,fn0_function_l kp up.1⟩,up,(atRow (prev hj) up.1).mpr ht⟩
    · rintro ⟨x,hx,g,_,hg,ht⟩
      exact ⟨x,g,hx,(se_update0_l kp hf hi hx).mp hg,(atRow (prev hj) hg.1).mp ht⟩

/-- 同一程序的两个候选表在每个合法查询上一致。归纳在模型内部进行。 -/
theorem sft_chart_agree_l {ω b n L F X R J C T U : M.Domain} (hw : M.IsOmega ω)
    (p : Fb_program_d kp ω b n L F) (t : Sft_chart_d kp b n L F X R J C T)
    (u : Sft_chart_d kp b n L F X R J C U) {r : M.Domain} (hr : M.mem r n) :
    ∀ f, M.mem f J → Fn0_d b X f → (Sft_at_d C T F r f ↔ Sft_at_d C U F r f) := by
  let ρ : Env M 7 := ⟨fun i => [C,T,U,F,J,b,X].get i,fun _ => C⟩
  let φ : UnarySchema 7 := {
    code := closedₛ Formula.forallMem (.bound 5) (.imp (fn0_m (.bound 7) (.bound 8) .newest)
      (.iff (sft_at_m (.bound 2) (.bound 3) (.bound 5) (.bound 1) .newest)
        (sft_at_m (.bound 2) (.bound 4) (.bound 5) (.bound 1) .newest))) }
  have read r : φ.denote ρ r ↔
      ∀ f, M.mem f J → Fn0_d b X f → (Sft_at_d C T F r f ↔ Sft_at_d C U F r f) := by
    simp only [φ,schema_eval,Formula.satisfies_forallMem_iff,Formula.satisfies_imp_iff,
      Formula.satisfies_iff_iff,fn0_sat_l Z.1,sft_at_sat_l Z.1]
    rfl
  let prog := (p.read_l Z hw).1
  apply (read r).mp
  refine sfm_induction_l I Z prog φ ρ (fun r hr ih => (read r).mpr ?_) hr
  intro f hf ff
  obtain ⟨c,hc,rc⟩ := p.2.2.1.2.1 r hr
  have ht := t r hr c hc f hf rc ff
  have hu := u r hr c hc f hf rc ff
  have bnd {k i j} (hs : Sop_d I k c i j) := (p.2.2.2 r hr c hc rc).operands_l kp hs
  rcases prog.2.2 r c rc with ⟨i,j,hs,_,_⟩ | ⟨i,j,hs,_,_⟩ | ⟨i,j,hs,hi,hj⟩ | ⟨i,j,hs,_,hj⟩
  · exact (ht.1 i (bnd hs).1 j (bnd hs).2 hs).trans (hu.1 i (bnd hs).1 j (bnd hs).2 hs).symm
  · exact (ht.2.1 i (bnd hs).1 j (bnd hs).2 hs).trans (hu.2.1 i (bnd hs).1 j (bnd hs).2 hs).symm
  · exact (ht.2.2.1 i (bnd hs).1 j (bnd hs).2 hs).trans
      ((not_congr (or_congr ((read i).mp (ih i hi) f hf ff) ((read j).mp (ih j hj) f hf ff))).trans
        (hu.2.2.1 i (bnd hs).1 j (bnd hs).2 hs).symm)
  · refine (ht.2.2.2 i (bnd hs).1 j (bnd hs).2 hs).trans (Iff.trans ?_
      (hu.2.2.2 i (bnd hs).1 j (bnd hs).2 hs).symm)
    exact ⟨fun ⟨x,hx,g,hg,hup,h⟩ => ⟨x,hx,g,hg,hup,((read j).mp (ih j hj) g hg hup.1).mp h⟩,
      fun ⟨x,hx,g,hg,hup,h⟩ => ⟨x,hx,g,hg,hup,((read j).mp (ih j hj) g hg hup.1).mpr h⟩⟩

/-- 有界检验接受的总表在全部合法查询上给出原满足关系。 -/
theorem sft_chart_truth_l {ω b n L F X R J C T E r f : M.Domain} (hw : M.IsOmega ω)
    (p : Fb_program_d kp ω b n L F) (codes : Scode_d I ω C) (space : Fseq_space_d I ω X J)
    (chart : Sft_chart_d kp b n L F X R J C T)
    (hE : M.IsFunctionSpace I E b X) (hr : M.mem r n) (hf : M.mem f E) :
    Sft_at_d C T F r f ↔ Ssat_d I X R E F n r f := by
  obtain ⟨U,_,table⟩ := sft_table_l Z ω X R C J
  have agree := sft_chart_agree_l Z hw p chart (sft_chart_l Z hw p codes space table) hr f
    ((space f).mpr ⟨b,p.1,(hE f).mp hf⟩) (fn0_of_function_l kp ((hE f).mp hf))
  exact agree.trans (sft_at_truth_l Z codes space table (p.read_l Z hw).1 p.1 (p.read_l Z hw).2 hE hr hf)

end YesMetaZFC.SetTheory.Internal
