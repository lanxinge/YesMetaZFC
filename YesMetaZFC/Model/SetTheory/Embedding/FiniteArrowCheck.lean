import YesMetaZFC.Model.SetTheory.Internal.SmallSkolemSyntax
import YesMetaZFC.SetTheory.Card.FiniteSequenceSyntax
import YesMetaZFC.Model.SetTheory.Embedding.FiniteTruthTable
import YesMetaZFC.SetTheory.Card.FiniteSequenceRecursion
import YesMetaZFC.SetTheory.CumulativeClosure

section _merged_0_FiniteAssignmentCheck
/-! # 全内部有限赋值域的有界检验 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

variable (hE : Extensional M) in
set_predicate Sft_fseq_d / sft_fseq_m (ω X J) in M using hE :=
  ⟪(∃ o ∈ J, num0_sat_l[0] (o)) ∧ (∀ f ∈ J, ∃ n ∈ ω, Fn0_d(n,X,f)) ∧
    ∀ n ∈ ω, ∀ m ∈ ω, KP.succ0_sat_l(m,n) → ∀ f ∈ J, Fn0_d(n,X,f) →
      ∀ x ∈ X, ∃ g ∈ J, Fn0_d(m,X,g) ∧ f ⊆ g ∧ rd_entry0_sat_l(n,x,g)⟫

theorem sft_fseq_delta_l {m} (ω X J : Term m) : (sft_fseq_m ω X J).IsDelta0 :=
  .conj (.existsMem _ (num0_delta_l 0 _))
    (.conj (.forallMem _ (.existsMem _ (fn0_delta_l ..)))
      (.forallMem _ (.forallMem _ (.imp (KP.succ0_delta_l ..)
        (.forallMem _ (.imp (fn0_delta_l ..) (.forallMem _ (.existsMem _
          (.conj (fn0_delta_l ..) (.conj (.atom _ _ _) (rd_entry0_delta_l ..)))))))))))

variable (Z : M.Models ZF)
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 只检查空赋值、类型和一步追加，即可恢复整个内部有限赋值域。 -/
theorem sft_fseq_iff_l {ω X J : M.Domain} (hw : M.IsOmega ω) :
    Sft_fseq_d ω X J ↔ Fseq_space_d I ω X J := by
  constructor
  · rintro ⟨⟨o,oj,empty⟩,typed,step⟩
    let ρ : Env M 2 := ⟨Fin.cases X (fun _ => J),fun _ => X⟩
    let φ : UnarySchema 2 := {
      code := closedₛ .forallE (.imp (fn0_m (.bound 1) (.bound 2) .newest) (.mem .newest (.bound 3))) }
    have spec n : φ.denote ρ n ↔ ∀ f, Fn0_d n X f → M.mem f J := by
      simp only [φ,schema_eval,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,
        fn0_sat_l Z.1,Formula.satisfies_mem_iff]
      rfl
    have all n (nw : M.mem n ω) : φ.denote ρ n := by
      obtain_dep ⟨D,bad⟩ := ZF.separation_exists_d Z φ.neg ρ n
      refine ((hw.isOrdinal kp).mem nw).inductionWithin (fun m => φ.denote ρ m) ⟨D,?_⟩ ?_
      · intro m
        simpa only [UnarySchema.neg,schema_eval,Formula.satisfies_neg_iff] using bad m
      · intro m _ hm ih
        apply (spec m).mpr
        intro f ff
        by_cases ne : ∃ i, M.mem i m
        · have mw := hm.elim (fun e => e ▸ nw) (fun h => hw.transitive kp n nw m h)
          obtain_dep ⟨l,lw,sl⟩ := hw.exists_predecessor_of_mem_of_nonempty Z mw ne
          obtain_dep ⟨p,cut⟩ := ZF.exists_restriction Z I f l
          have sub : M.MemberSubset l m := fun _ h => (sl _).mpr (.inl h)
          have pp := fn0_of_function_l kp (cut.isSetFunctionFromTo (fn0_function_l kp ff) sub)
          have pj := (spec l).mp (ih l sl.predecessor_mem) p pp
          obtain_dep ⟨x,hx,lx⟩ := ff.2.1 l sl.predecessor_mem
          obtain_dep ⟨g,gj,gg,pg,lg⟩ := step l lw m mw sl p pj pp x hx
          have graph i y (iy : Rd_entry_d i y f) : Rd_entry_d i y g := by
            rcases (sl i).mp (ff.bound_l iy).1 with il | eq
            · obtain_dep ⟨q,hq,hp⟩ := (cut.2 i y).mpr ⟨il,iy⟩
              exact ⟨q,hq,pg q hp⟩
            · have e := Z.1.eq_of_same_members i l eq
              subst i
              exact ff.2.2 l sl.predecessor_mem y (ff.bound_l iy).2 x hx iy lx ▸ lg
          have eq := Structure.IsSetRelation.eq_of_pairMember_iff Z.1
            (fn0_function_l kp ff).1.1 (fn0_function_l kp gg).1.1 fun i y =>
            ⟨graph i y,fun iy => by
              obtain_dep ⟨x,hx,ix⟩ := ff.2.1 i (gg.bound_l iy).1
              exact gg.2.2 i (gg.bound_l iy).1 x hx y (gg.bound_l iy).2 (graph i x ix) iy ▸ ix⟩
          exact eq.symm ▸ gj
        · have eq := Z.1.eq_of_same_members f o fun x =>
            iff_of_false (fun h => (ff.1 x h).elim fun i hi => ne ⟨i,hi.1⟩) (empty x)
          exact eq.symm ▸ oj
    intro f
    exact ⟨fun hf => (typed f hf).imp fun n h => ⟨h.1,fn0_function_l kp h.2⟩,
      fun ⟨n,nw,h⟩ => (spec n).mp (all n nw) f (fn0_of_function_l kp h)⟩
  · intro Jf
    obtain_dep ⟨o,zero,ow⟩ := hw.1.1
    have e := Structure.IsSequenceOfLength.empty I zero
    have ofn : M.IsSetFunctionFromTo I o o X := ⟨e.2.1,e.2.2,fun i h => (zero i h).elim⟩
    refine ⟨⟨o,(Jf o).mpr ⟨o,ow,ofn⟩,zero⟩,fun f hf => ((Jf f).mp hf).imp fun n hn =>
      ⟨hn.1,fn0_of_function_l kp hn.2⟩,?_⟩
    intro n nw m mw s f _ ff x hx
    have fn := fn0_function_l kp ff
    obtain_dep ⟨g,hg,entries⟩ := Structure.IsSequenceOfLength.exists_append (value := x) kp I
      ⟨(hw.isOrdinal kp).mem nw,fn.1,fn.2.1⟩ ((hw.isOrdinal kp).mem mw) s
    have gf : M.IsSetFunctionFromTo I g m X := ⟨hg.2.1,hg.2.2,fun i hi => by
      rcases (s i).mp hi with h | eq
      · obtain_dep ⟨y,hy,iy⟩ := fn.2.2 i h
        exact ⟨y,hy,(entries i y).mpr (.inl iy)⟩
      · have e := Z.1.eq_of_same_members i n eq
        exact ⟨x,hx,(entries i x).mpr (.inr ⟨e,rfl⟩)⟩⟩
    refine ⟨g,(Jf g).mpr ⟨m,mw,gf⟩,fn0_of_function_l kp gf,?_,
      (entries n x).mpr (.inr ⟨rfl,rfl⟩)⟩
    intro p hp
    obtain_dep ⟨i,y,hp₀⟩ := fn.1.1 p hp
    obtain_dep ⟨q,hq,h⟩ := (entries i y).mpr (.inl ⟨p,hp₀,hp⟩)
    exact (I).unique hq hp₀ ▸ h

end YesMetaZFC.SetTheory.Internal
end _merged_0_FiniteAssignmentCheck

section _merged_1_FiniteTruthCheck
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
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 真实总表在每一行读取原内部求值。 -/
theorem sft_at_truth_l {ω X R C J T b n F E r f : M.Domain}
    (codes : Scode_d I ω C) (space : Fseq_space_d I ω X J)
    (table : ∀ a s, Rd_entry_d a s T ↔ M.mem a C ∧ M.mem s J ∧ Sft_query_d I ω X R a s)
    (hF : Sfm_d I ω n F) (bω : M.mem b ω) (bound : Sbound_d I F b)
    (hE : M.IsFunctionSpace I E b X) (hr : M.mem r n) (hf : M.mem f E) :
    Sft_at_d C T F r f ↔ Ssat_d I X R E F n r f := by
  obtain_dep ⟨a,ha⟩ := (I).total F r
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
  obtain_dep ⟨prog,bound⟩ := p.read_l Z hw
  obtain_dep ⟨E,hE⟩ := ZF.exists_functionSpace Z I b X
  obtain_dep ⟨H,ev⟩ := seval_exists_l I Z X R E F prog.2.1.1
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
    obtain_dep ⟨hi,hj⟩ := (prog.2.2 r c rc).refs_l I kp hs
    exact (atRow hr hf).trans ((ssat_nor_l I Z prog ev rc hs hfe).trans
      (not_congr (or_congr (atRow (prev hi) hf).symm (atRow (prev hj) hf).symm)))
  · intro i hi j _ hs
    have hj := (prog.2.2 r c rc).refs_l I kp hs |>.2
    refine (atRow hr hf).trans ((ssat_exists_l I Z prog ev rc hs hfe).trans ⟨?_,?_⟩)
    · rintro ⟨x,g,hx,hg,ht⟩
      have up := (se_update0_l kp hf hi hx).mpr hg
      exact_pack ⟨x,hx,g,(space g).mpr ⟨b,p.1,fn0_function_l kp up.1⟩,up,(atRow (prev hj) up.1).mpr ht⟩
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
  obtain_dep ⟨c,hc,rc⟩ := p.2.2.1.2.1 r hr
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
  obtain_dep ⟨U,_,table⟩ := sft_table_l Z ω X R C J
  have agree := sft_chart_agree_l Z hw p chart (sft_chart_l Z hw p codes space table) hr f
    ((space f).mpr ⟨b,p.1,(hE f).mp hf⟩) (fn0_of_function_l kp ((hE f).mp hf))
  exact agree.trans (sft_at_truth_l Z codes space table (p.read_l Z hw).1 p.1 (p.read_l Z hw).2 hE hr hf)

end YesMetaZFC.SetTheory.Internal
end _merged_1_FiniteTruthCheck

section _merged_2_FiniteArrowCheck
/-! # 用两张总真值表核验原初等箭头 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

set_predicate Sft_test_d / sft_test_m (b n F X Y j J K C T U) in M :=
  ⟪∀ r ∈ n, ∀ f ∈ J, ∀ g ∈ K, Fn0_d(b,X,f) → Cp0_d(b,X,Y,f,j,g) →
    (Sft_at_d(C,T,F,r,f) ↔ Sft_at_d(C,U,F,r,g))⟫

theorem sft_test_delta_l {m} (b n F X Y j J K C T U : Term m) :
    (sft_test_m b n F X Y j J K C T U).IsDelta0 :=
  .forallMem _ (.forallMem _ (.forallMem _ (.imp (fn0_delta_l ..) (.imp (cp0_delta_l ..)
    (.iff (sft_at_delta_l ..) (sft_at_delta_l ..))))))

variable (kp : M.Models KP) in
set_predicate Sft_arrow_d / sft_arrow_m (ω L C X R Y S j J K T U) in M using kp, kp.1 :=
  ⟪Sft_fseq_d(ω,X,J) ∧ Sft_fseq_d(ω,Y,K) ∧ Fn0_d(X,Y,j) ∧
    (∀ p ∈ T, ∃ a ∈ C, ∃ f ∈ J, kpair0_sat_l(p,a,f)) ∧
    (∀ p ∈ U, ∃ a ∈ C, ∃ g ∈ K, kpair0_sat_l(p,a,g)) ∧
    (∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ Y, rd_entry0_sat_l(x,z,j) → rd_entry0_sat_l(y,z,j) →
      Formula.satisfies_extensionalEq_iff_eq(x,y)) ∧
    ∀ a ∈ C, ∀ p ∈ a, ∀ F ∈ p, ∀ b ∈ ω, ∀ n ∈ ω,
      Fb_program_d(ω,b,n,L,F) →
      Sft_chart_d(b,n,L,F,X,R,J,C,T) ∧ Sft_chart_d(b,n,L,F,Y,S,K,C,U) ∧
      Sft_test_d(b,n,F,X,Y,j,J,K,C,T,U)⟫

theorem sft_arrow_delta_l {m} (ω L C X R Y S j J K T U : Term m) :
    (sft_arrow_m ω L C X R Y S j J K T U).IsDelta0 := by
  refine .conj (sft_fseq_delta_l ..) (.conj (sft_fseq_delta_l ..) ?_)
  refine .conj (fn0_delta_l ..) (.conj (.forallMem _ (.existsMem _ (.existsMem _ (kpair0_delta_l ..))))
    (.conj (.forallMem _ (.existsMem _ (.existsMem _ (kpair0_delta_l ..)))) ?_))
  exact .conj
    (.forallMem _ (.forallMem _ (.forallMem _
      (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (.atom _ _ _))))))
    (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _
      (.imp (fb_program_delta_l ..) (.conj (sft_chart_delta_l ..)
        (.conj (sft_chart_delta_l ..) (sft_test_delta_l ..)))))))))

variable (Z : M.Models ZF)
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 从给定的候选表和实际字母表恢复原初等图。 -/
theorem Sft_arrow_d.read_l {ω c d P L C X R Y S j J K T U : M.Domain} (hw : M.IsOmega ω)
    (prod : M.IsCartesianProduct I P ω ω) (ops : M.IsCartesianProduct I L ω P)
    (codes : Scode_d I ω C) (src : Smdl_d I c X R) (dst : Smdl_d I d Y S)
    (h : Sft_arrow_d kp ω L C X R Y S j J K T U) : Smap_d I ω c d X Y j := by
  obtain_dep ⟨jt,kt,fn,_,_,inj,check⟩ := h
  apply (smap_finite_iff_l Z hw src dst).mpr
  have hJ := (sft_fseq_iff_l Z hw).mp jt
  have hK := (sft_fseq_iff_l Z hw).mp kt
  refine ⟨⟨fn0_function_l kp fn,fun x y z xz yz =>
    inj x (fn.bound_l xz).1 y (fn.bound_l yz).1 z (fn.bound_l xz).2 xz yz⟩,?_⟩
  intro b n F E D bw prog bnd hE hD r hr f g fe gd a
  have fl : M.IsSetFunctionFromTo I F n L := ⟨prog.2.1.2.1,prog.2.1.2.2,fun i hi => by
    obtain_dep ⟨v,iv⟩ := (prog.2.1.2.2 i).mp hi
    exact ⟨v,sfm_node_mem_l I Z hw prod ops (hw.transitive kp n prog.1 i hi) (prog.2.2 i v iv),iv⟩⟩
  have p := fb_program_of_l kp prog bw bnd (fn0_of_function_l kp fl)
  obtain_dep ⟨k,hk⟩ := (I).total F r
  have kc := (codes k).mpr ⟨n,F,r,hk,prog,hr⟩
  obtain_dep ⟨q,qk,Fq⟩ := (kpair_union_l M hk F).mpr (.inl rfl)
  obtain_dep ⟨t,u,cmp⟩ := check k kc q qk F Fq b bw n prog.1 p
  have ff := fn0_of_function_l kp ((hE f).mp fe)
  have gg := fn0_of_function_l kp ((hD g).mp gd)
  have fp := (hJ f).mpr ⟨b,bw,(hE f).mp fe⟩
  have gp := (hK g).mpr ⟨b,bw,(hD g).mp gd⟩
  have cp := (smf_assignment_l Z ff fn gg).mp a
  exact (sft_chart_truth_l Z hw p codes hJ t hE hr fe).symm.trans
    ((cmp r hr f fp g gp ff cp).trans (sft_chart_truth_l Z hw p codes hK u hD hr gd))

/-- 给定初等图，两张实际赋值真值表覆盖所有内部程序，无需给行载体预先编号。 -/
theorem smap_chart_exists_l {ω c d L C X R Y S j : M.Domain} (hw : M.IsOmega ω)
    (codes : Scode_d I ω C) (src : Smdl_d I c X R) (dst : Smdl_d I d Y S)
    (h : Smap_d I ω c d X Y j) : ∃ J K T U, Sft_arrow_d kp ω L C X R Y S j J K T U := by
  obtain_dep ⟨inj,agree⟩ := (smap_finite_iff_l Z hw src dst).mp h
  obtain_dep ⟨J,hJ⟩ := ZF.fseq_space_exists_l I Z hw X
  obtain_dep ⟨K,hK⟩ := ZF.fseq_space_exists_l I Z hw Y
  obtain_dep ⟨T,tBound,tRead⟩ := sft_table_l Z ω X R C J
  obtain_dep ⟨U,uBound,uRead⟩ := sft_table_l Z ω Y S C K
  let fn := fn0_of_function_l kp inj.1
  refine_pack ⟨J,K,T,U,(sft_fseq_iff_l Z hw).mpr hJ,(sft_fseq_iff_l Z hw).mpr hK,fn,tBound,uBound,
    fun x _ y _ z _ => inj.2 x y z,fun _ _ _ _ F _ b _ n _ p => ?_⟩
  refine ⟨sft_chart_l Z hw p codes hJ tRead,sft_chart_l Z hw p codes hK uRead,?_⟩
  obtain_dep ⟨prog,bnd⟩ := p.read_l Z hw
  obtain_dep ⟨E,hE⟩ := ZF.exists_functionSpace Z I b X
  obtain_dep ⟨D,hD⟩ := ZF.exists_functionSpace Z I b Y
  intro r hr f _ g _ hf cp
  have fe := (hE f).mpr (fn0_function_l kp hf)
  have gd := (hD g).mpr (fn0_function_l kp cp.1)
  have a := (smf_assignment_l Z hf fn cp.1).mpr cp
  exact (sft_at_truth_l Z codes hJ tRead prog p.1 bnd hE hr fe).trans
    ((agree p.1 prog bnd hE hD r hr f g fe gd a).trans
      (sft_at_truth_l Z codes hK uRead prog p.1 bnd hD hr gd).symm)

/-- 行载体可数时，同一真值档案的赋值域及真值关系均可数。 -/
theorem smap_chart_iff_l {ω c d P L C X R Y S j : M.Domain} (hw : M.IsOmega ω)
    (prod : M.IsCartesianProduct I P ω ω) (ops : M.IsCartesianProduct I L ω P)
    (codes : Scode_d I ω C) (src : Smdl_d I c X R) (dst : Smdl_d I d Y S)
    (sizeX : M.CardinalLessOrEqual I X ω) (sizeY : M.CardinalLessOrEqual I Y ω) :
    Smap_d I ω c d X Y j ↔ ∃ J K T U,
      M.CardinalLessOrEqual I J ω ∧ M.CardinalLessOrEqual I K ω ∧
      M.CardinalLessOrEqual I T ω ∧ M.CardinalLessOrEqual I U ω ∧
      Sft_arrow_d kp ω L C X R Y S j J K T U := by
  constructor
  · intro h
    obtain_dep ⟨J,K,T,U,hcert⟩ := smap_chart_exists_l Z hw (L := L) codes src dst h
    have jSmall := ZF.countable_fseq_l I Z hw sizeX ((sft_fseq_iff_l Z hw).mp hcert.1)
    have kSmall := ZF.countable_fseq_l I Z hw sizeY ((sft_fseq_iff_l Z hw).mp hcert.2.1)
    have small {J T : M.Domain} (size : M.CardinalLessOrEqual I J ω)
        (bound : ∀ p, M.mem p T → ∃ a, M.mem a C ∧ ∃ b, M.mem b J ∧ KPair_d M p a b) :
        M.CardinalLessOrEqual I T ω := by
      obtain_dep ⟨D,prod⟩ := KP.kprod_exists_l kp C J
      obtain_dep ⟨f,fi⟩ := ZF.countable_product_l I Z hw (scode_countable_l I Z hw codes) size prod
      obtain_dep ⟨g,gi⟩ := ZF.exists_inclusionInjection Z I (fun p pT => (prod p).mpr (bound p pT))
      exact ZF.exists_compositionInjection Z I gi fi
    exact_pack ⟨J,K,T,U,jSmall,kSmall,small jSmall hcert.2.2.2.1,small kSmall hcert.2.2.2.2.1,hcert⟩
  · rintro ⟨J,K,T,U,_,_,_,_,check⟩
    exact check.read_l Z hw prod ops codes src dst

/-- 完整赋值域及真值关系的实际秩由同一层中的原载体和程序码给出。 -/
theorem Sft_arrow_d.rank_l {ω L C X R Y S j J K T U ν V : M.Domain} (hw : M.IsOmega ω)
    (lim : M.IsLimitOrdinal ν) (rank : V_d I ν V) (wV : M.mem ω V) (cV : M.mem C V)
    (xV : M.mem X V) (yV : M.mem Y V) (h : Sft_arrow_d kp ω L C X R Y S j J K T U) :
    M.mem J V ∧ M.mem K V ∧ M.mem T V ∧ M.mem U V := by
  obtain_dep ⟨js,ks,_,t,u,_,_⟩ := h
  have jV := ZF.v_fseq_mem_l I Z rank lim hw wV xV ((sft_fseq_iff_l Z hw).mp js)
  have kV := ZF.v_fseq_mem_l I Z rank lim hw wV yV ((sft_fseq_iff_l Z hw).mp ks)
  obtain_dep ⟨A,AV,cA,jA⟩ := v_joint_bound_l I rank cV jV
  obtain_dep ⟨B,BV,cB,kB⟩ := v_joint_bound_l I rank cV kV
  exact ⟨jV,kV,v_relation_mem_l I rank lim AV (fun p hp => by
    obtain_dep ⟨a,aC,b,bJ,ab⟩ := t p hp
    exact ⟨a,cA a aC,b,jA b bJ,ab⟩),v_relation_mem_l I rank lim BV (fun p hp => by
    obtain_dep ⟨a,aC,b,bK,ab⟩ := u p hp
    exact ⟨a,cB a aC,b,kB b bK,ab⟩)⟩

end YesMetaZFC.SetTheory.Internal
end _merged_2_FiniteArrowCheck
