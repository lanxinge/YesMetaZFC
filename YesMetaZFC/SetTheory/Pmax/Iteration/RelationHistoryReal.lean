import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryCheck
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationDescentCheck
import YesMetaZFC.Model.SetTheory.Truth.CountableParameters
import YesMetaZFC.Model.SetTheory.Truth.CodedRelation
import YesMetaZFC.Model.SetTheory.Relations.BoundedInterpretation
import YesMetaZFC.Model.SetTheory.Relations.NumericFormula
import YesMetaZFC.SetTheory.Descriptive.Coding.RootedCollapse

section _merged_0_RelationHistoryBadCheck
/-! # 同一份历史核验指定根序数像以下的下降图 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}}

variable (kp : M.Models KP) in
set_predicate Il_history_bad0_d / il_history_bad0_m (S ω L C α T Q G z κ J H D W A U B i a b f) in M
    using kp, kp.1 :=
  ⟪Il_history0_d(S,ω,L,C,α,T,Q,G,z,κ,J,H,D,W,A,U,B) ∧ i ∈ α ∧
    ∃ j ∈ S, ∃ c ∈ S, ∃ X ∈ S, ∃ R ∈ S,
    It_map0_d(G,z,i,j) ∧ rd_entry0_sat_l(a,b,j) ∧ rd_entry0_sat_l(i,c,Q) ∧ Smdl0_d(c,X,R) ∧
    Il_descent0_d(ω,X,R,b,f)⟫

theorem il_history_bad0_delta_l {n} (S ω L C α T Q G z κ J H D W A U B i a b f : Term n) :
    (il_history_bad0_m S ω L C α T Q G z κ J H D W A U B i a b f).IsDelta0 := by
  refine .conj (il_history0_delta_l ..) (.conj (.mem _ _) ?_)
  iterate 4 apply Formula.IsDelta0.existsMem
  exact .conj (it_map0_delta_l ..) (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..)
    (.conj (smdl0_delta_l ..) (il_descent0_delta_l ..))))

variable (Z : M.Models ZF)
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 在已检验的历史上，窗口由指定地面元素和原根箭头给定。任何被接受的下降码都属于该窗口。 -/
theorem Il_history0_d.bad_code_l {S ω L C α T Q G z κ J H D W A U B i a b f j c X R : M.Domain}
    (hist : Il_history0_d kp S ω L C α T Q G z κ J H D W A U B)
    (iα : M.mem i α) (ji : It_map_d G z i j) (ab : Rd_entry_d a b j)
    (ic : Rd_entry_d i c Q) (m : Smdl_d I c X R) :
    Il_history_bad0_d kp S ω L C α T Q G z κ J H D W A U B i a b f ↔ Il_descent0_d ω X R b f := by
  have ⟨tr,qS,gS,_,_,_,_,_⟩ := hist
  have fn : Fn0_d α S Q := by
    obtain_dep ⟨_,_,_,_,_,_,diagram,_,_⟩ := hist
    exact diagram.1.2.1
  constructor
  · rintro ⟨_,_,_,_,c',_,X',_,R',_,_,_,ic',m',descent⟩
    have eq := (fn0_function_l kp fn).1.2 i c' c ic' ic
    subst c'
    obtain ⟨rfl,rfl⟩ := smdl_unique_l I ((smdl0_iff_l kp).mp m') m
    exact descent
  · intro descent
    have jS : M.mem j S := by
      obtain_dep ⟨r,_,e⟩ := ji
      exact (rd_entry_transitive_l tr gS e).2
    have cS := (rd_entry_transitive_l tr qS ic).2
    obtain_dep ⟨p,pc,xp⟩ := (kpair_union_l M m.1 X).mpr (.inl rfl)
    obtain_dep ⟨q,qc,rq⟩ := (kpair_union_l M m.1 R).mpr (.inr rfl)
    exact_pack ⟨hist,iα,j,jS,c,cS,X,tr p (tr c cS p pc) X xp,R,tr q (tr c cS q qc) R rq,
      it_map0_iff_l.mpr ji,ab,ic,(smdl0_iff_l kp).mpr m,descent⟩

/-- 对原编码窗口，实际坏子集与同一整条历史上接受的下降档案等价。 -/
theorem Il_history0_d.bad_window_l {S ω L C α T Q G z κ J H D W A U B i a b j c X R : M.Domain}
    (hw : M.IsOmega ω) (dc : Dc_d I ω) (hist : Il_history0_d kp S ω L C α T Q G z κ J H D W A U B)
    (iα : M.mem i α) (ji : It_map_d G z i j) (ab : Rd_entry_d a b j)
    (ic : Rd_entry_d i c Q) (m : Smdl_d I c X R) :
    ∃ E, (∀ x, M.mem x E ↔ M.mem x X ∧ Rd_entry_d x b R) ∧
      (¬ Wf_rel_d E R ↔ ∃ f, Il_history_bad0_d kp S ω L C α T Q G z κ J H D W A U B i a b f) := by
  obtain_dep ⟨E,cut,desc⟩ := il_window_descent0_l Z hw dc (X := X) (R := R) (b := b)
  exact ⟨E,cut,desc.trans (exists_congr fun _ => (hist.bad_code_l Z iα ji ab ic m).symm)⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_0_RelationHistoryBadCheck

section _merged_1_RelationHistoryReal
/-! # 坏历史的带根二值关系码 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}}

variable (kp : M.Models KP) in
set_predicate Il_bad_cols_d / il_bad_cols_m (v:22) in M using kp, kp.1 :=
  ⟪v[8] ∈ v[4] ∧ (∀ x ∈ v[8] , ⊥) ∧ rd_entry0_sat_l(v[8] ,v[21] ,v[6]) ∧ KP.succ0_sat_l(v[4] ,v[17]) ∧
    Il_history_bad0_d(v[0] ,v[1] ,v[2] ,v[3] ,v[4] ,v[5] ,v[6] ,v[7] ,v[8] ,v[9] ,v[10] ,
    v[11] ,v[12] ,v[13] ,v[14] ,v[15] ,v[16] ,v[17] ,v[18] ,v[19] ,v[20])⟫

private noncomputable def il_bad_root_m : Formula 1 23 :=
  .conj (rt_tuple0_m (fun i : Fin 22 => .bound i.castSucc) (.bound (Fin.last 22)))
    (il_bad_cols_m (fun i => .bound i.castSucc))

theorem il_bad_cols_delta_l {n} (w : Fin 22 → Term n) : (il_bad_cols_m w).IsDelta0 :=
  .conj (.mem _ _) (.conj (.forallMem _ .falsum)
    (.conj (rd_entry0_delta_l ..) (.conj (KP.succ0_delta_l ..) (il_history_bad0_delta_l ..))))

private theorem il_bad_root_delta_l : il_bad_root_m.IsDelta0 :=
  .conj (rt_tuple0_delta_l ..) (il_bad_cols_delta_l _)

private theorem il_bad_root_closed_l : il_bad_root_m.FreeClosed :=
  ⟨rt_tuple0_closed_l _ _ (fun _ => rfl) rfl,il_bad_cols_m_freeClosed _ (fun _ => rfl)⟩

private theorem il_bad_root_sat_l (kp : M.Models KP) (ρ : Env M 23) :
    Formula.satisfies ρ il_bad_root_m ↔
      Rt_tuple_d (fun i : Fin 22 => ρ.bound i.castSucc) (ρ.bound (Fin.last 22)) ∧
      Il_bad_cols_d kp (fun i => ρ.bound i.castSucc) := by
  simp only [il_bad_root_m,Formula.satisfies_conj_iff,rt_tuple0_sat_l kp.1,il_bad_cols_sat_l kp]
  rfl

attribute [local irreducible] il_bad_root_m

/-- 根记录的纯数字检验只查询载体、边和指定坐标。 -/
noncomputable def Il_bad_number_d (I : kpair_convention_l.Interpretation M) (D R o : M.Domain)
    (v : Fin 22 → M.Domain) : Prop :=
  Rr_denote_d I D R il_bad_root_m (Fin.lastCases o v)

/-- 坏历史根记录的实际数字查询程序。 -/
noncomputable def il_bad_query_m : Nr_formula 23 :=
  nr_compile_m il_bad_root_m il_bad_root_closed_l

theorem il_bad_query_l (I : kpair_convention_l.Interpretation M)
    {ω D R o : M.Domain} {v : Fin 22 → M.Domain} (sub : M.MemberSubset D ω) :
    il_bad_query_m.denote (fun x => M.mem x ω) (fun x => M.mem x D)
      (fun x y => M.PairMember I x y R) (Fin.lastCases o v) ↔ Il_bad_number_d I D R o v :=
  nr_compile_sat_l I sub il_bad_root_m il_bad_root_closed_l _

/-- 数字关系检验只读原二值实数解出的载体和边，再在这些编号上检查根记录。 -/
noncomputable def Il_bad_real_d (I : kpair_convention_l.Interpretation M) (ω b D R o : M.Domain)
    (v : Fin 22 → M.Domain) : Prop :=
  Bc_binary_d ω b ∧ Wo_read_d I ω b D R ∧ M.mem o D ∧ (∀ x, ¬ M.mem x o) ∧
    (∀ i, M.mem (v i) D) ∧ Il_bad_number_d I D R o v

noncomputable def il_bad_number_m {n} (D R o : Term n) (v : Fin 22 → Term n) : Formula 1 n :=
  rr_rel0_m il_bad_root_m D R (Fin.lastCases o v)

theorem il_bad_number_delta_l {n} (D R o : Term n) (v : Fin 22 → Term n) :
    (il_bad_number_m D R o v).IsDelta0 :=
  rr_rel0_delta_l ..

theorem il_bad_number_closed_l {n} (D R o : Term n) (v : Fin 22 → Term n)
    (d0 : D.freeSupport = []) (r0 : R.freeSupport = []) (o0 : o.freeSupport = [])
    (v0 : ∀ i, (v i).freeSupport = []) : (il_bad_number_m D R o v).FreeClosed := by
  refine rr_rel0_closed_l _ il_bad_root_closed_l D R (Fin.lastCases o v) d0 r0 ?_
  intro i
  refine Fin.lastCases (motive := fun j => (@Fin.lastCases 22 (fun _ => Term n) o v j).freeSupport = [])
    ?_ (fun j => ?_) i
  · simpa only [Fin.lastCases_last] using o0
  · simpa only [Fin.lastCases_castSucc] using v0 j

theorem il_bad_number_sat_l (ext : Extensional M) (I : kpair_convention_l.Interpretation M)
    {n} (ρ : Env M n) (D R o : Term n) (v : Fin 22 → Term n) :
    Formula.satisfies ρ (il_bad_number_m D R o v) ↔
      Il_bad_number_d I (D.eval ρ) (R.eval ρ) (o.eval ρ) (fun i => (v i).eval ρ) := by
  let t : Fin 23 → Term n := Fin.lastCases o v
  have eq : (fun i => (t i).eval ρ) = Fin.lastCases (o.eval ρ) (fun i => (v i).eval ρ) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [t,Fin.lastCases_last]
    · simp only [t,Fin.lastCases_castSucc]
  unfold il_bad_number_m Il_bad_number_d
  rw [rr_rel0_sat_l ext I _ il_bad_root_closed_l]
  exact Iff.of_eq (congrArg (Rr_denote_d I (D.eval ρ) (R.eval ρ) il_bad_root_m) eq)

/-- 在固定数字载体和边图上，成员满映射双向保持同一根检验。
    两侧只用外延性和实际 Kuratowski 配对。 -/
theorem il_bad_number_image_l {N : Structure.{u}} (ext : Extensional M) (ext' : Extensional N)
    (I : kpair_convention_l.Interpretation M) (J : kpair_convention_l.Interpretation N)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (full : ∀ x y, N.mem y (e x) ↔ ∃ z, M.mem z x ∧ e z = y)
    (D R o : M.Domain) (v : Fin 22 → M.Domain) :
    Il_bad_number_d I D R o v ↔ Il_bad_number_d J (e D) (e R) (e o) (fun i => e (v i)) := by
  let ρ : Env M 25 := ⟨Fin.cases D (Fin.cases R (Fin.cases o v)),fun _ => D⟩
  let t : Fin 22 → Term 25 := fun i => .bound i.succ.succ.succ
  exact (il_bad_number_sat_l ext I ρ (.bound 0) (.bound 1) (.bound 2) t).symm.trans
    ((delta0_image_l e inj full (il_bad_number_delta_l (.bound 0) (.bound 1) (.bound 2) t) ρ).trans
      (il_bad_number_sat_l ext' J (image_env_l e ρ) (.bound 0) (.bound 1) (.bound 2) t))

variable (Z : M.Models ZF)
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 给定原根及确切的末阶段，实际坏窗口的下降图进入同一份待编码的根记录。 -/
theorem Il_history0_d.bad_cols_l {S ω L C α T Q G z κ J H D W A U B i a b j c X R c₀ : M.Domain}
    (hw : M.IsOmega ω) (dc : Dc_d I ω) (hist : Il_history0_d kp S ω L C α T Q G z κ J H D W A U B)
    (zα : M.mem z α) (zero : ∀ x, ¬ M.mem x z) (root : Rd_entry_d z c₀ Q) (last : M.SuccessorOf α i)
    (ji : LargeCardinal.It_map_d G z i j) (ab : Rd_entry_d a b j) (ic : Rd_entry_d i c Q) (m : Smdl_d I c X R) :
    ∃ E, (∀ x, M.mem x E ↔ M.mem x X ∧ Rd_entry_d x b R) ∧
      (¬ Wf_rel_d E R ↔ ∃ f, Il_bad_cols_d kp
        (fun k => [S,ω,L,C,α,T,Q,G,z,κ,J,H,D,W,A,U,B,i,a,b,f,c₀].get k)) := by
  obtain_dep ⟨E,cut,bad⟩ := hist.bad_window_l Z hw dc last.predecessor_mem ji ab ic m
  exact ⟨E,cut,bad.trans (exists_congr fun _ => ⟨fun h => ⟨zα,zero,root,last,h⟩,fun h => h.2.2.2.2⟩)⟩

/-- 一旦给出了实际传递同构，数字检验恰好读出同一根记录与其中的坏历史。
    读法不对原迭代的模型成员关系附加良基性。 -/
theorem il_bad_real_check_l (k : M.Models KP) {D R B F o p : M.Domain} {v w : Fin 22 → M.Domain}
    (oD : M.mem o D)
    (iso : Wc_iso_d D R B F) (root : Rd_entry_d o p F) (edge : ∀ i, Rd_entry_d (v i) (w i) F) :
    Il_bad_number_d (kp_pair_l k) D R o v ↔ Rt_tuple_d w p ∧ Il_bad_cols_d k w := by
  have eg : ∀ i, Rd_entry_d (Fin.lastCases o v i) (Fin.lastCases p w i) F := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.lastCases_last] using root
    · simpa only [Fin.lastCases_castSucc] using edge j
  refine (wc_delta_denote_l k p ⟨o,oD⟩ iso _ _ eg il_bad_root_m il_bad_root_closed_l
    il_bad_root_delta_l).trans ?_
  simpa only [Fin.lastCases_last,Fin.lastCases_castSucc] using
    (il_bad_root_sat_l k (⟨Fin.lastCases p w,fun _ => p⟩ : Env M 23))

variable (ZC : M.Models ZFC)
local_alias "Z'" => ZFC.models_zf_l ZC
local_alias "kp'" => ZF.modelsKP (ZFC.models_zf_l ZC)
local_alias "I'" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))

/-- 从通过统一检验的实际历史构造单一实数。固定传递参数逐点保留，其他档案先取可数副本，
    再与所有列一起编码；同一个实数的数字关系检验成功。 -/
theorem il_bad_history_real_l {ω A U p₀ : M.Domain} (hw : M.IsOmega ω)
    (trU : M.TransitiveSet U) (trA : M.TransitiveSet A) (sizeA : M.CardinalLessOrEqual I' A ω)
    (aU : M.MemberSubset A U) {v : Fin 22 → M.Domain} (vU : ∀ i, M.mem (v i) U)
    (pU : M.mem p₀ U) (tuple : Rt_tuple_d v p₀) (hist : Il_bad_cols_d kp' v) :
    ∃ (b p B D R F o j : M.Domain) (w s : Fin 22 → M.Domain),
      M.CardinalLessOrEqual I' B ω ∧ M.MemberSubset A B ∧
      Rc_read_d I' ω b p ∧ Wc_iso_d D R B F ∧ Rd_entry_d o p F ∧
      Rt_tuple_d w p ∧ Il_bad_cols_d kp' w ∧ (∀ i, Rd_entry_d (s i) (w i) F) ∧
      (∀ i, M.mem (v i) A → w i = v i) ∧ Il_bad_real_d I' ω b D R o s ∧
      M.IsSetInjectionFromTo I' j B U ∧
      ∀ x y a b, Rd_entry_d x a j → Rd_entry_d y b j → (M.mem x y ↔ M.mem a b) := by
  have packed : ∀ i, M.mem (Fin.lastCases p₀ v i) U := by
    intro i
    exact Fin.lastCases (by simpa only [Fin.lastCases_last] using pU)
      (fun k => by simpa only [Fin.lastCases_castSucc] using vU k) i
  obtain_dep ⟨B,j,u,trB,sizeB,sub,inside,fix,inj,mem,_,_,preserve⟩ :=
    sc_countable_params_l ZC hw trU ⟨p₀,pU⟩ trA sizeA aU (Fin.lastCases p₀ v) packed
  let q : M.Domain := u (Fin.last 22)
  let w : Fin 22 → M.Domain := fun i => u i.castSucc
  have sat := (il_bad_root_sat_l kp' (⟨Fin.lastCases p₀ v,fun _ => ω⟩ : Env M 23)).mpr (by
    simpa only [Fin.lastCases_last,Fin.lastCases_castSucc] using
      (show Rt_tuple_d v p₀ ∧ Il_bad_cols_d kp' v from ⟨tuple,hist⟩))
  obtain_dep ⟨record,check⟩ := (il_bad_root_sat_l kp' (⟨u,fun _ => ω⟩ : Env M 23)).mp
    ((preserve il_bad_root_m il_bad_root_closed_l il_bad_root_delta_l).mpr sat)
  obtain_dep ⟨b,o,D,R,F,binary,ow,zero,read,iso,oq⟩ :=
    rc_read_on_l Z' hw trB (inside (Fin.last 22)) sizeB
  have oD := (iso.function.bound_l oq).1
  obtain_dep ⟨s,entries⟩ := Classical.axiomOfChoice (fun i : Fin 22 => iso.onto (w i) (inside i.castSucc))
  have test := (il_bad_real_check_l kp' oD iso oq (fun i => (entries i).2)).mpr ⟨record,check⟩
  refine_pack ⟨b,q,B,D,R,F,o,j,w,s,sizeB,sub,⟨binary,o,D,R,B,F,ow,zero,read,iso,oq⟩,iso,oq,record,check,
    fun i => (entries i).2,fun i hi => ?_,⟨binary,read,oD,zero,fun i => (entries i).1,test⟩,inj,mem⟩
  exact fix i.castSucc (by simpa only [Fin.lastCases_castSucc] using hi) |>.trans (Fin.lastCases_castSucc i)

end YesMetaZFC.SetTheory.Pmax
end _merged_1_RelationHistoryReal
