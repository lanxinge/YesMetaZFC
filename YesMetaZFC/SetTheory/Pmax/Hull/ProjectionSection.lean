import YesMetaZFC.SetTheory.Pmax.Hull.ProjectionSyntax
import YesMetaZFC.SetTheory.Descriptive.Tree.TreeWellFounded

/-! # 固定实数的实际前缀截面 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Descriptive
universe u
variable {M : Structure.{u}}

/-- 树的向下封闭只需逐个长度检查，无须把全部有限列的集合列为参数。 -/
set_predicate Mh_tree_d / mh_tree_m (ω Q T) in M :=
  ⟪∀ s ∈ T, ∃ n ∈ ω, Fn0_d(n,Q,s) ∧ ∀ m ∈ n, ∃ t ∈ T, Fn0_d(m,Q,t) ∧ t ⊆ s⟫

theorem mh_tree_delta_l {n} (ω Q T : Term n) : (mh_tree_m ω Q T).IsDelta0 :=
  .forallMem _ (.existsMem _ (.conj (fn0_delta_l ..)
    (.forallMem _ (.existsMem _ (.conj (fn0_delta_l ..) (.atom ..))))))

/-- 整棵树的一条枝由每个长度上的实际前缀认证。 -/
set_predicate Mh_path_d / mh_path_m (ω Q T q) in M :=
  ⟪Fn0_d(ω,Q,q) ∧ ∀ n ∈ ω, ∃ s ∈ T, Fn0_d(n,Q,s) ∧ s ⊆ q⟫

theorem mh_path_delta_l {n} (ω Q T q : Term n) : (mh_path_m ω Q T q).IsDelta0 :=
  .conj (fn0_delta_l ..) (.forallMem _ (.existsMem _ (.conj (fn0_delta_l ..) (.atom ..))))

set_predicate Mh_section_d / mh_section_m (ω Q T x C) in M :=
  ⟪C ⊆ T ∧ ∀ s ∈ T, s ∈ C ↔ ∃ n ∈ ω, Fn0_d(n,Q,s) ∧ Mh_match_d(n,ω,Q,x,s)⟫

theorem mh_section_delta_l {n} (ω Q T x C : Term n) : (mh_section_m ω Q T x C).IsDelta0 :=
  .conj (.atom ..) (.forallMem _ (.iff (.mem ..) (.existsMem _ (.conj (fn0_delta_l ..) (mh_match_delta_l ..)))))

variable (Z : M.Models ZF)
local notation "kp" => ZF.modelsKP Z
local notation "I" => kp_pair_l kp

theorem mh_path_iff_l {ω Q T F q : M.Domain} (hw : M.IsOmega ω) (space : Fseq_space_d I ω Q F) :
    Mh_path_d ω Q T q ↔ M.IsSetFunctionFromTo I q ω Q ∧ Branch_d F T q := by
  constructor
  · rintro ⟨fn,pre⟩
    have fq := fn0_function_l kp fn
    refine ⟨fq,(tree_branch_l I Z hw space fq).mpr fun n hn => ?_⟩
    obtain ⟨s,st,fs,sq⟩ := pre n hn
    exact ⟨s,st,(ds_restrict_iff_l I (fn0_function_l kp fs) fq.1).mpr sq⟩
  · rintro ⟨fq,br⟩
    refine ⟨fn0_of_function_l kp fq,fun n hn => ?_⟩
    obtain ⟨s,st,cut⟩ := (tree_branch_l I Z hw space fq).mp br n hn
    have fs := cut.isSetFunctionFromTo fq (hw.transitive kp n hn)
    exact ⟨s,st,fn0_of_function_l kp fs,(ds_restrict_iff_l I fs fq.1).mp cut⟩

theorem mh_tree_iff_l {ω Q F T : M.Domain} (hw : M.IsOmega ω) (space : Fseq_space_d I ω Q F) :
    Mh_tree_d ω Q T ↔ Tree_d F T := by
  constructor
  · intro tr
    have inside s (hs : M.mem s T) : M.mem s F := by
      obtain ⟨n,hn,fn,_⟩ := tr s hs
      exact (space s).mpr ⟨n,hn,fn0_function_l kp fn⟩
    refine ⟨inside,fun s hs t ht sub => ?_⟩
    obtain ⟨n,hn,fs,short⟩ := tr s hs
    obtain ⟨m,hm,ft⟩ := (space t).mp ht
    have fs' := fn0_function_l kp fs
    have mn : M.MemberSubset m n := fun i hi => by
      obtain ⟨a,_,p,hp,pt⟩ := ft.2.2 i hi
      exact fs'.input_mem_of_pairMember ⟨p,hp,sub p pt⟩
    rcases (hw.isOrdinal kp).wellOrder.linear.compare m hm n hn with eq | lt | gt
    · have eq := Z.1.eq_of_same_members m n eq
      have cut := (ds_restrict_iff_l I (eq ▸ ft : M.IsSetFunctionFromTo I t n Q) fs'.1).mpr sub
      have own := (ds_restrict_iff_l I fs' fs'.1).mpr (fun _ h => h)
      exact (cut.eq Z.1 own).symm ▸ hs
    · obtain ⟨p,hp,fp,ps⟩ := short m lt
      have a := (ds_restrict_iff_l I ft fs'.1).mpr sub
      have b := (ds_restrict_iff_l I (fn0_function_l kp fp) fs'.1).mpr ps
      exact (a.eq Z.1 b).symm ▸ hp
    · exact (KP.mem_irrefl_d kp n (mn n gt)).elim
  · intro tree s hs
    obtain ⟨n,hn,fs⟩ := (space s).mp (tree.1 s hs)
    refine ⟨n,hn,fn0_of_function_l kp fs,fun m mn => ?_⟩
    obtain ⟨t,cut⟩ := ZF.exists_restriction Z I s m
    have ft := cut.isSetFunctionFromTo fs ((hw.members_areOrdinals kp n hn).transitive.memberSubset mn)
    have sub := (ds_restrict_iff_l I ft fs.1).mp cut
    exact ⟨t,tree.2 s hs t ((space t).mpr ⟨m,hw.transitive kp n hn m mn,ft⟩) sub,fn0_of_function_l kp ft,sub⟩

include Z in
/-- 缩短函数图只保留已有坐标，读出的首坐标不变。 -/
private theorem mh_match_restrict_l {ω Q x n m s t : M.Domain}
    (ft : Fn0_d m Q t) (fs : Fn0_d n Q s) (sub : M.MemberSubset t s)
    (mch : Mh_match_d n ω Q x s) : Mh_match_d m ω Q x t := by
  intro i im a aw ia
  obtain ⟨b,_,ib⟩ := ft.2.1 i im
  have is : Rd_entry_d i b s := ib.elim fun p hp => ⟨p,hp.1,sub p hp.2⟩
  obtain ⟨p,pQ,ip,u,up,v,vu,pair⟩ := mch i (fs.bound_l is).1 a aw ia
  exact ⟨p,pQ,(fn0_function_l kp fs).1.2 i b p is ip ▸ ib,u,up,v,vu,pair⟩

theorem mh_section_exists_l (ext : Extensional M) (sep : Sep_schema_d M)
    (ω Q T x : M.Domain) : ∃ C, Mh_section_d ω Q T x C := by
  let ρ : Env M 3 := ⟨fun i => [ω,Q,x].get i,fun _ => ω⟩
  let φ : UnarySchema 3 := {
    code := closedₛ Formula.existsMem (.bound 1) (.conj (fn0_m .newest (.bound 3) (.bound 1))
      (mh_match_m .newest (.bound 2) (.bound 3) (.bound 4) (.bound 1))) }
  obtain ⟨C,h⟩ := sep φ ρ T
  have read s : φ.denote ρ s ↔ ∃ n, M.mem n ω ∧ Fn0_d n Q s ∧ Mh_match_d n ω Q x s := by
    simp only [φ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      fn0_sat_l ext,mh_match_sat_l ext]
    rfl
  exact ⟨C,fun s hs => ((h s).mp hs).1,fun s st => (h s).trans ((and_iff_right st).trans (read s))⟩

theorem Mh_section_d.tree_l {ω Q F T x C : M.Domain}
    (space : Fseq_space_d I ω Q F) (tree : Tree_d F T) (sec : Mh_section_d ω Q T x C) :
    Tree_d F C := by
  refine ⟨fun s hs => tree.1 s (sec.1 s hs),fun s hs t ht sub => ?_⟩
  have st := sec.1 s hs
  have tt := tree.2 s st t ht sub
  obtain ⟨n,_,fs,hs⟩ := (sec.2 s st).mp hs
  obtain ⟨m,hm,ft⟩ := (space t).mp ht
  have ft₀ := fn0_of_function_l kp ft
  exact (sec.2 t tt).mpr ⟨m,hm,ft₀,mh_match_restrict_l Z ft₀ fs sub hs⟩

/-- 截面树上的整枝正好是原树中首坐标为 x 的同一函数图。 -/
theorem Mh_section_d.branch_l {ω Q F T x C q : M.Domain} (hw : M.IsOmega ω)
    (space : Fseq_space_d I ω Q F) (sec : Mh_section_d ω Q T x C)
    (fq : M.IsSetFunctionFromTo I q ω Q) (fx : Fn0_d ω ω x) :
    Branch_d F C q ↔ Mh_branch_d ω Q T x q := by
  have fq₀ := fn0_of_function_l kp fq
  constructor
  · intro br
    have pre := (tree_branch_l I Z hw space fq).mp br
    refine ⟨fq₀,fx,?_ ,fun n hn => ?_⟩
    · intro i iw a aw ia
      obtain ⟨n,is,hn⟩ := hw.1.2 i iw
      obtain ⟨s,sC,r⟩ := pre n hn
      have fs := r.isSetFunctionFromTo fq (hw.transitive kp n hn)
      have sub := (ds_restrict_iff_l I fs fq.1).mp r
      obtain ⟨m,_,f,mch⟩ := (sec.2 s (sec.1 s sC)).mp sC
      obtain ⟨b,_,ib⟩ := fs.2.2 i is.predecessor_mem
      obtain ⟨p,pQ,ip,u,up,v,vu,pair⟩ := mch i (f.bound_l ib).1 a aw ia
      exact ⟨p,pQ,ip.elim (fun t h => ⟨t,h.1,sub t h.2⟩),u,up,v,vu,pair⟩
    · obtain ⟨s,sC,r⟩ := pre n hn
      have fs := r.isSetFunctionFromTo fq (hw.transitive kp n hn)
      exact ⟨s,sec.1 s sC,fn0_of_function_l kp fs,(ds_restrict_iff_l I fs fq.1).mp r⟩
  · intro b s hs sub
    obtain ⟨n,hn,fs⟩ := (space s).mp hs
    obtain ⟨t,tT,ft,tq⟩ := b.2.2.2 n hn
    have r₁ := (ds_restrict_iff_l I fs fq.1).mpr sub
    have r₂ := (ds_restrict_iff_l I (fn0_function_l kp ft) fq.1).mpr tq
    have st : M.mem s T := (r₁.eq Z.1 r₂).symm ▸ tT
    have fs₀ := fn0_of_function_l kp fs
    exact (sec.2 s st).mpr ⟨n,hn,fs₀,mh_match_restrict_l Z fs₀ fq₀ sub b.2.2.1⟩

end YesMetaZFC.SetTheory.Pmax
