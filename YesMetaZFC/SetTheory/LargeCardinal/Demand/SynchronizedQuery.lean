import YesMetaZFC.SetTheory.LargeCardinal.Demand.MarkedHistory
import YesMetaZFC.SetTheory.LargeCardinal.Demand.FiniteTruthTable

/-! # 用固定查询表分离同步树 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 一个字母同时保存实数位、标记历史字母及节点代表编号。 -/
set_predicate Td_sync_at_d / td_sync_at_m (w n a u k) in M using Z.1 :=
  ⟪∃ p q, rd_entry0_sat_l(n,p,w) ∧ kpair0_sat_l(p,a,q) ∧ kpair0_sat_l(q,u,k)⟫

set_predicate Td_sync_real_d / td_sync_real_m (ω w n x) in M using Z.1, (ZF.modelsKP Z) :=
  ⟪∃ m, KP.succ0_sat_l(m,n) ∧ fn0_sat_l(m,ω,x) ∧
    (∀ j a, rd_entry0_sat_l(j,a,x) → ∃ v l, td_sync_at_sat_l(w,j,a,v,l))⟫

set_predicate Td_sync_bit_d / td_sync_bit_m (J K a b c d e) in M using Z.1 :=
  ⟪∃ p t, rt_tuple_sat_l(rowₛ[a,b,c,d,e] ,p) ∧ rd_entry0_sat_l(p,t,J) ∧ t ∈ K⟫

set_predicate Td_sync_node_d / td_sync_node_m (ω L ζ τ J N w n u k) in M using Z, Z.1 :=
  ⟪∃ p i s b x v, kpair0_sat_l(u,p,i) ∧ rd_entry0_sat_l(p,s,L) ∧ rd_entry0_sat_l(s,b,ζ) ∧
    td_sync_real_sat_l(ω,w,n,x) ∧ rd_entry0_sat_l(x,v,τ) ∧ td_sync_bit_sat_l(J,N,b,i,k,n,v)⟫

set_predicate Td_sync_edge_d / td_sync_edge_m (L ζ J E u v k l) in M using Z.1 :=
  ⟪∃ p i q j s b, kpair0_sat_l(u,p,i) ∧ kpair0_sat_l(v,q,j) ∧ rd_entry0_sat_l(q,s,L) ∧
    rd_entry0_sat_l(s,b,ζ) ∧ td_sync_bit_sat_l(J,E,b,i,j,k,l)⟫

set_predicate Td_sync_word_d / td_sync_word_m (ω L ζ τ J N E w) in M using Z, Z.1, I :=
  ⟪(∀ n a u k, td_sync_at_sat_l(w,n,a,u,k) → td_mark_row_sat_l(L,n,u) ∧
      td_sync_node_sat_l(ω,L,ζ,τ,J,N,w,n,u,k)) ∧
    (∀ n m a b u v k l, n ∈ m → td_sync_at_sat_l(w,n,a,u,k) → td_sync_at_sat_l(w,m,b,v,l) →
      td_mark_link_sat_l(L,u,v) ∧ td_sync_edge_sat_l(L,ζ,J,E,u,v,k,l))⟫

set_option genCtorIdx false in set_option genInjectivity false in set_option genSizeOf false in
/-- 固定的两份查询实表、历史状态编号与取前缀需要的实际函数图。 -/
structure Td_sync_tables_m (M : Structure.{u}) where
  ζ : M.Domain
  F : M.Domain
  τ : M.Domain
  D : M.Domain
  J : M.Domain
  N : M.Domain
  E : M.Domain

structure Td_sync_tables_d (ω o A S C ν : M.Domain) (p : Td_sync_tables_m M) : Prop where
  states : M.IsSetInjectionFromTo I p.ζ C ω
  words : Fseq_space_d I ω ω p.F
  digits : M.IsSetInjectionFromTo I p.τ p.F ω
  tuples : ∀ q, M.mem q p.D ↔ ∃ v : Fin 5 → M.Domain, Rt_tuple_d v q ∧ ∀ i, M.mem (v i) ω
  indices : M.IsSetInjectionFromTo I p.J p.D ω
  node : ∀ q k, Rd_entry_d q k p.J → (M.mem k p.N ↔ Td_node_query_d Z ω o A S p.ζ ν p.τ q)
  edge : ∀ q k, Rd_entry_d q k p.J → (M.mem k p.E ↔ Td_link_query_d Z p.ζ ν q)

structure Td_sync_tree_d (ω : M.Domain) (μ : Td_mark_context_m M) (p : Td_sync_tables_m M)
    (H Y F T : M.Domain) : Prop where
  aux : M.IsCartesianProduct I H μ.Y ω
  alphabet : M.IsCartesianProduct I Y ω H
  words : Fseq_space_d I ω Y F
  tree : Tree_d F T
  nodes : ∀ w, M.mem w T ↔ M.mem w F ∧ Td_sync_word_d Z ω μ.L p.ζ p.τ p.J p.N p.E w

private theorem td_sync_at_mono_l {v w n a u k : M.Domain} (sub : M.MemberSubset v w) :
    Td_sync_at_d v n a u k → Td_sync_at_d w n a u k := by
  rintro ⟨p,q,⟨r,np,rv⟩,pq,qu⟩
  exact ⟨p,q,⟨r,np,sub r rv⟩,pq,qu⟩

private theorem td_sync_at_pull_l {v w l n a u k : M.Domain} (cut : M.IsRestrictionOf I v w l) (nl : M.mem n l) :
    Td_sync_at_d w n a u k → Td_sync_at_d v n a u k := by
  rintro ⟨p,q,np,pq,qu⟩
  exact ⟨p,q,(cut.2 n p).mpr ⟨nl,np⟩,pq,qu⟩

private theorem td_sync_node_mono_l {ω L ζ τ J N v w n u k : M.Domain} (sub : M.MemberSubset v w) :
    Td_sync_node_d ω L ζ τ J N v n u k → Td_sync_node_d ω L ζ τ J N w n u k := by
  rintro ⟨a,i,s,b,x,e,ui,as,sb,⟨m,successor,fx,read⟩,xe,bit⟩
  refine_pack ⟨a,i,s,b,x,e,ui,as,sb,⟨m,successor,fx,?_⟩,xe,bit⟩
  intro j r jr
  obtain_dep ⟨v,l,ha⟩ := read j r jr
  exact ⟨v,l,td_sync_at_mono_l sub ha⟩

private theorem td_sync_word_restrict_l {ω L ζ τ J N E X v w l : M.Domain} (hw : M.IsOmega ω)
    (fv : M.IsSetFunctionFromTo I v l X) (fw : M.IsSetFunction I w) (sub : M.MemberSubset v w) (lw : M.mem l ω)
    (all : Td_sync_word_d Z ω L ζ τ J N E w) : Td_sync_word_d Z ω L ζ τ J N E v := by
  have cut := (ds_restrict_iff_l I fv fw).mpr sub
  refine ⟨?_,fun n m a b u v' k l' nm nu mv =>
    all.2 n m a b u v' k l' nm (td_sync_at_mono_l sub nu) (td_sync_at_mono_l sub mv)⟩
  intro n a u k ha
  obtain_dep ⟨_,_,np,_,_⟩ := show Td_sync_at_d _ _ _ _ _ from ha
  have nl := fv.input_mem_of_pairMember np
  obtain_dep ⟨row,b,i,s,c,x,e,tag,bs,sc,⟨m,su,fx,read⟩,xe,bit⟩ :=
    all.1 n a u k (td_sync_at_mono_l sub ha)
  refine_pack ⟨row,b,i,s,c,x,e,tag,bs,sc,⟨m,su,fx,?_⟩,xe,bit⟩
  intro j r jr
  obtain_dep ⟨u',k',found⟩ := read j r jr
  have jl := ((su j).mp (fx.bound_l jr).1).elim
    (fun jn => (hw.members_areOrdinals (ZF.modelsKP Z) l lw).transitive n nl j jn)
    (fun eq => (Z.1.eq_of_same_members _ _ eq).symm ▸ nl)
  exact ⟨u',k',td_sync_at_pull_l Z cut jl found⟩

/-- 节点来自同一个实际分离。长度 n+1 的实词查询只读取截至 n 的行。 -/
private theorem td_sync_tree_l {ω H Y F : M.Domain} (hw : M.IsOmega ω)
    (μ : Td_mark_context_m M) (p : Td_sync_tables_m M) (aux : M.IsCartesianProduct I H μ.Y ω)
    (alphabet : M.IsCartesianProduct I Y ω H) (space : Fseq_space_d I ω Y F) :
    ∃ T, Td_sync_tree_d Z ω μ p H Y F T := by
  let ρ : Env M 7 := ⟨fun i => [ω,μ.L,p.ζ,p.τ,p.J,p.N,p.E].get i,fun _ => ω⟩
  let φ : UnarySchema 7 := { code := closedₛ (td_sync_word_m (.bound 1) (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 7) .newest) }
  obtain_dep ⟨T,sep⟩ := ZF.separation_exists_d Z φ ρ F
  have read w : M.mem w T ↔ M.mem w F ∧ Td_sync_word_d Z ω μ.L p.ζ p.τ p.J p.N p.E w :=
    (sep w).trans (and_congr_right fun _ => readₛ td_sync_word_sat_l Z ..)
  refine_pack ⟨T,aux,alphabet,space,⟨fun w h => ((read w).mp h).1,?_⟩,read⟩
  intro w wt v vf sub
  obtain_dep ⟨l,lw,fv⟩ := (space v).mp vf
  obtain_dep ⟨_,_,fw⟩ := (space w).mp ((read w).mp wt).1
  exact (read v).mpr ⟨vf,td_sync_word_restrict_l Z hw fv fw.1 sub lw ((read w).mp wt).2⟩

/-- 两棵同步树共用字母表、有限词、所有编号和过渡实表。各自的节点位由原树决定。 -/
theorem Td_finite_tables_d.trees_l {ω o A C ν : M.Domain}
    (tables : Td_finite_tables_d Z ω o A C ν) (hw : M.IsOmega ω)
    (μ : Td_mark_context_m M) (S₀ S₁ : M.Domain) :
    ∃ p : Td_sync_tables_m M, ∃ N H Y F T₀ T₁,
      Td_sync_tables_d Z ω o A S₀ C ν p ∧ Td_sync_tables_d Z ω o A S₁ C ν { p with N := N } ∧
      Td_sync_tree_d Z ω μ p H Y F T₀ ∧ Td_sync_tree_d Z ω μ { p with N := N } H Y F T₁ := by
  obtain_dep ⟨ζ,F₀,τ,D,J,E,states,words,digits,tuples,indices,_,edge,all⟩ := tables.tables
  obtain_dep ⟨N₀,_,node₀⟩ := all S₀
  obtain_dep ⟨N₁,_,node₁⟩ := all S₁
  let p : Td_sync_tables_m M := ⟨ζ,F₀,τ,D,J,N₀,E⟩
  obtain_dep ⟨H,aux⟩ := ZF.exists_cartesianProduct Z I μ.Y ω
  obtain_dep ⟨Y,alphabet⟩ := ZF.exists_cartesianProduct Z I ω H
  obtain_dep ⟨F,space⟩ := ZF.fseq_space_exists_l I Z hw Y
  obtain ⟨T₀,pos⟩ := td_sync_tree_l Z hw μ p aux alphabet space
  obtain ⟨T₁,neg⟩ := td_sync_tree_l Z hw μ { p with N := N₁ } aux alphabet space
  exact_pack ⟨p,N₁,H,Y,F,T₀,T₁,⟨states,words,digits,tuples,indices,node₀,edge⟩,
    ⟨states,words,digits,tuples,indices,node₁,edge⟩,pos,neg⟩

/-- 每个有限同步检验可以在无限词上逐行执行，结论精确等价于整枝。 -/
theorem Td_sync_tree_d.branch_iff_l {ω H Y F T w : M.Domain}
    {μ : Td_mark_context_m M} {p : Td_sync_tables_m M}
    (t : Td_sync_tree_d Z ω μ p H Y F T) (hw : M.IsOmega ω) (fw : M.IsSetFunctionFromTo I w ω Y) :
    Branch_d F T w ↔ Td_sync_word_d Z ω μ.L p.ζ p.τ p.J p.N p.E w := by
  constructor
  · intro b
    have window {n : M.Domain} (nw : M.mem n ω) :
        ∃ m v, M.SuccessorOf m n ∧ M.IsRestrictionOf I v w m ∧
          Td_sync_word_d Z ω μ.L p.ζ p.τ p.J p.N p.E v ∧ M.MemberSubset v w := by
      obtain_dep ⟨m,su,mw⟩ := hw.1.2 n nw
      obtain_dep ⟨v,vt,cut⟩ := (tree_branch_l I Z hw t.words fw).mp b m mw
      have fv := cut.isSetFunctionFromTo fw (hw.transitive (ZF.modelsKP Z) m mw)
      exact_pack ⟨m,v,su,cut,((t.nodes v).mp vt).2,(ds_restrict_iff_l I fv fw.1).mp cut⟩
    refine ⟨?_,?_⟩
    · intro n a u k ha
      obtain_dep ⟨_,_,np,_,_⟩ := show Td_sync_at_d _ _ _ _ _ from ha
      obtain_dep ⟨_,_,su,cut,all,sub⟩ := window (fw.input_mem_of_pairMember np)
      obtain_dep ⟨row,node⟩ := all.1 n a u k (td_sync_at_pull_l Z cut su.predecessor_mem ha)
      exact ⟨row,td_sync_node_mono_l sub node⟩
    · intro n m a b u v k l nm nu mv
      obtain_dep ⟨_,_,mp,_,_⟩ := show Td_sync_at_d _ _ _ _ _ from mv
      obtain_dep ⟨_,_,su,cut,all,_⟩ := window (fw.input_mem_of_pairMember mp)
      exact all.2 n m a b u v k l nm (td_sync_at_pull_l Z cut ((su n).mpr (.inl nm)) nu)
        (td_sync_at_pull_l Z cut su.predecessor_mem mv)
  · intro all v vf sub
    obtain_dep ⟨l,lw,fv⟩ := (t.words v).mp vf
    exact (t.nodes v).mpr ⟨vf,td_sync_word_restrict_l Z hw fv fw.1 sub lw all⟩

end YesMetaZFC.SetTheory.LargeCardinal
