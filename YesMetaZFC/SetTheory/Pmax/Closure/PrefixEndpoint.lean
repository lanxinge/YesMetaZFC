import YesMetaZFC.SetTheory.Pmax.Closure.PrefixUnion

/-! # 共尾原前缀的传递末行与临界点 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 用原普通可迭代性补足共尾并的真实极限行。
    若旧末阶段共尾且原根腿在这些阶段的临界点像恰等于索引，末根腿也精确给出该极限索引。 -/
theorem cl_history_prefix_endpoint_l {ω Ω z c X R κ J P δ T Q G H : M.Domain}
    (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (oΩ : M.IsOrdinal Ω) (δΩ : δ = Ω ∨ M.mem δ Ω) (lim : M.IsLimitOrdinal δ)
    (iterable : Co_iterable_d Z ω Ω z c κ J) (root : Co_row_d Z ω c X R κ J P)
    (hist : Co_trans_history_d Z ω z c κ J δ T Q G H)
    (fixed : ∀ i, M.mem i δ → ∃ k, M.mem k δ ∧ M.mem i k ∧
      ∃ q, It_map_d G z k q ∧ Rd_entry_d κ k q) :
    ∃ α T' Q' G' d Y S E j, M.SuccessorOf α δ ∧ Co_trans_history_d Z ω z c κ J α T' Q' G' H ∧
      Rd_entry_d δ d Q' ∧ M.TransitiveSet Y ∧ Smem_d I d Y S ∧
      It_cone_d I ω δ Q G d Y S E ∧ It_map_d G' z δ j ∧ Rd_entry_d κ δ j ∧
      (∀ i f, M.mem i δ → (It_map_d G' i δ f ↔ Rd_entry_d i f E)) ∧
      ∀ i, M.mem i δ → Co_history_stage_same_d i Q Q' G G' H H := by
  obtain_dep ⟨α,T',Q',G',d,Y,S,E,ha,diag,linear,steps,limits,model,arrows,tip,ld,tr,target,cone,_⟩ :=
    co_history_limit_l CM hw oΩ δΩ iterable lim hist.diagram hist.linear hist.steps hist.limits
      hist.first root.transitive root.model
  have zδ := (hist.diagram.model_domain z).mpr ⟨c,hist.first⟩
  obtain_dep ⟨j,zj⟩ := (cone.domain z).mp zδ
  have leg := cone.elementary z j c X R zj hist.first root.model.1
  obtain_dep ⟨θ,_,kθ⟩ := leg.1.1.2.2 κ root.kappa_mem
  obtain_dep ⟨F,inc,read,keep⟩ := co_history_regular_l Z hw hist.diagram hist.linear zero
    hist.first root hist.rows hist.steps hist.limits
  obtain_dep ⟨_,C,range,un⟩ := co_critical_limit_l Z hw hist.diagram hist.linear hist.first root.model.1
    inc.1 read hist.rows keep cone target tr zj kθ
  have eq : θ = δ := by
    refine Z.1.eq_of_same_members θ δ fun x => ⟨?_,?_⟩
    · intro xθ
      obtain_dep ⟨a,aC,xa⟩ := (un x).mp xθ
      obtain_dep ⟨i,ia⟩ := (range a).mp aC
      have iδ := ((read i a).mp ia).1
      obtain_dep ⟨k,kδ,ik,q,zq,kq⟩ := fixed i iδ
      have kk := (read k k).mpr ⟨kδ,q,zq,kq⟩
      have ak := inc.2 i iδ k kδ ik a k ia kk
      exact lim.1.transitive k kδ x ((lim.1.mem kδ).transitive a ak x xa)
    · intro xδ
      obtain_dep ⟨k,kδ,xk,q,zq,kq⟩ := fixed x xδ
      have kk := (read k k).mpr ⟨kδ,q,zq,kq⟩
      exact (un x).mpr ⟨k,(range k).mpr ⟨k,kk⟩,xk⟩
  have h : Co_trans_history_d Z ω z c κ J α T' Q' G' H := by
    refine_pack ⟨diag,linear,(model z c).mpr (.inl hist.first),?_,steps,limits,?_⟩
    · intro i iα
      rcases (ha i).mp iα with iδ | same
      · obtain_dep ⟨a,D,V,ia,trD,src⟩ := hist.rows i iδ
        exact_pack ⟨a,D,V,(model i a).mpr (.inl ia),trD,src⟩
      · have e := Z.1.eq_of_same_members i δ same
        exact_pack ⟨d,Y,S,e.symm ▸ ld,tr,target⟩
    · intro i u iu
      obtain_dep ⟨iδ,p,sp⟩ := hist.filter_index i u iu
      exact ⟨(ha i).mpr (.inl iδ),p,sp⟩
  refine_pack ⟨α,T',Q',G',d,Y,S,E,j,ha,h,ld,tr,target,cone,(tip z j zδ).mpr zj,eq ▸ kθ,tip,?_⟩
  intro i iδ
  refine ⟨fun a => ⟨fun ia => (model i a).mpr (.inl ia),fun ia => ?_⟩,
    fun k _ g => (arrows k i g iδ).symm,fun _ => Iff.rfl⟩
  exact ((model i a).mp ia).resolve_right (fun e => KP.mem_irrefl_d K δ (e.1 ▸ iδ))

/-- 从实际共尾前缀表直接取得长度 δ 的完整传递历史。
    所有登记的旧阶段逐行保留，末根腿把初始临界点送到 δ。 -/
theorem cl_history_cofinal_end_l {ω Ω z c X R κ J P δ A Q₀ G₀ H₀ : M.Domain}
    (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (oΩ : M.IsOrdinal Ω) (δΩ : δ = Ω ∨ M.mem δ Ω) (lim : M.IsLimitOrdinal δ)
    (iterable : Co_iterable_d Z ω Ω z c κ J) (root : Co_row_d Z ω c X R κ J P)
    (qf : M.IsSetFunction I Q₀) (gf : M.IsSetFunction I G₀) (hf : M.IsSetFunction I H₀)
    (qd : M.IsDomainOf I A Q₀) (gd : M.IsDomainOf I A G₀) (hd : M.IsDomainOf I A H₀)
    (rows : ∀ n, M.mem n A → ∃ α T Q G H, Cl_prefix_row_d Z ω z c κ J δ Q₀ G₀ H₀ n α T Q G H)
    (cofinal : ∀ i, M.mem i δ → ∃ k n α T Q G H j,
      Cl_prefix_row_d Z ω z c κ J δ Q₀ G₀ H₀ n α T Q G H ∧
      M.SuccessorOf α k ∧ M.mem i k ∧ It_map_d G z k j ∧ Rd_entry_d κ k j)
    (agree : ∀ {n m α β T V Q N G F H P}, Cl_prefix_row_d Z ω z c κ J δ Q₀ G₀ H₀ n α T Q G H →
      Cl_prefix_row_d Z ω z c κ J δ Q₀ G₀ H₀ m β V N F P →
      ∀ i, M.mem i α → M.mem i β → Co_history_stage_same_d i Q N G F H P) :
    ∃ α T Q G H d Y S j, M.SuccessorOf α δ ∧ Co_trans_history_d Z ω z c κ J α T Q G H ∧
      Rd_entry_d δ d Q ∧ M.TransitiveSet Y ∧ Smem_d I d Y S ∧ It_map_d G z δ j ∧ Rd_entry_d κ δ j ∧
      ∀ {n β T' Q' G' H'}, Cl_prefix_row_d Z ω z c κ J δ Q₀ G₀ H₀ n β T' Q' G' H' →
        ∀ i, M.mem i β → Co_history_stage_same_d i Q' Q G' G H' H := by
  have zd := lim.1.empty_mem_of_nonempty K lim.2.1 zero
  obtain_dep ⟨T,Q,G,H,hist,read,_⟩ := cl_history_prefix_union_l Z lim.1 zd qf gf hf qd gd hd rows
    (fun i id => by
      obtain_dep ⟨k,n,α,T,Q,G,H,j,s,sk,ik,_,_⟩ := cofinal i id
      exact_pack ⟨n,α,T,Q,G,H,s,(sk i).mpr (.inl ik)⟩) agree
  have fixed i (id : M.mem i δ) : ∃ k, M.mem k δ ∧ M.mem i k ∧
      ∃ j, It_map_d G z k j ∧ Rd_entry_d κ k j := by
    obtain_dep ⟨k,n,α,T',Q',G',H',j,s,sk,ik,zj,kj⟩ := cofinal i id
    have ka := sk.predecessor_mem
    have zk := s.history.diagram.order.forward z k (s.history.diagram.map_bound_l Z zj)
    exact_pack ⟨k,s.bounded k ka,ik,j,((read s k ka).arrows z zk j).mp zj,kj⟩
  obtain_dep ⟨α,T',Q',G',d,Y,S,_,j,ha,next,ld,tr,src,_,zj,kj,_,keep⟩ :=
    cl_history_prefix_endpoint_l CM hw zero oΩ δΩ lim iterable root hist fixed
  refine_pack ⟨α,T',Q',G',H,d,Y,S,j,ha,next,ld,tr,src,zj,kj,fun s i ib => ?_⟩
  have h₀ := read s i ib
  have h₁ := keep i (s.bounded i ib)
  exact ⟨fun a => (h₀.model a).trans (h₁.model a),fun k ki f => (h₀.arrows k ki f).trans (h₁.arrows k ki f),
    fun u => (h₀.filter u).trans (h₁.filter u)⟩

end YesMetaZFC.SetTheory.Pmax
