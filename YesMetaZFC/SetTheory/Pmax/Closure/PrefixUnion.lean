import YesMetaZFC.SetTheory.Pmax.Condition.HistoryCommonPrefix

/-! # 相容原泛型迭代前缀的实际并 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 同一行号的三张原图。长度和图的认证都沿用原历史。 -/
structure Cl_prefix_row_d (ω z c κ J δ Q₀ G₀ H₀ n α T Q G H : M.Domain) : Prop where
  row : Rd_entry_d n Q Q₀
  map : Rd_entry_d n G G₀
  filter : Rd_entry_d n H H₀
  bounded : M.MemberSubset α δ
  history : Co_trans_history_d Z ω z c κ J α T Q G H

theorem cl_union_graph_l (kp : M.Models KP) (F : M.Domain) :
    ∃ U, (∀ p, M.mem p U ↔ ∃ n G, Rd_entry_d n G F ∧ M.mem p G) ∧
      ∀ x y, Rd_entry_d x y U ↔ ∃ n G, Rd_entry_d n G F ∧ Rd_entry_d x y G := by
  obtain_dep ⟨B,range⟩ := rd_fun_exists_l kp .range F F F
  obtain_dep ⟨U,un⟩ := KP.exists_union kp B
  have read p : M.mem p U ↔ ∃ n G, Rd_entry_d n G F ∧ M.mem p G := by
    constructor
    · intro hp
      obtain_dep ⟨G,gB,pg⟩ := (un p).mp hp
      obtain_dep ⟨n,ng⟩ := (range G).mp gB
      exact ⟨n,G,ng,pg⟩
    · rintro ⟨n,G,ng,pg⟩
      exact (un p).mpr ⟨G,(range G).mpr ⟨n,ng⟩,pg⟩
  refine ⟨U,read,fun x y => ⟨?_,?_⟩⟩
  · rintro ⟨p,tag,hp⟩
    obtain_dep ⟨n,G,ng,pg⟩ := (read p).mp hp
    exact_pack ⟨n,G,ng,p,tag,pg⟩
  · rintro ⟨n,G,ng,p,tag,pg⟩
    exact ⟨p,tag,(read p).mpr ⟨n,G,ng,pg⟩⟩

/-- 从三张实际前缀表构造共尾并。新图在每个已经出现的阶段保留原载体、
    全部末腿及原滤子，故后继和极限判据可以直接在原前缀中验证。 -/
theorem cl_history_prefix_union_l {ω z c κ J δ D Q₀ G₀ H₀ : M.Domain}
    (oδ : M.IsOrdinal δ) (zl : M.mem z δ)
    (qf : M.IsSetFunction I Q₀) (gf : M.IsSetFunction I G₀) (hf : M.IsSetFunction I H₀)
    (qd : M.IsDomainOf I D Q₀) (gd : M.IsDomainOf I D G₀) (hd : M.IsDomainOf I D H₀)
    (rows : ∀ n, M.mem n D → ∃ α T Q G H, Cl_prefix_row_d Z ω z c κ J δ Q₀ G₀ H₀ n α T Q G H)
    (cover : ∀ i, M.mem i δ → ∃ n α T Q G H,
      Cl_prefix_row_d Z ω z c κ J δ Q₀ G₀ H₀ n α T Q G H ∧ M.mem i α)
    (agree : ∀ {n m α β T V Q N G F H P}, Cl_prefix_row_d Z ω z c κ J δ Q₀ G₀ H₀ n α T Q G H →
      Cl_prefix_row_d Z ω z c κ J δ Q₀ G₀ H₀ m β V N F P →
      ∀ i, M.mem i α → M.mem i β → Co_history_stage_same_d i Q N G F H P) :
    ∃ T Q G H, Co_trans_history_d Z ω z c κ J δ T Q G H ∧
      (∀ {n α T' Q' G' H'}, Cl_prefix_row_d Z ω z c κ J δ Q₀ G₀ H₀ n α T' Q' G' H' →
        ∀ i, M.mem i α → Co_history_stage_same_d i Q' Q G' G H' H) ∧
      (∀ i j, Rd_entry_d i j T ↔ M.mem i δ ∧ M.mem j δ ∧ (i = j ∨ M.mem i j)) ∧
      (∀ p, M.mem p Q ↔ ∃ n A, Rd_entry_d n A Q₀ ∧ M.mem p A) ∧
      (∀ p, M.mem p G ↔ ∃ n A, Rd_entry_d n A G₀ ∧ M.mem p A) ∧
      (∀ p, M.mem p H ↔ ∃ n A, Rd_entry_d n A H₀ ∧ M.mem p A) := by
  obtain_dep ⟨Q,Qmem,qr⟩ := cl_union_graph_l K Q₀
  obtain_dep ⟨G,Gmem,gr⟩ := cl_union_graph_l K G₀
  obtain_dep ⟨H,Hmem,hr⟩ := cl_union_graph_l K H₀
  obtain_dep ⟨T,order,tread,_⟩ := it_linear_order_l K oδ
  have linear i j (jδ : M.mem j δ) (ij : M.mem i j) : Rd_entry_d i j T :=
    (tread i j).mpr ⟨oδ.transitive j jδ i ij,jδ,.inr ij⟩
  have oq {i a} (ia : Rd_entry_d i a Q) :
      ∃ n α T' Q' G' H', Cl_prefix_row_d Z ω z c κ J δ Q₀ G₀ H₀ n α T' Q' G' H' ∧ Rd_entry_d i a Q' := by
    obtain_dep ⟨n,A,nA,ia⟩ := (qr i a).mp ia
    obtain_dep ⟨α,T',Q',G',H',s⟩ := rows n ((qd n).mpr ⟨A,nA⟩)
    exact_pack ⟨n,α,T',Q',G',H',s,qf.2 n A Q' nA s.row ▸ ia⟩
  have og {i j g} (ij : It_map_d G i j g) :
      ∃ n α T' Q' G' H', Cl_prefix_row_d Z ω z c κ J δ Q₀ G₀ H₀ n α T' Q' G' H' ∧ It_map_d G' i j g := by
    obtain_dep ⟨r,tag,rg⟩ := ij
    obtain_dep ⟨n,A,nA,rg⟩ := (gr r g).mp rg
    obtain_dep ⟨α,T',Q',G',H',s⟩ := rows n ((gd n).mpr ⟨A,nA⟩)
    exact_pack ⟨n,α,T',Q',G',H',s,r,tag,gf.2 n A G' nA s.map ▸ rg⟩
  have oh {i u} (iu : Rd_entry_d i u H) :
      ∃ n α T' Q' G' H', Cl_prefix_row_d Z ω z c κ J δ Q₀ G₀ H₀ n α T' Q' G' H' ∧ Rd_entry_d i u H' := by
    obtain_dep ⟨n,A,nA,iu⟩ := (hr i u).mp iu
    obtain_dep ⟨α,T',Q',G',H',s⟩ := rows n ((hd n).mpr ⟨A,nA⟩)
    exact_pack ⟨n,α,T',Q',G',H',s,hf.2 n A H' nA s.filter ▸ iu⟩
  have edge {i j g} (ij : It_map_d G i j g) : Rd_entry_d i j T := by
    obtain_dep ⟨n,α,T',Q',G',H',s,it⟩ := og ij
    have old := s.history.diagram.map_bound_l Z it
    have ⟨ia,ja⟩ := s.history.diagram.order.bound i j old
    exact (tread i j).mpr ⟨s.bounded i ia,s.bounded j ja,s.history.diagram.order.forward i j old⟩
  have stage {n α T' Q' G' H'} (s : Cl_prefix_row_d Z ω z c κ J δ Q₀ G₀ H₀ n α T' Q' G' H')
      (i : M.Domain) (ia : M.mem i α) : Co_history_stage_same_d i Q' Q G' G H' H := by
    refine ⟨fun a => ⟨fun zr => (qr i a).mpr ⟨n,Q',s.row,zr⟩,?_⟩,fun j ji f => ⟨?_,?_⟩,
      fun u => ⟨fun iu => (hr i u).mpr ⟨n,H',s.filter,iu⟩,?_⟩⟩
    · intro zr
      obtain_dep ⟨m,β,V,N,F,P,t,ir⟩ := oq zr
      have ib := (t.history.diagram.model_domain i).mpr ⟨a,ir⟩
      exact ((agree s t i ia ib).model a).mpr ir
    · rintro ⟨r,tag,rf⟩
      exact ⟨r,tag,(gr r f).mpr ⟨n,G',s.map,rf⟩⟩
    · intro jf
      obtain_dep ⟨m,β,V,N,F,P,t,jf'⟩ := og jf
      have ib := (t.history.diagram.order.bound j i (t.history.diagram.map_bound_l Z jf')).2
      exact ((agree s t i ia ib).arrows j ji f).mpr jf'
    · intro iu
      obtain_dep ⟨m,β,V,N,F,P,t,iu'⟩ := oh iu
      exact ((agree s t i ia (t.history.filter_index i u iu').1).filter u).mpr iu'
  have column {i a} (ia : Rd_entry_d i a Q) : M.mem i δ := by
    obtain_dep ⟨n,α,T',Q',G',H',s,ia'⟩ := oq ia
    exact s.bounded i ((s.history.diagram.model_domain i).mpr ⟨a,ia'⟩)
  have pickQ : M.IsSetFunction I Q := by
    refine ⟨fun p hp => ?_,fun i a b ia ib => ?_⟩
    · obtain_dep ⟨n,A,nA,hA⟩ := (Qmem p).mp hp
      obtain_dep ⟨α,T',Q',G',H',s⟩ := rows n ((qd n).mpr ⟨A,nA⟩)
      exact s.history.diagram.model_function.1 p (qf.2 n A Q' nA s.row ▸ hA)
    · obtain_dep ⟨n,α,T',Q',G',H',s,hi⟩ := cover i (column ia)
      have read := (stage s i hi).model
      exact s.history.diagram.model_function.2 i a b ((read a).mpr ia) ((read b).mpr ib)
  have modelDom : M.IsDomainOf I δ Q := fun i => ⟨fun il => by
    obtain_dep ⟨n,α,T',Q',G',H',s,ia⟩ := cover i il
    obtain_dep ⟨a,ir⟩ := (s.history.diagram.model_domain i).mp ia
    exact ⟨a,((stage s i ia).model a).mp ir⟩,fun ⟨_,ia⟩ => column ia⟩
  have models i a (ia : Rd_entry_d i a Q) : ∃ Y S, M.TransitiveSet Y ∧ Smem_d I a Y S := by
    obtain_dep ⟨n,α,T',Q',G',H',s,ia'⟩ := oq ia
    exact s.history.model_l Z ia'
  have graph : M.IsSetFunction I G := by
    refine ⟨fun p hp => ?_,fun r f g rf rg => ?_⟩
    · obtain_dep ⟨n,A,nA,hA⟩ := (Gmem p).mp hp
      obtain_dep ⟨α,T',Q',G',H',s⟩ := rows n ((gd n).mpr ⟨A,nA⟩)
      exact s.history.diagram.map_function.1 p (gf.2 n A G' nA s.map ▸ hA)
    · obtain_dep ⟨n,A,nA,rf'⟩ := (gr r f).mp rf
      obtain_dep ⟨α,T',Q',G',H',s⟩ := rows n ((gd n).mpr ⟨A,nA⟩)
      have entry : Rd_entry_d r f G' := gf.2 n A G' nA s.map ▸ rf'
      obtain_dep ⟨i,j,tag⟩ := s.history.diagram.order.relation r ((s.history.diagram.map_domain r).mpr ⟨f,entry⟩)
      have ef : It_map_d G i j f := ⟨r,tag,rf⟩
      have eg : It_map_d G i j g := ⟨r,tag,rg⟩
      have ij := (tread i j).mp (edge ef)
      obtain_dep ⟨_,β,V,N,F,P,t,jb⟩ := cover j ij.2.1
      have take := (stage t j jb).arrows i ij.2.2
      exact t.history.diagram.map_unique_l Z ((take f).mpr ef) ((take g).mpr eg)
  have mapDom : M.IsDomainOf I T G := by
    intro r
    constructor
    · intro rt
      obtain_dep ⟨i,j,tag⟩ := order.relation r rt
      obtain_dep ⟨_,jl,ij⟩ := (tread i j).mp ⟨r,tag,rt⟩
      obtain_dep ⟨n,α,T',Q',G',H',s,ja⟩ := cover j jl
      obtain_dep ⟨f,r',tag',rf⟩ := s.history.leg_l Z ja ij
      exact ⟨f,kpair_unique_l M Z.1 tag' tag ▸ (gr r' f).mpr ⟨n,G',s.map,rf⟩⟩
    · rintro ⟨f,rf⟩
      obtain_dep ⟨n,A,nA,rf'⟩ := (gr r f).mp rf
      obtain_dep ⟨α,T',Q',G',H',s⟩ := rows n ((gd n).mpr ⟨A,nA⟩)
      obtain_dep ⟨i,j,tag⟩ := s.history.diagram.order.relation r
        ((s.history.diagram.map_domain r).mpr ⟨f,gf.2 n A G' nA s.map ▸ rf'⟩)
      obtain_dep ⟨r',tag',rt⟩ := edge (show It_map_d G i j f from ⟨r,tag,rf⟩)
      exact kpair_unique_l M Z.1 tag' tag ▸ rt
  have diag : It_diagram_d I ω δ T Q G := by
    refine_pack ⟨order,pickQ,modelDom,fun i a ia => (models i a ia).imp fun Y h => h.imp fun S h => h.2.1,
      graph,mapDom,?_,?_,?_⟩
    · intro i j f a Y S b W V ij ia jb sy sw
      obtain_dep ⟨_,jl,ij'⟩ := (tread i j).mp (edge ij)
      obtain_dep ⟨n,α,T',Q',G',H',s,ja⟩ := cover j jl
      have iα := ij'.elim (fun e => e.symm ▸ ja) (s.history.diagram.order.ordinal.transitive j ja i)
      have r := stage s j ja
      exact s.history.diagram.elementary i j f a Y S b W V ((r.arrows i ij' f).mpr ij)
        (((stage s i iα).model a).mpr ia) ((r.model b).mpr jb) sy sw
    · intro i f ii x y xy
      obtain_dep ⟨n,α,T',Q',G',H',s,ii'⟩ := og ii
      exact s.history.diagram.identity i f ii' x y xy
    · intro i j k f g r ij jk ik x y z xy yz
      obtain_dep ⟨_,kl,jk'⟩ := (tread j k).mp (edge jk)
      have ij' := ((tread i j).mp (edge ij)).2.2
      have ik' := ((tread i k).mp (edge ik)).2.2
      obtain_dep ⟨n,α,T',Q',G',H',s,ka⟩ := cover k kl
      have ja := jk'.elim (fun e => e.symm ▸ ka) (s.history.diagram.order.ordinal.transitive k ka j)
      have rK := stage s k ka
      exact s.history.diagram.comp i j k f g r (((stage s j ja).arrows i ij' f).mpr ij)
        ((rK.arrows j jk' g).mpr jk) ((rK.arrows i ik' r).mpr ik) x y z xy yz
  have root : Rd_entry_d z c Q := by
    obtain_dep ⟨n,α,T',Q',G',H',s,za⟩ := cover z zl
    exact ((stage s z za).model c).mp s.history.first
  refine_pack ⟨T,Q,G,H,⟨diag,linear,root,?_,?_,?_,?_⟩,(fun s => stage s),tread,Qmem,Gmem,Hmem⟩
  · intro i il
    obtain_dep ⟨a,ia⟩ := (modelDom i).mp il
    obtain_dep ⟨Y,S,tr,sm⟩ := models i a ia
    exact_pack ⟨a,Y,S,ia,tr,sm⟩
  · refine ⟨⟨fun p hp => ?_,fun i u v iu iv => ?_⟩,?_⟩
    · obtain_dep ⟨n,A,nA,hA⟩ := (Hmem p).mp hp
      obtain_dep ⟨α,T',Q',G',H',s⟩ := rows n ((hd n).mpr ⟨A,nA⟩)
      exact s.history.steps.1.1 p (hf.2 n A H' nA s.filter ▸ hA)
    · obtain_dep ⟨n,α,T',Q',G',H',s,iu'⟩ := oh iu
      have ia := (s.history.filter_index i u iu').1
      exact s.history.steps.1.2 i u v iu' (((stage s i ia).filter v).mpr iv)
    · intro i k il sk
      obtain_dep ⟨n,α,T',Q',G',H',s,ia⟩ := cover i il
      have ka := s.history.diagram.order.ordinal.transitive i ia k sk.predecessor_mem
      have is₀ := stage s i ia
      have ks₀ := stage s k ka
      obtain_dep ⟨u,iu,succ⟩ := s.history.steps.2 i k ia sk
      refine ⟨u,(is₀.filter u).mp iu,fun p η J a A R b B V f zp pη pJ ka sm ib dst kf => ?_⟩
      have zk := ((tread z k).mp (edge zp)).2.2
      exact succ p η J a A R b B V f ((ks₀.arrows z zk p).mpr zp) pη pJ
        ((ks₀.model a).mpr ka) sm ((is₀.model b).mpr ib) dst ((is₀.arrows k (.inr sk.predecessor_mem) f).mpr kf)
  · intro i a B V il lim ia sm y yB
    obtain_dep ⟨n,α,T',Q',G',H',s,iα⟩ := cover i il
    have atI := stage s i iα
    obtain_dep ⟨k,ki,f,x,kf,xy⟩ := s.history.limits i a B V iα lim ((atI.model a).mpr ia) sm y yB
    exact_pack ⟨k,ki,f,x,(atI.arrows k (.inr ki) f).mp kf,xy⟩
  · intro i v iv
    obtain_dep ⟨n,α,T',Q',G',H',s,iv'⟩ := oh iv
    obtain_dep ⟨iα,p,sp⟩ := s.history.filter_index i v iv'
    exact ⟨s.bounded i iα,p,sp⟩

end YesMetaZFC.SetTheory.Pmax
