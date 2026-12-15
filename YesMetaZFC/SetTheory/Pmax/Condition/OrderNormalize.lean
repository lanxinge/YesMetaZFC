import YesMetaZFC.SetTheory.Pmax.Condition.OrderHistoryCheck
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryNumericSuccessors

/-! # 统一坍塌见证严格加强的原关系历史 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal LargeCardinal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

/-- 坍塌同一实际历史的所有行。两个端点已经传递，因此原根、原末行及根末箭头逐项保持。 -/
theoremₛ co_strength_normalize_l {ω α T Q G H z c X R κ J P l d W V j}
    (hw : M.IsOmega ω) (diag : It_diagram_d I ω α T Q G) (hα : M.SuccessorOf α l)
    (linear : ∀ i k, M.mem k α → M.mem i k → Rd_entry_d i k T)
    (zero : ∀ x, ¬ M.mem x z) (zc : Rd_entry_d z c Q) (root : Co_row_d Z ω c X R κ J P)
    (steps : Il_input_successors_d Z ω α Q G z κ J H) (limits : Il_input_limits_d Z α Q G)
    (ld : Rd_entry_d l d Q) (trW : M.TransitiveSet W) (last : Smem_d I d W V) (zj : It_map_d G z l j) :
    ∃ N K H', It_diagram_d I ω α T N K ∧ Rd_entry_d z c N ∧ Rd_entry_d l d N ∧ It_map_d K z l j ∧
      (∀ i, M.mem i α → ∃ b Y S, Rd_entry_d i b N ∧ M.TransitiveSet Y ∧ Smem_d I b Y S) ∧
      Il_input_successors_d Z ω α N K z κ J H' ∧ Il_input_limits_d Z α N K ∧
      ∀ i U, Rd_entry_d i U H' → M.mem i α ∧ ∃ k, M.SuccessorOf i k := by
  -- 两个端点的原模型已是传递呈示。行码与模型解码的唯一性只用一次。
  have endRow i b Y S (endpt : i = z ∨ i = l) (ib : Rd_entry_d i b Q) (old : Smdl_d I b Y S) :
      M.TransitiveSet Y ∧ Smem_d I b Y S := by
    have coded : ∃ a D V, Rd_entry_d i a Q ∧ M.TransitiveSet D ∧ Smem_d I a D V := by
      rcases endpt with rfl | rfl
      · exact ⟨_,_,_,zc,root.transitive,root.model⟩
      · exact ⟨_,_,_,ld,trW,last⟩
    obtain_dep ⟨a,D,U,ia,tr,sm⟩ := coded
    have eq := diag.model_function.2 i a b ia ib
    subst a
    obtain ⟨rfl,rfl⟩ := smdl_unique_l I old sm.1
    exact ⟨tr,sm⟩
  obtain_dep ⟨E,N,rows,stage,fixed⟩ := il_history_transitive_rows_l CM hw diag endRow (fun i b Y S iα ib old => by
    obtain_dep ⟨A,a,U,h,_,_,tr,sm,_,bij,map,_,_⟩ := co_strength_row_collapse_l Z hw diag linear zero zc
      root.transitive root.model ib old ld last (co_stage_last_l Z.1 diag.order hα linear iα)
    exact_pack ⟨a,A,U,h,tr,sm,bij,map⟩)
  have endpoint {i b Y S} (endpt : i = z ∨ i = l) (ib : Rd_entry_d i b Q) (old : Smdl_d I b Y S) :
      ∃ p π, Rd_entry_d i p E ∧ KPair_d M p b π ∧ Rd_entry_d i b N ∧
        ∀ x, M.mem x Y → Rd_entry_d x x π := by
    obtain_dep ⟨p,ip⟩ := (rows.archive_domain i).mp ((diag.model_domain i).mpr ⟨b,ib⟩)
    obtain_dep ⟨π,pc,id⟩ := fixed i p b Y S endpt ip ib old
    exact_pack ⟨p,π,ip,pc,(rows.read_model i b).mpr ⟨p,π,ip,pc⟩,id⟩
  obtain_dep ⟨p,π,zp,pc,zc',idπ⟩ := endpoint (.inl rfl) zc root.model.1
  obtain_dep ⟨q,σ,lq,qd,ld',idσ⟩ := endpoint (.inr rfl) ld last.1
  obtain_dep ⟨K,arrows⟩ := il_history_recode_arrows_l CM hw diag rows
  have new := il_recode_diagram_l Z hw diag rows arrows
  -- 两端换码逐点固定，原箭头的每个值仍是新箭头的值。同域函数外延性给出图相等。
  obtain_dep ⟨u,zu⟩ := arrows.image_edge_l Z diag.map_domain zj
  have copy := arrows.read z l j p q c d π σ u zj zp lq pc qd zu
  have old := (diag.elementary z l j c X R d W V zj zc ld root.model.1 last.1).1.1
  have recoded := (new.elementary z l u c X R d W V zu zc' ld' root.model.1 last.1).1.1
  have eu : u = j := (fn0_of_function_l kp recoded).ext_l Z.1 (fn0_of_function_l kp old) fun x hx =>
    (old.2.2 x hx).imp fun y hy => ⟨(copy.2 x y).mpr ⟨x,y,idπ x hx,hy.2,idσ y hy.1⟩,hy.2⟩
  obtain_dep ⟨H',_,succ,filterRead⟩ := il_recode_successors_l CM hw diag rows arrows zc root.model.1 root.model.1 zp pc
    root.kappa_mem root.ideal_mem (idπ κ root.kappa_mem) (idπ J root.ideal_mem) root.kp root.theory root.uniform steps
  exact_pack ⟨N,K,H',new,zc',ld',eu ▸ zu,stage,succ,il_recode_limits_l Z diag rows arrows limits,
    fun i U iu => (filterRead i U iu).imp_right (fun ⟨k,_,_,_,_,sk,_⟩ => ⟨k,sk⟩)⟩

/-- 对任意严格加强，在实际加强条件内取得完整传递图、泛型表和共同的有界检查。
    末箭头、末理想迹及末参数仍使用原见证。 -/
theoremₛ co_strength_normalized_inside_l {ω Ω z p q P₀}
    (hw zero)
    (P : Co_pmax_condition_d Z ω Ω z p) (Q : Co_pmax_condition_d Z ω Ω z q)
    (row : Co_row_d Z ω P.c P.D P.R P.k.val P.J.val P₀) (pq : Co_pmax_lt_d Z P Q) :
    ∃ α T N K H i d Y S j J' A F B,
      M.SuccessorOf α i ∧ It_diagram_d I ω α T N K ∧
      (∀ h l, M.mem l α → M.mem h l → Rd_entry_d h l T) ∧
      Rd_entry_d z P.c N ∧ Il_input_successors_d Z ω α N K z P.k.val P.J.val H ∧ Il_input_limits_d Z α N K ∧
      Rd_entry_d i d N ∧ M.TransitiveSet Y ∧ Smem_d I d Y S ∧ It_map_d K z i j ∧
      M.mem j Q.D ∧ M.mem Y Q.D ∧ Rd_entry_d P.a.val Q.a.val j ∧ Rd_entry_d P.J.val J' j ∧
      Co_ns_trace0_d J' Y Q.J.val ∧ M.mem α Q.D ∧ M.mem A Q.D ∧
      (∀ h y, Rd_entry_d h y A ↔ M.mem h α ∧ ∃ f x, It_map_d K h i f ∧ Rd_entry_d x y f) ∧
      (∀ h, M.mem h α → ∃ b B V, Rd_entry_d h b N ∧ M.TransitiveSet B ∧ Smem_d I b B V) ∧
      (∀ h a B V f, Rd_entry_d h a N → M.TransitiveSet B → Smem_d I a B V →
        It_map_d K h i f → M.mem B Q.D ∧ M.mem f Q.D) ∧
      (∀ h k U, M.mem h α → M.SuccessorOf h k → Rd_entry_d h U H → M.mem U Q.D) ∧
      M.mem T Q.D ∧ M.mem N Q.D ∧ M.mem K Q.D ∧ M.mem H Q.D ∧
      M.mem F Q.D ∧ M.IsSetFunction I F ∧ M.IsDomainOf I α F ∧
      (∀ h b f, (∃ u, Rd_entry_d h u F ∧ KPair_d M u b f) ↔
        M.mem h α ∧ Rd_entry_d h b N ∧ It_map_d K h i f) ∧
      (∀ h k f, It_map_d K h k f → M.mem f Q.D) ∧
      M.mem B Q.D ∧ Co_history_eval0_d B α T N K H z P.k.val P.J.val := by
  obtain_dep ⟨α,T,B,G,H,i,d,Y,S,j,J',hα,diag,linear,zc,steps,limits,id,trY,last,zj,jQ,yQ,ab,jJ,trace⟩ := pq.2
  have height := co_strength_last_height_l Z hw P Q diag zc id trY last zj jJ trace
  obtain_dep ⟨N,K,H',new,zc',id',zj',stage,succ,lim,shape⟩ :=
    co_strength_normalize_l CM hw diag hα linear zero zc row steps limits id trY last zj
  obtain_dep ⟨aQ,A,AQ,reads,keep,filters⟩ := co_strength_history_data_inside_l Z hw new hα linear zero zc' row
    stage succ lim id' trY last zj' height Q.transitive Q.src Q.kpD Q.circle.core yQ jQ
  obtain_dep ⟨F,fQ,fn,dom,joint⟩ := co_strength_joint_rows_l Z hw new hα linear stage id' last Q.transitive
    Q.src Q.kpD Q.circle.core aQ yQ AQ reads
  have tQ := co_strength_order_inside_l Z new.order linear Q.transitive Q.src Q.kpD aQ
  have nQ := co_strength_model_table_inside_l Z new hα linear Q.transitive Q.src Q.kpD aQ fQ joint
  have kQ := co_strength_arrow_table_inside_l Z new hα linear id' last.1 Q.transitive Q.src Q.kpD
    aQ tQ yQ fQ joint
  have hQ := co_strength_filter_table_inside_l Z hw new hα linear zero zc' row stage succ lim shape id' last
    zj' height Q.transitive Q.src Q.kpD aQ yQ fQ AQ Q.k.property joint reads filters
  obtain_dep ⟨C,cQ,checked⟩ := co_history_eval_archive_l Z hw new linear zero zc' row stage succ lim
    shape Q.transitive Q.src Q.kpD nQ kQ hQ
  -- 整张箭头表已在传递的加强模型内，逐项归属直接从表中读出。
  have owned : ∀ h k f, It_map_d K h k f → M.mem f Q.D := fun _ _ _ ⟨_,_,pf⟩ =>
    (rd_entry_transitive_l Q.transitive kQ pf).2
  exact_pack ⟨α,T,N,K,H',i,d,Y,S,j,J',A,F,C,hα,new,linear,zc',succ,lim,id',trY,last,zj',jQ,yQ,ab,jJ,trace,aQ,AQ,
    reads,stage,keep,filters,tQ,nQ,kQ,hQ,fQ,fn,dom,joint,owned,cQ,checked⟩

end YesMetaZFC.SetTheory.Pmax
