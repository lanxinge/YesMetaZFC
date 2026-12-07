import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryNumericSuccessors
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationDescentCheck

/-! # 原线性迭代在固定秩层中的数字副本 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}}

section
variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 新原图的全部行载体由固定根载体与 ω 的同一个上界界定。 -/
theorem Il_numeric_rows_d.carrier_l {ω α T Q G z E N c X R C : M.Domain}
    (diag : It_diagram_d I ω α T Q G) (rows : Il_numeric_rows_d I ω α Q z E N)
    (root : Rd_entry_d z c Q) (src : Smdl_d I c X R) (xC : M.MemberSubset X C) (wC : M.MemberSubset ω C)
    {i d Y S : M.Domain} (id : Rd_entry_d i d N) (dst : Smdl_d I d Y S) : M.MemberSubset Y C := by
  obtain_dep ⟨a,A,V,p,b,Y',S',π,row⟩ := rows.toIl_recode_rows_d.node_l Z diag ((rows.model_domain i).mpr ⟨d,id⟩)
  have eb := rows.models.2 i b d row.new_entry id
  subst b
  obtain_dep ⟨ey,es⟩ := smdl_unique_l I row.new_model dst
  subst Y' S'
  obtain_dep ⟨atRoot,small⟩ := rows.bounds i p a A V d Y S π row.archive row.old_entry row.old_model row.code dst
  by_cases eq : i = z
  · have ec := diag.model_function.2 z a c (eq ▸ row.old_entry) root
    have ed := (atRoot eq).1.symm.trans ec
    exact (smdl_unique_l I (ed ▸ dst) src).1.symm ▸ xC
  · exact fun y hy => wC y (small eq y hy)

end

variable (ZC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l ZC
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l ZC)
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))

/-- 任意可数原迭代的原图与滤子表同时换到固定极限秩层内。
    预算仅依赖固定根代码、ω 及阶段序数。 -/
theorem il_history_numeric_rank_l {ω α T Q G z c X R κ J H ν V : M.Domain}
    (hw : M.IsOmega ω) (diag : It_diagram_d I ω α T Q G)
    (linear : ∀ k i, M.mem i α → M.mem k i → Rd_entry_d k i T)
    (zα : M.mem z α) (empty : ∀ x, ¬ M.mem x z) (root : Rd_entry_d z c Q) (src : Smdl_d I c X R)
    (κX : M.mem κ X) (JX : M.mem J X) (kx : (smdl_structure_l I (R := R) src.2.1).Models KP)
    (th : Sc_theory_d I ω X R) (un : Sc_uniform_d I ω X R κ)
    (steps : Il_input_successors_d Z ω α Q G z κ J H) (limits : Il_input_limits_d Z α Q G)
    (sizeα : M.CardinalLessOrEqual I α ω) (sizeX : M.CardinalLessOrEqual I X ω)
    (lim : M.IsLimitOrdinal ν) (rank : V_d I ν V) (wV : M.mem ω V) (aV : M.mem α V) (cV : M.mem c V) :
    ∃ E N K H' C, Il_numeric_rows_d I ω α Q z E N ∧ Il_recode_arrows_d I T E G K ∧
      It_diagram_d I ω α T N K ∧ Rd_entry_d z c N ∧
      Il_input_successors_d Z ω α N K z κ J H' ∧ Il_input_limits_d Z α N K ∧
      M.mem T V ∧ M.mem N V ∧ M.mem K V ∧ M.mem H' V ∧ M.mem C V ∧
      (∀ i d Y S, Rd_entry_d i d N → Smdl_d I d Y S → M.MemberSubset Y C) := by
  have size := il_input_rows_countable_l ZC hw diag linear zα empty root src κX JX kx steps limits sizeα sizeX
  obtain_dep ⟨E,N,rows⟩ := il_history_numeric_rows_l ZC (z := z) hw diag size
  let recode := rows.toIl_recode_rows_d
  obtain_dep ⟨K,arrows⟩ := il_history_recode_arrows_l ZC hw diag recode
  have new := il_recode_diagram_l Z hw diag recode arrows
  obtain_dep ⟨m,A',R',q,e,X',R'',σ,base⟩ := recode.node_l Z diag zα
  have em := diag.model_function.2 z m c base.old_entry root
  subst m
  obtain_dep ⟨ex,er⟩ := smdl_unique_l I base.old_model src
  subst A' R'
  have id := (rows.bounds z q c X R e X' R'' σ base.archive root src base.code base.new_model).1 rfl
  obtain_dep ⟨e',fix⟩ := id
  subst e
  obtain_dep ⟨H',root',steps',hread⟩ := il_recode_successors_l ZC hw diag recode arrows root src src base.archive base.code
    κX JX (fix κ κX) (fix J JX) kx th un steps
  have limits' := il_recode_limits_l Z diag recode arrows limits
  obtain_dep ⟨C,CV,xC,wC⟩ := v_joint_bound_l I rank ((src.1).mem_l M (v_transitive_l I rank) cV).1 wV
  have cap {i d A B : M.Domain} (nd : Rd_entry_d i d N) (m : Smdl_d I d A B) : M.MemberSubset A C :=
    rows.carrier_l Z diag root src xC wC nd m
  have TV := v_relation_mem_l I rank lim aV (fun p hp => by
    obtain_dep ⟨k,l,code⟩ := diag.order.relation p hp
    have h := diag.order.bound k l ⟨p,code,hp⟩
    exact ⟨k,h.1,l,h.2,code⟩)
  have NV := rows.model_rank_l Z diag root lim rank wV aV cV
  obtain_dep ⟨F,FV,cut⟩ := v_relation_cover_l I rank lim CV
  obtain_dep ⟨A,AV,ta,fa⟩ := v_joint_bound_l I rank TV FV
  have KV := v_relation_mem_l I rank lim AV (fun p hp => by
    obtain_dep ⟨r,l,code⟩ := arrows.function.1 p hp
    have rl : Rd_entry_d r l K := ⟨p,code,hp⟩
    have rt := (arrows.domain r).mpr ⟨l,rl⟩
    obtain_dep ⟨i,j,pair⟩ := diag.order.relation r rt
    obtain ⟨iα,jα⟩ := diag.order.bound i j ⟨r,pair,rt⟩
    obtain_dep ⟨a,P,R,ia,mi⟩ := new.model_l Z iα
    obtain_dep ⟨b,Q',S,jb,mj⟩ := new.model_l Z jα
    have e := new.elementary i j l a P R b Q' S ⟨r,pair,rl⟩ ia jb mi mj
    have lF := cut l fun q hq => by
      obtain_dep ⟨x,y,xy⟩ := e.1.1.1.1 q hq
      have xy' : Rd_entry_d x y l := ⟨q,xy,hq⟩
      exact ⟨x,cap ia mi x (e.1.1.input_mem_of_pairMember xy'),y,
        cap jb mj y (e.1.1.output_mem_of_pairMember xy'),xy⟩
    exact ⟨r,ta r rt,l,fa l lF,code⟩)
  obtain_dep ⟨P,pow⟩ := ZF.exists_powerSet Z C
  obtain_dep ⟨L,LV,αL,pL⟩ := v_joint_bound_l I rank aV (v_power_mem_l I rank lim CV pow)
  have HV := v_relation_mem_l I rank lim LV (fun p hp => by
    obtain_dep ⟨i,u,code⟩ := steps'.1.1 p hp
    obtain_dep ⟨iα,k,q,e,π,g,s,kq,qcode,ig,read⟩ := hread i u ⟨p,code,hp⟩
    have kα := diag.order.ordinal.transitive i iα k s.predecessor_mem
    obtain_dep ⟨m,B,T₀,q',e',B',T₁,π',node⟩ := recode.node_l Z diag kα
    have eq := rows.archives.2 k q q' kq node.archive
    subst q
    have ep := (kpair_injective_l M qcode node.code).2
    subst π
    have uP := (pow u).mpr (fun x hx => by
      obtain_dep ⟨y,_,yx⟩ := (read x).mp hx
      exact cap node.new_entry node.new_model x (node.bij.1.1.output_mem_of_pairMember yx))
    exact ⟨i,αL i iα,u,pL u uP,code⟩)
  exact_pack ⟨E,N,K,H',C,rows,arrows,new,root',steps',limits',TV,NV,KV,HV,CV,fun _ _ _ _ => cap⟩

/-- 旧坏窗口使用同一数值历史，并将指定的下降列沿末行同构搬运。 -/
theorem il_numeric_bad_l {ω α T Q G z c X R κ J H i d Y S j a b f ν V : M.Domain}
    (hw : M.IsOmega ω) (diag : It_diagram_d I ω α T Q G)
    (linear : ∀ k i, M.mem i α → M.mem k i → Rd_entry_d k i T)
    (zα : M.mem z α) (empty : ∀ x, ¬ M.mem x z) (root : Rd_entry_d z c Q) (src : Smdl_d I c X R)
    (κX : M.mem κ X) (JX : M.mem J X) (kx : (smdl_structure_l I (R := R) src.2.1).Models KP)
    (th : Sc_theory_d I ω X R) (un : Sc_uniform_d I ω X R κ)
    (steps : Il_input_successors_d Z ω α Q G z κ J H) (limits : Il_input_limits_d Z α Q G)
    (sizeα : M.CardinalLessOrEqual I α ω) (sizeX : M.CardinalLessOrEqual I X ω)
    (ij : It_map_d G z i j) (id : Rd_entry_d i d Q) (dst : Smdl_d I d Y S)
    (ab : Rd_entry_d a b j) (bad : Il_descent0_d ω Y S b f)
    (lim : M.IsLimitOrdinal ν) (rank : V_d I ν V) (wV : M.mem ω V) (aV : M.mem α V) (cV : M.mem c V) :
    ∃ N K H' d' Y' S' j' b' f',
      It_diagram_d I ω α T N K ∧ Rd_entry_d z c N ∧
      Il_input_successors_d Z ω α N K z κ J H' ∧ Il_input_limits_d Z α N K ∧
      Rd_entry_d i d' N ∧ Smdl_d I d' Y' S' ∧ It_map_d K z i j' ∧ Rd_entry_d a b' j' ∧
      Il_descent0_d ω Y' S' b' f' ∧
      M.mem T V ∧ M.mem N V ∧ M.mem K V ∧ M.mem H' V ∧ M.mem b' V ∧ M.mem f' V := by
  obtain_dep ⟨E,N,K,H',C,rows,arrows,new,root',steps',limits',TV,NV,KV,HV,CV,cap⟩ :=
    il_history_numeric_rank_l ZC hw diag linear zα empty root src κX JX kx th un steps limits sizeα sizeX
      lim rank wV aV cV
  let recode := rows.toIl_recode_rows_d
  obtain_dep ⟨m,A',R',q,e,X',R'',σ,base⟩ := recode.node_l Z diag zα
  have em := diag.model_function.2 z m c base.old_entry root
  subst m
  obtain_dep ⟨ex,er⟩ := smdl_unique_l I base.old_model src
  subst A' R'
  obtain_dep ⟨e',fix⟩ := (rows.bounds z q c X R e X' R'' σ base.archive root src base.code base.new_model).1 rfl
  subst e
  have iα := (diag.order.bound z i (diag.map_bound_l Z ij)).2
  obtain_dep ⟨m,A',R',p,d',Y',S',π,row⟩ := recode.node_l Z diag iα
  have em := diag.model_function.2 i m d row.old_entry id
  subst m
  obtain_dep ⟨ey,er⟩ := smdl_unique_l I row.old_model dst
  subst A' R'
  have old := diag.elementary z i j c X R d Y S ij root id src dst
  obtain_dep ⟨b',bY,bb⟩ := row.bij.1.1.2.2 b (old.1.1.output_mem_of_pairMember ab)
  obtain_dep ⟨j',ij'⟩ := arrows.image_edge_l Z diag.map_domain ij
  have jtest := arrows.read z i j q p c d' σ π j' ij base.archive row.archive base.code row.code ij'
  have ab' := (jtest.2 a b').mpr ⟨a,b,fix a (old.1.1.input_mem_of_pairMember ab),ab,bb⟩
  obtain_dep ⟨f',fn,read⟩ := ZF.exists_compositionFunction Z I (fn0_function_l kp bad.1) row.bij.1.1
  have descent : Il_descent0_d ω Y' S' b' f' := by
    refine ⟨fn0_of_function_l kp fn,?_,?_⟩
    · intro k kω x xY kx
      obtain_dep ⟨_,v,kv,vx⟩ := (read k x).mp kx
      exact (row.elem.relation_l I Z hw dst row.new_model vx bb).mp (bad.2.1 k kω v (bad.1.bound_l kv).2 kv)
    · intro k kω l lω kl x xY y yY kx ly
      obtain_dep ⟨_,u,ku,ux⟩ := (read k x).mp kx
      obtain_dep ⟨_,v,lv,vy⟩ := (read l y).mp ly
      exact (row.elem.relation_l I Z hw dst row.new_model vy ux).mp
        (bad.2.2 k kω l lω kl u (bad.1.bound_l ku).2 v (bad.1.bound_l lv).2 ku lv)
  obtain_dep ⟨W,WV,ww,cw⟩ := v_joint_bound_l I rank wV CV
  have fV := v_relation_mem_l I rank lim WV (fun p hp => by
    obtain_dep ⟨n,x,px⟩ := fn.1.1 p hp
    have entry : Rd_entry_d n x f' := ⟨p,px,hp⟩
    exact ⟨n,ww n (fn.input_mem_of_pairMember entry),x,
      cw x (cap i d' Y' S' row.new_entry row.new_model x (fn.output_mem_of_pairMember entry)),px⟩)
  exact_pack ⟨N,K,H',d',Y',S',j',b',f',new,root',steps',limits',row.new_entry,row.new_model,ij',ab',descent,
    TV,NV,KV,HV,v_transitive_l I rank C CV b' (cap i d' Y' S' row.new_entry row.new_model b' bY),fV⟩

end YesMetaZFC.SetTheory.Pmax
