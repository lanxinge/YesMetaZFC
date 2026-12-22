import YesMetaZFC.SetTheory.LargeCardinal.Iteration.CopyCollapseCommon
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.CopyRow
import YesMetaZFC.SetTheory.LargeCardinal.Extender.CopySuccessor
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.RelativeRankSegment
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.CopyFixedBound
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.ActivityRead
import YesMetaZFC.SetTheory.LargeCardinal.Extender.StrengthAgreement
import YesMetaZFC.SetTheory.LargeCardinal.Extender.RawCoherence
import YesMetaZFC.Model.SetTheory.Source.OmegaClosed
import YesMetaZFC.Model.SetTheory.Source.RankSizeInitial
import YesMetaZFC.Model.SetTheory.Source.RankClosure
import YesMetaZFC.SetTheory.LargeCardinal.Extender.OmegaClosed
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.CopyQuality
import YesMetaZFC.SetTheory.LargeCardinal.Extender.SetCopy
import YesMetaZFC.SetTheory.LargeCardinal.Extender.SuccessorApplication
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.CopyHistory
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.Tuple
import YesMetaZFC.SetTheory.RelationChain
import YesMetaZFC.SetTheory.TransitiveClosure
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.CopyExtend
import YesMetaZFC.Model.SetTheory.ClassChoice
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.CopyNice
import YesMetaZFC.Tactic.Witness.Let

/-! # 固定复制因子在实际共同秩层上的交换

共同层自身携带的支撑枚举，把有限幂子集交换提升为整层逐点交换。
两张复制图随后搬运同一秩历史，直接接到原关系后继的完整共同层。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
section
variable (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

/-- 只读取已经产生的共同层和同一因子，不另选原后继或工作秩段。 -/
theoremₛ Ic_row_d.collapse_agree_l
    {ω L L' K K' c Y S B σ u U β e P T d N R g a C Q q k W}
    (row : Ic_row_d hZF ω c Y B σ u U β)
    (owner : Ep_source_d I ω L K Y S) (norm : Ep_source_d I ω L K' P T)
    (my : Smem_d I c Y S) (mp : Smem_d I e P T) (mn : Smdl_d I d N R)
    (collapse : Smap_d I ω d e N P g) (bij : M.IsSetBijectionFromTo I g N P)
    (mc : Smem_d I a C Q) (ct : M.TransitiveSet C)
    (copy : Smap_d I ω e a P C q) (conjugate : It_comp_d g q k)
    (hW : M.mem W Y) (rank : Vr_d Y L W) (level : Er_level_d P L W)
    (limit : M.IsLimitOrdinal L) (exactness : Es_strength_d Y L P)
    (endσ : Rd_entry_d L L' σ) (endq : Rd_entry_d L L' q)
    (fixed : ∀ α α', M.mem α L → Rd_entry_d α α' σ → Rd_entry_d α α' q)
    (maps : Ea_maps_d ω L P q σ) :
    ∃ l V t, Rd_entry_d l L g ∧ Rd_entry_d V W g ∧
      (∀ x E, Rd_entry_d x E t ↔ M.mem x W ∧ Rd_entry_d E x g) ∧
      Ic_agree_d I Y S B σ N R C k L l L' W V W t := by
  obtain_dep ⟨S₀,Sb,Su,b,Kb,Ku,raw,mb,_,small,_,_,_,_,map⟩ := row
  have eq := (smdl_unique_l I raw my.1).2
  subst S₀
  obtain_dep ⟨J,f,_,hf,iso⟩ := level.code
  haveₛ same := maps.transitive_l via [small.transitive, iso.transitive, iso.bijection_l (ZF.modelsKP hZF)]
  chaseₛ [copy.1, level.member] at W as ⟨W',hWC,hWq⟩
  have hWσ := same.2.2.1 W' hWq
  have rankB := (map.hierarchy_l hZF owner.omega owner.transitive small.transitive my mb endσ hWσ).mp rank
  have rankC := (copy.hierarchy_l hZF owner.omega norm.transitive ct mp mc endq hWq).mp level.hierarchy
  have limit' := (map.limit_l hZF owner.omega owner.transitive small.transitive my mb endσ).mp limit
  exact ic_collapse_agree_l hZF owner.omega my owner.transitive mn mp norm.transitive collapse bij
    owner.cardinal_mem norm.cardinal_mem hW level.member rank level.hierarchy limit exactness
    small.transitive ct limit' (by chaseₛ) hWC rankB rankC hWσ hWq endσ endq
    conjugate (fun x x' hx hxx => (same.2.2.2 x x' hx).mpr hxx)

end

/-! ## 固定活动步的有限幂复制交换

真实历史的共同图在已规范化的前缀上就是恒等图。共同端点的全局缺失子集
排除临界点达到该端点；因此施加条件涉及的全部有限幂子集都落入共同秩段，
两条原复制图在这些对象上的值由历史的同一交换证书确定。
-/
section
variable (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

/-- 规范化只读取已有前驱方程，保留历史中给定的共同图。 -/
private theoremₛ ic_common_mem_graph_l {X R Y S L l U V D t c d}
    (h : Ic_common_d I X R Y S L l U V D t)
    (mx : Smem_d I c X R) (my : Smem_d I d Y S)
    (xt : M.TransitiveSet X) (yt : M.TransitiveSet Y) :
    ∀ x y, Rd_entry_d x y t ↔ M.mem x U ∧ y = x := by
  have rank := (rr_rank_mem_l I (ZF.modelsKP hZF) mx xt h.left_rank.1 h.left_rank.2.1).mp h.left_rank
  have dc x : M.mem x D ↔ M.mem x U := (h.carrier x).trans
    ⟨fun hx => ((mx.2 x U).mp hx.2).2.2,fun hx =>
      ⟨xt U h.left_rank.2.1 x hx,(mx.2 x U).mpr ⟨xt U h.left_rank.2.1 x hx,h.left_rank.2.1,hx⟩⟩⟩
  have eq := hZF.1.eq_of_same_members D U dc
  subst D
  have layer : Rr_layer_d I U Y S V t := by
    refine ⟨rank.transitive_l xt h.left_rank.2.1,h.right_rank.2.1,h.injection,h.image,?_⟩
    intro x y hxy z
    apply (h.pred x y hxy z).trans
    constructor
    · balance via []
    · rintro ⟨a,ha,az⟩
      have hx := xt U h.left_rank.2.1 x (by chaseₛ [h.injection.1])
      exact ⟨a,(mx.2 a x).mpr ⟨xt x hx a ha,hx,ha⟩,az⟩
  balance [layer.mem_l]

/-- 全局缺失子集迫使临界点严格低于共同端点，随后共同点方程给出全部复制交换。 -/
theoremₛ Ic_agree_d.mem_read_l
    {ω κ K K' X R A π Y S B σ L l φ U V D t c d a RA}
    (h : Ic_agree_d I X R A π Y S B σ L l φ U V D t)
    (source : Ep_source_d I ω κ K X R) (target : Ep_source_d I ω κ K' Y S)
    (mx my) (ma : Smem_d I a A RA)
    (copy : Smap_d I ω c a X A π) (ordinal : M.IsOrdinal κ)
    (agree : Ea_agree_d ω κ X Y) : M.mem κ L ∧ Ea_maps_d ω κ X π σ := by
  have rank := (rr_rank_mem_l I (ZF.modelsKP hZF) mx source.transitive
    h.common.left_rank.1 h.common.left_rank.2.1).mp h.common.left_rank
  have fixed := ic_common_mem_graph_l hZF h.common mx my source.transitive target.transitive
  obtain_dep ⟨x,hx,sub,missing⟩ := h.common.exactness.2.2
  have sub' : M.MemberSubset x L := fun v hv => ((mx.2 v L).mp
    (sub v (source.transitive x hx v hv)
      ((mx.2 v x).mpr ⟨source.transitive x hx v hv,hx,hv⟩))).2.2
  have absent : ¬ M.mem x Y := by
    intro hy
    apply missing x
    refine ⟨hx,hy,fun v => ⟨?_,?_⟩⟩
    · intro hv
      have vx := ((my.2 v x).mp hv).2.2
      have vu := rank.ordinal_subset_l hZF source.transitive h.common.left_rank.2.1 v (sub' v vx)
      exact ⟨v,source.transitive x hx v vx,
        (mx.2 v x).mpr ⟨source.transitive x hx v vx,hx,vx⟩,(fixed v v).mpr ⟨vu,rfl⟩⟩
    · rintro ⟨v',_,vx,vv⟩
      have eq := ((fixed v' v).mp vv).2
      subst v'
      have vx := ((mx.2 v x).mp vx).2.2
      exact (my.2 v x).mpr ⟨target.transitive x hy v vx,hy,vx⟩
  have not_le (le : M.MemberSubset L κ) : False := absent
    (agree.subset_l.set_l hZF source target hx (fun v hv => le v (sub' v hv)))
  have below : M.mem κ L := by
    rcases (rank.ordinal_l h.common.left_rank.2.1).trichotomy hZF.1 ordinal
      (KP.difference_exists_d (ZF.modelsKP hZF)) (KP.intersection_exists_d (ZF.modelsKP hZF) L κ) with eq | lt | gt
    · exact (not_le (fun v hv => (eq v).mp hv)).elim
    · exact (not_le (ordinal.transitive L lt)).elim
    · exact gt
  have limit := (copy.limit_l hZF source.omega source.transitive h.left_trans mx ma h.left_end).mpr h.limit
  haveₛ low := source.rank_agree_l via
    [h.common.left_rank.2.1, rank.ordinal_subset_l hZF source.transitive h.common.left_rank.2.1 κ below]
  refine ⟨below,?_⟩
  intro n D' E E' hn space hE subE image
  exact h.points E E' E image ((fixed E E).mpr ⟨(low n D' E hn space subE).mpr hE,rfl⟩)

/-- 指定原活动步自动读取其两源及历史交换，不另要求源理论或规范化假设。 -/
theoremₛ Ic_history_d.fixed_read_l
    {ω c₀ T Q G E L m H ST QT GT i n X A π z Z α Y B σ u U β c d b j p κ ρ F}
    (nice : It_pnice_d hZF ω c₀ ω T Q G E L)
    (hist : Ic_history_d hZF ω T Q G E L m H ST QT GT)
    (old : Ic_at_d H i X A π z Z α) (top : Ic_at_d H n Y B σ u U β)
    (hn : M.mem n ω) (before : i = n ∨ M.mem i n)
    (qd : Rd_entry_d i d Q) (qc : Rd_entry_d n c Q) (event : Rd_entry_d n p E)
    (payload : It_payload_d p κ ρ F) (active : It_active_d hZF ω c d b j p) :
    Ea_maps_d ω κ X π σ ∧ ∃ κ', Rd_entry_d κ κ' π ∧ Rd_entry_d κ κ' σ ∧ Ea_agree_d ω κ' Z U := by
  have level := (nice.levels n ρ).mpr ⟨p,κ,F,event,payload⟩
  obtain_dep ⟨d',qd',_,row⟩ := hist.row_l hZF old
  have eq := nice.tree.diagram.model_function.2 i d' d qd' qd
  subst d'
  obtain_dep ⟨c',qc',_,own⟩ := hist.row_l hZF top
  have eq := nice.tree.diagram.model_function.2 n c' c qc' qc
  subst c'
  have data := row
  obtain_dep ⟨R,RA,RZ,a,KA,KZ,mx₀,ma,mz,sa,az,hA,ra,hα,copy⟩ := data
  have data := own
  obtain_dep ⟨S,RB,RU,a',KB,KU,my₀,mb,mu,sb,bu,hB,rb,hβ,map⟩ := data
  obtain_dep ⟨X',R',mx,xt⟩ := fillₛ nice.active_prefix_l via []
  obtain_dep ⟨eqX,eqR⟩ := smdl_unique_l I mx.1 mx₀
  subst X' R'
  obtain_dep ⟨Y',S',my,yt⟩ := fillₛ nice.active_prefix_l via [Or.inl rfl]
  obtain_dep ⟨eqY,eqS⟩ := smdl_unique_l I my.1 my₀
  subst Y' S'
  obtain_dep ⟨X',R',K,mx',parent⟩ := (row.source_l hZF).mem_l hZF ⟨X,R,mx,xt⟩
  obtain_dep ⟨eqX,eqR⟩ := smdl_unique_l I mx'.1 mx.1
  subst X' R'
  obtain_dep ⟨Y',S',K',my',owner⟩ := (own.source_l hZF).mem_l hZF ⟨Y,S,my,yt⟩
  obtain_dep ⟨eqY,eqS⟩ := smdl_unique_l I my'.1 my.1
  subst Y' S'
  obtain_dep ⟨loc,agree,K₀,_,_,_,_,_,_,_,_,_,_,source,_⟩ := fillₛ active.system_l via []
  have ordinal := (fillₛ loc.ordinals_l .. yt ⟨c,my⟩).1
  have back : Ea_agree_d ω κ X Y := fun n D A hn space sub => (agree n D A hn space sub).symm
  obtain ⟨K₁,target⟩ := fillₛ back.subset_l.alphabet_l via [hZF]
  chaseₛ [copy.1, source.cardinal_mem] at κ as ⟨κ',hκA,hκπ⟩
  have ord' := copy.ordinal_l hZF source.omega xt sa.transitive mx ma hκπ ordinal
  have below := copy.ordinal_le_l hZF source.omega xt sa.transitive mx ma hκπ ordinal
  have ωκ' : M.MemberSubset ω κ' := fun v hv => below v (source.below v hv)
  have finish (hκσ : Rd_entry_d κ κ' σ) (small : Ea_agree_d ω κ' A B) : Ea_agree_d ω κ' Z U := by
    obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,outer,_,_,_,_⟩ := row.rebase_l hZF ord' ωκ' hκπ
    obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,outer',_,_,_,_⟩ := fillₛ own.rebase_l via []
    haveₛ left := outer.source.rank_agree_l via [hZF]
    haveₛ right := outer'.source.rank_agree_l via [hZF, map.1.1.output_mem_of_pairMember hκσ]
    exact fun n D C hn space sub => (left n D C hn space sub).symm.trans
      ((small n D C hn space sub).trans (right n D C hn space sub))
  have same (eqA : A = B) (eqπ : π = σ) :
      Ea_maps_d ω κ X π σ ∧ ∃ κ', Rd_entry_d κ κ' π ∧ Rd_entry_d κ κ' σ ∧ Ea_agree_d ω κ' Z U := by
    have hκσ := eqπ ▸ hκπ
    have small : Ea_agree_d ω κ' A B := by
      intro n D C hn space sub
      rw [eqA]
    exact ⟨fun _ _ _ _ _ _ _ _ h => eqπ ▸ h,κ',hκπ,hκσ,finish hκσ small⟩
  rcases before with eq | lt
  · subst i
    balance [same] via [(fillₛ old.unique_l .. hist.function top)]
  rcases (fillₛ hist.past via []).prior_l with
      ⟨_,_,_,_,eqA,eqπ⟩ | ⟨μ,l,φ,V,W,D,t,d',c',R',S',qd',qc',mx',my',common⟩
  · balance [same]
  have eq := nice.tree.diagram.model_function.2 i d' d qd' qd
  subst d'
  have eq := nice.tree.diagram.model_function.2 n c' c qc' qc
  subst c'
  have eq := (smdl_unique_l I mx' mx.1).2
  subst R'
  have eq := (smdl_unique_l I my' my.1).2
  subst S'
  obtain_dep ⟨low,maps⟩ := fillₛ common.mem_read_l via []
  have rank := (rr_rank_mem_l I (ZF.modelsKP hZF) mx xt
    common.common.left_rank.1 common.common.left_rank.2.1).mp common.common.left_rank
  have hκV := rank.ordinal_subset_l hZF xt common.common.left_rank.2.1 κ low
  have fixed := ic_common_mem_graph_l hZF common.common mx my xt yt
  haveₛ hκσ := common.points .. hκπ ((fixed κ κ).mpr ⟨hκV,rfl⟩)
  obtain_dep ⟨C,hCA,hCB,rCA,rCB,hVC,_⟩ := common.work
  have hκC := ((ma.2 κ' C).mp ((copy.relation_l I hZF source.omega mx.1 ma.1 hκπ hVC).mp
    ((mx.2 κ V).mpr ⟨source.cardinal_mem,common.common.left_rank.2.1,hκV⟩))).2.2
  obtain_dep ⟨KA',sa'⟩ := sa.rebase_l hκA ωκ'
    (sc_ordinal_small_l hZF sa.omega sa.transitive ma sa.theory hκA ord')
  chaseₛ as hκB : M.mem κ' B
  obtain_dep ⟨KB',sb'⟩ := sb.rebase_l hκB ωκ'
    (sc_ordinal_small_l hZF sb.omega sb.transitive mb sb.theory hκB ord')
  haveₛ left := sa'.rank_agree_l via [common.limit]
  haveₛ right := sb'.rank_agree_l via [common.limit]
  have small : Ea_agree_d ω κ' A B := fun n D C hn space sub =>
    (left n D C hn space sub).symm.trans (right n D C hn space sub)
  balance via []

end

/-! ## 实际复制行的规范源与同一活动系统

工作外层的枝反射和完整结构核限制到已有的小秩段，再沿同一复制图回拉。
规范原源由此取得层级、幂集、覆盖和不可达闭包；两份实际行自动供应
给定原活动的测度族和协调性，不增加源公理或闭包假设。
-/
section
variable (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

theoremₛ Ic_row_d.source_closure_l {ω c X A π z Z α R}
    (row : Ic_row_d hZF ω c X A π z Z α) (mx : Smem_d I c X R) (xt : M.TransitiveSet X) :
    ∃ K, Ep_source_d I ω ω K X R ∧ Sc_branch_d ω X ∧ Sc_hierarchy_d X ∧
      Sc_power_d X ∧ Sc_cover_d X ∧ Sc_inaccessible_closure_d I ω X := by
  obtain_dep ⟨X₀,R₀,K₀,mx₀,source⟩ := (row.source_l hZF).mem_l hZF ⟨X,R,mx,xt⟩
  obtain_dep ⟨ex,er⟩ := smdl_unique_l I mx₀.1 mx.1
  subst X₀ R₀
  obtain_dep ⟨R₁,S,V,a,K,K',raw,ma,mz,small,outer,hA,rank,limit,map⟩ := row
  have er := (smdl_unique_l I raw mx.1).2
  subst R₁
  obtain_dep ⟨hierarchy,power,_,closure⟩ := outer.read_l hZF
  have branches := (outer.closed.bounded_l I).branch_l (ZF.modelsKP hZF)
    outer.source.omega outer.source.transitive mz outer.source.omega_mem
  haveₛ ba := branches.rank_l via [outer.source.transitive, small.omega_mem]
  haveₛ ha := hierarchy.rank_l via [outer.source.transitive]
  haveₛ pa := power.rank_l via [outer.source.transitive]
  have ca := sc_rank_cover_l outer.source.transitive hA rank
  haveₛ ia := closure.rank_l via [outer.source.transitive, (outer.source.algebra_l (ZF.modelsKP hZF)).pair]
  exact_pack ⟨K₀,source,
    ba.pull_l hZF source.omega xt small.transitive source.omega_mem mx ma map,
    (fillₛ sc_hierarchy_iff_l via [source.omega, small.transitive]).mpr ha,
    (fillₛ sc_power_iff_l via [source.omega, small.transitive]).mpr pa,
    (fillₛ sc_cover_iff_l via [source.omega, small.transitive]).mpr ca,
    (sc_inaccessible_closure_iff_l hZF source.omega xt small.transitive
      (source.algebra_l (ZF.modelsKP hZF)).pair (small.algebra_l (ZF.modelsKP hZF)).pair
      mx ma map source.omega_mem).mpr ia⟩

/-- 当前活动已给出的不可达支撑，取得同一规范源中的整层枚举及关系码。 -/
theoremₛ Ic_row_d.level_l {ω c X A π z Z α R L}
    (row mx xt)
    (card : Sc_inaccessible_d ω X L) :
    M.IsLimitOrdinal L ∧ Sc_regular_d X L ∧ Sc_rank_size_d I X L ∧ ∃ W, Er_level_d X L W := by
  obtain_dep ⟨K,source,_,_,_,_,closure⟩ := row.source_closure_l hZF mx xt
  obtain_dep ⟨regular,sizes⟩ := closure L card
  obtain_dep ⟨W,f,hW,rank,hf,bij⟩ := sizes.level
  obtain_dep ⟨T,hT,_,iso⟩ := fillₛ ep_transitive_code_l via [rank.transitive_l xt hW]
  exact_pack ⟨card.limit_l (ZF.modelsKP hZF) xt (source.algebra_l (ZF.modelsKP hZF)).pair,
    regular,sizes,W,hW,rank,T,f,hT,hf,iso⟩

/-- 两份真实规范行读取给定活动，并自动生产同一原系统所需的测度族及协调性。 -/
theoremₛ It_active_d.row_data_l
    {ω c d b j p κ ℓ F X R Y S A π z Z α B σ u U β}
    (ownerRow : Ic_row_d hZF ω c X A π z Z α) (parentRow : Ic_row_d hZF ω d Y B σ u U β)
    (mx xt) (my : Smem_d I d Y S) (yt : M.TransitiveSet Y)
    (payload : It_payload_d p κ ℓ F) (active : It_active_d hZF ω c d b j p) :
    It_local_d I ω X R κ ℓ F ∧ Ea_agree_d ω κ X Y ∧
      ∃ Ko Kp J O Z₀ H q V W r N T, Ep_source_d I ω κ Ko X R ∧ Ep_source_d I ω κ Kp Y S ∧
        Em_source_d ω κ ℓ Y F ∧ Ec_source_d I ω κ ℓ Y F ∧
        Ep_system_d I ω κ ℓ Y S F J O Z₀ H q V W ∧ Di_limit_d H q V W r N T ∧
        Smdl_d I b N T ∧ Smap_d I ω d b Y N j ∧ Ep_constants_d Y r j := by
  obtain_dep ⟨X₀,R₀,K₀,mx₀,owner₀⟩ := (ownerRow.source_l hZF).mem_l hZF ⟨X,R,mx,xt⟩
  obtain ⟨rfl,rfl⟩ := smdl_unique_l I mx.1 mx₀.1
  obtain_dep ⟨Y₀,S₀,K₁,my₀,parent₀⟩ := (parentRow.source_l hZF).mem_l hZF ⟨Y,S,my,yt⟩
  obtain_dep ⟨ey,es⟩ := smdl_unique_l I my₀.1 my.1
  subst Y₀ S₀
  obtain_dep ⟨loc,agree,Kp,J,O,Z₀,H,q,V,W,r,N,T,parent,system,limit,target,embed,constants⟩ :=
    (fillₛ active.system_l via [])
  have ordinal := (fillₛ loc.ordinals_l .. xt ⟨c,mx⟩).1
  have data := loc
  obtain_dep ⟨_,hk,_,_,pre⟩ := (it_local_mem_l I ⟨c,mx⟩).mp data
  rw [ex_short_m, Formula.satisfies_conj_iff, ex_pre_m, Formula.satisfies_conj_iff,
    Formula.satisfies_conj_iff, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff] at pre
  obtain_dep ⟨Ko,owner⟩ := owner₀.rebase_l hk (ordinal.transitive ω pre.1.2.2.1)
    (fillₛ sc_ordinal_small_l via [owner₀.omega, owner₀.theory])
  have family := (loc.measures_l hZF owner.omega (owner.read_source_l hZF) ⟨c,mx⟩ owner.theory).transfer_l agree
  have coherent := (loc.coherent_l hZF (owner.read_source_l hZF) ⟨c,mx⟩).transfer_l hZF agree
  balance via []

end

/-! ## 给定原后继与所属源的共同支撑秩段

所属行与同一坍塌目标的真实复制行提供全部闭包。只在实际临界点和支撑
重定源证书，再把原最大强度送入指定后继；共同秩段、源内枚举及两个
支撑源一并返回，供同一原目标的共同图直接使用。
-/
section
variable (hZFC : M.Models ZFC)
local_alias "hZF" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

theoremₛ It_local_d.fixed_rank_l
    {ω κ K X R Y S L F N T d B σ u U β b C τ z Z α}
    (source : Ep_source_d I ω κ K X R)
    (ownerRow : Ic_row_d hZF ω d Y B σ u U β)
    (normRow : Ic_row_d hZF ω b N C τ z Z α)
    (my : Smem_d I d Y S) (yt : M.TransitiveSet Y) (mn : Smem_d I b N T)
    (agree : Ea_agree_d ω κ X Y) (loc : It_local_d I ω Y S κ L F)
    (strength : Ex_strength_d I ω κ L Y F) (card : Sc_inaccessible_d ω Y L)
    (next : Ep_successor_d hZF ω κ L X R F N T) (member : M.mem L N) :
    ∃ Ko Kn, Ep_source_d I ω L Ko Y S ∧ Ep_source_d I ω L Kn N T ∧
      ∃ W, M.mem W Y ∧ Vr_d Y L W ∧ Er_level_d N L W ∧
        Sc_rank_size_d I N L ∧ Es_strength_d Y L N := by
  -- 传递性读取指定后继的实际坍塌；这里没有另选目标。
  have nt : M.TransitiveSet N := by
    obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,trans,_⟩ := next
    exact trans
  obtain_dep ⟨K₀,owner₀,branches,_,power,cover,_⟩ := ownerRow.source_closure_l hZF my yt
  obtain_dep ⟨K₁,target₀,_,hierarchy,targetPower,_,_⟩ := normRow.source_closure_l hZF mn nt
  obtain_dep ⟨limit,_,sizes,_⟩ := ownerRow.level_l hZF my yt card
  have ord := (fillₛ loc.ordinals_l .. yt ⟨d,my⟩).1
  have data := loc
  obtain_dep ⟨_,hκ,hL,_,_⟩ := data
  have inaccessible := card
  obtain_dep ⟨_,_,valid⟩ := inaccessible
  have above : M.mem ω L := ((Formula.satisfies_conj_iff ..).mp valid).1
  have below : M.MemberSubset ω L := limit.1.transitive ω above
  -- 有限幂和内部编号只随实际 κ、L 重定，模型及其关系码保持同一份。
  obtain ⟨Kκ,owner⟩ := owner₀.rebase_l hκ source.below
    (sc_ordinal_small_l hZF source.omega yt my owner₀.theory hκ ord)
  obtain_dep ⟨Ko,ownerL⟩ := owner₀.rebase_l hL below
    (sc_ordinal_small_l hZF source.omega yt my owner₀.theory hL limit.1)
  obtain_dep ⟨Kn,target⟩ := fillₛ target₀.rebase_l via
    [sc_ordinal_small_l hZF source.omega nt mn target₀.theory member limit.1]
  obtain_dep ⟨W,hW,rank,level,sizes',exactness,_⟩ :=
    (fillₛ loc.rank_agree_l via [])
  balance via []

end

/-! ## 固定原活动系统的实际工作后继

所属行搬运同一扩展器的最大强度与不可达性；外层实际施加它后，
给定原商极限经代表复制进入这条大超幂边的集合像 j(A)。原目标、原常值边、
复制因子和代表求值均保留，下一行不预设原后继良基或已有共同层。
-/

/-- 同一次原商、大商和复制因子的证书，供下一共同层读取原代表。 -/
noncomputable def Ic_fixed_factor_d (hZF : M.Models ZF)
    (ω κ L F c b j₀ κ' L' F' z v j A C π σ k : M.Domain) : Prop :=
  let I := kp_pair_l (ZF.modelsKP hZF)
  ∃ X R P Rₚ Z Rz N Rn a Sc a₀ Ra,
    Smem_d I c X R ∧ Smdl_d I b P Rₚ ∧ Smem_d I z Z Rz ∧ Smem_d I v N Rn ∧ Smem_d I a C Sc ∧
    Smem_d I a₀ A Ra ∧ Smap_d I ω c a₀ X A π ∧ Smap_d I ω c b X P j₀ ∧ Smap_d I ω b a P C k ∧
    ∃ J O D H p T V q,
      Ep_system_d I ω κ L X R F J O D H p T V ∧ Di_limit_d H p T V q P Rₚ ∧ Ep_constants_d X q j₀ ∧
      ∃ J₁ O₁ D₁ H₁ p₁ T₁ V₁ q₁ b₁ P₁ R₁ i₁ g₁,
        Ep_system_d I ω κ' L' Z Rz F' J₁ O₁ D₁ H₁ p₁ T₁ V₁ ∧ Di_limit_d H₁ p₁ T₁ V₁ q₁ P₁ R₁ ∧
        Smdl_d I b₁ P₁ R₁ ∧ Wc_graph_d P₁ R₁ g₁ ∧ M.IsSetBijectionFromTo I g₁ P₁ N ∧
        Smap_d I ω b₁ v P₁ N g₁ ∧ Smap_d I ω z v Z N j ∧ Ep_constants_d Z q₁ i₁ ∧ It_comp_d i₁ g₁ j ∧
        ∃ J₂ O₂ D₂ H₂ p₂ T₂ V₂ q₂ b₂ P₂ R₂ τ ν,
          Ep_system_d I ω κ' L' A Ra F' J₂ O₂ D₂ H₂ p₂ T₂ V₂ ∧
          Di_limit_d H₂ p₂ T₂ V₂ q₂ P₂ R₂ ∧ Smdl_d I b₂ P₂ R₂ ∧
          Smap_d I ω b b₂ P P₂ τ ∧ Smap_d I ω b₂ a P₂ C ν ∧
          (∀ E B, Rd_entry_d E B τ ↔ M.mem E P ∧ ∃ u, Rd_entry_d u E q ∧ Ec_node_d π σ q₂ u B) ∧
          (∀ a f E x, Ep_repr_d q₂ a f E → Rd_entry_d E x ν → Ep_value_d q₁ g₁ a f x) ∧
          It_comp_d τ ν k ∧ ∀ a a' f f' E x, Rd_entry_d a a' σ → Rd_entry_d f f' π →
            Ep_repr_d q a f E → Ep_value_d q₁ g₁ a' f' x → Rd_entry_d E x k

section
variable (hZFC : M.Models ZFC)
local_alias "hZF" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

/-- 两份实际行和真实活动系统生成下一行，兼容性只用已经读取的有限幂交换。 -/
theoremₛ Ic_row_d.fixed_step_l
    {ω c X A π z Z α d Y B σ u U β R S b j₀ p κ κ' L F}
    (row : Ic_row_d hZF ω c X A π z Z α) (own : Ic_row_d hZF ω d Y B σ u U β)
    (mx : Smem_d I c X R) (xt : M.TransitiveSet X) (my : Smem_d I d Y S) (yt : M.TransitiveSet Y)
    (payload : It_payload_d p κ L F) (active : It_active_d hZF ω d c b j₀ p)
    (strength : Ex_strength_d I ω κ L Y F) (card : Sc_inaccessible_d ω Y L)
    (maps : Ea_maps_d ω κ X π σ) (hκπ : Rd_entry_d κ κ' π) (hκσ : Rd_entry_d κ κ' σ)
    (compatible : Ea_agree_d ω κ' Z U) :
    ∃ P Rₚ N v C γ j k L' F', Smdl_d I b P Rₚ ∧ Ic_row_d hZF ω b P C k v N γ ∧
      Rd_entry_d L L' σ ∧ Rd_entry_d F F' σ ∧ Rd_entry_d α γ j ∧ Rd_entry_d A C j ∧
      It_ultra_d I ω κ' L' F' z v j ∧
      (∀ x x' y y', Rd_entry_d x x' π → Rd_entry_d x y j₀ → Rd_entry_d x' y' j → Rd_entry_d y y' k) ∧
      Wf_rel_d P Rₚ ∧ It_source_d hZF ω b ∧ Ic_quality_d hZF ω κ' L' F' u U ∧
      (∃ D, M.mem D U ∧ Vr_d U L' D ∧ Er_level_d N L' D ∧ Sc_rank_size_d I N L' ∧
        Es_strength_d U L' N ∧ ∀ η, M.mem η L' → Ea_agree_d ω η U N) ∧
      Ic_fixed_factor_d hZF ω κ L F c b j₀ κ' L' F' z v j A C π σ k := by
  obtain_dep ⟨loc,agree,Ko,Kp,J₀,O₀,D₀,H₀,p₀,T₀,V₀,q₀,P,Rₚ,owner,parent,family,coherent,
    system₀,limit₀,original,embed₀,constants₀⟩ := fillₛ active.row_data_l via []
  have data := row
  obtain_dep ⟨R₀,Ra,Rz,a,Ka,Kz,raw,ma,mz,small,ambient,hA,ra,hα,copy⟩ := data
  have eq := (smdl_unique_l I raw mx.1).2
  subst R₀
  have data := own
  obtain_dep ⟨S₀,Rb,Ru,a₁,Kb,Ku,raw,mb,mu,cut,outer,hB,rb,hβ,map⟩ := data
  have eq := (smdl_unique_l I raw my.1).2
  subst S₀
  have ordinal := (fillₛ loc.ordinals_l .. yt ⟨d,my⟩).1
  have ord' := copy.ordinal_l hZF parent.omega xt small.transitive mx ma hκπ ordinal
  have below := copy.ordinal_le_l hZF parent.omega xt small.transitive mx ma hκπ ordinal
  have ωκ' : M.MemberSubset ω κ' := fun x hx => below x (parent.below x hx)
  chaseₛ as hκA : M.mem κ' A
  chaseₛ as hκB : M.mem κ' B
  obtain_dep ⟨Ka',sa⟩ := small.rebase_l hκA ωκ'
    (sc_ordinal_small_l hZF parent.omega small.transitive ma small.theory hκA ord')
  have hκZ := ambient.source.transitive A hA κ' hκA
  obtain_dep ⟨Kz',az⟩ := fillₛ ambient.rebase_l via
    [sc_ordinal_small_l hZF parent.omega ambient.source.transitive mz ambient.source.theory hκZ ord']
  have hκU := outer.source.transitive B hB κ' hκB
  obtain_dep ⟨Ku',ou⟩ := fillₛ outer.rebase_l via
    [sc_ordinal_small_l hZF parent.omega outer.source.transitive mu outer.source.theory hκU ord']
  chaseₛ [map.1, strength.2.2.1] at L as ⟨L',hL',hL⟩
  chaseₛ [map.1, strength.2.2.2.1] at F as ⟨F',hF',hF⟩
  have hw := map.omega_l I hZF parent.omega yt cut.transitive my mb owner.omega_mem
  have loc' := loc.map_l hZF parent.omega my.1 mb.1 map hw hκσ hL hF
  have strong' := strength.map_l hZF parent.omega yt cut.transitive my mb map cut.theory hκσ hL hF
  have card' := card.map_l hZF parent.omega yt cut.transitive my mb map hL
  have card_u := card'.of_rank_l hZF ou.source.transitive (ou.source.algebra_l (ZF.modelsKP hZF)).pair hB rb hβ
  obtain_dep ⟨_,power,cover,inaccessible⟩ := ou.read_l hZF
  obtain_dep ⟨regular,sizes⟩ := inaccessible L' card_u
  have above : M.mem ω L' := (Formula.satisfies_mem_iff _ _ _).mp
    ((Formula.satisfies_conj_iff _ _ _).mp card_u.2.2).1
  obtain_dep ⟨up,strong,card_full,N,Rn,v,j,Kn,D,hn,big,next,hD,rD,level,rank_size,exactness,later⟩ :=
    az.rank_apply_l hZFC ou.source (ou.closed.bounded_l I) power cover (regular ω above) sizes
      compatible mz hB rb hβ ⟨a₁,mb⟩ loc' strong' card'
  -- 同一大超幂边搬运原工作秩段及其高度，得到实际的集合像。
  have hj := big.elementary_l hZF mz.1 hn.1
  chaseₛ [hj.1] at A as ⟨C,hC,hAC⟩
  obtain_dep ⟨E,e,hE,he,cert⟩ := ra
  have hαZ := sc_function_domain_mem_l hZF parent.omega az.source.transitive mz az.source.theory he (cert A hA).2.1
  have ra : Vr_d Z α A := ⟨E,e,hE,he,cert⟩
  chaseₛ [hj.1] at α as ⟨γ,hγ,hαγ⟩
  have rc := (hj.hierarchy_l hZF parent.omega az.source.transitive next.source.transitive mz hn hαγ hAC).mp ra
  have hγlim := (hj.limit_l hZF parent.omega az.source.transitive next.source.transitive mz hn hαγ).mp hα
  have hwj := hj.omega_l I hZF parent.omega az.source.transitive next.source.transitive mz hn az.source.omega_mem
  have hωC := ((hn.2 ω C).mp ((hj.relation_l I hZF parent.omega mz.1 hn.1 hwj hAC).mp
    ((mz.2 ω A).mpr ⟨az.source.omega_mem,hA,small.omega_mem⟩))).2.2
  obtain_dep ⟨a₂,Sc,mc⟩ := smdl_membership_l I hZF ⟨ω,hωC⟩
  have relation := ep_set_membership_l hZF az.source next.source mz hn hj ma mc hAC
  obtain_dep ⟨r,_,hr⟩ := ep_set_restriction_l hZF az.source next.source mz hn hj ma.1 mc.1 hAC relation
  obtain_dep ⟨Kc,sc⟩ := (it_source_mem_l hZF ma small).image_mem_l hZF ma.1 mc
    (rc.transitive_l next.source.transitive hC) hr
  -- 原源与完整工作源的两份商系统由同一次代表复制连接。
  have reverse : Ea_agree_d ω κ' U Z := fun n D A hn space sub => (compatible n D A hn space sub).symm
  have family' := (up.measures_l hZF parent.omega (ou.source.read_source_l hZF) ⟨u,mu⟩ ou.source.theory).transfer_l reverse
  have coherent' := (up.coherent_l hZF (ou.source.read_source_l hZF) ⟨u,mu⟩).transfer_l hZF reverse
  have saved := big
  obtain_dep ⟨Z₀,Rz₀,N₀,Rn₀,J₁,O₁,D₁,H₁,p₁,T₁,V₁,q₁,b₁,P₁,R₁,i₁,g₁,
    mz₀,mn₀,system₁,limit₁,model₁,wc,bij,hg,_,constants₁,_,comp⟩ := saved
  obtain_dep ⟨eqZ,eqR⟩ := smdl_unique_l I mz₀.1 mz.1
  subst Z₀ Rz₀
  obtain_dep ⟨eqN,eqR⟩ := smdl_unique_l I mn₀.1 hn.1
  subst N₀ Rn₀
  haveₛ rank_agree := az.source.rank_agree_l via [hZF]
  obtain_dep ⟨J₂,O₂,D₂,H₂,p₂,T₂,V₂,q₂,b₂,P₂,R₂,τ,ν,k,system₂,limit₂,model₂,hτ,hν,hk,
    nodes,values,copied,commute,factor⟩ :=
    ep_set_factor_l hZFC parent sa az.source next.source mx ma mz hn mc copy hκπ
      yt cut.transitive my mb map owner.theory owner.omega_mem hL hF family family' coherent coherent' maps
      system₀ limit₀ original constants₀ system₁ limit₁ model₁ hg hj constants₁ comp hAC
      (fun n D A hn space sub => (rank_agree n D A hn space sub).mpr)
  -- 原后继的完整源和良基性从实际集合像沿 k 回传，绝不先假定原后继为隶属模型。
  have ready := (it_source_mem_l hZF mc sc).pull_l hZF original mc.1 hk
  have wfC : Wf_rel_d C Sc := by
    intro B _ ne
    obtain_dep ⟨x,hx,minimal⟩ := KP.mem_minimal_exists_d (ZF.modelsKP hZF) ne
    exact ⟨x,hx,fun y hy edge => minimal y hy ((mc.2 y x).mp edge).2.2⟩
  have wf := wf_of_map_l hZF wfC (fn0_of_function_l (ZF.modelsKP hZF) hk.1.1)
    (fun a b x y edge ha hb => (hk.relation_l I hZF parent.omega original mc.1 ha hb).mp edge)
  obtain ⟨Kn',nextω⟩ := next.rebase_l hZF next.source.omega_mem (fun _ h => h)
    (next.source.cardinal_small.mono_mem_l I hn next.source.omega_mem next.source.below)
  exact_pack ⟨P,Rₚ,N,v,C,γ,j,k,L',F',original,
    ⟨Rₚ,Sc,Rn,a₂,Kc,Kn',original,mc,hn,sc,nextω,hC,rc,hγlim,hk⟩,
    hL,hF,hαγ,hAC,big,commute,wf,ready,⟨Ru,parent.omega,ou.source.transitive,mu,up,strong,card_full⟩,
    ⟨D,hD,rD,level,rank_size,exactness,later⟩,
    ⟨X,R,P,Rₚ,Z,Rz,N,Rn,a₂,Sc,a,Ra,mx,original,mz,hn,mc,ma,copy,embed₀,hk,
      J₀,O₀,D₀,H₀,p₀,T₀,V₀,q₀,system₀,limit₀,constants₀,
      J₁,O₁,D₁,H₁,p₁,T₁,V₁,q₁,b₁,P₁,R₁,i₁,g₁,system₁,limit₁,model₁,wc,bij,hg,hj,constants₁,comp,
      J₂,O₂,D₂,H₂,p₂,T₂,V₂,q₂,b₂,P₂,R₂,τ,ν,system₂,limit₂,model₂,hτ,hν,nodes,values,factor,copied⟩⟩

end

/-! ## 给定原商的坍塌及固定复制图的共轭

原系统和原常值图保持不变。已证良基性给出这个原目标的完整 Mostowski 同构，
原复制图沿其逆图共轭；两条复合方程将后续支撑证明接回同一个原目标。
-/
section
variable (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

theoremₛ Ep_system_d.fixed_collapse_l
    {ω κ K L X R F J O Z A p V W q b P Rp c j a C k}
    (source : Ep_source_d I ω κ K X R) (mx : Smem_d I c X R)
    (system : Ep_system_d I ω κ L X R F J O Z A p V W)
    (limit : Di_limit_d A p V W q P Rp) (model : Smdl_d I b P Rp)
    (embed : Smap_d I ω c b X P j) (constants : Ep_constants_d X q j)
    (wf : Wf_rel_d P Rp) (copy : Smap_d I ω b a P C k) :
    ∃ N T d g inv j' k', Smem_d I d N T ∧ M.TransitiveSet N ∧ Wc_graph_d P Rp g ∧
      M.IsSetBijectionFromTo I g P N ∧ Smap_d I ω b d P N g ∧
      M.IsSetBijectionFromTo I inv N P ∧ (∀ x y, Rd_entry_d y x inv ↔ Rd_entry_d x y g) ∧
      Smap_d I ω d b N P inv ∧ Smap_d I ω d a N C k' ∧ It_comp_d g k' k ∧ It_comp_d j g j' ∧
      It_ultra_d I ω κ L F c d j' ∧ Ep_successor_d hZF ω κ L X R F N T ∧
      ∃ K', Ep_source_d I ω ω K' N T := by
  have ext : Wc_ext_d X R := fun x hx y hy same => hZF.1.eq_of_same_members x y (fun z =>
    ⟨fun hz => ((mx.2 z y).mp ((same z (source.transitive x hx z hz)).mp
      ((mx.2 z x).mpr ⟨source.transitive x hx z hz,hx,hz⟩))).2.2,
      fun hz => ((mx.2 z x).mp ((same z (source.transitive y hy z hz)).mpr
      ((mx.2 z y).mpr ⟨source.transitive y hy z hz,hy,hz⟩))).2.2⟩)
  obtain_dep ⟨N,g,inv,d,T,trans,collapse,bij,mn,hg,bi,inverse,back⟩ :=
    wc_smaps_l hZF source.omega model wf (embed.extensional_l hZF source.omega mx.1 model ext)
  obtain_dep ⟨j',hj,js⟩ := smap_comp_l I hZF embed hg
  chaseₛ as comp : It_comp_d j g j'
  obtain_dep ⟨k',hk,ks⟩ := smap_comp_l I hZF back copy
  have conjugate : It_comp_d g k' k := by
    refine ⟨copy.1.1.1.1,fun x y => ⟨?_,?_⟩⟩
    · chaseₛ
    · chaseₛ
  have ultra : It_ultra_d I ω κ L F c d j' :=
    ⟨X,R,N,T,J,O,Z,A,p,V,W,q,b,P,Rp,j,g,mx,mn,system,limit,model,
      collapse,bij,hg,embed,constants,hj,comp⟩
  haveₛ hw := hj.omega_l via [source.omega, source.transitive, source.omega_mem]
  obtain_dep ⟨K',next⟩ := source.successor_l hZF mx mn trans hj
    (by chaseₛ) (fun _ h => h)
    ((hj.small_l I hZF source.omega mx.1 mn.1 hw).mp
      (source.cardinal_small.mono_mem_l I mx source.omega_mem source.below))
  exact_pack ⟨N,T,d,g,inv,j',k',mn,trans,collapse,bij,hg,bi,inverse,back,hk,conjugate,comp,ultra,
    ⟨J,O,Z,A,p,V,W,q,b,P,Rp,d,g,system,limit,model,mn,trans,collapse,bij,hg⟩,K',next⟩

end

/-! ## 固定复制后继在支撑以下的实际对应

原商只使用因子包中保存的那一份系统。已证良基性给出同对象的坍塌呈示，
原复制图沿其逆图共轭；同一次代表方程随后确定全部支撑子集的复制值。
规范后继仍以原工作集合像为目标，因而也返回一条可直接读取结构闭包的真实行。
-/
section
variable (hZFC : M.Models ZFC)
local_alias "hZF" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

theoremₛ Ic_fixed_factor_d.support_l
    {ω κ L F c b j₀ κ' L' F' z v j A C π σ k X R Y S d B u U β Z α P Rp N γ p}
    (packet : Ic_fixed_factor_d hZF ω κ L F c b j₀ κ' L' F' z v j A C π σ k)
    (row : Ic_row_d hZF ω c X A π z Z α) (own : Ic_row_d hZF ω d Y B σ u U β)
    (next : Ic_row_d hZF ω b P C k v N γ)
    (mx : Smem_d I c X R) (xt : M.TransitiveSet X) (my : Smem_d I d Y S) (yt : M.TransitiveSet Y)
    (payload : It_payload_d p κ L F) (active : It_active_d hZF ω d c b j₀ p)
    (card : Sc_inaccessible_d ω Y L) (maps : Ea_maps_d ω κ X π σ)
    (hκπ : Rd_entry_d κ κ' π) (hκσ : Rd_entry_d κ κ' σ)
    (hLσ : Rd_entry_d L L' σ) (hFσ : Rd_entry_d F F' σ)
    (compatible : Ea_agree_d ω κ' Z U) (hAC : Rd_entry_d A C j)
    (original : Smdl_d I b P Rp) (wf : Wf_rel_d P Rp)
    (commute : ∀ x x' E y, Rd_entry_d x x' π → Rd_entry_d x E j₀ → Rd_entry_d x' y j → Rd_entry_d E y k) :
    ∃ Q T e g inv jn kn K a Sc, Smem_d I e Q T ∧ M.TransitiveSet Q ∧ Wc_graph_d P Rp g ∧
      M.IsSetBijectionFromTo I g P Q ∧ Smap_d I ω b e P Q g ∧
      M.IsSetBijectionFromTo I inv Q P ∧ (∀ x y, Rd_entry_d y x inv ↔ Rd_entry_d x y g) ∧
      Smap_d I ω e b Q P inv ∧ Smem_d I a C Sc ∧ Smap_d I ω e a Q C kn ∧
      Ic_row_d hZF ω e Q C kn v N γ ∧ It_comp_d g kn k ∧ It_comp_d j₀ g jn ∧
      It_ultra_d I ω κ L F c e jn ∧ Ep_successor_d hZF ω κ L X R F Q T ∧ Ep_source_d I ω ω K Q T ∧
      M.mem L Q ∧ M.mem L' C ∧
      (∀ ξ ξ', M.mem ξ L → Rd_entry_d ξ ξ' σ → Rd_entry_d ξ ξ' kn) ∧
      Rd_entry_d L L' kn ∧ Ea_maps_d ω L Q kn σ := by
  -- 这里只读取原源和所属数据；本次商系统始终从 packet 取得。
  obtain_dep ⟨loc,agree,Ko,Kp,_,_,_,_,_,_,_,_,_,_,owner,parent,family,coherent,_⟩ :=
    (fillₛ active.row_data_l via [])
  obtain_dep ⟨_,_,_,_,power,_,_⟩ := own.source_closure_l hZF my yt
  obtain_dep ⟨hlim,_,_,V₀,level⟩ := own.level_l hZF my yt card
  have data := row
  obtain_dep ⟨R₀,Ra,Rz,a₀,Ka,Kz,raw,ma,mz,small,ambient,hA,ra,hα,copy⟩ := data
  have eq := (smdl_unique_l I raw mx.1).2
  subst R₀
  have data := own
  obtain_dep ⟨S₀,Rb,Ru,a₁,Kb,Ku,raw,mb,mu,cut,outer,hB,rb,hβ,map⟩ := data
  have eq := (smdl_unique_l I raw my.1).2
  subst S₀
  have data := next
  obtain_dep ⟨Rp₀,Sc,Rn,a₂,Kc,Kn,mp,mc,mn,cutC,outerN,hC,rc,hγ,copyN⟩ := data
  have eq := (smdl_unique_l I mp original).2
  subst Rp₀
  obtain_dep ⟨X₀,R₀,P₀,Rp₀,Z₀,Rz₀,N₀,Rn₀,a₂',Sc₀,a₀',Ra₀,
      mx₀,mp₀,mz₀,mn₀,mc₀,ma₀,_,embed,rawk,
      J₀,O₀,D₀,H₀,p₀,T₀,V₁,q₀,system₀,limit₀,constants₀,
      J₁,O₁,D₁,H₁,p₁,T₁,V₂,q₁,b₁,P₁,R₁,i₁,g₁,system₁,limit₁,model₁,wc₁,bij₁,hg₁,hj,constants₁,comp₁,
      J₂,O₂,D₂,H₂,p₂,T₂,V₃,q₂,b₂,P₂,R₂,τ,ν,system₂,limit₂,model₂,hτ,hν,nodes,values,factor,copied⟩ := packet
  obtain_dep ⟨eqX,eqR⟩ := smdl_unique_l I mx₀.1 mx.1
  subst X₀ R₀
  obtain_dep ⟨eqP,eqR⟩ := smdl_unique_l I mp₀ original
  subst P₀ Rp₀
  obtain_dep ⟨eqZ,eqR⟩ := smdl_unique_l I mz₀.1 mz.1
  subst Z₀ Rz₀
  obtain_dep ⟨eqN,eqR⟩ := smdl_unique_l I mn₀.1 mn.1
  subst N₀ Rn₀
  obtain_dep ⟨eqA,eqR⟩ := smem_unique_l I hZF.1 ma₀ ma
  subst a₀' Ra₀
  obtain_dep ⟨eqC,eqR⟩ := smem_unique_l I hZF.1 mc₀ mc
  subst a₂' Sc₀
  obtain_dep ⟨Q,T,e,g,inv,jn,kn,mq,qt,wc,bij,hg,bi,inverse,back,hkn,conjugate,comp,ultra,successor,Kq,sq⟩ :=
    system₀.fixed_collapse_l hZF parent mx limit₀ original embed constants₀ wf rawk
  -- κ 的同一实际像重定工作源；两个外层的一致性限制到所属小秩段。
  have ordinal := (fillₛ loc.ordinals_l .. yt ⟨d,my⟩).1
  have ord' := copy.ordinal_l hZF parent.omega xt small.transitive mx ma hκπ ordinal
  have below := copy.ordinal_le_l hZF parent.omega xt small.transitive mx ma hκπ ordinal
  have ωκ' : M.MemberSubset ω κ' := fun x hx => below x (parent.below x hx)
  chaseₛ as hκA : M.mem κ' A
  chaseₛ as hκB : M.mem κ' B
  obtain_dep ⟨Ka',sa⟩ := small.rebase_l hκA ωκ'
    (sc_ordinal_small_l hZF parent.omega small.transitive ma small.theory hκA ord')
  obtain_dep ⟨Kb',sb⟩ := cut.rebase_l hκB ωκ'
    (sc_ordinal_small_l hZF parent.omega cut.transitive mb cut.theory hκB ord')
  have hκZ := ambient.source.transitive A hA κ' hκA
  obtain_dep ⟨Kz',az⟩ := fillₛ ambient.rebase_l via
    [sc_ordinal_small_l hZF parent.omega ambient.source.transitive mz ambient.source.theory hκZ ord']
  have hκU := outer.source.transitive B hB κ' hκB
  obtain_dep ⟨Ku',ou⟩ := fillₛ outer.rebase_l via
    [sc_ordinal_small_l hZF parent.omega outer.source.transitive mu outer.source.theory hκU ord']
  haveₛ rankB := ou.source.rank_agree_l via [hZF]
  have agree' : Ea_agree_d ω κ' Z B := fun n D A hn space sub =>
    (compatible n D A hn space sub).trans (rankB n D A hn space sub).symm
  have reverse : Ea_agree_d ω κ' B Z := fun n D A hn space sub => (agree' n D A hn space sub).symm
  have original_agree : Ea_agree_d ω κ X Y := fun n D A hn space sub => (agree n D A hn space sub).symm
  have hw := map.omega_l I hZF parent.omega yt cut.transitive my mb owner.omega_mem
  have loc' := loc.map_l hZF parent.omega my.1 mb.1 map hw hκσ hLσ hFσ
  have family' := (loc'.measures_l hZF parent.omega (sb.read_source_l hZF) ⟨a₁,mb⟩ sb.theory).transfer_l reverse
  have coherent' := (loc'.coherent_l hZF (sb.read_source_l hZF) ⟨a₁,mb⟩).transfer_l hZF reverse
  haveₛ rankA := az.source.rank_agree_l via [hZF]
  have hjn := ultra.elementary_l hZF mx.1 mq.1
  obtain_dep ⟨_,hLQ,hLC,fixed,support,subsets,_⟩ :=
    ep_set_support_l hZFC parent sa az.source owner sb original_agree agree' power
      mx ma mz mn mc copy hκπ my mb map hκσ hLσ hFσ maps loc hlim level
      (fun n D A hn space sub => (rankA n D A hn space sub).mpr)
      family coherent family' coherent' system₀ limit₀ original mq qt wc bij hg hjn constants₀ comp
      system₁ limit₁ model₁ outerN.source.transitive wc₁ bij₁ hg₁ hj constants₁ comp₁ hAC
      system₂ limit₂ hτ.1.1 hν.1.1 nodes values factor conjugate hkn copied commute
  exact_pack ⟨Q,T,e,g,inv,jn,kn,Kq,a₂,Sc,mq,qt,wc,bij,hg,bi,inverse,back,mc,hkn,
    ⟨T,Sc,Rn,a₂,Kc,Kn,mq.1,mc,mn,cutC,outerN,hC,rc,hγ,hkn⟩,
    conjugate,comp,ultra,successor,sq,hLQ,hLC,fixed,support,subsets⟩

end

/-! ## 相容有限复制历史的并

三张实际图取并后仍为函数。每个旧定义域上的限制恰为原图，因此所有
有限元条件在包含其指标的同一阶段验证，得到长度ω的完整复制图列。
阶段长度只要求在ω内且覆盖本轮指标，不要求等于该指标的后继。
-/

set_predicate Ic_extend_d / ic_extend_m (s t) in M :=
  ⟪∃ H S Q G H' S' Q' G', Rd_quad_d(s, H, S, Q, G) ∧ Rd_quad_d(t, H', S', Q', G') ∧
    H ⊆ H' ∧ Q ⊆ Q' ∧ G ⊆ G'⟫

theoremₛ Ic_extend_d.read_l {s t H S Q G H' S' Q' G'} (h : Ic_extend_d s t)
    (hs : Rd_quad_d s H S Q G) (ht : Rd_quad_d t H' S' Q' G') :
    M.MemberSubset H H' ∧ M.MemberSubset Q Q' ∧ M.MemberSubset G G' := by
  obtain_dep ⟨A, B, C, D, A', B', C', D', hp, hq, keep⟩ := h
  obtain_dep ⟨rfl, rfl, rfl, rfl⟩ := hp.unique_l hs
  obtain_dep ⟨rfl, rfl, rfl, rfl⟩ := hq.unique_l ht
  exact keep

theoremₛ Ic_extend_d.trans_l {s t u} (h) (g : Ic_extend_d t u) : Ic_extend_d s u := by
  obtain_dep ⟨H, S, Q, G, H', S', Q', G', hs, ht, hh, hq, hg⟩ := h
  have g₀ := g
  obtain_dep ⟨A, B, C, D, H'', S'', Q'', G'', hp, hu, _⟩ := g
  obtain_dep ⟨hh', hq', hg'⟩ := g₀.read_l ht hu
  exact_pack ⟨H, S, Q, G, H'', S'', Q'', G'', hs, hu,
    fun x hx => hh' x (hh x hx), fun x hx => hq' x (hq x hx), fun x hx => hg' x (hg x hx)⟩

private noncomputable def ic_pick {A : Type u} (H Q G : A) (a : Fin 3) : A :=
  if a == 0 then H else if a == 1 then Q else G

variable (hE : Extensional M) (a : Fin 3) in
private set_predicate Ic_union_d / ic_union_m (f x) in M using hE :=
  ⟪∃ i s H S Q G, Rd_entry_d(i, s, f) ∧ Rd_quad_d(s, H, S, Q, G) ∧
    x ∈ (if (a == 0) then H else (if (a == 1) then Q else G))⟫

variable (hE : Extensional M) in
private set_predicate Ic_chain_prefix_d / ic_chain_prefix_m (f j) in M using hE :=
  ⟪∀ i x y, i ∈ j → Rd_entry_d(i, x, f) → Rd_entry_d(j, y, f) → Ic_extend_d(x, y)⟫

section
variable (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

theoremₛ ic_sequence_union_l {ω T Q G E L D f} (hω : M.IsOmega ω)
    (original : It_diagram_d I ω ω T Q G) (fn : Fn0_d ω D f)
    (valid : ∀ i s, Rd_entry_d i s f → ∃ m H S Q' G', M.mem m ω ∧ M.mem i m ∧
      Rd_quad_d s H S Q' G' ∧ Ic_history_d hZF ω T Q G E L m H S Q' G')
    (chain : ∀ i j s t, M.SuccessorOf j i → Rd_entry_d i s f → Rd_entry_d j t f → Ic_extend_d s t) :
    ∃ H Q' G', Ic_history_d hZF ω T Q G E L ω H T Q' G' ∧
      ∀ i s H₀ S₀ Q₀ G₀, Rd_entry_d i s f → Rd_quad_d s H₀ S₀ Q₀ G₀ →
        M.MemberSubset H₀ H ∧ M.MemberSubset Q₀ Q' ∧ M.MemberSubset G₀ G' := by
  have ff := fn0_function_l (ZF.modelsKP hZF) fn
  have read {i s H S Q' G'} (hs : Rd_entry_d i s f) (hp : Rd_quad_d s H S Q' G') :
      ∃ m, M.mem m ω ∧ M.mem i m ∧ Ic_history_d hZF ω T Q G E L m H S Q' G' := by
    obtain_dep ⟨m, A, B, C, D, hmω, hm, pack, hist⟩ := valid i s hs
    obtain_dep ⟨e₁, e₂, e₃, e₄⟩ := pack.unique_l hp
    subst A B C D
    exact ⟨m, hmω, hm, hist⟩
  have increasing : ∀ i j s t, M.mem i j → Rd_entry_d i s f → Rd_entry_d j t f → Ic_extend_d s t := by
    have all : ∀ j, M.mem j ω → Ic_chain_prefix_d f j := by
      apply hω.induction (Ic_chain_prefix_d f)
      · letₛ C := ⟪j ∈ ω | Ic_chain_prefix_d(f, j)⟫
        exact ⟨C, hC⟩
      · exact fun _ he i _ _ hi => (he i hi).elim
      · intro k hk ih j hj i x y hij hx hy
        chaseₛ [ff] at k as ⟨z, _, hz⟩
        rcases (hj i).mp hij with hik | hik
        · exact (ih i x z hik hx hz).trans_l (chain k j z y hj hz hy)
        · have he := hZF.1.eq_of_same_members i k hik
          balance via []
    exact fun i j s t hij hs ht => all j (by chaseₛ) i s t hij hs ht
  have self {i s} (hs : Rd_entry_d i s f) : Ic_extend_d s s := by
    balance via [valid i s hs]
  have merge {i j s t} (hs : Rd_entry_d i s f) (ht : Rd_entry_d j t f) :
      ∃ k v, Rd_entry_d k v f ∧ Ic_extend_d s v ∧ Ic_extend_d t v := by
    rcases (hω.isOrdinal (ZF.modelsKP hZF)).wellOrder.linear.compare i (fn.bound_l hs).1 j (fn.bound_l ht).1 with eq | lt | gt
    · have eq := hZF.1.eq_of_same_members i j eq
      chaseₛ
    · balance via []
    · balance via []
  have part {m H S Q' G'} (hist : Ic_history_d hZF ω T Q G E L m H S Q' G') (a : Fin 3) :
      M.IsSetFunction I (ic_pick H Q' G' a) :=
    by revert a; rowₛ [hist.function, hist.diagram.model_function, hist.diagram.map_function]
  have keep {s t H S Q' G' H' S' Q'' G''} (ext : Ic_extend_d s t)
      (hs : Rd_quad_d s H S Q' G') (ht : Rd_quad_d t H' S' Q'' G'') (a : Fin 3) :
      M.MemberSubset (ic_pick H Q' G' a) (ic_pick H' Q'' G'' a) := by
    obtain_dep ⟨hh, hq, hg⟩ := ext.read_l hs ht
    revert a; rowₛ
  -- 传递闭包只给本次分离提供集合界；它不限制复制模型的高度。
  obtain_dep ⟨U, tu, hDU, _⟩ := ZF.tc_exists_l I hZF D
  have owned {i s H S Q' G'} (hs : Rd_entry_d i s f) (pack : Rd_quad_d s H S Q' G') (a : Fin 3) :
      M.mem (ic_pick H Q' G' a) U := by
    obtain_dep ⟨p, hp, q, hq, hr⟩ := pack
    obtain_dep ⟨hH, hqU⟩ := hr.mem_l M tu (tu D hDU s (fn.bound_l hs).2)
    have hpU := (hq.mem_l M tu hqU).2
    obtain_dep ⟨hQ, hG⟩ := hp.mem_l M tu hpU
    revert a; rowₛ
  have collect (a : Fin 3) : ∃ B, ∀ x, M.mem x B ↔ Ic_union_d a f x := by
    letₛ B := ⟪x ∈ U | Ic_union_d[a] (f, x)⟫ with hb
    refine ⟨B, fun x => (hb x).trans ?_⟩
    exact ⟨And.right, fun h => ⟨by obtain_dep ⟨i, s, H, S, Q', G', hs, hp, hx⟩ := h; exact tu _ (owned hs hp a) x hx, h⟩⟩
  have graphs (a : Fin 3) {B} (bs : ∀ x, M.mem x B ↔ Ic_union_d a f x) :
      M.IsSetFunction I B ∧ ∀ x y, Rd_entry_d x y B ↔ ∃ i s H S Q' G',
        Rd_entry_d i s f ∧ Rd_quad_d s H S Q' G' ∧ Rd_entry_d x y (ic_pick H Q' G' a) := by
    have entries x y : Rd_entry_d x y B ↔ ∃ i s H S Q' G',
        Rd_entry_d i s f ∧ Rd_quad_d s H S Q' G' ∧ Rd_entry_d x y (ic_pick H Q' G' a) := by
      refine ⟨fun ⟨p, pair, hp⟩ => ?_, fun ⟨i, s, H, S, Q', G', hs, pack, p, pair, hp⟩ => ?_⟩
      · obtain_dep ⟨i, s, H, S, Q', G', hs, pack, hp⟩ := (bs p).mp hp
        balance via []
      · exact ⟨p, pair, (bs p).mpr ⟨i, s, H, S, Q', G', hs, pack, hp⟩⟩
    refine ⟨⟨fun p hp => ?_, fun x y z hy hz => ?_⟩, entries⟩
    · obtain_dep ⟨i, s, H, S, Q', G', hs, pack, hp⟩ := (bs p).mp hp
      obtain_dep ⟨m, _, _, hist⟩ := read hs pack
      exact (part hist a).1 p hp
    · obtain_dep ⟨i, s, H, S, Q', G', hs, pack, hy⟩ := (entries x y).mp hy
      obtain_dep ⟨j, t, H', S', Q'', G'', ht, pack', hz⟩ := (entries x z).mp hz
      obtain_dep ⟨k, v, hv, sv, tv⟩ := merge hs ht
      obtain_dep ⟨m, A, B, C, D, _, _, vp, vh⟩ := valid k v hv
      obtain_dep ⟨p, pair, hp⟩ := hy
      obtain_dep ⟨q, qp, hq⟩ := hz
      exact (part vh a).2 x y z ⟨p, pair, keep sv pack vp a p hp⟩ ⟨q, qp, keep tv pack' vp a q hq⟩
  obtain_dep ⟨H, hs⟩ := collect 0
  obtain_dep ⟨Q', qs⟩ := collect 1
  obtain_dep ⟨G', gs⟩ := collect 2
  obtain_dep ⟨hf, he⟩ := graphs 0 hs
  obtain_dep ⟨qf, qe⟩ := graphs 1 qs
  obtain_dep ⟨gf, ge⟩ := graphs 2 gs
  have inside {i s H₀ S₀ Q₀ G₀} (h : Rd_entry_d i s f) (hp : Rd_quad_d s H₀ S₀ Q₀ G₀) :
      M.MemberSubset H₀ H ∧ M.MemberSubset Q₀ Q' ∧ M.MemberSubset G₀ G' :=
    ⟨fun x hx => (hs x).mpr ⟨i, s, H₀, S₀, Q₀, G₀, h, hp, hx⟩,
      fun x hx => (qs x).mpr ⟨i, s, H₀, S₀, Q₀, G₀, h, hp, hx⟩,
      fun x hx => (gs x).mpr ⟨i, s, H₀, S₀, Q₀, G₀, h, hp, hx⟩⟩
  have below {m j} (hmω : M.mem m ω) (hj : M.mem j m) : M.mem j ω := hω.transitive (ZF.modelsKP hZF) m hmω j hj
  have hdom : M.IsDomainOf I ω H := by
    intro i
    constructor
    · intro hi
      chaseₛ [fn] at i as ⟨s, _, hsi⟩
      obtain_dep ⟨m, A, B, C, D, hmω, hm, pack, hist⟩ := valid i s hsi
      obtainₛ r from (hist.domain i).mp hm
      exact ⟨r, (he i r).mpr ⟨i, s, A, B, C, D, hsi, pack, hr⟩⟩
    · rintro ⟨r, hr⟩
      obtain_dep ⟨j, s, A, B, C, D, hj, pack, hr⟩ := (he i r).mp hr
      obtain_dep ⟨m, hmω, hm, hist⟩ := read hj pack
      exact below hmω ((hist.domain i).mpr ⟨r, hr⟩)
  have qdom : M.IsDomainOf I ω Q' := by
    intro i
    constructor
    · intro hi
      chaseₛ [fn] at i as ⟨s, _, hsi⟩
      obtain_dep ⟨m, A, B, C, D, hmω, hm, pack, hist⟩ := valid i s hsi
      obtainₛ r from (hist.diagram.model_domain i).mp hm
      exact ⟨r, (qe i r).mpr ⟨i, s, A, B, C, D, hsi, pack, hr⟩⟩
    · rintro ⟨r, hr⟩
      obtain_dep ⟨j, s, A, B, C, D, hj, pack, hr⟩ := (qe i r).mp hr
      obtain_dep ⟨m, hmω, hm, hist⟩ := read hj pack
      exact below hmω ((hist.diagram.model_domain i).mpr ⟨r, hr⟩)
  have pair_mem {r i j A} (pair : KPair_d M r i j) (hr : Rd_entry_d i j A) : M.mem r A := by
    obtain_dep ⟨q, hq, hqA⟩ := hr
    exact kpair_unique_l M hZF.1 hq pair ▸ hqA
  have gdom : M.IsDomainOf I T G' := by
    intro r
    constructor
    · intro hr
      obtain_dep ⟨i, j, pair⟩ := original.order.relation r hr
      have hj := (original.order.bound i j ⟨r, pair, hr⟩).2
      chaseₛ [fn] at j as ⟨s, _, hjs⟩
      obtain_dep ⟨m, A, B, C, D, hmω, hm, pack, hist⟩ := valid j s hjs
      obtainₛ g from (hist.diagram.map_domain r).mp (pair_mem pair ((hist.order i j).mpr ⟨⟨r, pair, hr⟩, hm⟩))
      exact ⟨g, (ge r g).mpr ⟨j, s, A, B, C, D, hjs, pack, hg⟩⟩
    · rintro ⟨g, hg⟩
      obtain_dep ⟨j, s, A, B, C, D, hj, pack, hg⟩ := (ge r g).mp hg
      obtain_dep ⟨m, _, _, hist⟩ := read hj pack
      obtain_dep ⟨i, k, pair⟩ := hist.diagram.order.relation r ((hist.diagram.map_domain r).mpr ⟨g, hg⟩)
      exact pair_mem pair ((hist.order i k).mp ⟨r, pair, (hist.diagram.map_domain r).mpr ⟨g, hg⟩⟩).1
  have map_bound {i j g} (hg : It_map_d G' i j g) : Rd_entry_d i j T := by
    obtain_dep ⟨r, pair, hr⟩ := hg
    exact ⟨r, pair, (gdom r).mpr ⟨g, hr⟩⟩
  have recover {A B C} (af : M.IsSetFunction I A) (bd : M.IsDomainOf I C B) (sub : M.MemberSubset B A)
      {i} (hi : M.mem i C) (x) : Rd_entry_d i x A ↔ Rd_entry_d i x B := by
    refine ⟨fun h => ?_, fun ⟨p, pair, hp⟩ => ⟨p, pair, sub p hp⟩⟩
    obtain_dep ⟨y, p, pair, hp⟩ := (bd i).mp hi
    exact af.2 i y x ⟨p, pair, sub p hp⟩ h ▸ (show Rd_entry_d i y B from ⟨p, pair, hp⟩)
  -- 任一有限阶段都恰为三张并图在其旧定义域上的限制。
  have stage i (hi : M.mem i ω) : ∃ m A B C D, M.mem i m ∧ Ic_history_d hZF ω T Q G E L m A B C D ∧
      (∀ j, M.mem j m → ∀ r, Rd_entry_d j r H ↔ Rd_entry_d j r A) ∧
      (∀ j, M.mem j m → ∀ r, Rd_entry_d j r Q' ↔ Rd_entry_d j r C) ∧
      ∀ k j, M.mem j m → ∀ g, It_map_d G' k j g ↔ It_map_d D k j g := by
    chaseₛ [fn] at i as ⟨s, _, his⟩
    obtain_dep ⟨m, A, B, C, D, hmω, hm, pack, hist⟩ := valid i s his
    obtain_dep ⟨ah, cq, dg⟩ := inside his pack
    refine_pack ⟨m, A, B, C, D, hm, hist, fun j hj r => recover hf hist.domain ah hj r,
      fun j hj r => recover qf hist.diagram.model_domain cq hj r, ?_⟩
    intro k j hj g
    refine ⟨fun hg => ?_, fun ⟨r, pair, hr⟩ => ⟨r, pair, (recover gf hist.diagram.map_domain dg
      ((hist.diagram.map_domain r).mpr ⟨g, hr⟩) g).mpr hr⟩⟩
    obtain_dep ⟨r, pair, hr⟩ := hg
    exact ⟨r, pair, (recover gf hist.diagram.map_domain dg
      (pair_mem pair ((hist.order k j).mpr ⟨map_bound ⟨r, pair, hr⟩, hj⟩)) g).mp hr⟩
  have small {i j m} (mo : M.IsOrdinal m) (hm : M.mem j m) (hij : Rd_entry_d i j T) : M.mem i m :=
    (original.order.forward i j hij).elim (fun eq => eq.symm ▸ hm) (mo.transitive j hm i)
  have diagram : It_diagram_d I ω ω T Q' G' := by
    refine_pack ⟨original.order, qf, qdom, ?_, gf, gdom, ?_, ?_, ?_⟩
    · intro i c hc
      obtain_dep ⟨m, A, B, C, D, hm, hist, _, q, _⟩ := stage i ((qdom i).mpr ⟨c, hc⟩)
      balance [hist.diagram.models]
    · intro i j g c X R d Y S hg hc hd mx my
      have hij := map_bound hg
      obtain_dep ⟨m, A, B, C, D, hm, hist, _, q, maps⟩ := stage j (original.order.bound i j hij).2
      have hi := small hist.diagram.order.ordinal hm hij
      balance [hist.diagram.elementary]
    · intro i g hg x y hxy
      obtain_dep ⟨m, A, B, C, D, hm, hist, _, _, maps⟩ := stage i (original.order.bound i i (map_bound hg)).1
      balance [hist.diagram.identity]
    · intro i j k f g h hf hg hh x y z hxy hyz
      have hjk := map_bound hg
      obtain_dep ⟨m, A, B, C, D, hm, hist, _, _, maps⟩ := stage k (original.order.bound j k hjk).2
      have hj := small hist.diagram.order.ordinal hm hjk
      balance via [hist.diagram, hist.diagram.comp]
  have at_stage {i m A X P π z Z α} (h : ∀ j, M.mem j m → ∀ r, Rd_entry_d j r H ↔ Rd_entry_d j r A) (hi : M.mem i m) :
      Ic_at_d H i X P π z Z α ↔ Ic_at_d A i X P π z Z α :=
    exists_congr fun r => and_congr (h i hi r) Iff.rfl
  refine ⟨H, Q', G', ⟨diagram, fun i j => ⟨fun hij => ⟨hij, (original.order.bound i j hij).2⟩, And.left⟩,
    hf, hdom, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun _ _ _ _ _ _ hs hp => inside hs hp⟩
  · intro i r hr
    obtain_dep ⟨m, A, B, C, D, hm, hist, h, q, _⟩ := stage i ((hdom i).mpr ⟨r, hr⟩)
    obtain_dep ⟨c, X, P, π, z, Z, α, cell, hc, hz, row⟩ := hist.rows i r ((h i hm r).mp hr)
    balance via []
  · intro i j X A π z Z α Y B σ u U β ai aj hij
    obtain_dep ⟨r, hr, hcell⟩ := aj
    obtain_dep ⟨m, C, S, Q₀, G₀, hm, hist, h, _, _⟩ := stage j ((hdom j).mpr ⟨r, hr⟩)
    exact fillₛ hist.past ..
      ((at_stage h (hist.diagram.order.ordinal.transitive j hm i hij)).mp ai) ((at_stage h hm).mp ⟨r, hr, hcell⟩) hij
  · intro i j X A π z Z α Y B σ u U β g ai aj hg
    have hij := map_bound hg
    obtain_dep ⟨m, C, S, Q₀, G₀, hm, hist, h, _, maps⟩ := stage j (original.order.bound i j hij).2
    have hi := small hist.diagram.order.ordinal hm hij
    balance [hist.cuts]
  · intro i j X A π z Z α Y B σ u U β g k ai aj hg hk
    have hij := map_bound hk
    obtain_dep ⟨m, C, S, Q₀, G₀, hm, hist, h, _, maps⟩ := stage j (original.order.bound i j hij).2
    exact hist.squares i j X A π z Z α Y B σ u U β g k
      ((at_stage h (small hist.diagram.order.ordinal hm hij)).mp ai) ((at_stage h hm).mp aj)
      hg ((maps i j hm k).mp hk)
  · intro i j k N B σ u U β X A π z Z α P C τ v V γ p κ ρ F g succ pred ai ak aj hp pay hg
    obtain_dep ⟨m, A₀, S, Q₀, G₀, hm, hist, h, _, maps⟩ := stage j (original.order.bound k j (map_bound hg)).2
    exact fillₛ hist.steps via [(at_stage h (hist.diagram.order.ordinal.transitive j hm i succ.predecessor_mem)).mp ai,
      (at_stage h (hist.diagram.order.ordinal.transitive j hm k pred.1)).mp ak, (at_stage h hm).mp aj,
      (maps k j hm g).mp hg]
  · intro i j p succ hj hp empty
    obtain_dep ⟨m, A, B, C, D, hm, hist, h, _, maps⟩ := stage j hj
    balance via [hist]

  · intro i j r X A π z Z α Y B σ u U β ρ ψ a b ai aj succ hr hρ hψ ha hb hij
    obtain_dep ⟨m, C, S, Q₀, G₀, hm, hist, h, _, _⟩ := stage r hr
    have hj := hist.diagram.order.ordinal.transitive r hm j succ.predecessor_mem
    have hi := hist.diagram.order.ordinal.transitive j hj i hij
    exact hist.increasing i j r X A π z Z α Y B σ u U β ρ ψ a b
      ((at_stage h hi).mp ai) ((at_stage h hj).mp aj) succ hm hρ hψ ha hb hij

end

/-! ## 全部内部有限复制历史的实际 ω 序列

初值为给定嵌入。历史界、有限幂复制交换和工作施加条件均从实际历史读取。
同一原目标的下一复制行及相邻共同层给出活动延伸，类依赖选择收集全部内部有限历史。
-/
section
variable (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

set_predicate Ic_state_d / ic_state_m (ω T Q G E L i s) in M using hZF, hZF.1 :=
  ⟪∃ m H S Q' G', KP.succ0_sat_l(m, i) ∧ Rd_quad_d(s, H, S, Q', G') ∧
    ic_history_sat_l(ω, T, Q, G, E, L, m, H, S, Q', G')⟫

end

section
variable (hZFC : M.Models ZFC)
local_alias "hZF" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

/-- 从指定首行收集复制历史，活动步始终使用给定原树的同一个商系统和后继。 -/
theoremₛ Ic_row_d.sequence_l {ω c X A π z Z α o T Q G E L}
    (nice : It_pnice_d hZF ω c ω T Q G E L) (row : Ic_row_d hZF ω c X A π z Z α) (ho : ∀ x, ¬ M.mem x o) :
    ∃ D f s₀ H₀ S₀ Q₀ G₀, Fn0_d ω D f ∧ Rd_entry_d o s₀ f ∧ Rd_quad_d s₀ H₀ S₀ Q₀ G₀ ∧
      Ic_at_d H₀ o X A π z Z α ∧ (∀ i s, Rd_entry_d i s f → Ic_state_d hZF ω T Q G E L i s) ∧
      ∀ i j s t, M.SuccessorOf j i → Rd_entry_d i s f → Rd_entry_d j t f → Ic_extend_d s t := by
  obtain_dep ⟨m, H, S, Q', G', hm, hist, first⟩ := row.start_l hZF nice.tree.diagram ho (nice.tree.root o ho)
  obtain ⟨s₀, pack⟩ := rd_quad_exists_l (ZF.modelsKP hZF) H S Q' G'
  let η := envₛ[L, E, G, Q, T, ω]
  let V : BinarySchema 6 := { code := closedₛ set! (s i L E G Q T ω) ⟪⌜ic_state_m⌝ₚ(ω, T, Q, G, E, L, i, s)⟫ }
  let φ : UnarySchema 8 := { code := closedₛ ic_extend_m (.bound 1) .newest }
  have valid i s : V.denote η i s ↔ Ic_state_d hZF ω T Q G E L i s := readₛ ic_state_sat_l hZF ..
  have step i s t : φ.denote ((η.push i).push s) t ↔ Ic_extend_d s t := readₛ ic_extend_sat_l hZF.1 ..
  obtain_dep ⟨D, f, hf, hs, all, next⟩ := ZFC.class_indexed_choice_l I hZFC V φ η nice.tree.omega ho
    ((valid o s₀).mpr ⟨m, H, S, Q', G', hm, pack, hist⟩) (by
      intro i j s hi hij hv
      obtain_dep ⟨m, H, S, Q', G', hm, pack, hist⟩ := (valid i s).mp hv
      have eq := hm.eq hZF.1 hij
      subst m
      -- 固定树的原商系统、历史界与相邻共同层共同生产下一份完整历史。
      obtain_dep ⟨l, J, S', Q'', G'', hl, hist', rows, codes, maps⟩ :
          ∃ l J S' Q'' G'', M.SuccessorOf l j ∧ Ic_history_d hZF ω T Q G E L l J S' Q'' G'' ∧
            M.MemberSubset H J ∧ M.MemberSubset Q' Q'' ∧ M.MemberSubset G' G'' := by
        classical
        by_cases active : ∃ ρ, Rd_entry_d i ρ L
        · obtainₛ ρ from active
          obtain_dep ⟨b,N,B,σ,u,U,β,top,qc,_,row⟩ := hist.at_l hZF hij.predecessor_mem
          have own := row
          obtain_dep ⟨Rn,_,_,_,_,_,mn,_,_,_,_,_,_,_,_⟩ := row
          obtain_dep ⟨χ,bound,above⟩ := fillₛ hist.fixed_bound_l via []
          obtain_dep ⟨j₀,succ,hjω⟩ := nice.tree.omega.1.2 i hi
          have eq := succ.eq hZF.1 hij
          subst j₀
          obtain_dep ⟨k,c₁,d,e,f,p,κ,ρ₀,F,X,R,Y,S,pred,qc₁,qd,qe,edge,event,pay,mx,xt,my,raw,strong,card,level⟩ :=
            nice.step_l hZF hjω hij ⟨ρ,hρ⟩
          have eq := nice.tree.diagram.model_function.2 i c₁ b qc₁ qc
          subst c₁
          obtain_dep ⟨eqX,eqR⟩ := smdl_unique_l I mx.1 mn
          subst X R
          have eq := nice.function.2 i ρ₀ ρ level hρ
          subst ρ₀
          obtain_dep ⟨d₀,Y₀,A₀,π₀,z₀,Z₀,α₀,old,qd₀,_,parentRow⟩ := hist.at_l hZF pred.1
          have eq := nice.tree.diagram.model_function.2 k d₀ d qd₀ qd
          subst d₀
          have data := parentRow
          obtain_dep ⟨S₀,_,_,_,_,_,my₀,_,_,_,_,_,_,_,_⟩ := data
          obtain_dep ⟨eqY,eqS⟩ := smdl_unique_l I my₀ my
          subst Y₀ S₀
          have before : k = i ∨ M.mem k i := ((hij k).mp pred.1).elim Or.inr
            (fun eq => Or.inl (hZF.1.eq_of_same_members k i eq))
          obtain_dep ⟨maps,κ',hκπ,hκσ,compatible⟩ :=
            (fillₛ hist.fixed_read_l via [])
          obtain_dep ⟨Y',S',parent,yt⟩ := nice.active_prefix_l hZF hi hρ k d before qd
          obtain_dep ⟨eqY,eqS⟩ := smdl_unique_l I parent.1 my
          subst Y' S'
          obtain_dep ⟨P,Rp,N',v,C,γ,j',τ,ρ',F',mp,next,hρσ,hFσ,hαγ,hAC,big,commute,wf,ready,quality,work,factor⟩ :=
            (fillₛ parentRow.fixed_step_l via [])
          obtain_dep ⟨D,Td,ed,g,inv,jn,kn,Kd,aC,Sc,md,dt,wc,bij,hg,bi,inverse,back,mc,hkn,
              normRow,conjugate,comp,ultra,successor,base,hρD,hρC,fixed,endq,subsets⟩ :=
            (fillₛ factor.support_l via [])
          obtain_dep ⟨loc,agree,Ko,Kp,_,_,_,_,_,_,_,_,_,_,owner,source,_⟩ :=
            (fillₛ raw.row_data_l via [])
          have reverse : Ea_agree_d ω κ Y N := fun n D A hn space sub => (agree n D A hn space sub).symm
          obtain_dep ⟨Ko',Kd',ownerL,normL,W,hW,rank,levelD,sizes,exactness⟩ :=
            (fillₛ loc.fixed_rank_l via [])
          have hlim := card.limit_l (ZF.modelsKP hZF) xt (ownerL.algebra_l (ZF.modelsKP hZF)).pair
          have data := next
          obtain_dep ⟨_,_,_,_,_,_,_,_,_,cutC,_,_,_,_,_⟩ := data
          obtain_dep ⟨l₀,V₀,t₀,hl,hV,graph,adjacent⟩ :=
            (fillₛ own.collapse_agree_l via [cutC.transitive])
          obtain_dep ⟨l,J,S',Q'',G'',hl,history,rows,codes,arrows,_,_⟩ :=
            (fillₛ hist.active_push_l via [nice.tree, nice.function])
          balance via []
        · obtain_dep ⟨j₀, hj₀, hjω⟩ := nice.tree.omega.1.2 i hi
          have eq := hj₀.eq hZF.1 hij
          subst j₀
          balance via [hist.pad_extend_l hZF nice.tree nice.levels hij hjω (fun ρ hρ => active ⟨ρ, hρ⟩)]
      obtain_dep ⟨t, pack'⟩ := rd_quad_exists_l (ZF.modelsKP hZF) J S' Q'' G''
      exact ⟨t, (valid j t).mpr ⟨l, J, S', Q'', G'', hl, pack', hist'⟩,
        (step i s t).mpr ⟨H, S, Q', G', J, S', Q'', G'', pack, pack', rows, codes, maps⟩⟩)
  exact_pack ⟨D, f, s₀, H, S, Q', G', fn0_of_function_l (ZF.modelsKP hZF) hf, hs, pack, first,
    fun i s hs => (valid i s).mp (all i s hs), fun i j s t hij hs ht => (step i s t).mp (next i j s t hij hs ht)⟩

end

/-! ## 原关系树的实际复制性质

支撑列来自原操作载荷。每个给定根嵌入都延长成同一原树的完整工作历史；
nice 树和 demanding 运行分别有实际构造。返回论证随后使用其自行构造的正规根行。
-/
section
variable (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

noncomputable def It_copyable_d (ω c T Q G E : M.Domain) : Prop := ∃ L, M.IsSetFunction I L ∧
  (∀ i ρ, Rd_entry_d i ρ L ↔ ∃ p κ F, Rd_entry_d i p E ∧ It_payload_d p κ ρ F) ∧
  ∀ o X A π z Z α, (∀ x, ¬ M.mem x o) → Ic_row_d hZF ω c X A π z Z α →
    ∃ H Q' G', Ic_history_d hZF ω T Q G E L ω H T Q' G' ∧ Ic_at_d H o X A π z Z α

end

/-! ## 有限历史递推得到完整 nice 复制树 -/

/-- 给定首行自动复制整棵 nice 树，同时返回全部工作模型和原根嵌入。 -/
theoremₛ Ic_row_d.copy_l (hZFC : M.Models ZFC) {ω c X A π z Z α o T Q G E L}
    (nice : It_pnice_d (ZFC.models_zf_l hZFC) ω c ω T Q G E L)
    (row : Ic_row_d (ZFC.models_zf_l hZFC) ω c X A π z Z α) (ho : ∀ x, ¬ M.mem x o) :
    ∃ H Q' G' E' L', Ic_history_d (ZFC.models_zf_l hZFC) ω T Q G E L ω H T Q' G' ∧
      It_pnice_d (ZFC.models_zf_l hZFC) ω z ω T Q' G' E' L' ∧ Ic_at_d H o X A π z Z α ∧
      ∀ i p, Rd_entry_d i p E' ↔ Ic_operation_d H E i p := by
  let hZF := ZFC.models_zf_l hZFC
  obtain_dep ⟨D, f, s₀, H₀, S₀, Q₀, G₀, fn, first, pack, start, valid, chain⟩ := row.sequence_l hZFC nice ho
  obtain_dep ⟨H, Q', G', hist, kept⟩ := ic_sequence_union_l hZF nice.tree.omega nice.tree.diagram fn (by
    intro i s hs
    obtain_dep ⟨m,H,S,Q,G,succ,pack,hist⟩ := valid i s hs
    obtain_dep ⟨j,sj,hj⟩ := nice.tree.omega.1.2 i (fn.bound_l hs).1
    exact_pack ⟨m,H,S,Q,G,sj.eq hZF.1 succ ▸ hj,succ.predecessor_mem,pack,hist⟩) chain
  obtain_dep ⟨r, ⟨p, pair, hp⟩, cell⟩ := start
  have first : Ic_at_d H o X A π z Z α := ⟨r, ⟨p, pair, (fillₛ kept via []).1 p hp⟩, cell⟩
  balance via [hist.nice_l hZF nice.tree nice.levels ho first]

/-- nice 树的已实现复制构造给出一般原树复制性质。 -/
theoremₛ It_pnice_d.copyable_l (hZFC) ..
    (nice) :
    It_copyable_d (ZFC.models_zf_l hZFC) ω c T Q G E := by
  refine ⟨L,nice.function,nice.levels,?_⟩
  intro o X A π z Z α empty row
  obtain_dep ⟨H,Q',G',_,_,hist,_,first,_⟩ := fillₛ row.copy_l via []
  balance via []

end YesMetaZFC.SetTheory.LargeCardinal
