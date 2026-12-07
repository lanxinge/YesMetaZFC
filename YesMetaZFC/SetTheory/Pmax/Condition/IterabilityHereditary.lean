import YesMetaZFC.SetTheory.Pmax.Condition.HistoryIterability
import YesMetaZFC.SetTheory.Pmax.Iteration.LimitExternalWellFounded
import YesMetaZFC.SetTheory.Card.Properties.SuccessorRegularity
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryNumericRank
import YesMetaZFC.SetTheory.HereditaryFunction
import YesMetaZFC.SetTheory.Card.CountablePair

section _merged_0_IterabilityPrefix
/-! # 第一不可数末行的失败产生一份原可数前缀 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 在指定序数处限制原阶段、模型、箭头及滤子四张表。 -/
theorem il_input_prefix_l {ω α β T Q G z c κ J H : M.Domain}
    (diag : It_diagram_d I ω α T Q G) (linear : ∀ i j, M.mem j α → M.mem i j → Rd_entry_d i j T)
    (root : Rd_entry_d z c Q) (steps : Il_input_successors_d Z ω α Q G z κ J H)
    (limits : Il_input_limits_d Z α Q G) (ord : M.IsOrdinal β) (sub : M.MemberSubset β α) (zβ : M.mem z β) :
    ∃ T' Q' G' H', It_diagram_d I ω β T' Q' G' ∧
      (∀ i j, M.mem j β → M.mem i j → Rd_entry_d i j T') ∧ Rd_entry_d z c Q' ∧
      Il_input_successors_d Z ω β Q' G' z κ J H' ∧ Il_input_limits_d Z β Q' G' ∧
      (∀ i b, Rd_entry_d i b Q' ↔ M.mem i β ∧ Rd_entry_d i b Q) ∧
      (∀ i j f, It_map_d G' i j f ↔ M.mem j β ∧ It_map_d G i j f) ∧
      (∀ i h, Rd_entry_d i h H' ↔ M.mem i β ∧ Rd_entry_d i h H) := by
  obtain_dep ⟨T',order,inc,tt⟩ := il_order_prefix_l Z diag.order ord sub
  obtain_dep ⟨Q',G',pre,_,_,qq,gg⟩ := il_diagram_prefix_l Z diag sub order inc tt
  obtain_dep ⟨H',rel,hh⟩ := ZF.exists_restriction Z I H β
  have hf : M.IsSetFunction I H' := ⟨rel,fun i a b ia ib => steps.1.2 i a b ((hh i a).mp ia).2 ((hh i b).mp ib).2⟩
  refine_pack ⟨T',Q',G',H',pre,fun i j jβ ij => (tt i j).mpr ⟨linear i j (sub j jβ) ij,jβ⟩,
    (qq z c).mpr ⟨zβ,root⟩,⟨hf,?_⟩,?_,qq,gg,hh⟩
  · intro j k jβ sj
    obtain_dep ⟨u,ju,read⟩ := steps.2 j k (sub j jβ) sj
    exact ⟨u,(hh j u).mpr ⟨jβ,ju⟩,fun p a B b X R d Y S f zp kpa jpb kb src jd dst kf =>
      read p a B b X R d Y S f ((gg z k p).mp zp).2 kpa jpb ((qq k b).mp kb).2 src
        ((qq j d).mp jd).2 dst ((gg k j f).mp kf).2⟩
  · intro i b X R iβ li ib dst x hx
    obtain_dep ⟨j,ji,f,y,jf,yx⟩ := limits i b X R (sub i iβ) li ((qq i b).mp ib).2 dst x hx
    exact_pack ⟨j,ji,f,y,(gg j i f).mpr ⟨iβ,jf⟩,yx⟩

/-- 一个实际失败档案只记录可数前缀的原图与末行上的实际下降列。 -/
noncomputable def Co_short_bad_d (ω Ω z c κ J : M.Domain) : Prop :=
  ∃ α T Q G H i b B S f, M.mem α Ω ∧ M.SuccessorOf α i ∧ It_diagram_d I ω α T Q G ∧
    (∀ j k, M.mem k α → M.mem j k → Rd_entry_d j k T) ∧ Rd_entry_d z c Q ∧
    Il_input_successors_d Z ω α Q G z κ J H ∧ Il_input_limits_d Z α Q G ∧
    Rd_entry_d i b Q ∧ Smdl_d I b B S ∧ Il_descent_d ω B S f

variable (CM : M.Models ZFC)
local_alias "Z₀" => ZFC.models_zf_l CM
local_alias "K₀" => ZF.modelsKP Z₀
local_alias "I₀" => kp_pair_l K₀

/-- 若坏行在 Ω，先沿真正的极限入腿把下降列拉回一个严格早期行，再取原前缀。 -/
theorem co_short_bad_iff_l {ω Ω z c κ J : M.Domain} (wf : WellFounded M.mem) (hw : M.IsOmega ω)
    (empty : ∀ a, ¬ M.mem a z) (hΩ : M.IsHartogsNumber I₀ Ω ω) :
    Co_short_bad_d Z₀ ω Ω z c κ J ↔ ¬ Co_iterable_d Z₀ ω Ω z c κ J := by
  constructor
  · rintro ⟨α,T,Q,G,H,i,b,B,S,f,aΩ,_,diag,lin,root,steps,limits,ib,dst,down⟩ it
    have bound k (kα : M.mem k α) : k = Ω ∨ M.mem k Ω := .inr (hΩ.1.transitive α aΩ k kα)
    exact il_descent_not_wf_l Z₀ hw dst down (it α T Q G H bound diag lin root steps limits i b B S ib dst)
  · intro no
    apply Classical.byContradiction
    intro short
    apply no
    intro α T Q G H bound diag lin root steps limits i b B S ib dst
    apply Classical.byContradiction
    intro bad
    obtain_dep ⟨e,id⟩ := ZF.exists_identityBijection Z₀ I₀ ω
    have wΩ := (hΩ.2 ω (hw.isOrdinal K₀)).mpr ⟨e,id.1⟩
    have reg := ZFC.hartogs_regular_l I₀ CM hw ⟨ZF.omega_cardinal_l I₀ Z₀ hw,e,id.1⟩ hΩ
    obtain_dep ⟨f,down⟩ := il_external_relation_descent_l Z₀ hw (ZFC.dc_l I₀ CM hw) wf bad
    have iα := (diag.model_domain i).mpr ⟨b,ib⟩
    have descend : ∃ k d X R g, M.mem k Ω ∧ Rd_entry_d k d Q ∧ Smdl_d I₀ d X R ∧ Il_descent_d ω X R g := by
      rcases bound i iα with e | iΩ
      · subst i
        obtain_dep ⟨k,d,X,R,_,g,kΩ,kd,src,_,desc,_⟩ := il_limit_descent_pull_l Z₀ hw reg wΩ diag lin limits ib dst down
        exact_pack ⟨k,d,X,R,g,kΩ,kd,src,desc⟩
      · exact_pack ⟨i,b,B,S,f,iΩ,ib,dst,down⟩
    obtain_dep ⟨k,d,X,R,g,kΩ,kd,src,desc⟩ := descend
    have kα := (diag.model_domain k).mpr ⟨d,kd⟩
    have ok := hΩ.1.mem kΩ
    obtain_dep ⟨β,oβ,sk⟩ := KP.ordinal_successor_l K₀ ok
    obtain_dep ⟨s,sΩ,ks⟩ := reg.isLimitOrdinal.2.2 k kΩ
    have bΩ : M.mem β Ω := by
      have sb : M.MemberSubset β s := fun j hj => ((sk j).mp hj).elim
        (fun jk => (hΩ.1.mem sΩ).transitive k ks j jk) (fun eq => (Z₀.1.eq_of_same_members j k eq).symm ▸ ks)
      rcases oβ.trichotomy Z₀.1 (hΩ.1.mem sΩ) (KP.difference_exists_d K₀) (KP.intersection_exists_d K₀ β s) with eq | lt | gt
      · exact (Z₀.1.eq_of_same_members β s eq).symm ▸ sΩ
      · exact hΩ.1.transitive s sΩ β lt
      · exact (KP.mem_irrefl_d K₀ s (sb s gt)).elim
    have sub : M.MemberSubset β α := fun j hj => ((sk j).mp hj).elim (diag.order.ordinal.transitive k kα j)
      (fun eq => (Z₀.1.eq_of_same_members j k eq).symm ▸ kα)
    have zβ : M.mem z β := oβ.empty_mem_of_nonempty K₀ ⟨k,sk.predecessor_mem⟩ empty
    obtain_dep ⟨T',Q',G',H',pre,lin',root',steps',limits',qq,_,_⟩ := il_input_prefix_l Z₀ diag lin root steps limits oβ sub zβ
    exact short ⟨β,T',Q',G',H',k,d,X,R,g,bΩ,sk,pre,lin',root',steps',limits',
      (qq k d).mpr ⟨sk.predecessor_mem,kd⟩,src,desc⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_0_IterabilityPrefix

section _merged_1_IterabilityHereditary
/-! # 固定根的遗传可数坏迭代 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

/-- 根保留字面值，其他行重编号。阶段、行、箭头、滤子和末行下降列同时进入 HC。 -/
theorem co_hc_short_bad_l {ω Ω z c X R κ J HC : M.Domain}
    (hw : M.IsOmega ω) (hΩ : M.IsHartogsNumber I Ω ω) (hc : H_d I Ω HC)
    (zero : ∀ x, ¬ M.mem x z) (src : Smdl_d I c X R) (tr : M.TransitiveSet X)
    (sizeX : M.CardinalLessOrEqual I X ω) (κX : M.mem κ X) (JX : M.mem J X)
    (kx : (smdl_structure_l I (R := R) src.2.1).Models KP)
    (th : Sc_theory_d I ω X R) (un : Sc_uniform_d I ω X R κ)
    (bad : Co_short_bad_d Z ω Ω z c κ J) :
    ∃ α T Q G H i b B S f, M.mem α Ω ∧ M.SuccessorOf α i ∧ It_diagram_d I ω α T Q G ∧
      (∀ j k, M.mem k α → M.mem j k → Rd_entry_d j k T) ∧ Rd_entry_d z c Q ∧
      Il_input_successors_d Z ω α Q G z κ J H ∧ Il_input_limits_d Z α Q G ∧
      Rd_entry_d i b Q ∧ Smdl_d I b B S ∧ Il_descent_d ω B S f ∧
      ∀ t : Fin 10, M.mem ([α,T,Q,G,H,i,b,B,S,f].get t) HC := by
  obtain_dep ⟨α,T,Q,G,H,i,b,B,S,f,aΩ,last,diag,lin,root,steps,limits,ib,dst,down⟩ := bad
  obtain ⟨e,idω⟩ := ZF.exists_identityBijection Z I ω
  have ow := hw.isOrdinal kp
  have wΩ := (hΩ.2 ω ow).mpr ⟨e,idω.1⟩
  have reg := ZFC.hartogs_regular_l I CM hw ⟨ZF.omega_cardinal_l I Z hw,e,idω.1⟩ hΩ
  have sizeα := (hΩ.2 α diag.order.ordinal).mp aΩ
  have zα := diag.order.ordinal.empty_mem_of_nonempty kp ⟨i,last.predecessor_mem⟩ zero
  have size := il_input_rows_countable_l CM hw diag lin zα zero root src κX JX kx steps limits sizeα sizeX
  obtain_dep ⟨E,N,rows⟩ := il_history_numeric_rows_l CM (z := z) hw diag size
  let recode := rows.toIl_recode_rows_d
  obtain_dep ⟨K,arrows⟩ := il_history_recode_arrows_l CM hw diag recode
  have new := il_recode_diagram_l Z hw diag recode arrows
  obtain_dep ⟨m,A,V,q,d,Y,W,σ,base⟩ := recode.node_l Z diag zα
  have em := diag.model_function.2 z m c base.old_entry root
  subst m
  obtain_dep ⟨ex,er⟩ := smdl_unique_l I base.old_model src
  subst A V
  obtain_dep ⟨ed,fix⟩ := (rows.bounds z q c X R d Y W σ base.archive root src base.code base.new_model).1 rfl
  subst d
  obtain_dep ⟨H',root',steps',hread⟩ := il_recode_successors_l CM hw diag recode arrows root src src base.archive base.code
    κX JX (fix κ κX) (fix J JX) kx th un steps
  have limits' := il_recode_limits_l Z diag recode arrows limits
  obtain_dep ⟨C,cu⟩ := KP.exists_unionOfTwo kp X ω
  have xC : M.MemberSubset X C := fun x hx => (cu x).mpr (.inl hx)
  have wC : M.MemberSubset ω C := fun x hx => (cu x).mpr (.inr hx)
  have ct : M.TransitiveSet C := fun x hx y hy => ((cu x).mp hx).elim
    (fun hx => xC y (tr x hx y hy)) (fun hx => wC y (ow.transitive x hx y hy))
  have CH := (hc C).mpr (ZF.hmem_of_subset_l I Z reg.isLimitOrdinal ct (fun _ h => h) wΩ
    (ZF.countable_union_two_l I Z hw sizeX ⟨e,idω.1⟩ cu))
  have cap {i d Y S} (id : Rd_entry_d i d N) (m : Smdl_d I d Y S) : M.mem Y HC :=
    ZF.h_subsets_l I Z reg.isLimitOrdinal hc CH Y (rows.carrier_l Z diag root src xC wC id m)
  have rel {U V F} (u : M.mem U HC) (v : M.mem V HC) (fn : M.IsSetFunctionFromTo I F U V) : M.mem F HC :=
    ZFC.h_function_l CM hw reg wΩ hc u (fn.mono_target_l I (ZF.h_transitive_l I Z hc V v))
  have relCode {d Y S : M.Domain} (m : Smdl_d I d Y S) (y : M.mem Y HC) : M.mem S HC :=
    ZFC.h_relation_l CM hw reg wΩ hc y y (fun p hp => by
      obtain_dep ⟨a,b,ab⟩ := m.2.2.1 p hp
      have h := m.2.2.2 a b ⟨p,ab,hp⟩
      exact ⟨a,h.1,b,h.2,ab⟩)
  have αH := ZF.h_ordinal_l I Z reg.isLimitOrdinal hc aΩ
  have ωH := ZF.h_ordinal_l I Z reg.isLimitOrdinal hc wΩ
  have TH := ZFC.h_relation_l CM hw reg wΩ hc αH αH (R := T) (fun p hp => by
    obtain_dep ⟨j,k,jk⟩ := diag.order.relation p hp
    obtain_dep ⟨hj,hk⟩ := diag.order.bound j k ⟨p,jk,hp⟩
    exact ⟨j,hj,k,hk,jk⟩)
  have NH := ZFC.h_function_l CM hw reg wΩ hc αH (F := N) ⟨new.model_function,new.model_domain,fun j hj => by
    obtain_dep ⟨d,Y,S,jd,m⟩ := new.model_l Z hj
    exact ⟨d,ZFC.h_kpair_l CM hw reg wΩ hc m.1 (cap jd m) (relCode m (cap jd m)),jd⟩⟩
  have KH := ZFC.h_function_l CM hw reg wΩ hc TH (F := K) ⟨new.map_function,new.map_domain,fun p hp => by
    obtain_dep ⟨j,k,jk⟩ := new.order.relation p hp
    obtain_dep ⟨hj,hk⟩ := new.order.bound j k ⟨p,jk,hp⟩
    obtain_dep ⟨g,pg⟩ := (new.map_domain p).mp hp
    obtain_dep ⟨a,U,V,ja,ma⟩ := new.model_l Z hj
    obtain_dep ⟨b,Y,W,kb,mb⟩ := new.model_l Z hk
    have f := new.elementary j k g a U V b Y W ⟨p,jk,pg⟩ ja kb ma mb
    exact ⟨g,rel (cap ja ma) (cap kb mb) f.1.1,pg⟩⟩
  let φ : UnarySchema 1 := { code := closedₛ .existsE (rd_entry0_m (.bound 1) .newest (.bound 2)) }
  let ρ : Env M 1 := ⟨fun _ => H',fun _ => H'⟩
  have hf j : φ.denote ρ j ↔ ∃ u, Rd_entry_d j u H' := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨D,dr⟩ := ZF.separation_exists_d Z φ ρ α
  have dom : M.IsDomainOf I D H' := fun j => (dr j).trans ((and_congr_right fun _ => hf j).trans
    ⟨And.right,fun ⟨u,ju⟩ => ⟨(hread j u ju).1,u,ju⟩⟩)
  have DH := ZF.h_subsets_l I Z reg.isLimitOrdinal hc αH D (fun j hj => ((dr j).mp hj).1)
  have HH := ZFC.h_function_l CM hw reg wΩ hc DH (F := H') ⟨steps'.1,dom,fun j hj => by
    obtain_dep ⟨u,ju⟩ := (dom j).mp hj
    obtain_dep ⟨jα,k,q,d,π,g,s,kq,qcode,_,read⟩ := hread j u ju
    have kα := diag.order.ordinal.transitive j jα k s.predecessor_mem
    obtain_dep ⟨m,A,R₀,q',d',B,R₁,π',node⟩ := recode.node_l Z diag kα
    have eq := rows.archives.2 k q q' kq node.archive
    subst q
    have ep := (kpair_injective_l M qcode node.code).2
    subst π
    refine ⟨u,ZF.h_subsets_l I Z reg.isLimitOrdinal hc (cap node.new_entry node.new_model) u ?_,ju⟩
    intro x hx
    obtain_dep ⟨y,_,yx⟩ := (read x).mp hx
    exact node.bij.1.1.output_mem_of_pairMember yx⟩
  obtain_dep ⟨m,A,V,p,b',B',S',π,row⟩ := recode.node_l Z diag last.predecessor_mem
  have em := diag.model_function.2 i m b row.old_entry ib
  subst m
  obtain_dep ⟨ey,er⟩ := smdl_unique_l I row.old_model dst
  subst A V
  obtain_dep ⟨f',fn,read⟩ := ZF.exists_compositionFunction Z I (fn0_function_l kp down.1) row.bij.1.1
  have descent : Il_descent_d ω B' S' f' := by
    refine ⟨fn0_of_function_l kp fn,?_⟩
    intro j jw k kw jk x xB y yB jx ky
    obtain_dep ⟨_,u,ju,ux⟩ := (read j x).mp jx
    obtain_dep ⟨_,v,kv,vy⟩ := (read k y).mp ky
    exact (row.elem.relation_l I Z hw dst row.new_model vy ux).mp
      (down.2 j jw k kw jk u (down.1.bound_l ju).2 v (down.1.bound_l kv).2 ju kv)
  have BH := cap row.new_entry row.new_model
  have SH := relCode row.new_model BH
  have bH := ZFC.h_kpair_l CM hw reg wΩ hc row.new_model.1 BH SH
  have iH := ZF.h_ordinal_l I Z reg.isLimitOrdinal hc (hΩ.1.transitive α aΩ i last.predecessor_mem)
  exact_pack ⟨α,T,N,K,H',i,b',B',S',f',aΩ,last,new,lin,root',steps',limits',row.new_entry,row.new_model,descent,
    fun t => match t with
      | 0 => αH
      | 1 => TH
      | 2 => NH
      | 3 => KH
      | 4 => HH
      | 5 => iH
      | 6 => bH
      | 7 => BH
      | 8 => SH
      | 9 => rel ωH BH fn⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_1_IterabilityHereditary
