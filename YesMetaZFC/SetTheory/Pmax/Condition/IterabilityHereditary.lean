import YesMetaZFC.SetTheory.Pmax.Condition.IterabilityPrefix
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryNumericRank
import YesMetaZFC.SetTheory.HereditaryFunction
import YesMetaZFC.SetTheory.Card.CountablePair

/-! # 固定根的遗传可数坏迭代 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "kp" => ZF.modelsKP Z
local notation "I" => kp_pair_l kp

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
  obtain ⟨α,T,Q,G,H,i,b,B,S,f,aΩ,last,diag,lin,root,steps,limits,ib,dst,down⟩ := bad
  obtain ⟨e,idω⟩ := ZF.exists_identityBijection Z I ω
  have ow := hw.isOrdinal kp
  have wΩ := (hΩ.2 ω ow).mpr ⟨e,idω.1⟩
  have reg := ZFC.hartogs_regular_l I CM hw ⟨ZF.omega_cardinal_l I Z hw,e,idω.1⟩ hΩ
  have sizeα := (hΩ.2 α diag.order.ordinal).mp aΩ
  have zα := diag.order.ordinal.empty_mem_of_nonempty kp ⟨i,last.predecessor_mem⟩ zero
  have size := il_input_rows_countable_l CM hw diag lin zα zero root src κX JX kx steps limits sizeα sizeX
  obtain ⟨E,N,rows⟩ := il_history_numeric_rows_l CM (z := z) hw diag size
  let recode := rows.toIl_recode_rows_d
  obtain ⟨K,arrows⟩ := il_history_recode_arrows_l CM hw diag recode
  have new := il_recode_diagram_l Z hw diag recode arrows
  obtain ⟨m,A,V,q,d,Y,W,σ,base⟩ := recode.node_l Z diag zα
  have em := diag.model_function.2 z m c base.old_entry root
  subst m
  obtain ⟨ex,er⟩ := smdl_unique_l I base.old_model src
  subst A V
  obtain ⟨ed,fix⟩ := (rows.bounds z q c X R d Y W σ base.archive root src base.code base.new_model).1 rfl
  subst d
  obtain ⟨H',root',steps',hread⟩ := il_recode_successors_l CM hw diag recode arrows root src src base.archive base.code
    κX JX (fix κ κX) (fix J JX) kx th un steps
  have limits' := il_recode_limits_l Z diag recode arrows limits
  obtain ⟨C,cu⟩ := KP.exists_unionOfTwo kp X ω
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
      obtain ⟨a,b,ab⟩ := m.2.2.1 p hp
      have h := m.2.2.2 a b ⟨p,ab,hp⟩
      exact ⟨a,h.1,b,h.2,ab⟩)
  have αH := ZF.h_ordinal_l I Z reg.isLimitOrdinal hc aΩ
  have ωH := ZF.h_ordinal_l I Z reg.isLimitOrdinal hc wΩ
  have TH := ZFC.h_relation_l CM hw reg wΩ hc αH αH (R := T) (fun p hp => by
    obtain ⟨j,k,jk⟩ := diag.order.relation p hp
    obtain ⟨hj,hk⟩ := diag.order.bound j k ⟨p,jk,hp⟩
    exact ⟨j,hj,k,hk,jk⟩)
  have NH := ZFC.h_function_l CM hw reg wΩ hc αH (F := N) ⟨new.model_function,new.model_domain,fun j hj => by
    obtain ⟨d,Y,S,jd,m⟩ := new.model_l Z hj
    exact ⟨d,ZFC.h_kpair_l CM hw reg wΩ hc m.1 (cap jd m) (relCode m (cap jd m)),jd⟩⟩
  have KH := ZFC.h_function_l CM hw reg wΩ hc TH (F := K) ⟨new.map_function,new.map_domain,fun p hp => by
    obtain ⟨j,k,jk⟩ := new.order.relation p hp
    obtain ⟨hj,hk⟩ := new.order.bound j k ⟨p,jk,hp⟩
    obtain ⟨g,pg⟩ := (new.map_domain p).mp hp
    obtain ⟨a,U,V,ja,ma⟩ := new.model_l Z hj
    obtain ⟨b,Y,W,kb,mb⟩ := new.model_l Z hk
    have f := new.elementary j k g a U V b Y W ⟨p,jk,pg⟩ ja kb ma mb
    exact ⟨g,rel (cap ja ma) (cap kb mb) f.1.1,pg⟩⟩
  let φ : UnarySchema 1 := { code := closedₛ .existsE (rd_entry0_m (.bound 1) .newest (.bound 2)) }
  let ρ : Env M 1 := ⟨fun _ => H',fun _ => H'⟩
  have hf j : φ.denote ρ j ↔ ∃ u, Rd_entry_d j u H' := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,rd_entry0_sat_l Z.1]
    rfl
  obtain ⟨D,dr⟩ := ZF.separation_exists_d Z φ ρ α
  have dom : M.IsDomainOf I D H' := fun j => (dr j).trans ((and_congr_right fun _ => hf j).trans
    ⟨And.right,fun ⟨u,ju⟩ => ⟨(hread j u ju).1,u,ju⟩⟩)
  have DH := ZF.h_subsets_l I Z reg.isLimitOrdinal hc αH D (fun j hj => ((dr j).mp hj).1)
  have HH := ZFC.h_function_l CM hw reg wΩ hc DH (F := H') ⟨steps'.1,dom,fun j hj => by
    obtain ⟨u,ju⟩ := (dom j).mp hj
    obtain ⟨jα,k,q,d,π,g,s,kq,qcode,_,read⟩ := hread j u ju
    have kα := diag.order.ordinal.transitive j jα k s.predecessor_mem
    obtain ⟨m,A,R₀,q',d',B,R₁,π',node⟩ := recode.node_l Z diag kα
    have eq := rows.archives.2 k q q' kq node.archive
    subst q
    have ep := (kpair_injective_l M qcode node.code).2
    subst π
    refine ⟨u,ZF.h_subsets_l I Z reg.isLimitOrdinal hc (cap node.new_entry node.new_model) u ?_,ju⟩
    intro x hx
    obtain ⟨y,_,yx⟩ := (read x).mp hx
    exact node.bij.1.1.output_mem_of_pairMember yx⟩
  obtain ⟨m,A,V,p,b',B',S',π,row⟩ := recode.node_l Z diag last.predecessor_mem
  have em := diag.model_function.2 i m b row.old_entry ib
  subst m
  obtain ⟨ey,er⟩ := smdl_unique_l I row.old_model dst
  subst A V
  obtain ⟨f',fn,read⟩ := ZF.exists_compositionFunction Z I (fn0_function_l kp down.1) row.bij.1.1
  have descent : Il_descent_d ω B' S' f' := by
    refine ⟨fn0_of_function_l kp fn,?_⟩
    intro j jw k kw jk x xB y yB jx ky
    obtain ⟨_,u,ju,ux⟩ := (read j x).mp jx
    obtain ⟨_,v,kv,vy⟩ := (read k y).mp ky
    exact (row.elem.relation_l I Z hw dst row.new_model vy ux).mp
      (down.2 j jw k kw jk u (down.1.bound_l ju).2 v (down.1.bound_l kv).2 ju kv)
  have BH := cap row.new_entry row.new_model
  have SH := relCode row.new_model BH
  have bH := ZFC.h_kpair_l CM hw reg wΩ hc row.new_model.1 BH SH
  have iH := ZF.h_ordinal_l I Z reg.isLimitOrdinal hc (hΩ.1.transitive α aΩ i last.predecessor_mem)
  exact ⟨α,T,N,K,H',i,b',B',S',f',aΩ,last,new,lin,root',steps',limits',row.new_entry,row.new_model,descent,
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
