import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureForcingNodes
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureComplement
import YesMetaZFC.SetTheory.Stationary.CountableSharpTreeDisjoint
import YesMetaZFC.Model.Forcing.Ground.SmallPower
import YesMetaZFC.Model.Forcing.Proper.Hereditary.Cardinal

/-! # 同一对地面树在有界力迫中的实际投影互补 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
variable {B R b : M.Domain} {G : M.Domain → Prop}
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "E" => extension_l M Z B R B G

/-- 一次提升完整可数池，使任意使用该池的实际地面树都保有其表示。
    互补树、字母表和节点取原地面的规范名称像。 -/
theorem rq_forcing_complements_l (O : Cond_order_d M B R B) (gen : Generic_d M B R B G)
    (hb : G b) {e : M.Domain → (E).Domain} (ei : Function.Injective e)
    (ef : ∀ a x, (E).mem x (e a) ↔ ∃ d, M.mem d a ∧ e d = x)
    (ec : ∀ a t, Check_d M b a t → Qval_d M B R B G t (e a))
    {ω P S U_t κ θ C J L i Λ H R₀ μ W : M.Domain}
    (hw : M.IsOmega ω) (oκ : M.IsOrdinal κ) (wκ : M.mem ω κ)
    (hμ : M.mem μ κ)
    (names : M.IsCartesianProduct I S ω B) (power : M.IsPowerSetOf W S)
    (bound : M.CardinalLessOrEqual I W μ)
    (words : Fseq_space_d I ω U_t L) (index : M.IsSetInjectionFromTo I i L ω)
    (small : M.CardinalLessOrEqual I U_t ω) (pool : Rq_complete_pool_d ω P κ U_t) (chart : Rq_pool_quotients_d Z ω P θ U_t C J)
    (budget : Rq_complement_budget_d Z ω P U_t κ θ Λ J)
    (pair : M.IsCartesianProduct I H ω Λ) (space : Fseq_space_d I ω H R₀) :
    let ZE := preserves_zf_l O Z gen
    let K := kp_pair_l (ZF.modelsKP ZE)
    ∃ V_t, Rq_complete_pool_d (e ω) (e P) (e κ) V_t ∧ (E).CardinalLessOrEqual K V_t (e ω) ∧
      ∀ {Q Y T D₀ : M.Domain},
      M.IsCartesianProduct I Q ω P → Fseq_space_d I ω Q Y → Tree_d Y T →
      (∀ p, M.mem p D₀ ↔ M.mem p R₀ ∧ Rq_complement_node_d ω P Q T U_t i θ J Λ p) →
      (∀ x, Fn0_d ω ω x → (Tp_projection_d I ω ω Q Y T x ↔ Td_measured_projection_d ω P Q T U_t x)) →
      ∀ x, Fn0_d (e ω) (e ω) x →
        (Tp_projection_d K (e ω) (e ω) (e Q) (e Y) (e T) x ↔
          Td_measured_projection_d (e ω) (e P) (e Q) (e T) V_t x) ∧
        (Tp_projection_d K (e ω) (e ω) (e H) (e R₀) (e D₀) x ↔
          ¬ Tp_projection_d K (e ω) (e ω) (e Q) (e Y) (e T) x) := by
  let XE := E
  let ZE := preserves_zf_l O Z gen
  let CE := preserves_zfc_l O CM gen
  let kp := ZF.modelsKP Z
  let ke := ZF.modelsKP ZE
  let K := kp_pair_l ke
  have mem {a b} := image_member_l e ei ef (a := a) (b := b)
  have einj {f X Y : M.Domain} (ff : M.IsSetInjectionFromTo I f X Y) :=
    image_injection_l (hEN := ZE.1) (hPN := KP.exists_pair ke) e ei ef ff
  have epair {F X Y : M.Domain} (p : M.IsCartesianProduct I F X Y) :=
    image_product_l (hEN := ZE.1) (hPN := KP.exists_pair ke) e ei ef p
  have hw' := image_omega_l (hEN := ZE.1) e ei ef Z (internal_foundation_l O Z gen) hw
    (fun T => KP.difference_exists_d ke T (e ω))
  have ewords {X F : M.Domain} (w : Fseq_space_d I ω X F) := image_fseq_l Z ZE e ei ef hw hw' w
  obtain_dep ⟨o,_,ow⟩ := hw.1.1
  obtain ⟨k,size⟩ : M.CardinalLessOrEqual I B μ := by
    obtain_dep ⟨l,li⟩ := sm_power_condition_bound_l Z names power ⟨o,ow⟩
    obtain_dep ⟨s,si⟩ := bound
    exact ZF.exists_compositionInjection Z I li si
  have oκ' := image_ordinal_l e ei ef Z.1 (internal_foundation_l O Z gen) oκ
  have card := small_cardinal_l O CM gen hw (budget.cardinal.1.transitive κ budget.above ω wκ)
    (budget.cardinal.1.transitive κ budget.above μ hμ) ⟨k,size⟩ hb e ei ef ec budget.cardinal
  obtain_dep ⟨U,pow,le⟩ := sm_power_bound_l CM O gen hb ei ef ec names power
  obtain_dep ⟨f,fi⟩ := le
  obtain_dep ⟨g,gi⟩ := bound
  have newSize := ZF.exists_compositionInjection ZE K fi (einj gi)
  obtain_dep ⟨D,F,V_t,π,lift,bij,graph,meas⟩ := rq_force_pool_l CM O gen hb ei ef ec hw hμ size pool chart
  obtain_dep ⟨A,J',charts,align⟩ := rq_reindex_charts_l Z ZE e ei ef CE hw hw' chart lift bij graph
  obtain_dep ⟨L',i',words',index',number⟩ := rq_reindex_words_l Z ZE e ei ef hw hw' words index bij
  obtain_dep ⟨inv,ib,_⟩ := ZF.exists_inverseBijectionWithPairs ZE K bij
  obtain_dep ⟨h,hi⟩ := small
  have sc := ZF.exists_compositionInjection ZE K ib.1 (einj hi)
  -- 同一对配对词域经字母双射重编，故原规模界仍严格低于保持的 θ。
  obtain_dep ⟨A₀,H₀,β,pr,ws,βθ,βle⟩ := budget.words
  obtain ⟨A₁,pr'⟩ := ZF.exists_cartesianProduct ZE K V_t (e P)
  obtain_dep ⟨rP,idP⟩ := ZF.exists_identityBijection ZE K (e P)
  obtain_dep ⟨u,ui⟩ := ZF.exists_cartesianProductInjection ZE K pr' (epair pr) ib.1 idP.1
  obtain_dep ⟨v,vi⟩ := ZF.exists_cartesianProductInjection ZE K (epair pr) pr' bij.1 idP.1
  obtain_dep ⟨c,cb⟩ := ZF.equinumerous_of_cardinalLessOrEqual ZE K ⟨u,ui⟩ ⟨v,vi⟩
  obtain ⟨H₁,ws'⟩ := ZF.fseq_space_exists_l K ZE hw' A₁
  obtain_dep ⟨d,db,_,_⟩ := ZF.fseq_recode_l K ZE hw' ws' (ewords ws) cb
  obtain_dep ⟨j,jf⟩ := βle
  have size' : ¬ XE.CardinalLessOrEqual K (e θ) H₁ := by
    rintro ⟨a,af⟩
    obtain_dep ⟨t,td⟩ := ZF.exists_compositionInjection ZE K af db.1
    exact ZF.cardinal_not_le_member_l K ZE card (mem.mpr βθ) (ZF.exists_compositionInjection ZE K td (einj jf))
  have label V a (h : Rq_label_bound_d J' V a) : XE.mem a (e Λ) := by
    obtain_dep ⟨d,X,A,δ,q,vd,cd,ad⟩ := h
    obtain_dep ⟨u,_,uv⟩ := bij.2 V ((fn0_function_l ke charts.function).input_mem_of_pairMember vd)
    obtain ⟨U,u_t,rfl⟩ := (ef U_t u).mp (bij.1.1.input_mem_of_pairMember uv)
    obtain_dep ⟨c,_,uc⟩ := chart.function.2.1 U u_t
    obtain_dep ⟨n,X₀,A₀,δ₀,q₀,_,cc,_,_,_⟩ := chart.row U c uc
    obtain_dep ⟨d',A',r,vd',cd',_,_,_,_,_⟩ := align.read U c X₀ A₀ δ₀ q₀ V uc cc uv
    have eq := (fn0_function_l ke charts.function).1.2 V d' d vd' vd
    subst d'
    have eq := (cd.unique_l cd').2.2.1
    subst δ
    obtain ⟨a₀,ad₀,rfl⟩ := (ef δ₀ a).mp ad
    exact mem.mpr (budget.labels U a₀ ⟨c,X₀,A₀,δ₀,q₀,uc,cc,ad₀⟩)
  refine ⟨V_t,meas,sc,?_⟩
  intro Q Y T D₀ suite support tree nodes truth
  -- 原互补性给共同投影尝试树一个可运输的地面秩。
  obtain_dep ⟨T',tr',nd,proj⟩ := rq_complement_tree_l Z hw pair space
    (P := P) (Q := Q) (T := T) (U_t := U_t) (e := i) (θ := θ) (J := J)
  have eq := Z.1.eq_of_same_members T' D₀ fun p => (nd p).trans (nodes p).symm
  subst T'
  have disj x (tx : Tp_projection_d I ω ω Q Y T x) : ¬ Tp_projection_d I ω ω H R₀ D₀ x := by
    have fx := fn0_of_function_l kp (tx.elim fun _ h => h.2.2.1)
    intro rx
    obtain_dep ⟨f,ff,check⟩ := (proj x fx).mp rx
    exact check.not_measured_l Z CM hw words index.1 ff (pool.countably_complete_l wκ) chart ((truth x fx).mp tx)
  have disjoint := tp_disjoint_image_l Z ZE e ei ef hw hw' (ZFC.dc_l I CM hw) suite pair support space tree tr' disj
  obtain_dep ⟨_,_,branch⟩ := rq_complement_image_l Z ZE e ei ef hw hw' words index.1 chart charts align number pair space nodes
  intro x fx
  have exact' := (branch x fx).trans (rq_checks_exact_l ZE CE hw' sc pow newSize oκ' (mem.mpr hμ) (mem.mpr wκ)
    meas pr' ws' card.1 size' charts words' index' (mem.mpr (budget.alphabet κ budget.above)) label)
  have forward : Tp_projection_d K (e ω) (e ω) (e Q) (e Y) (e T) x →
      Td_measured_projection_d (e ω) (e P) (e Q) (e T) V_t x := fun h =>
    Classical.byContradiction (fun no => disjoint x h (exact'.mpr no))
  have back (h : Td_measured_projection_d (e ω) (e P) (e Q) (e T) V_t x) :=
    h.branch_l ZE CE hw' (epair suite) (ewords support) fx
  exact ⟨⟨forward,back⟩,exact'.trans (not_congr ⟨back,forward⟩)⟩

end YesMetaZFC.SetTheory.LargeCardinal
