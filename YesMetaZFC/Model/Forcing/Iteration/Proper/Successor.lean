import YesMetaZFC.Model.Forcing.Proper.Elementary.RowMap
import YesMetaZFC.Model.Forcing.TwoStep.Proper.Composition
import YesMetaZFC.Model.Forcing.Iteration.Names.Witness
import YesMetaZFC.Model.Forcing.Proper.Forcing
import YesMetaZFC.Model.Forcing.Proper.Family.Forcing
import YesMetaZFC.Model.Forcing.Iteration.Names.NameOrder

section _merged_0_Master
/-! # 坐标后继的固定前缀主条件

主条件先在真实二步偏序中合成，再沿 N 内的实际重编码图搬到坐标阶段。
名称库代表只改变第二坐标的名称，首坐标及其作为限制图的对象精确保留。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.Internal
universe u
variable {M : SetTheory.Structure.{u}} (hZFC : M.Models ZFC)
local_alias "hZF" => ZFC.models_zf_l hZFC
local_alias "I" => kpair_interpretation_l M (And.left hZFC) (KP.exists_pair (ZF.modelsKP hZF))
variable {ω χ H c J d N K α t C S D V : M.Domain}
variable (hω : M.IsOmega ω)
  (hχ : M.IsRegularCardinal (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) χ)
  (hωχ : M.mem ω χ)
  (hH : H_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) χ H)
  (hJ : ∀ x y, M.PairMember (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) x y J ↔
    M.mem x H ∧ M.mem y H ∧ M.mem x y)
  (hSub : Ssub_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) c d H J N K)
  (hElem : Selem_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω c d)
  (hαN : M.mem α N) (htN : M.mem t N) (hCN : M.mem C N) (hDN : M.mem D N)
include hω hχ hωχ hH hJ hSub hElem hαN htN hCN hDN

theorem selem_row_repr_l {B R z b A T} (h : Two_step_d M B R z b A T W C S)
    (hrow : ∀ p, M.mem p B → Row_d M α p) (k : Row_repr_d M α t C S D V) : ∃ F,
    M.mem F N ∧ M.IsSetBijectionFromTo I F C D ∧
    (∀ x q, Entry_d M x q F ↔ M.mem x C ∧ Row_code_d M α t x q) ∧
    ∀ x y p q, Entry_d M x p F → Entry_d M y q F → (Entry_d M p q V ↔ Entry_d M x y S) := by
  obtain_dep ⟨F, hF, hf, he⟩ := row_repr_map_l hZF h hrow k
  have hMap : Row_map_d M α t C D F := by
    refine ⟨fun v hv => ?_, fun x q hx _ => (hf x q).trans (and_iff_right hx)⟩
    obtain_dep ⟨x, q, hvp⟩ := hF.1.1.1.1 v hv
    have hxq : Entry_d M x q F := ⟨v, hvp, hv⟩
    exact ⟨x, q, hF.1.1.input_mem_of_pairMember hxq, hF.1.1.output_mem_of_pairMember hxq, hvp⟩
  have hFN := selem_row_map_l hZFC hω hχ hωχ hH hJ hSub hElem hαN htN hCN hDN hMap
  exact ⟨F, hFN, hF, hf, he⟩

theorem row_repr_master_l {B R z b A T x q} (h : Two_step_d M B R z b A T W C S)
    (hrow : ∀ p, M.mem p B → Row_d M α p) (k : Row_repr_d M α t C S D V)
    (hm : Mstr_d M C S C N x) (hxq : Row_code_d M α t x q) : Mstr_d M D V D N q := by
  obtain_dep ⟨F, hFN, hF, hf, he⟩ := selem_row_repr_l hZFC hω hχ hωχ hH hJ hSub hElem hαN htN hCN hDN h hrow k
  exact mstr_map_l hZF hω hχ.isLimitOrdinal hH hJ hSub hElem hCN hFN hF he hm ((hf x q).mpr ⟨hm.1, hxq⟩)

/-- N 中的坐标条件经实际逆图解码，其原前缀和第二坐标名称仍属于 N。 -/
theorem row_repr_coords_mem_l {B R z b A T x q p s} (h : Two_step_d M B R z b A T W C S)
    (hrow : ∀ p, M.mem p B → Row_d M α p) (k : Row_repr_d M α t C S D V)
    (hx : M.mem x C) (hxq : Row_code_d M α t x q) (hxp : KPair_d M x p s) (hqN : M.mem q N) :
    M.mem p N ∧ M.mem s N := by
  obtain_dep ⟨F, hFN, hF, hf, _⟩ := selem_row_repr_l hZFC hω hχ hωχ hH hJ hSub hElem hαN htN hCN hDN h hrow k
  have htr := ZF.h_transitive_l I hZF hH
  have hxF := (hf x q).mpr ⟨hx, hxq⟩
  obtain_dep ⟨y, hyN, hyF⟩ := selem_entry_witness_l I hJ htr hZF hω hSub hElem hFN hqN ⟨x, hxF⟩
  have hyx := hF.1.2 y x q hyF hxF
  exact selem_kpair_coords_l I hZF hω htr hJ hSub hElem (hyx ▸ hyN) hxp

/-- 保留给定主前缀 p，把任意被迫的 N[G] 主条件名称装入实际坐标后继。 -/
theorem row_step_master_l {B R e A T W p μ v}
    (hB : M.mem B N) (hR : M.mem R N) (h : Row_stage_d M α B R e)
    (hStep : Two_step_d M B R B e A T W C S) (hPool : Name_pool_d M B A t W)
    (k : Row_repr_d M α t C S D V) (L : Cond_order_d M D V D) (hT : Name_d M B T)
    (hm : Mstr_d M B R B N p) (hμ : Ng_name_d M B N μ) (hv : Name_d M B v)
    (hvA : Mem_force_d M B R B p v A)
    (hvM : Forces_d M B R B mstr_body_m (mstr_env_l A T μ v) p) :
    ∃ s q, Name_d M B s ∧ Row_append_d M α t p s q ∧ M.mem q D ∧
      M.IsRestrictionOf I p q α ∧ Mstr_d M D V D N q ∧ Eq_force_d M B R B p s v := by
  obtain_dep ⟨s, x, hs, hxp, hx, hsv⟩ := two_step_represent_l h.order hZF hStep hPool hv
    ⟨hm.1, hm.2.1, h.top p hm.1⟩ hvA
  have hsN : Name_d M B s := ⟨W, hs, hStep.closed⟩
  let ρ : Env M 3 := ((⟨fun _ => A, fun _ => A⟩ : Env M 1).push T).push μ
  let φ : UnarySchema 3 := { code := closedₛ[mstr_body_closed_l] mstr_body_m }
  have hA : Name_d M B A := ⟨W, hStep.root, hStep.closed⟩
  have hρ : ∀ i, Name_d M B (ρ.bound i) := Fin.cases hμ.1 (Fin.cases hT (fun _ => hA))
  have hsM := (forces_name_congr_l h.order hZF φ ρ hρ hv hsN hm.1 hm.2.1
    (eq_force_symm_l hZF hsN hv hsv)).mp hvM
  have hxM := two_step_master_l h.order hZFC hω hχ hωχ hH hJ hSub hElem hB hR hB hStep
    (row_repr_order_l hZF hStep h.rows k L) hT hx hxp hm hμ hsM
  obtain_dep ⟨q, hq⟩ := row_append_exists_l M (ZF.modelsKP hZF) α t p s
  have hxq : Row_code_d M α t x q := ⟨p, s, hxp, hq⟩
  exact_pack ⟨s, q, hsN, hq, (k.conditions q).mpr ⟨x, hx, hxq⟩,
    ⟨(h.rows p hm.1).graph, row_append_prefix_l (KP.mem_irrefl_d (ZF.modelsKP hZF) α) (h.rows p hm.1) hq⟩,
    row_repr_master_l hZFC hω hχ hωχ hH hJ hSub hElem hαN htN hCN hDN hStep h.rows k hxM hxq, hsv⟩

/-- 在指定的主前缀 p 上选择后继主加强，同时低于原坐标条件；无需再次加强 p。 -/
theorem row_step_lower_master_l {B R e A T W r a u p μ}
    (hB : M.mem B N) (hR : M.mem R N) (h : Row_stage_d M α B R e)
    (hStep : Two_step_d M B R B e A T W C S) (hPool : Name_pool_d M B A t W)
    (k : Row_repr_d M α t C S D V) (L : Cond_order_d M D V D) (hT : Name_d M B T)
    (hr : M.mem r D) (ha : M.mem a B) (har : Row_append_d M α t a u r) (hpa : Entry_d M p a R)
    (hm : Mstr_d M B R B N p) (hμ : Ng_name_d M B N μ)
    (hex : Forces_d M B R B (.existsE (.conj (.mem .newest (.bound 4)) mstr_lower_s.code.erase))
      (mstr_env_l A T μ u) p) :
    ∃ s q, Name_d M B s ∧ Row_append_d M α t p s q ∧ M.mem q D ∧ Entry_d M q r V ∧
      M.IsRestrictionOf I p q α ∧ Mstr_d M D V D N q ∧
      Forces_d M B R B mstr_lower_s.code.erase ((mstr_env_l A T μ u).push s) p := by
  obtain_dep ⟨x, hx, a', u', hxa, har'⟩ := (k.conditions r).mp hr
  have ha' := ((two_step_mem_l hStep hxa).mp hx).2.1.1
  have hα := KP.mem_irrefl_d (ZF.modelsKP hZF) α
  obtain_dep ⟨he, hu⟩ := row_append_injective_l hZF.1 hα (h.rows a ha) (h.rows a' ha') har har'
  subst a' u'
  have huN : Name_d M B u := ⟨W, ((two_step_mem_l hStep hxa).mp hx).1, hStep.closed⟩
  have hA : Name_d M B A := ⟨W, hStep.root, hStep.closed⟩
  let ρ := mstr_env_l A T μ u
  have hρ : ∀ i, Name_d M B (ρ.bound i) := Fin.cases huN (Fin.cases hμ.1 (Fin.cases hT (fun _ => hA)))
  obtain_dep ⟨s, y, hs, hyp, hy, hsF⟩ := two_step_witness_l h.order hZFC mstr_lower_s ρ 3 hρ hStep hPool
    ⟨hm.1, hm.2.1, h.top p hm.1⟩ hex
  obtain_dep ⟨hsu, hsM⟩ := force_mstr_lower_l hZF.1 hsF
  have hyM := two_step_master_l h.order hZFC hω hχ hωχ hH hJ hSub hElem hB hR hB hStep
    (row_repr_order_l hZF hStep h.rows k L) hT hy hyp hm hμ hsM
  obtain_dep ⟨q, hq⟩ := row_append_exists_l M (ZF.modelsKP hZF) α t p s
  have hyq : Row_code_d M α t y q := ⟨p, s, hyp, hq⟩
  have hyx := (two_step_le_l hStep hy hx hyp hxa).mpr ⟨⟨hm.1, hm.2.1, hpa⟩, hsu⟩
  exact_pack ⟨s, q, ⟨W, hs, hStep.closed⟩, hq, (k.conditions q).mpr ⟨y, hy, hyq⟩,
    (k.relation q r).mpr ⟨y, x, hy, hx, hyq, ⟨a, u, hxa, har⟩, hyx⟩,
    ⟨(h.rows p hm.1).graph, row_append_prefix_l hα (h.rows p hm.1) hq⟩,
    row_repr_master_l hZFC hω hχ hωχ hH hJ hSub hElem hαN htN hCN hDN hStep h.rows k hyM hyq, hsF⟩

end YesMetaZFC.Model.Forcing.Internal
end _merged_0_Master

section _merged_1_Successor
/-! # proper 后继的固定前缀主加强

从统一 H(χ) 提升证书及 N 中的实际 club 名称开始，先在同一个 N[G] 内取得
主加强的存在力迫，再装配真实坐标条件。输入前缀始终原样保留。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.Internal
universe u
variable {M : SetTheory.Structure.{u}} (hZFC : M.Models ZFC)
local_alias "hZF" => ZFC.models_zf_l hZFC
local_alias "I" => kpair_interpretation_l M (And.left hZFC) (KP.exists_pair (ZF.modelsKP hZF))

/-- 旧条件可以是任意商条件名称；同一主前缀延长为低于该名称的后继主条件。 -/
theorem row_step_proper_name_l {ω χ H c J' d N K δ F G e w v α B R A T t W C S D V w' X J L' τ p}
    (hω : M.IsOmega ω) (hχ : M.IsRegularCardinal I χ) (hωχ : M.mem ω χ) (hH : H_d I χ H)
    (hRel : ∀ x y, M.PairMember I x y J' ↔ M.mem x H ∧ M.mem y H ∧ M.mem x y)
    (hSub : Ssub_d I c d H J' N K) (hElem : Selem_d I ω c d)
    (hLift : Hlift_d M ω δ F G e χ H N w v)
    (hF : M.IsSetFunction I F) (hG : M.IsSetFunction I G) (hFN : M.mem F N) (hGN : M.mem G N)
    (hα : M.mem α δ) (hαN : M.mem α N) (hiB : Entry_d M α B F) (hiR : Entry_d M α R G)
    (htN : M.mem t N) (hCN : M.mem C N) (hDN : M.mem D N)
    (h : Row_stage_d M α B R e) (hStep : Two_step_d M B R B e A T W C S)
    (hPool : Name_pool_d M B A t W) (k : Row_repr_d M α t C S D V) (L : Cond_order_d M D V D)
    (hPr : Pr_name_d M B R B e A T w' X J) (hwN : M.mem w' N) (hJN : M.mem J N)
    (hQ : Row_quot_d I α B e D N L') (hτ : Name_d M B τ)
    (hτQ : Mem_force_d M B R B p τ L') (hm : Mstr_d M B R B N p) :
    ∃ s q, Name_d M B s ∧ Row_append_d M α t p s q ∧ M.mem q D ∧
      M.IsRestrictionOf I p q α ∧ Mstr_d M D V D N q ∧
      Row_below_name_d (M := M) α B R e t D N T τ p s := by
  have htr := ZF.h_transitive_l I hZF hH
  have hBN := selem_entry_value_l I hRel htr hZF hω hSub hElem hFN hαN hF.2 hiB
  have hRN := selem_entry_value_l I hRel htr hZF hω hSub hElem hGN hαN hG.2 hiR
  obtain ⟨μ, hμ⟩ := ng_name_exists_l M hZF B N
  obtain_dep ⟨u, huW, huA, hsel⟩ := row_select_l hZF h hStep hPool k hQ hτ hτQ
  have hu : Name_d M B u := ⟨W, huW, hStep.closed⟩
  -- 混合名称本身未必属于 N；在每个决定分支上，它等于 N 中的实际坐标名称。
  have huN : Mem_force_d M B R B p u μ := by
    apply mem_force_dense_l h.order hm.1
    intro q hq
    obtain_dep ⟨a, haq, s, hs⟩ := row_pick_dense_l hZF h hStep k hQ hτQ q hq
    have he := hsel s a hs
    obtain_dep ⟨r, b, _, hr, hrN, hb, hbr, _⟩ := hs
    obtain_dep ⟨hsW, _, x, hx, hxb⟩ := row_repr_decode_l hZF h hStep k hr hb hbr
    have hsN := (row_repr_coords_mem_l hZFC hω hχ hωχ hH hRel hSub hElem hαN htN hCN hDN
      hStep h.rows k hx ⟨b, s, hxb, hbr⟩ hxb hrN).2
    have hs : Name_d M B s := ⟨W, hsW, hStep.closed⟩
    have hsm := mem_force_entry_l h.order hZF haq.1 hs haq.1
      ((hμ.2 s a).mpr ⟨hsN, hs, haq.1⟩) (h.order.refl a haq.1)
    exact ⟨a, haq, mem_force_left_l h.order hZF hs hu hμ.1 (eq_force_symm_l hZF hu hs he) hsm⟩
  have hPr' := pr_name_lower_l h.order hZF h.base hPr ⟨hm.1, hm.2.1, h.top p hm.1⟩
  have hex := hlift_master_exists_l h.order hZFC hLift hα hαN hiB hiR h.base hm
    (h.top p hm.1) hPr' hwN hJN hμ hu huN huA
  let ρ := mstr_env_l A T μ u
  have hρ : ∀ i, Name_d M B (ρ.bound i) := Fin.cases hu (Fin.cases hμ.1 (Fin.cases hPr.2.1 (fun _ => hPr.1)))
  obtain_dep ⟨s, x, hsW, hxp, hx, hsF⟩ := two_step_witness_l h.order hZFC mstr_lower_s ρ 3 hρ hStep hPool
    ⟨hm.1, hm.2.1, h.top p hm.1⟩ hex
  obtain_dep ⟨hsu, hsM⟩ := force_mstr_lower_l hZF.1 hsF
  have hs : Name_d M B s := ⟨W, hsW, hStep.closed⟩
  have hxM := two_step_master_l h.order hZFC hω hχ hωχ hH hRel hSub hElem hBN hRN hBN hStep
    (row_repr_order_l hZF hStep h.rows k L) hPr.2.1 hx hxp hm hμ hsM
  obtain_dep ⟨q, hq⟩ := row_append_exists_l M (ZF.modelsKP hZF) α t p s
  have hxq : Row_code_d M α t x q := ⟨p, s, hxp, hq⟩
  exact_pack ⟨s, q, hs, hq, (k.conditions q).mpr ⟨x, hx, hxq⟩,
    ⟨(h.rows p hm.1).graph, row_append_prefix_l (KP.mem_irrefl_d (ZF.modelsKP hZF) α) (h.rows p hm.1) hq⟩,
    row_repr_master_l hZFC hω hχ hωχ hH hRel hSub hElem hαN htN hCN hDN hStep h.rows k hxM hxq,
    row_select_below_l hZF h hStep k hPr.2.1 hu hs hm.1 hsu hsel⟩

/-- 对 N 内旧条件，指定的 N 主前缀一次延长为后继 N 主加强，不另加主加强存在假设。 -/
theorem row_step_proper_l {ω χ H c J' d N K δ F G e w v α B R A T t W C S D V w' X J r a p}
    (hω : M.IsOmega ω) (hχ : M.IsRegularCardinal I χ) (hωχ : M.mem ω χ) (hH : H_d I χ H)
    (hRel : ∀ x y, M.PairMember I x y J' ↔ M.mem x H ∧ M.mem y H ∧ M.mem x y)
    (hSub : Ssub_d I c d H J' N K) (hElem : Selem_d I ω c d)
    (hLift : Hlift_d M ω δ F G e χ H N w v)
    (hF : M.IsSetFunction I F) (hG : M.IsSetFunction I G) (hFN : M.mem F N) (hGN : M.mem G N)
    (hα : M.mem α δ) (hαN : M.mem α N) (hiB : Entry_d M α B F) (hiR : Entry_d M α R G)
    (htN : M.mem t N) (hCN : M.mem C N) (hDN : M.mem D N)
    (h : Row_stage_d M α B R e) (hStep : Two_step_d M B R B e A T W C S)
    (hPool : Name_pool_d M B A t W) (k : Row_repr_d M α t C S D V) (L : Cond_order_d M D V D)
    (hPr : Pr_name_d M B R B e A T w' X J) (hwN : M.mem w' N) (hJN : M.mem J N)
    (hr : M.mem r D) (hrN : M.mem r N) (hpre : M.IsRestrictionOf I a r α)
    (hpa : Entry_d M p a R) (hm : Mstr_d M B R B N p) :
    ∃ s q, Name_d M B s ∧ Row_append_d M α t p s q ∧ M.mem q D ∧ Entry_d M q r V ∧
      M.IsRestrictionOf I p q α ∧ Mstr_d M D V D N q := by
  obtain_dep ⟨x, hx, a', u, hxa, har⟩ := (k.conditions r).mp hr
  have ha := ((two_step_mem_l hStep hxa).mp hx).2.1
  have he := hpre.eq hZF.1 ⟨(h.rows a' ha.1).graph,
    row_append_prefix_l (KP.mem_irrefl_d (ZF.modelsKP hZF) α) (h.rows a' ha.1) har⟩
  subst a'
  obtain_dep ⟨L', hQ⟩ := row_quot_exists_l hZF h.base α D N
  obtain_dep ⟨τ, hτr, hτ, _⟩ := zf_check_l M hZF h.base r
  have hτQ := row_quot_check_l hZF h.order h.base hQ hr hrN ha.1 hpre hτr hm.1 hpa
  obtain_dep ⟨s, q, hs, hq, hqD, hpre', hqM, hle⟩ := row_step_proper_name_l hZFC hω hχ hωχ hH hRel
    hSub hElem hLift hF hG hFN hGN hα hαN hiB hiR htN hCN hDN h hStep hPool k L hPr hwN hJN hQ hτ hτQ hm
  exact_pack ⟨s, q, hs, hq, hqD, row_below_name_ground_l hZF h hStep k hqD hm.1 hq hr hrN ha.1 har hpa hτr
    (eq_force_refl_l h.order hZF hm.1 hτ) hle, hpre', hqM⟩

end YesMetaZFC.Model.Forcing.Internal
end _merged_1_Successor
