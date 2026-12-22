import YesMetaZFC.SetTheory.LargeCardinal.Extender.Limit
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Coordinates

/-! # 任意有限种子的源函数求值都进入现有极限

重复坐标的种子先覆盖到单射支撑；源函数沿真实坐标投影复合，再由求值
交换律识别同一值。这里不把全系统扩充为另一套支撑表示。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

theoremₛ ee_represent_l (hZF : M.Models ZF) {ω δ X A Y B j κ k K R L S F J O Z D p T V q C W n H a f x}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP hZF)) ω κ K X R)
    (hV : V_d (kp_pair_l (ZF.modelsKP hZF)) δ X) (hδ : M.IsLimitOrdinal δ)
    (h : Spred_emb_d (kp_pair_l (ZF.modelsKP hZF)) ω X A Y B j) (hY : M.TransitiveSet Y)
    (hc : Wd_crit_d (kp_pair_l (ZF.modelsKP hZF)) X j κ k)
    (hL : M.MemberSubset L k)
    (hS : Fseq_space_d (kp_pair_l (ZF.modelsKP hZF)) ω L S) (hSY : M.MemberSubset S Y)
    (hF : Es_family_d (kp_pair_l (ZF.modelsKP hZF)) j κ L S F)
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP hZF)) ω κ L X R F J O Z D p T V) (limit : Di_limit_d D p T V q C W)
    (hn : M.mem n ω) (hH : Ep_space_d κ n H) (ha : Fn0_d n L a)
    (hfX : M.mem f X) (hf : Fn0_d H X f) (hx : Ee_value_d j a f x) :
    ∃ E u, M.mem E C ∧ Rd_entry_d u E q ∧ Ee_node_d j u x := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  obtain_dep ⟨b, t, hbJ, m, l, _, hl, ht, hb, hba⟩ := fillₛ ep_support_cover_l via [source.omega]
  have eq := hba.1.domain_eq_l hZF.1 ha
  subst m
  obtain ⟨_, hZ⟩ := system.codes
  have models := system.components
  chaseₛ [hZ] at b as ⟨c, _, hbc⟩
  have md := models b c hbc
  obtain_dep ⟨l', E, U, G, r, Q, S₀, _, hb', hE, hbU, hG, model⟩ := md
  have eq := hb'.domain_eq_l hZF.1 hb
  subst l'
  obtain_dep ⟨s, hsX, hs, ss⟩ := fillₛ source.projection_l via []
  obtain ⟨c₀, hX⟩ := source.code
  obtain_dep ⟨g, hg, comp⟩ := fillₛ sc_compose_l via
    [source.omega, source.transitive, source.theory, source.space_mem_l hZF hl hE, source.space_mem_l hZF hn hH]
  haveₛ pull := ep_pull_of_comp_l via []
  obtain_dep ⟨Q', S', e, code, he, _, any, _⟩ := fillₛ ee_component_l via [models b c hbc]
  obtain ⟨rfl, rfl⟩ := smdl_unique_l I model.code code
  chaseₛ [model.map.projection, ((hG g).mpr ⟨hg.1, comp.1⟩)] at g as ⟨D₀, hD₀, hgD₀⟩
  chaseₛ [he] at D₀ as ⟨y, _, hD₀y⟩
  have ultra := (fillₛ es_measures_l via [source.omega]).at_l hZF.1 hbU hb' hE
  have hgD := model.map.representative_l I ultra.1.base_l hgD₀
  haveₛ value := any .. hD₀y hgD
  have eq := ee_pull_l hZF source hV hδ h hY hc hL hn hl ht
    (hSY a ((hS a).mpr ⟨n, hn, by balance [fn0_function_l]⟩))
    (hSY b ((hS b).mpr ⟨l, hl, by balance [fn0_function_l]⟩)) hb hba hfX pull hx value
  obtainₛ u from I.total b D₀
  have huD := (system.nodes u).mpr ⟨b, D₀, hu, c, Q, S₀, hbc, model.code.1, hD₀⟩
  chaseₛ [limit.projection] at u as ⟨E₀, hE₀, huE₀⟩
  exact_pack ⟨E₀, u, hE₀, huE₀, b, D₀, g, hu, hgD, eq.symm ▸ value⟩

end YesMetaZFC.SetTheory.LargeCardinal
