import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureHistoryAlignment
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureSeed

/-! # 极限测度由临界点的尾段检验

把极限中的待测集合放回一个旧阶段。每个足够晚的临界点在紧接的超幂
中是种子，此后固定，因此它是否属于待测集合准确反映原测度。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

/-- 过渡箭头在其实际参数上保持并反射测度成员关系。 -/
theorem Dj_history_d.measure_iff_l {k : M.Models KP}
    {D X U α L Q G K V i j a A N c R b B W d S f x y : M.Domain}
    (h : Dj_history_d k D X U α L Q G K V) (ij : It_map_d G i j f)
    (si : Dj_at_d Q K V i a A N c R) (sj : Dj_at_d Q K V j b B W d S) (xy : Rd_entry_d x y f) :
    M.mem x N ↔ M.mem y W := by
  let I := kp_pair_l k
  obtain_dep ⟨_, P, src⟩ := h.stages i a A N c R si
  obtain_dep ⟨_, T, dst⟩ := h.stages j b B W d S sj
  have rel := h.diagram.relation i j f c A R d B S ij si.2.2.1 sj.2.2.1 src.2.1 dst.2.1
  have cut {x X U P : M.Domain} (hx : M.mem x X) (hp : Ra_cut_d U X P) : M.mem x U ↔ M.mem x P :=
    ⟨hp.2 x hx, fun h => (hp.1 x h).2⟩
  exact (cut (rel.1.1.input_mem_of_pairMember xy) src.1).trans
    (((spred_read_l I k src.2 x x).1).symm.trans
      ((rel.2 x x y y xy xy).trans (((spred_read_l I k dst.2 y y).1).trans
        (cut (rel.1.1.output_mem_of_pairMember xy) dst.1).symm)))

/-- 每个极限处的临界点子集，都由此极限以前足够晚的临界点统一检验。 -/
theorem Dj_history_d.limit_measure_tail_l (Z : M.Models ZF)
    {D X U α L Q G K V j b Y W d S A : M.Domain} (h : Dj_history_d (ZF.modelsKP Z) D X U α L Q G K V)
    (lim : M.IsLimitOrdinal j) (sj : Dj_at_d Q K V j b Y W d S) (hA : M.mem A Y) (subA : M.MemberSubset A b) :
    ∃ i, M.mem i j ∧ ∀ t a, M.mem t j → (i = t ∨ M.mem i t) → Rd_entry_d t a K →
      (M.mem A W ↔ M.mem a A) := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  have hj := (h.index_domain j).mpr ⟨b, sj.1⟩
  have sub := h.diagram.order.ordinal.transitive j hj
  obtain_dep ⟨l, q, g, a, u, P, pref, access, _, legs⟩ := h.limit_access_l Z hj lim sj
  have old := h.prefix_l lim.1 sub pref
  obtain_dep ⟨i₀, hi₀⟩ := lim.2.1
  obtain_dep ⟨f₀, ij₀⟩ := h.map_l (sub i₀ hi₀) hj (.inr hi₀)
  obtain_dep ⟨c₀, T₀, R₀, ic₀, sm₀⟩ := old.diagram.model_l hi₀
  obtain_dep ⟨_, _, B₀, _, _, src⟩ := old.measured_l ic₀ sm₀
  let s : Dj_lim_node_m I q P := ⟨i₀, c₀, T₀, B₀, R₀, f₀, ic₀, (legs i₀ f₀).mpr ⟨hi₀, ij₀⟩, src.2⟩
  obtain_dep ⟨r, _, A₀, _, _, _, A₀A⟩ := access.lift s A hA
  have ⟨hi, ij⟩ := (legs r.index r.map).mp r.map_in
  obtain_dep ⟨_, _, _, si, _, _⟩ := h.measured_l ((pref.2.2.1.2 _ _).mp r.code_in).2 r.stage.1
  refine ⟨r.index, hi, fun t a ht it ta => ?_⟩
  obtain_dep ⟨T, N, c, R, st⟩ := h.at_index_l ta
  obtain_dep ⟨f, ift⟩ := h.map_l (sub r.index hi) (sub t ht) it
  obtain_dep ⟨B, hB, AB⟩ := (h.arrow_function_l ift si st).2.2 A₀
    ((access.inject r).1.input_mem_of_pairMember A₀A)
  obtain_dep ⟨v, hv, tv⟩ := lim.2.2 t ht
  obtain_dep ⟨m, _, sm⟩ := KP.ordinal_successor_l k (lim.1.mem ht)
  have hm := (dj_successor_le_l k (lim.1.mem ht) (lim.1.mem hv) sm tv).elim
    (fun e => e.symm ▸ hv) (lim.1.transitive v hv m)
  obtain_dep ⟨a', T', N', c', R', ss⟩ := h.at_l (sub m hm)
  obtain_dep ⟨e, te, next⟩ := h.successor t m a T N c R a' T' N' c' R' sm st ss
  obtain_dep ⟨C, hC, BC⟩ := (h.arrow_function_l te st ss).2.2 B hB
  obtain_dep ⟨g', mj⟩ := h.map_l (sub m hm) hj (.inr hm)
  obtain_dep ⟨A', _, CA⟩ := (h.arrow_function_l mj ss sj).2.2 C hC
  obtain_dep ⟨p, tj⟩ := h.map_l (sub t ht) hj (.inr ht)
  have BA := h.diagram.comp t m j e g' p te mj tj B C A' BC CA
  have eA := (access.inject r).1.1.2 A₀ A' A
    (h.diagram.comp r.index t j f p r.map ift tj ij A₀ B A' AB BA) A₀A
  subst A'
  have stage := (h.stages t a T N c R st).1
  obtain_dep ⟨_, _, hT⟩ := stage.level
  have tr := ja_value_trans_l (ZF.models_kpi_l Z) hT
  have subB : M.MemberSubset B a := by
    intro x hx
    obtain_dep ⟨y, _, xy⟩ := (h.arrow_function_l tj st sj).2.2 x (tr B hB x hx)
    have ya := subA y ((h.mem_iff_l tj xy BA).mp hx)
    exact (h.mem_iff_l tj xy (h.critical t j p a b tj ta sj.1)).mpr ya
  have lt := (dj_succ_stage_l Z stage next).2.1
  exact (h.measure_iff_l tj st sj BA).symm.trans
    ((next.seed_l Z stage BC subB).trans (h.mem_iff_l mj (h.fixed_l Z mj ss.1 lt) CA))

end YesMetaZFC.SetTheory.InnerModel
