import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureDiagramExtend

/-! # 单测度后继步的全部入腿

新入腿是到旧末结点的原箭头与本次超幂图的复合。由唯一值替代收集整列，
然后用统一添列定理延长图。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

set_predicate Dj_succ_link_d / dj_succ_link_m (G ξ e i f) in M :=
  ⟪∃ g, It_map_d(G, i, ξ, g) ∧ It_comp_d(g, e, f)⟫

theorem dj_successor_column_l (Z : M.Models ZF) {α L Q G K ξ a X U c A R b Y V e d S : M.Domain}
    (old : Dj_lim_diagram_d (kp_pair_l (ZF.modelsKP Z)) α L Q G K) (hα : M.SuccessorOf α ξ)
    (ia : Rd_entry_d ξ a K) (ic : Rd_entry_d ξ c Q) (src : Dj_stage_model_d (kp_pair_l (ZF.modelsKP Z)) X U c A R)
    (stage : Dj_stage_d a X U) (succ : Dj_succ_d a X U b Y V e)
    (target : Spred_d (kp_pair_l (ZF.modelsKP Z)) d Y V S) :
    ∃ P, Dj_column_d (kp_pair_l (ZF.modelsKP Z)) α Q G K b Y d S P target.1 ∧ Rd_entry_d ξ e P := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  have h := old.relation
  have next := dj_succ_arrow_l Z stage succ src (B := V)
    ⟨⟨fun x hx => ⟨target.2.1 x hx, hx⟩, fun _ _ hx => hx⟩, target⟩
  have endMap i (hi : M.mem i α) : ∃ g, It_map_d G i ξ g := by
    have iξ := (dj_diagram_order_l k old).mpr ⟨hi, hα.predecessor_mem,
      ((hα i).mp hi).elim Or.inr (fun e => .inl (Z.1.eq_of_same_members _ _ e))⟩
    obtain_dep ⟨q, pair, hq⟩ := iξ
    obtain_dep ⟨g, qg⟩ := (h.map_domain q).mp hq
    exact ⟨g, q, pair, qg⟩
  have mapUnique {i g g'} (hg : It_map_d G i ξ g) (hg' : It_map_d G i ξ g') : g = g' := by
    obtain_dep ⟨p, ip, pg⟩ := hg
    obtain_dep ⟨q, iq, qg⟩ := hg'
    exact h.map_function.2 p g g' pg (kpair_unique_l M k.1 iq ip ▸ qg)
  have make i (hi : M.mem i α) : ∃ f, Dj_succ_link_d G ξ e i f := by
    obtain_dep ⟨g, gmap⟩ := endMap i hi
    obtain_dep ⟨c₀, i0⟩ := (h.model_domain i).mp hi
    obtain_dep ⟨X₀, R₀, m₀⟩ := h.models i c₀ i0
    obtain_dep ⟨_, _, A₀, _, _, _, s₀⟩ := old.source i c₀ X₀ R₀ i0 m₀
    have first := old.arrows i ξ g c₀ X₀ A₀ R₀ c X A R gmap i0 ic s₀ src.2
    obtain_dep ⟨f, elem, read⟩ := spred_s1_comp_l I Z first next
    exact ⟨f, g, gmap, elem.inject.1.1.1, fun x z => (read x z).trans
      ⟨And.right, fun ⟨y, xy, yz⟩ => ⟨first.inject.1.input_mem_of_pairMember xy, y, xy, yz⟩⟩⟩
  have unique i f f' (p : Dj_succ_link_d G ξ e i f) (q : Dj_succ_link_d G ξ e i f') : f = f' := by
    obtain_dep ⟨g, gmap, comp⟩ := p
    obtain_dep ⟨g', gmap', comp'⟩ := q
    exact comp.unique_l Z.1 ((mapUnique gmap gmap').symm ▸ comp')
  let ρ : Env M 3 := ⟨fun i => [G, ξ, e].get i, fun _ => ξ⟩
  let φ : BinarySchema 3 := { code := closedₛ dj_succ_link_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest }
  have sat i f : φ.denote ρ i f ↔ Dj_succ_link_d G ξ e i f := by
    simp only [φ, schema_eval, dj_succ_link_sat_l Z.1]; rfl
  have ht i hi := (make i hi).imp (fun f hf => (sat i f).mpr hf)
  have hd i f f' (hf : φ.denote ρ i f) (hf' : φ.denote ρ i f') := unique i f f' ((sat i f).mp hf) ((sat i f').mp hf')
  obtain_dep ⟨B, hB⟩ := ZF.exists_functionalImage Z φ ρ α ht hd
  obtain_dep ⟨P, pfn, read⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := α) (target := B) ht
    (fun i _ => hd i) (fun i f hi hf => (hB f).mpr ⟨i, hi, hf⟩)
  have link i f (ip : Rd_entry_d i f P) := (sat i f).mp ((read i f).mp ip).2
  have last : Rd_entry_d ξ e P := by
    obtain_dep ⟨g, gg⟩ := endMap ξ hα.predecessor_mem
    have fn := (h.relation ξ ξ g c X R c X R gg ic ic src.2.1 src.2.1).1.1
    have comp : It_comp_d g e e := by
      refine ⟨next.inject.1.1.1, fun x z => ⟨?_, ?_⟩⟩
      · intro xz
        obtain_dep ⟨y, _, xy⟩ := fn.2.2 x (next.inject.1.input_mem_of_pairMember xz)
        exact ⟨y, xy, h.identity ξ g gg x y xy ▸ xz⟩
      · rintro ⟨y, xy, yz⟩
        exact (h.identity ξ g gg x y xy).symm ▸ yz
    exact (read ξ e).mpr ⟨hα.predecessor_mem, (sat ξ e).mpr ⟨g, gg, comp⟩⟩
  refine ⟨P, ⟨pfn.1, pfn.2.1, ?_, ?_, ?_⟩, last⟩
  · intro i f c₀ X₀ A₀ R₀ ip i0 st
    obtain_dep ⟨g, gmap, comp⟩ := link i f ip
    have first := old.arrows i ξ g c₀ X₀ A₀ R₀ c X A R gmap i0 ic st src.2
    obtain_dep ⟨f', elem, spec⟩ := spred_s1_comp_l I Z first next
    have cmp : It_comp_d g e f' := ⟨elem.inject.1.1.1, fun x z => (spec x z).trans
      ⟨And.right, fun ⟨y, xy, yz⟩ => ⟨first.inject.1.input_mem_of_pairMember xy, y, xy, yz⟩⟩⟩
    exact comp.unique_l Z.1 cmp ▸ elem
  · intro i j f u v hf iu jv x y z xy yz
    obtain_dep ⟨r, hr, ru⟩ := link i u iu
    obtain_dep ⟨t, ht, tv⟩ := link j v jv
    obtain_dep ⟨w, yw, wz⟩ := (tv.2 y z).mp yz
    exact (ru.2 x z).mpr ⟨w, h.comp i j ξ f t r hf ht hr x y w xy yw, wz⟩
  · intro i x f ix ip
    obtain_dep ⟨g, hg, cmp⟩ := link i f ip
    have s := succ
    obtain_dep ⟨_, _, _, _, _, _, _, _, _, _, _, ab, _⟩ := s
    exact (cmp.2 x b).mpr ⟨a, old.critical i ξ g x a hg ix ia, ab⟩

end YesMetaZFC.SetTheory.InnerModel
