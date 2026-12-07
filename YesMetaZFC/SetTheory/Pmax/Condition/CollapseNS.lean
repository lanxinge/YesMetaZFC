import YesMetaZFC.SetTheory.Pmax.Condition.HereditaryNS

/-! # 末端理想迹沿实际壳坍塌反射 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate Co_ns_trace0_d / co_ns_trace0_m (J Y NS) in M :=
  ⟪(∀ x ∈ J, x ∈ Y ∧ x ∈ NS) ∧ ∀ x ∈ Y, x ∈ NS → x ∈ J⟫

theorem co_ns_trace0_delta_l {n} (J Y NS : Term n) : (co_ns_trace0_m J Y NS).IsDelta0 :=
  .conj (.forallMem _ (.conj (.mem ..) (.mem ..))) (.forallMem _ (.imp (.mem ..) (.mem ..)))

theorem co_ns_trace0_iff_l {J Y NS : M.Domain} :
    Co_ns_trace0_d J Y NS ↔ ∀ x, M.mem x J ↔ M.mem x Y ∧ M.mem x NS :=
  ⟨fun h x => ⟨h.1 x, fun h' => h.2 x h'.1 h'.2⟩,fun h => ⟨fun x => (h x).mp,fun x xy xn => (h x).mpr ⟨xy,xn⟩⟩⟩

/-- 同一条实际初等回嵌把目标的非平稳理想公式拉回坍塌。 -/
theorem co_ns_pull_l {ω c d X R Y S f a A n N : M.Domain}
    (hw : M.IsOmega ω) (src : Smem_d I c X R) (dst : Smem_d I d Y S) (map : Smap_d I ω c d X Y f)
    (ha : Rd_entry_d a A f) (hn : Rd_entry_d n N f)
    (ns : Ns_ideal_d (M := rt_model_l Y ⟨⟨A,map.1.1.output_mem_of_pairMember ha⟩⟩)
      ⟨A,map.1.1.output_mem_of_pairMember ha⟩ ⟨N,map.1.1.output_mem_of_pairMember hn⟩) :
    Ns_ideal_d (M := rt_model_l X ⟨⟨a,map.1.1.input_mem_of_pairMember ha⟩⟩)
      ⟨a,map.1.1.input_mem_of_pairMember ha⟩ ⟨n,map.1.1.input_mem_of_pairMember hn⟩ := by
  let ax : {x // M.mem x X} := ⟨a,map.1.1.input_mem_of_pairMember ha⟩
  let ay : {y // M.mem y Y} := ⟨A,map.1.1.output_mem_of_pairMember ha⟩
  let nx : Nonempty {x // M.mem x X} := ⟨ax⟩
  let ny : Nonempty {x // M.mem x Y} := ⟨ay⟩
  let ρ : Env (rt_model_l X nx) 2 := ⟨Fin.cases ax (fun _ => ⟨n,map.1.1.input_mem_of_pairMember hn⟩),fun _ => ax⟩
  let η : Env (rt_model_l Y ny) 2 := ⟨Fin.cases ay (fun _ => ⟨N,map.1.1.output_mem_of_pairMember hn⟩),fun _ => ay⟩
  let φ : Formula 1 2 := ns_ideal_m (.bound 0) (.bound 1)
  have h := (ns_ideal_sat_l η (.bound 0) (.bound 1)).mpr ns
  have pulled := (smap_source_l I Z hw src.1 dst.1 map φ (ns_ideal_m_freeClosed _ _ rfl rfl)
    ⟨ρ.bound,ρ.free⟩ ⟨η.bound,η.free⟩ (Fin.cases ha (fun _ => hn))).mpr ((smem_formula_l I dst ny φ η).mp h)
  exact (ns_ideal_sat_l ρ (.bound 0) (.bound 1)).mp ((smem_formula_l I src nx φ ρ).mpr pulled)

/-- 在受保护片段内计算真正 NS，再经同一壳坍塌读取小模型的 NS 与末行的限制。 -/
theorem co_hchi_ns_collapse_l {ω χ X K c R d S f P Ω NS Y J a n y j : M.Domain}
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal χ) (layer : H_d I χ K) (Ωχ : M.mem Ω χ)
    (power : M.IsPowerSetOf P Ω) (pK : M.mem P K) (ns : Ns_ideal_d Ω NS)
    (tx : M.TransitiveSet X) (src : Smem_d I c X R) (dst : Smem_d I d K S) (map : Smap_d I ω c d X K f)
    (ha : Rd_entry_d a Ω f) (hn : Rd_entry_d n NS f) (hy : Rd_entry_d y Y f) (hj : Rd_entry_d j J f)
    (trace : ∀ B, M.mem B J ↔ M.mem B Y ∧ M.mem B NS) :
    Ns_ideal_d (M := rt_model_l X ⟨⟨a,map.1.1.input_mem_of_pairMember ha⟩⟩)
      ⟨a,map.1.1.input_mem_of_pairMember ha⟩ ⟨n,map.1.1.input_mem_of_pairMember hn⟩ ∧
    (∀ B, M.mem B j ↔ M.mem B y ∧ M.mem B n) := by
  obtain_dep ⟨oK,nK,actual,_⟩ := co_hchi_ns_l Z lim layer Ωχ power pK ns
    (map.1.1.output_mem_of_pairMember hy) (map.1.1.output_mem_of_pairMember hj) trace
  let ρ : Env M 3 := ⟨fun k => [j,y,n].get k,fun _ => j⟩
  let η : Env M 3 := ⟨fun k => [J,Y,NS].get k,fun _ => J⟩
  let φ : Formula 1 3 := co_ns_trace0_m (.bound 0) (.bound 1) (.bound 2)
  have move := smap_delta_l I Z hw tx (ZF.h_transitive_l I Z layer) src dst map φ
    (co_ns_trace0_m_freeClosed _ _ _ rfl rfl rfl) (co_ns_trace0_delta_l ..) ρ η
    (Fin.cases hj (Fin.cases hy (Fin.cases hn (fun i => Fin.elim0 i))))
  have exactTrace := (co_ns_trace0_sat_l ρ (.bound 0) (.bound 1) (.bound 2)).mp
    (move.mpr ((co_ns_trace0_sat_l η (.bound 0) (.bound 1) (.bound 2)).mpr (co_ns_trace0_iff_l.mpr trace)))
  exact ⟨co_ns_pull_l Z hw src dst map ha hn actual,co_ns_trace0_iff_l.mp exactTrace⟩

end YesMetaZFC.SetTheory.Pmax
