import YesMetaZFC.Model.SetTheory.EM.FiniteTerm
import YesMetaZFC.Model.SetTheory.Reflection.WeakSkolemTransport

/-! # 真实初等图搬运有限嵌套项的值

生成元按给定图对应。应用节点先逐项搬运有限个实参，再将目标值列编码为
实际内部参数图，最后调用弱 Skolem 函数图的保持定理。全过程保持关系式求值，
不引入宿主取值函数，也不把项的语义保持作为假设。
-/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project
universe u v
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 外部有限值列的逐点对应，自动生成实际内部赋值图之间的对应。 -/
theorem Wt_seq_d.map_l {n : Nat} {a b : Fin n → M.Domain} {s t N j}
    (hs : Wt_seq_d I a s) (ht : Wt_seq_d I b t) (hj : M.IsSetFunction I j)
    (hab : ∀ i, M.PairMember I (a i) (b i) j) : Smap_assign_d I N j s t := by
  intro k _ x y hx hy
  obtain ⟨i, hi, rfl⟩ := (hs.entries k x).mp hx
  exact (ht.entries k y).mpr ⟨i, hi, hj.2 (a i) (b i) y (hab i) hy⟩

/-- 每个已有的源项值沿初等图映到同一嵌套项的目标值。 -/
theorem wt_eval_map_exists_l (hZF : M.Models ZF)
    {ω c d X R Y S u u' C A A' T D D' K K' j : M.Domain}
    (hω : M.IsOmega ω) (h : Smap_d I ω c d X Y j)
    (hX : Smdl_d I c X R) (hY : Smdl_d I d Y S)
    (hK : Wsk_d I ω c X u C A T D K) (hK' : Wsk_d I ω d Y u' C A' T D' K')
    (hu : M.PairMember I u u' j) {G : Type v} (ρ σ : G → M.Domain)
    (hρ : ∀ a, M.PairMember I (ρ a) (σ a) j)
    (t : Wt_term_m G {l // M.mem l T}) {x : M.Domain} (hx : Wt_eval_d I K ρ t x) :
    ∃ y, M.PairMember I x y j ∧ Wt_eval_d I K' σ t y := by
  have hKP := ZF.modelsKP hZF
  have bound a := h.1.1.input_mem_of_pairMember (hρ a)
  induction t generalizing x with
  | gen a => exact ⟨σ a, hx ▸ hρ a, rfl⟩
  | app l n t ih =>
    obtain ⟨a, s, p, ha, hs, hp, hx⟩ := hx
    obtain ⟨b, hb⟩ := wt_collect_l (fun i => ih i (ha i))
    obtain ⟨s', hs'⟩ := wt_seq_exists_l I hKP b
    obtain ⟨N, hN⟩ := num_exists_l hKP n
    have hNω := num_mem_l hKP.1 hω hN
    have hsX := hs.function_l I hKP hN (fun i => wt_eval_bound_l I hK.graph ρ bound (ha i))
    have hsY := hs'.function_l I hKP hN (fun i => h.1.1.output_mem_of_pairMember (hb i).1)
    obtain ⟨a₀, ha₀, i, hi, hl⟩ := (hK.labels l.val).mp l.property
    obtain ⟨m, F, r, hF⟩ := (hK.codes a₀).mp ha₀
    obtain ⟨q, hq⟩ := I.total l.val s'
    obtain ⟨y, _, hxy⟩ := h.1.1.2.2 x (hK.graph.output_mem_of_pairMember hx)
    have hy := (hK.map_l I hZF hω h hX hY hK' hF hi hNω hsX hsY
      (hs.map_l I hs' h.1.1.1 (fun i => (hb i).1)) hu hxy hl hp hq).mp hx
    exact ⟨y, hxy, b, s', q, fun i => (hb i).2, hs', hq, hy⟩

/-- 图中对应的两个点满足同一项的求值关系，当且仅当彼此同时满足。 -/
theorem wt_eval_map_l (hZF : M.Models ZF)
    {ω c d X R Y S u u' C A A' T D D' K K' j : M.Domain}
    (hω : M.IsOmega ω) (h : Smap_d I ω c d X Y j)
    (hX : Smdl_d I c X R) (hY : Smdl_d I d Y S)
    (hK : Wsk_d I ω c X u C A T D K) (hK' : Wsk_d I ω d Y u' C A' T D' K')
    (hu : M.PairMember I u u' j) {G : Type v} (ρ σ : G → M.Domain)
    (hρ : ∀ a, M.PairMember I (ρ a) (σ a) j)
    (t : Wt_term_m G {l // M.mem l T}) {x y : M.Domain} (hxy : M.PairMember I x y j) :
    Wt_eval_d I K ρ t x ↔ Wt_eval_d I K' σ t y := by
  constructor
  · intro hx
    obtain ⟨z, hxz, hz⟩ := wt_eval_map_exists_l I hZF hω h hX hY hK hK' hu ρ σ hρ t hx
    exact (h.1.1.1.2 x z y hxz hxy) ▸ hz
  · intro hy
    obtain ⟨z, _, hz⟩ := wt_eval_total_l I (ZF.modelsKP hZF) hω hK ρ
      (fun a => h.1.1.input_mem_of_pairMember (hρ a)) t
    obtain ⟨w, hzw, hw⟩ := wt_eval_map_exists_l I hZF hω h hX hY hK hK' hu ρ σ hρ t hz
    have he := wt_eval_unique_l I hZF.1 hK'.graph.1 σ t hw hy
    exact (h.1.2 z x y (he ▸ hzw) hxy) ▸ hz

end YesMetaZFC.SetTheory.Internal
