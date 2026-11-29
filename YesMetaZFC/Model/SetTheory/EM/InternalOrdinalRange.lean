import YesMetaZFC.Model.SetTheory.EM.InternalTermSupport
import YesMetaZFC.Model.SetTheory.EM.StandardSkolem
import YesMetaZFC.SetTheory.Card.OrdinalImage
import YesMetaZFC.SetTheory.Card.BoundedComparison

/-! # 实际项模型的序数值域及其大小 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel LargeCardinal
universe u
variable {M : Structure.{u}}

/-- 一元投影公式给出每个种子在实际平坦项域中的代表。 -/
theorem Et_flat_d.seed_l (z : M.Models ZF) {ω c X R u B C T P D f x : M.Domain}
    (terms : Et_flat_d (kp_pair_l (ZF.modelsKP z)) ω c X u B C T P D f)
    (hw : M.IsOmega ω) (source : Smem_d (kp_pair_l (ZF.modelsKP z)) c X R)
    (tr : M.TransitiveSet X) (hx : M.mem x B) : ∃ t, Rd_entry_d t x f := by
  let kp := ZF.modelsKP z
  let I := kp_pair_l kp
  let N := smdl_structure_l I (R := R) source.1.2.1
  let y : N.Domain := ⟨x,terms.subset x hx⟩
  let u₀ : N.Domain := ⟨u,terms.point⟩
  let φ : Formula 0 2 := st_eq_m (.bound 0) (.bound 1)
  obtain ⟨a,i,code⟩ := st_code_exists_l I z hw φ (st_eq_closed_l _ _ rfl rfl)
  have ha := (terms.codes a).mpr (by
    obtain ⟨l,F,r,_,ha,_,_,_⟩ := code
    exact ⟨l,F,r,ha⟩)
  have hi : M.mem i ω := by
    obtain ⟨_,_,_,_,_,_,hi,_⟩ := code
    exact num_mem_l z.1 hw hi
  obtain ⟨s,seq⟩ := wt_seq_exists_l I kp (fun _ : Fin 1 => x)
  obtain ⟨n,hn⟩ := num_exists_l kp 1
  have fs := seq.function_l I kp hn (fun _ => hx)
  have hs := (terms.params s).mpr ⟨n,num_mem_l z.1 hw hn,fs⟩
  obtain ⟨l,al⟩ := I.total a i
  obtain ⟨t,ts⟩ := I.total l s
  have ext := smem_ext_l I source.1 source.2 tr z.1
  have read (v : N.Domain) : St_pred_d φ (fun _ => y) (fun _ : Fin 1 => y) v ↔ y = v := by
    exact st_eq_sat_l ext (St_env_m (fun _ => y) (fun _ : Fin 1 => y) v) (.bound 0) (.bound 1)
  have ev := (code.unique_l I z hw source.1 u₀ y (fun _ : Fin 1 => y) (fun _ => y) seq).mpr (by
    rw [st_pad_self_l]
    exact ⟨(read y).mpr rfl,fun v hv => ((read v).mp hv).symm⟩)
  refine ⟨t,(terms.values t x).mpr ⟨?_,a,i,l,s,al,ts,Or.inl ev⟩⟩
  exact (terms.domain t).mpr ⟨l,(terms.labels l).mpr ⟨a,ha,i,hi,al⟩,s,hs,ts⟩

/-- 参数种子的缩小只限制原取值图，公式池、标签及每个保留项的取值都相同。 -/
theorem Et_flat_d.narrow_l (z : M.Models ZF) {ω c X u B B' C T P D f : M.Domain}
    (terms : Et_flat_d (kp_pair_l (ZF.modelsKP z)) ω c X u B C T P D f)
    (hw : M.IsOmega ω) (sub : M.MemberSubset B' B) :
    ∃ P' D' f', Et_flat_d (kp_pair_l (ZF.modelsKP z)) ω c X u B' C T P' D' f' ∧
      ∀ t x, Rd_entry_d t x f' ↔ Rd_entry_d t x f ∧
        ∃ l s, KPair_d M t l s ∧ ∀ i y, Rd_entry_d i y s → M.mem y B' := by
  let kp := ZF.modelsKP z
  let I := kp_pair_l kp
  obtain ⟨P',params⟩ := ZF.fseq_space_exists_l I z hw B'
  obtain ⟨D',domain⟩ := ZF.exists_cartesianProduct z I T P'
  have dsub t (ht : M.mem t D') : M.mem t D := by
    obtain ⟨l,hl,s,hs,code⟩ := (domain t).mp ht
    obtain ⟨n,hn,fs⟩ := (params s).mp hs
    exact (terms.domain t).mpr ⟨l,hl,s,(terms.params s).mpr ⟨n,hn,fs.mono_target_l I sub⟩,code⟩
  obtain ⟨f',cut⟩ := ZF.exists_restriction z I f D'
  refine ⟨P',D',f',⟨terms.point,fun x hx => terms.subset x (sub x hx),terms.codes,terms.labels,params,domain,
    cut.isSetFunctionFromTo terms.graph dsub,?_⟩,?_⟩
  · intro t x
    exact (cut.2 t x).trans ((and_congr_right fun ht => terms.values t x).trans
      ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,dsub t h.1,h.2⟩⟩)
  · intro t x
    refine (cut.2 t x).trans ⟨?_,?_⟩
    · rintro ⟨ht,tx⟩
      obtain ⟨l,_,s,hs,code⟩ := (domain t).mp ht
      obtain ⟨n,_,fs⟩ := (params s).mp hs
      exact ⟨tx,l,s,code,fun _ _ h => fs.output_mem_of_pairMember h⟩
    · rintro ⟨tx,l,s,code,all⟩
      obtain ⟨l',hl,s',hs,code'⟩ := (terms.domain t).mp (terms.graph.input_mem_of_pairMember tx)
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M code code'
      obtain ⟨n,hn,fs⟩ := (terms.params s).mp hs
      have fs' : M.IsSetFunctionFromTo I s n B' := ⟨fs.1,fs.2.1,fun i hi =>
        (fs.2.2 i hi).imp fun y hy => ⟨all i y hy.2,hy.2⟩⟩
      exact ⟨(domain t).mpr ⟨l,hl,s,(params s).mpr ⟨n,hn,fs'⟩,code⟩,tx⟩

/-- 实际内部项值的大小由种子集与模型内的可数公式池给出。 -/
theorem Et_flat_d.range_bound_l (z : M.Models ZF) {ω c X u B C T P D f Y μ : M.Domain}
    (terms : Et_flat_d (kp_pair_l (ZF.modelsKP z)) ω c X u B C T P D f)
    (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP z)) ω μ)
    (small : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP z)) B μ)
    (range : M.IsRangeOf (kp_pair_l (ZF.modelsKP z)) Y f) :
    M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP z)) Y μ := by
  let I := kp_pair_l (ZF.modelsKP z)
  obtain ⟨g,cω⟩ := scode_countable_l I z hw terms.codes
  obtain ⟨h,ωμ⟩ := inf.2
  have labels := ZF.infinite_product_l I z hw inf (ZF.exists_compositionInjection z I cω ωμ) inf.2 terms.labels
  have ds := ZF.infinite_product_l I z hw inf labels (ZF.fseq_bound_l I z hw inf small terms.params) terms.domain
  have ff : M.IsSetFunctionFromTo I f D Y := ⟨terms.graph.1,terms.graph.2.1,fun t ht =>
    (terms.graph.2.2 t ht).imp fun x hx => ⟨(range x).mpr ⟨t,hx.2⟩,hx.2⟩⟩
  exact ZF.ordinal_image_bound_l I z inf.1.1 ds ff
    (fun x hx => ((range x).mp hx).imp fun t tx => ⟨ff.input_mem_of_pairMember tx,tx⟩)

end YesMetaZFC.SetTheory.Internal
