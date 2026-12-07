import YesMetaZFC.Model.SetTheory.EM.InternalTermSupport
import YesMetaZFC.Model.SetTheory.EM.StandardSkolem
import YesMetaZFC.SetTheory.Card.OrdinalImage
import YesMetaZFC.SetTheory.Card.BoundedComparison
import YesMetaZFC.Model.SetTheory.EM.InternalTailCertificate

section _merged_0_InternalOrdinalRange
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
  obtain_dep ⟨a,i,code⟩ := st_code_exists_l I z hw φ (st_eq_closed_l _ _ rfl rfl)
  have ha := (terms.codes a).mpr (by
    obtain_dep ⟨l,F,r,_,ha,_,_,_⟩ := code
    exact ⟨l,F,r,ha⟩)
  have hi : M.mem i ω := by
    obtain_dep ⟨_,_,_,_,_,_,hi,_⟩ := code
    exact num_mem_l z.1 hw hi
  obtain_dep ⟨s,seq⟩ := wt_seq_exists_l I kp (fun _ : Fin 1 => x)
  obtain_dep ⟨n,hn⟩ := num_exists_l kp 1
  have fs := seq.function_l I kp hn (fun _ => hx)
  have hs := (terms.params s).mpr ⟨n,num_mem_l z.1 hw hn,fs⟩
  obtain_dep ⟨l,al⟩ := I.total a i
  obtain_dep ⟨t,ts⟩ := I.total l s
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
  obtain_dep ⟨P',params⟩ := ZF.fseq_space_exists_l I z hw B'
  obtain_dep ⟨D',domain⟩ := ZF.exists_cartesianProduct z I T P'
  have dsub t (ht : M.mem t D') : M.mem t D := by
    obtain_dep ⟨l,hl,s,hs,code⟩ := (domain t).mp ht
    obtain_dep ⟨n,hn,fs⟩ := (params s).mp hs
    exact (terms.domain t).mpr ⟨l,hl,s,(terms.params s).mpr ⟨n,hn,fs.mono_target_l I sub⟩,code⟩
  obtain_dep ⟨f',cut⟩ := ZF.exists_restriction z I f D'
  refine ⟨P',D',f',⟨terms.point,fun x hx => terms.subset x (sub x hx),terms.codes,terms.labels,params,domain,
    cut.isSetFunctionFromTo terms.graph dsub,?_⟩,?_⟩
  · intro t x
    exact (cut.2 t x).trans ((and_congr_right fun ht => terms.values t x).trans
      ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,dsub t h.1,h.2⟩⟩)
  · intro t x
    refine (cut.2 t x).trans ⟨?_,?_⟩
    · rintro ⟨ht,tx⟩
      obtain_dep ⟨l,_,s,hs,code⟩ := (domain t).mp ht
      obtain_dep ⟨n,_,fs⟩ := (params s).mp hs
      exact ⟨tx,l,s,code,fun _ _ h => fs.output_mem_of_pairMember h⟩
    · rintro ⟨tx,l,s,code,all⟩
      obtain_dep ⟨l',hl,s',hs,code'⟩ := (terms.domain t).mp (terms.graph.input_mem_of_pairMember tx)
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M code code'
      obtain_dep ⟨n,hn,fs⟩ := (terms.params s).mp hs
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
end _merged_0_InternalOrdinalRange

section _merged_1_InternalOrdinalPrefix
/-! # 同一内部项域的序数初段及精确值域 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel LargeCardinal
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP z)

/-- 初段使用原公式池，只限制参数域及原取值图。 -/
theorem Et_flat_d.prefix_l {ω κ α c X B H e u V C T P D f : M.Domain}
    (terms : Et_flat_d I ω c X u V C T P D f) (hw : M.IsOmega ω)
    (oa : M.IsOrdinal α) (sub : M.MemberSubset α κ)
    (seeds : ∀ y, M.mem y V ↔ M.mem y B ∨ M.mem y H)
    (en : M.IsSetFunctionFromTo I e κ H) (inc : M.IsIncreasingOrdinalSequence I e κ) :
    ∃ L V₀ P₀ D₀ f₀ E,
      Bp_initial_d I e α L ∧ M.IsRestrictionOf I E e α ∧ M.IsSetBijectionFromTo I E α L ∧
      M.IsIncreasingOrdinalSequence I E α ∧ (∀ y, M.mem y V₀ ↔ M.mem y B ∨ M.mem y L) ∧
      Et_flat_d I ω c X u V₀ C T P₀ D₀ f₀ ∧
      ∀ t x, Rd_entry_d t x f₀ ↔ Rd_entry_d t x f ∧
        ∃ l s, KPair_d M t l s ∧ ∀ i y, Rd_entry_d i y s → M.mem y V₀ := by
  obtain_dep ⟨L,E,initial,LH,restrict,eb,ei⟩ := bp_initial_exists_l I z oa sub en inc
  obtain ⟨V₀,union⟩ := KP.exists_unionOfTwo (ZF.modelsKP z) B L
  obtain_dep ⟨P₀,D₀,f₀,small,read⟩ := terms.narrow_l z hw (fun x hx =>
    (seeds x).mpr (((union x).mp hx).imp_right (LH x)))
  exact_pack ⟨L,V₀,P₀,D₀,f₀,E,initial,restrict,eb,ei,union,small,read⟩

/-- 非零极限指标处，短项的序数值恰是全项序数值在该不可分辨元以下的截口。
    正则性不参与此比较，原齐性涵盖全部内部有限长度。 -/
theorem Et_flat_d.limit_ordinal_cut_l
    {ω κ β b U H e c X B u V C T P D f L V₀ P₀ D₀ f₀ : M.Domain}
    (terms : Et_flat_d I ω c X u V C T P D f) (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal κ)
    (blim : M.IsLimitOrdinal β) (edge : Rd_entry_d β b e) (measure : Nm_measure_d κ U) (large : M.mem H U)
    (ready : Ep_ready_d I ω κ c X B u H) (seeds : ∀ y, M.mem y V ↔ M.mem y B ∨ M.mem y H)
    (en : M.IsSetBijectionFromTo I e κ H) (inc : M.IsIncreasingOrdinalSequence I e κ)
    (initial : Bp_initial_d I e β L) (union : ∀ y, M.mem y V₀ ↔ M.mem y B ∨ M.mem y L)
    (part : Et_flat_d I ω c X u V₀ C T P₀ D₀ f₀)
    (read : ∀ t x, Rd_entry_d t x f₀ ↔ Rd_entry_d t x f ∧
      ∃ l s, KPair_d M t l s ∧ ∀ i y, Rd_entry_d i y s → M.mem y V₀) :
    ∀ x, (M.mem x κ ∧ ∃ t, Rd_entry_d t x f₀) ↔ M.mem x b ∧ ∃ t, Rd_entry_d t x f := by
  let kp := ZF.modelsKP z
  have βκ := en.1.1.input_mem_of_pairMember edge
  have bκ := measure.ultra.1.1 H large b (en.1.1.output_mem_of_pairMember edge)
  obtain_dep ⟨C',T',A,o,p,W,codes,labels,alphabet,words,hom⟩ := ready
  have eC := scode_unique_l I z.1 codes terms.codes
  subst C'
  have eT := z.1.eq_of_same_members T' T (fun t => (labels t).trans (terms.labels t).symm)
  subst T'
  intro x
  constructor
  · rintro ⟨xκ,t,tx⟩
    have full := ((read t x).mp tx).1
    refine ⟨terms.ordinal_bound_l z hw lim measure large alphabet words hom seeds en inc edge xκ full ?_,t,full⟩
    intro l s i y j ts iy jy nB
    obtain_dep ⟨l',_,s',ps,ts'⟩ := (part.domain t).mp (part.graph.input_mem_of_pairMember tx)
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M ts ts'
    obtain_dep ⟨n,_,fn⟩ := (part.params s).mp ps
    obtain_dep ⟨k,hk,ky⟩ := (initial y).mp (((union y).mp (fn.output_mem_of_pairMember iy)).resolve_left nB)
    exact (en.1.2 j k y jy ky).symm ▸ hk
  · rintro ⟨xb,t,tx⟩
    obtain_dep ⟨l,_,r,_,s,rs,rx,good⟩ := terms.sh30_internal_l z hw lim blim βκ measure large
      alphabet words hom seeds en inc edge initial xb tx
    exact ⟨lim.1.transitive b bκ x xb,r,(read r x).mpr ⟨rx,l,s,rs,fun i y iy => (union y).mpr (good i y iy)⟩⟩

end YesMetaZFC.SetTheory.Internal
end _merged_1_InternalOrdinalPrefix
