import YesMetaZFC.Model.SetTheory.EM.InternalOrdinalRange
import YesMetaZFC.Model.SetTheory.EM.InternalTailCertificate

/-! # 同一内部项域的序数初段及精确值域 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel LargeCardinal
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP z)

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
  obtain ⟨L,E,initial,LH,restrict,eb,ei⟩ := bp_initial_exists_l I z oa sub en inc
  obtain ⟨V₀,union⟩ := KP.exists_unionOfTwo (ZF.modelsKP z) B L
  obtain ⟨P₀,D₀,f₀,small,read⟩ := terms.narrow_l z hw (fun x hx =>
    (seeds x).mpr (((union x).mp hx).imp_right (LH x)))
  exact ⟨L,V₀,P₀,D₀,f₀,E,initial,restrict,eb,ei,union,small,read⟩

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
  obtain ⟨C',T',A,o,p,W,codes,labels,alphabet,words,hom⟩ := ready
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
    obtain ⟨l',_,s',ps,ts'⟩ := (part.domain t).mp (part.graph.input_mem_of_pairMember tx)
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M ts ts'
    obtain ⟨n,_,fn⟩ := (part.params s).mp ps
    obtain ⟨k,hk,ky⟩ := (initial y).mp (((union y).mp (fn.output_mem_of_pairMember iy)).resolve_left nB)
    exact (en.1.2 j k y jy ky).symm ▸ hk
  · rintro ⟨xb,t,tx⟩
    obtain ⟨l,_,r,_,s,rs,rx,good⟩ := terms.sh30_internal_l z hw lim blim βκ measure large
      alphabet words hom seeds en inc edge initial xb tx
    exact ⟨lim.1.transitive b bκ x xb,r,(read r x).mpr ⟨rx,l,s,rs,fun i y iy => (union y).mpr (good i y iy)⟩⟩

end YesMetaZFC.SetTheory.Internal
