import YesMetaZFC.Model.SetTheory.Embedding.ElementaryTrace
import YesMetaZFC.SetTheory.FinitaryHigh

/-! # 逆坍塌在高共尾度序数上的行为

不可数大小的小壳可同时要求每个共尾度大于壳大小的序数在逆坍塌下有不可数共尾度。
本层只使用壳上的双射和隶属关系的保持。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project Internal InnerModel
universe u
variable {M : Structure.{u}}

theorem Internal.selem_high_hull_l {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    (C : M.Models ZFC) {ω μ c X R A : M.Domain} (hw : M.IsOmega ω)
    (inf : M.IsInfiniteCardinal I ω μ) (tr : M.TransitiveSet X)
    (hm : Smdl_d I c X R) (ax : M.MemberSubset A X) (am : M.CardinalLessOrEqual I A μ) :
    ∃ N d S, Ssub_d I c d X R N S ∧ M.MemberSubset A N ∧ M.CardinalLessOrEqual I N μ ∧
      Selem_d I ω c d ∧ (M.mem ω μ → ∀ a, M.mem a N → Fc_high_d I μ a → Fc_countable_trace_d I ω a N) := by
  by_cases wm : M.mem ω μ
  · let Z := ZFC.models_zf_l C
    obtain_dep ⟨_, _, _, T, _, _, h⟩ := ssk_exists_l I C hw c hm.2.1
    obtain_dep ⟨_, self⟩ := ZF.exists_identityBijection Z I ω
    obtain_dep ⟨_, small⟩ := ZF.countable_product_l I Z hw (scode_countable_l I Z hw h.codes) ⟨_, self.1⟩ h.labels
    obtain_dep ⟨_, inc⟩ := inf.2
    have tm : M.CardinalLessOrEqual I T μ := ZF.exists_compositionInjection Z I small inc
    obtain_dep ⟨N, an, nx, nm, closed, trace⟩ := ZFC.fc_high_hull_l I C hw inf wm tr ax am h.graph tm
    obtain_dep ⟨d, S, sub, elem⟩ := selem_of_skolem_l I Z hw hm h.codes nx
      (h.point_mem_l I Z hw hm closed) (h.closed_l I nx closed)
    exact ⟨N, d, S, sub, an, nm, elem, fun _ => trace⟩
  · obtain_dep ⟨N, d, S, sub, an, nm, elem⟩ := selem_hull_bound_l I C hw inf hm ax am
    exact ⟨N, d, S, sub, an, nm, elem, fun p => (wm p).elim⟩

def Lr_wide_d (ω κ : M.Domain) : Prop :=
  ∀ f, Fn0_d ω κ f → ∃ γ, M.mem γ κ ∧ ∀ i y, Rd_entry_d i y f → M.mem y γ

def Lr_trace_d (k : M.Models KP) (ω μ j : M.Domain) : Prop :=
  M.mem ω μ → ∀ x y, Rd_entry_d x y j → Fc_high_d (kp_pair_l k) μ y → Lr_wide_d ω x

theorem ZF.lr_trace_l (Z : M.Models ZF) {ω μ B N j : M.Domain} (hw : M.IsOmega ω)
    (tr : M.TransitiveSet B) (bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) j B N)
    (rel : ∀ x y u v, Rd_entry_d x u j → Rd_entry_d y v j → (M.mem x y ↔ M.mem u v))
    (trace : M.mem ω μ → ∀ a, M.mem a N → Fc_high_d (kp_pair_l (ZF.modelsKP Z)) μ a →
      Fc_countable_trace_d (kp_pair_l (ZF.modelsKP Z)) ω a N) :
    Lr_trace_d (ZF.modelsKP Z) ω μ j := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  intro wm x y xy high f fn
  have fb := (fn0_function_l k fn).mono_target_l I (tr x (bij.1.1.input_mem_of_pairMember xy))
  obtain_dep ⟨g, gf, comp⟩ := ZF.exists_compositionFunction Z I fb bij.1.1
  obtain_dep ⟨D, ran⟩ := ZF.exists_range_of_setFunction Z I gf.1 gf.2.1
  have dw := ZF.range_size_l I Z (hw.isOrdinal k) (ZF.exists_inclusionInjection Z I (fun _ h => h)) gf ran
  have dn : M.MemberSubset D N := fun v hv => ((ran v).mp hv).elim fun _ iv => gf.output_mem_of_pairMember iv
  have dy : M.MemberSubset D y := by
    intro v hv
    obtain_dep ⟨i, iv⟩ := (ran v).mp hv
    obtain_dep ⟨_, u, iu, uv⟩ := (comp i v).mp iv
    exact (rel u x v y uv xy).mp (fn.bound_l iu).2
  obtain_dep ⟨b, by', bn, db⟩ := trace wm y (bij.1.1.output_mem_of_pairMember xy) high D dn dy dw
  obtain_dep ⟨a, _, ab⟩ := bij.2 b bn
  refine ⟨a, (rel a x b y ab xy).mpr by', ?_⟩
  intro i u iu
  obtain_dep ⟨v, _, uv⟩ := bij.1.1.2.2 u (fb.output_mem_of_pairMember iu)
  exact (rel u a v b uv ab).mpr (db v ((ran v).mpr ⟨i, (comp i v).mpr ⟨(fn.bound_l iu).1, u, iu, uv⟩⟩))

end YesMetaZFC.SetTheory
