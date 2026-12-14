import YesMetaZFC.Model.SetTheory.EM.OrdinalColors
import YesMetaZFC.Model.SetTheory.EM.BlueprintImage

/-! # 有限元组的全池和齐次颜色的绝对性

有限序列可沿满成员嵌入回拉。于是模型中以序数编号的颜色关系在上层
作用于所有有限递增元组，齐次性也可直接传回原模型。
-/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (Z : M.Models ZF) (W : N.Models ZF)
  (e : M.Domain → N.Domain) (ei : Function.Injective e)
  (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
  {ω κ c X B u α S A E : M.Domain}
local_alias "k" => ZF.modelsKP Z
local_alias "l" => ZF.modelsKP W
local_alias "I" => kp_pair_l k
local_alias "J" => kp_pair_l l

open Model.Forcing.Internal
namespace Mc_table_d
variable (hw : M.IsOmega ω) (ok : M.IsOrdinal κ) (t : Mc_table_d k ω κ c X B u α S A E)
include ei full hw ok t

theoremₛ tuples_image_l (wo : N.IsOmega (e ω)) (s : N.Domain) :
    N.mem s (e S) ↔ ∃ n, N.mem n (e ω) ∧ Fn0_d n (e κ) s ∧ N.IsIncreasingOrdinalSequence J s n := by
  constructor
  · intro ss
    obtain_dep ⟨q, qs, rfl⟩ := (full S s).mp ss
    obtain_dep ⟨n, nw, fn, inc⟩ := (t.tuples q).mp qs
    have f := fn0_function_l k fn
    exact ⟨e n, (image_member_l e ei full).mpr nw,
      fn0_of_function_l l (image_function_l (hEN := W.1) (hPN := KP.exists_pair l) e ei full f),
      (bp_inc_image_l Z W e ei full f (hw.members_areOrdinals k n nw) (fun _ h => ok.mem h)).mp inc⟩
  · rintro ⟨n, nw, fn, inc⟩
    obtain_dep ⟨m, q, mw, fq, rfl, rfl⟩ :=
      image_finite_function_pull_l Z W e ei full hw wo nw (fn0_function_l l fn)
    exact (image_member_l e ei full).mpr ((t.tuples q).mpr ⟨m, mw, fn0_of_function_l k fq,
      (bp_inc_image_l Z W e ei full fq (hw.members_areOrdinals k m mw) (fun _ h => ok.mem h)).mpr inc⟩)

omit hw in
theoremₛ indiscernible_l {H} (sub : M.MemberSubset H κ)
    (color : ∀ i n, Rd_entry_d i n (e A) →
      ((∀ s, Fn0_d n (e H) s → N.IsIncreasingOrdinalSequence J s n → Rd_entry_d i s (e E)) ∨
       (∀ s, Fn0_d n (e H) s → N.IsIncreasingOrdinalSequence J s n → ¬ Rd_entry_d i s (e E)))) :
    Mc_indiscernible_d I ω c X B u H := by
  intro a b F r n m p s q code nw mw fp fs fq si qi
  obtain_dep ⟨i, edge, read⟩ := t.read a b F r n m p code nw mw fp
  have entry := image_entry_iff_l e ei full (KP.exists_pair k) W.1
  have ord x (xh : M.mem x H) := ok.mem (sub x xh)
  have lift {s} (fs : Fn0_d n H s) (inc : M.IsIncreasingOrdinalSequence I s n) :
      Fn0_d (e n) (e H) (e s) ∧ N.IsIncreasingOrdinalSequence J (e s) (e n) := by
    have fn := fn0_function_l k fs
    exact ⟨fn0_of_function_l l (image_function_l (hEN := W.1) (hPN := KP.exists_pair l) e ei full fn),
      (bp_inc_image_l Z W e ei full fn inc.1.1.1 ord).mp inc⟩
  obtain ⟨ss, is'⟩ := lift fs si
  obtain ⟨qq, iq⟩ := lift fq qi
  have sat v (fv : Fn0_d n H v) := (entry i v E).symm.trans (read v (fv.mono_target_l sub))
  apply (sat s fs).symm.trans
  apply Iff.trans _ (sat q fq)
  rcases color (e i) (e n) ((entry i n A).mp edge) with pos | neg
  · exact iff_of_true (pos _ ss is') (pos _ qq iq)
  · exact iff_of_false (neg _ ss is') (neg _ qq iq)

end Mc_table_d

end YesMetaZFC.SetTheory.Internal
