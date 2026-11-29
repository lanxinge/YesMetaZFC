import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistorySequence
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationGivenSuccessor

/-! # 从根行读取任意后继入口所需的真实参数 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Ideal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- 原理想、共同幂集、代表闭性和全内部统一化全都从根图运输。
    给定小迭代史读出的两个标记，与大行对应的根像由交换图逐点识别。 -/
theorem il_history_state_l
    {ω α T Q G Q' G' A F z i p c₀ X₀ R₀ n₀ N₀ W₀ c X R n N W m₀ f₀ κ₀ ζ₀ P₀ J₀ J₀' κ J : M.Domain}
    (hw : M.IsOmega ω) (small : It_diagram_d I ω α T Q G) (large : It_diagram_d I ω α T Q' G')
    (pair : Il_pair_rows_d I α Q G Q' G' A F)
    (zc : Rd_entry_d z c₀ Q) (zn : Rd_entry_d z n₀ Q') (ic : Rd_entry_d i c Q) (in₀ : Rd_entry_d i n Q')
    (zm : Rd_entry_d z m₀ A) (zf : Rd_entry_d z f₀ F) (zp : It_map_d G z i p)
    (mx₀ : Smdl_d I c₀ X₀ R₀) (mn₀ : Smdl_d I n₀ N₀ W₀)
    (mx : Smdl_d I c X R) (mn : Smdl_d I n N W)
    (k₀ : Rd_entry_d κ₀ ζ₀ f₀) (j₀ : Rd_entry_d J₀ J₀' f₀)
    (ki : Rd_entry_d κ₀ κ p) (ji : Rd_entry_d J₀ J p)
    (mk : M.mem ζ₀ N₀) (mm : M.mem m₀ N₀) (mp : M.mem P₀ N₀) (mj : M.mem J₀' N₀)
    (kpX : (smdl_structure_l I (R := R₀) mx₀.2.1).Models KP)
    (kpN : (smdl_structure_l I (R := W₀) mn₀.2.1).Models KP)
    (thX : Sc_theory_d I ω X₀ R₀) (thN : Sc_theory_d I ω N₀ W₀)
    (uX : Sc_uniform_d I ω X₀ R₀ κ₀) (uN : Sc_uniform_d I ω N₀ W₀ ζ₀)
    (budget : Il_budget_d (M := smdl_structure_l I (R := W₀) mn₀.2.1) ⟨ζ₀,mk⟩ ⟨m₀,mm⟩ ⟨P₀,mp⟩)
    (ideal : Id_ideal_d (M := smdl_structure_l I (R := W₀) mn₀.2.1) ⟨ζ₀,mk⟩ ⟨J₀',mj⟩) :
    ∃ q m f ζ P J' D d S, It_map_d G' z i q ∧ Rd_entry_d i m A ∧ Rd_entry_d i f F ∧
      Rd_entry_d m₀ m q ∧ Rd_entry_d ζ₀ ζ q ∧ Rd_entry_d P₀ P q ∧ Rd_entry_d J₀' J' q ∧
      Rd_entry_d κ ζ f ∧ Rd_entry_d J J' f ∧
      (∀ x, M.mem x D ↔ Rd_entry_d x m W) ∧
      ∃ sub : Ssub_d I n d N W D S,
        M.IsSetBijectionFromTo I f X D ∧ Smap_d I ω c d X D f ∧
        (smdl_structure_l I (R := R) mx.2.1).Models KP ∧
        (smdl_structure_l I (R := W) sub.source.2.1).Models KP ∧
        Sc_theory_d I ω X R ∧ Sc_theory_d I ω N W ∧ Sc_uniform_d I ω X R κ ∧ Sc_uniform_d I ω N W ζ ∧
        ∃ (kD : M.mem ζ D) (pD : M.mem P D) (jD : M.mem J' D) (mN : M.mem m N),
          Il_budget_d (M := smdl_structure_l I (R := W) sub.source.2.1)
            ⟨ζ,sub.subset ζ kD⟩ ⟨m,mN⟩ ⟨P,sub.subset P pD⟩ ∧
          Id_ideal_d (M := smdl_structure_l I (R := W) sub.source.2.1)
            ⟨ζ,sub.subset ζ kD⟩ ⟨J',sub.subset J' jD⟩ := by
  have zi := small.map_bound_l Z zp
  have hi := (small.order.bound z i zi).2
  obtain ⟨q,zq⟩ := large.map_l Z zi
  obtain ⟨m,im⟩ := (pair.marker_domain i).mp hi
  obtain ⟨f,if₀⟩ := (pair.factor_domain i).mp hi
  obtain ⟨D,d,S,mN,cut,sub,fb,fe⟩ := pair.cut_l Z hw im if₀ ic in₀ mx mn
  have fp := small.elementary z i p c₀ X₀ R₀ c X R zp zc ic mx₀ mx
  have fq := large.elementary z i q n₀ N₀ W₀ n N W zq zn in₀ mn₀ mn
  obtain ⟨ζ,_,kq⟩ := fq.1.1.2.2 ζ₀ mk
  obtain ⟨P,_,pq⟩ := fq.1.1.2.2 P₀ mp
  obtain ⟨J',_,jq⟩ := fq.1.1.2.2 J₀' mj
  have mq := pair.marker_move z i q m₀ m zq zm im
  have kf := pair.commute z i p q f₀ f zp zq zf if₀ κ₀ κ ζ₀ ζ ki k₀ kq
  have jf := pair.commute z i p q f₀ f zp zq zf if₀ J₀ J J₀' J' ji j₀ jq
  have extX : Rf_ext_d I X₀ R₀ := fun a ha b hb eq => congrArg Subtype.val
    (kpX.1.eq_of_same_members ⟨a,ha⟩ ⟨b,hb⟩ (fun x => eq x.val x.property))
  have extN : Rf_ext_d I N₀ W₀ := fun a ha b hb eq => congrArg Subtype.val
    (kpN.1.eq_of_same_members ⟨a,ha⟩ ⟨b,hb⟩ (fun x => eq x.val x.property))
  have moved := il_native_budget_image_l Z hw mn₀ sub.source extN fq ⟨ζ₀,mk⟩ ⟨m₀,mm⟩ ⟨P₀,mp⟩ kq mq pq budget
  have newI := il_native_ideal_image_l Z hw mn₀ sub.source fq kq jq ideal
  exact ⟨q,m,f,ζ,P,J',D,d,S,zq,im,if₀,mq,kq,pq,jq,kf,jf,cut,sub,fb,fe,
    fp.native_models_l Z hw mx₀ mx kpX,fq.native_models_l Z hw mn₀ sub.source kpN,
    thX.map_l I Z hw mx₀ mx fp,thN.map_l I Z hw mn₀ sub.source fq,
    il_uniform_image_l Z hw mx₀ mx extX (fp.extensional_l Z hw mx₀ mx extX) fp ki uX,
    il_uniform_image_l Z hw mn₀ sub.source extN (fq.extensional_l Z hw mn₀ sub.source extN) fq kq uN,
    fb.1.1.output_mem_of_pairMember kf,(cut P).mpr moved.2.2.1,fb.1.1.output_mem_of_pairMember jf,mN,moved,newI⟩

end YesMetaZFC.SetTheory.Pmax
