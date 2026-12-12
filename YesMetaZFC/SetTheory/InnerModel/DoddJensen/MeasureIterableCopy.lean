import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureHistoryCopyRecursion

/-! # 单测度可迭代性的向下传递

若源有最早停点，取超过停点的目标历史。到停点前的两条规范历史有同长的
实际复制列，故目标的下一阶段可以复制到源，排除该停点。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

theorem Dj_iterable_d.pullback_l (Z : M.Models ZF)
    {a X U c A R b Y V d B S j : M.Domain}
    (it : Dj_iterable_d (ZF.modelsKP Z) b Y V) (sx : Dj_stage_d a X U) (sy : Dj_stage_d b Y V)
    (mx : Dj_stage_model_d (kp_pair_l (ZF.modelsKP Z)) X U c A R)
    (my : Dj_stage_model_d (kp_pair_l (ZF.modelsKP Z)) Y V d B S)
    (f : Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) c R d S j mx.2.1 my.2.1) (ab : Rd_entry_d a b j) :
    Dj_iterable_d (ZF.modelsKP Z) a X U := by
  let k := ZF.modelsKP Z
  apply (dj_iterable_iff_l Z sx).mpr
  rintro ⟨α,L,Q₀,G₀,K₀,U₀,h₀,stop⟩
  have oa := h₀.diagram.order.ordinal
  obtain_dep ⟨β,ob,hβ⟩ := KP.ordinal_successor_l k oa
  obtain_dep ⟨Lt,Qt,Gt,Kt,Ut,found⟩ := it β ob
  have ht := (dj_history0_iff_l k).mp found
  obtain_dep ⟨l,q,g,a,u,p⟩ := dj_prefix_exists_l Z α Lt Qt Gt Kt Ut
  have h := ht.prefix_l oa (fun i hi => (hβ i).mpr (.inl hi)) p
  have eq := dj_copy_order_l k (h.elementary_l Z) (h₀.elementary_l Z)
  subst l
  obtain_dep ⟨J,rec⟩ := dj_copy_record_exists_l Z h₀ h sx sy mx my f ab
  exact h₀.copy_no_stop_l Z h ((dj_copy_check_iff_l Z h₀ h).mp rec.1) hβ.predecessor_mem ht stop

/-- 第一归约的向下延拓保留原归约，同时给出实际可迭代的单测度源层。 -/
theorem Dj_iterable_d.downward_extension_l (Z : M.Models ZF)
    {ω D U A α c C R ρ p β B Q d S A₀ β₀ B₀ Q₀ ρ₀ c₀ R₀ e₀ S₀ j : M.Domain}
    (it : Dj_iterable_d (ZF.modelsKP Z) D C U) (hw : M.IsOmega ω)
    (stage : Dj_stage_d D C U) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (sc : Dj_stage_model_d (kp_pair_l (ZF.modelsKP Z)) C U c A R)
    (hρ : Ra_pr1_d (ZF.modelsKP Z) ω c C ρ) (pC : M.mem p C)
    (h : Ra_r1_d (ZF.modelsKP Z) ω A α c C ρ p β B Q d S)
    (ob₀ : M.IsOrdinal β₀) (h₀ : Ja_value_d A₀ β₀ B₀) (ht₀ : Ra_height_d ρ₀ B₀) (lim₀ : M.IsLimitOrdinal ρ₀)
    (s₀ : Spred_d (kp_pair_l (ZF.modelsKP Z)) c₀ B₀ Q₀ R₀)
    (f : Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) c₀ R₀ d S j s₀.1 h.model.1)
    (a₀ : Spred_d (kp_pair_l (ZF.modelsKP Z)) e₀ B₀ A₀ S₀)
    (base : Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) e₀ S₀ c R j a₀.1 sc.2.1)
    (amen : Ra_column_amen_d B₀ Q₀ ρ₀) :
    let k := ZF.modelsKP Z
    ∃ D' Y A' e R' g b u, Dj_stage_d D' Y A' ∧ Dj_iterable_d k D' Y A' ∧
      M.IsOrdinal b ∧ Ja_value_d A' b Y ∧ M.MemberSubset b α ∧
      ∃ s' : Spred_d (kp_pair_l k) e Y A' R', Spred_s1map_d (kp_pair_l k) e R' c R g s'.1 sc.2.1 ∧
        Rd_entry_d D' D g ∧ Rd_entry_d u p g ∧ Ra_pr1_d k ω e Y ρ₀ ∧ Ra_r1_gen_d k ω e Y ρ₀ u ∧
        Ra_r1_d k ω A' b e Y ρ₀ u β₀ B₀ Q₀ c₀ R₀ ∧
        (∀ x, M.mem x B₀ → ∀ y, Rd_entry_d x y g ↔ Rd_entry_d x y j) ∧ Ra_cut_d A' B₀ A₀ := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  obtain_dep ⟨D',Y,A',e,R',g,b,u,src,ob,hY,incl,s',hg,dd,up,proj,gen,red,read,trace⟩ :=
    stage.downward_extension_l Z hw oa hC sc hρ pC h ob₀ h₀ ht₀ lim₀ s₀ f a₀ base amen
  have model : Dj_stage_model_d I Y A' e A' R' :=
    ⟨ra_cut_iff_l.mpr fun x => ⟨fun hx => ⟨s'.2.1 x hx,hx⟩,And.right⟩,s'⟩
  have iter := it.pullback_l Z src stage model sc (hg.s0_l I) dd
  exact ⟨D',Y,A',e,R',g,b,u,src,iter,ob,hY,incl,s',hg,dd,up,proj,gen,red,read,trace⟩

end YesMetaZFC.SetTheory.InnerModel
