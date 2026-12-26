import YesMetaZFC.SetTheory.InnerModel.Relative.PayoffQuerySound

/-! # 沿共同 Jensen 层搬运带谓词的传递见证

两模型的像只须在实数族、谓词及所用序数上重合。源见证所在层
由递归唯一性识别，从而给出目标中的实际见证，不要求完整初等性。
-/
namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Internal Descriptive Model.Forcing.Internal
universe u v w
variable {M : Structure.{u}} {N : Structure.{v}} {V : Structure.{w}}

theoremₛ Dr_lar_truth_d.common_l (hM : M.Models ZF) (hN : N.Models ZF) (hV : V.Models ZF)
    (e : M.Domain → V.Domain) (ei : Function.Injective e)
    (ef : ∀ a y, V.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y)
    (f : N.Domain → V.Domain) (fi : Function.Injective f)
    (ff : ∀ a y, V.mem y (f a) ↔ ∃ b, N.mem b a ∧ f b = y)
    {ω A B} (hw : M.IsOmega ω) (reals : ∀ y, M.mem y B → Fn0_d ω ω y) (ne : ∃ y, M.mem y B)
    {w U Z} (space : Baire_d (kp_pair_l (ZF.modelsKP hN)) w Z)
    (ea : e A = f U) (eb : e B = f Z)
    (ordinals : ∀ α, M.IsOrdinal α → ∃ β, N.IsOrdinal β ∧ e α = f β)
    {n} {φ : Formula 1 (n+2)} (hc : φ.FreeClosed) {x} (truth : Dr_lar_truth_d A B φ x) :
    ∃ y : Fin n → N.Domain, (∀ i, f (y i) = e (x i)) ∧ Dr_lar_truth_d U Z φ y := by
  obtain ⟨params,sub,S,tc,Q,⟨α,Y,layer,qy⟩,tq,sat⟩ := truth
  have sub' : N.MemberSubset U Z := (image_subset_iff_l f fi ff).mp
    (by rw [← ea,← eb]; exact (image_subset_iff_l e ei ef).mpr sub)
  obtain ⟨T,base⟩ := lar_tc_exists_l hN U Z
  have seed : e S = f T := by
    have left := tc.image_l (ZF.modelsKP hM) hV.1 e ei ef (hw.transitive (ZF.modelsKP hM)) reals ne sub
    have right := base.image_l (ZF.modelsKP hN) hV.1 f fi ff (space.1.transitive (ZF.modelsKP hN))
      (fun y hy => fn0_of_function_l (ZF.modelsKP hN) ((space.2 y).mp hy)) (lar_baire_ne_l hN space) sub'
    rw [ea,eb] at left
    exact lar_tc_unique_l hV.1 left right
  obtain ⟨β,ob,eq⟩ := ordinals α layer.1
  obtain ⟨W,W',hw',layer',common⟩ := ja_common_layer_l (ZF.models_kpi_l hM) (ZF.models_kpi_l hN)
    (ZF.models_kpi_l hV) e ei ef f fi ff seed eq layer.1 ob
  have same := ja_value_unique_l S (ZF.models_kpi_l hM) layer.2 hw'.2
  subst W
  obtain ⟨R,hr,er⟩ := (ff W' (e Q)).mp (common ▸ (image_member_l e ei ef).mpr qy)
  have tr : N.TransitiveSet R := by
    have t : V.TransitiveSet (f R) := er.symm ▸ image_transitive_l e ef tq
    exact fun a ha b hb => (image_member_l f fi ff).mp
      (t _ ((image_member_l f fi ff).mpr ha) _ ((image_member_l f fi ff).mpr hb))
  obtain ⟨y,hy⟩ := Classical.axiomOfChoice (fun i =>
    (ff Z (e (x i))).mp (eb ▸ (image_member_l e ei ef).mpr (params i)))
  refine ⟨y,fun i => (hy i).2,fun i => (hy i).1,sub',T,base,R,⟨β,W',layer',hr⟩,tr,?_⟩
  apply (st_image_l f fi ff R φ hc _).mpr
  rw [er]
  have moved := (st_image_l e ei ef Q φ hc _).mp sat
  refine Eq.mp (congrArg (St_d (e Q) φ) ?_) moved
  exact funext (Fin.cases ea (Fin.cases eb (fun i => (hy i).2.symm)))

end YesMetaZFC.SetTheory.InnerModel.Relative
