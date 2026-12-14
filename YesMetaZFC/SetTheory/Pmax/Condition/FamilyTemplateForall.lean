import YesMetaZFC.SetTheory.Pmax.Condition.FamilyTemplateLogic
import YesMetaZFC.SetTheory.Pmax.Condition.FamilyProjectionImage

/-! # 原全称模板在实际小泛型扩张中的逐列比较 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Relative Descriptive LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 全称步在同一准备族选取子公式的否定及其存在量词。原全称树经交叉排斥
    识别为存在反例树的补，因此绑定变量遍历扩张的整个实际实数域。 -/
theoremₛ co_family_template_forall_l {ω Ω Λ A T S U V W τ : M.Domain} {n : Nat} {φ : Rt_form_m (n+1)}
    (d : Co_family_budget_d CM ω Ω Λ A) (hw : M.IsOmega ω) (oβ : M.IsOrdinal d.β)
    (tW : M.mem T d.W) (sW : M.mem S d.W) (uW : M.mem U d.W) (vW : M.mem V d.W)
    (parent : Kq_template_d I ω A d.B d.Q d.F T (.forallR φ)) (child : Kq_template_d I ω A d.B d.Q d.F U φ)
    (ct : ∀ x, Fn0_d ω ω x → (Tp_projection_d I ω ω d.Q d.F T x ↔ ¬ Tp_projection_d I ω ω d.Q d.F S x))
    (cu : ∀ x, Fn0_d ω ω x → (Tp_projection_d I ω ω d.Q d.F U x ↔ ¬ Tp_projection_d I ω ω d.Q d.F V x))
    (pow : M.IsPowerSetOf W ω) (size : M.CardinalLessOrEqual I W τ) (τβ : M.mem τ d.β)
    {B R Y W' μ b : M.Domain} (O : Cond_order_d M B R B) {G : M.Domain → Prop} (gen : Generic_d M B R B G)
    (e : M.Domain → (extension_l M Z B R B G).Domain) (gb : G b) (ei : Function.Injective e)
    (ef : ∀ a x, (extension_l M Z B R B G).mem x (e a) ↔ ∃ c, M.mem c a ∧ e c = x)
    (ec : ∀ a t, Check_d M b a t → Qval_d M B R B G t (e a))
    (μβ : M.mem μ d.β) (vp : M.IsCartesianProduct I Y ω B) (wp : M.IsPowerSetOf W' Y)
    (wsize : M.CardinalLessOrEqual I W' μ) :
    let E := extension_l M Z B R B G
    let ZE := preserves_zf_l O Z gen
    let J := kp_pair_l (ZF.modelsKP ZE)
    ∀ {C}, Baire_d J (e ω) C → ∀ (v : Fin n → E.Domain), (∀ i, E.mem (v i) C) →
      (Kq_value_d J (e ω) (e d.Q) (e d.F) (e T) v ↔
        ∀ y, E.mem y C → Kq_value_d J (e ω) (e d.Q) (e d.F) (e U) (Fin.cases y v)) := by
  let E := extension_l M Z B R B G
  let ZE := preserves_zf_l O Z gen
  let J := kp_pair_l (ZF.modelsKP ZE)
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,lift⟩ :=
    co_family_projection_image_l CM d hw oβ pow size τβ O gen e gb ei ef ec μβ vp wp wsize
  obtain_dep ⟨P,Q,pW,qW,cp,np⟩ := d.templates (n+1) (.neg φ)
  obtain_dep ⟨L,H,lW,hW,cl,ex⟩ := d.templates n (.existsR (.neg φ))
  dsimp only
  intro C ba v vC
  have quant := co_family_template_exists_l CM d hw oβ lW pW ex np
    pow size τβ O gen e gb ei ef ec μβ vp wp wsize (C := C) ba v vC
  have neg := co_family_template_neg_l CM ZE e ei ef d hw ba pW qW uW vW
    (fun w h => kq_value_complement_l Z d.baire w h cp)
    (fun w h => kq_value_complement_l Z d.baire w h cu)
    (fun w h => kq_value_complement_l ZE ba w h (lift _ _ pW qW cp))
    (fun w h => kq_value_complement_l ZE ba w h (lift _ _ uW vW cu))
    (fun w h => (np.value_l CM w h).trans (not_congr (child.value_l CM w h).symm))
  have law : ∀ w : Fin n → M.Domain, (∀ i, M.mem (w i) d.B) →
      (Kq_value_d I ω d.Q d.F T w ↔ ¬ Kq_value_d I ω d.Q d.F L w) := by
    intro w h
    refine (parent.value_l CM w h).trans (Iff.trans ?_ (not_congr (ex.value_l CM w h).symm))
    change (∀ y, M.mem y d.B → Rt_truth_d A d.B φ (Fin.cases y w)) ↔
      ¬ ∃ y, M.mem y d.B ∧ ¬ Rt_truth_d A d.B φ (Fin.cases y w)
    exact ⟨fun all ⟨y,yB,hy⟩ => hy (all y yB),fun no y yB => Classical.byContradiction (fun hy => no ⟨y,yB,hy⟩)⟩
  have pos := co_family_template_neg_l CM ZE e ei ef d hw ba tW sW lW hW
    (fun w h => kq_value_complement_l Z d.baire w h ct)
    (fun w h => kq_value_complement_l Z d.baire w h cl)
    (fun w h => kq_value_complement_l ZE ba w h (lift _ _ tW sW ct))
    (fun w h => kq_value_complement_l ZE ba w h (lift _ _ lW hW cl)) law
  refine (pos v vC).trans ((not_congr quant).trans ?_)
  have hc {y} (yC : E.mem y C) : ∀ i, E.mem (Fin.cases y v i) C := Fin.cases yC vC
  refine ⟨fun no y yC => Classical.byContradiction (fun h => ?_),fun all ⟨y,yC,h⟩ => ?_⟩
  · let w : Fin (n+1) → E.Domain := Fin.cases y v
    exact no ⟨y,yC,(neg w (hc yC)).mpr h⟩
  · let w : Fin (n+1) → E.Domain := Fin.cases y v
    exact (neg w (hc yC)).mp h (all y yC)

end YesMetaZFC.SetTheory.Pmax
