import YesMetaZFC.SetTheory.Pmax.Condition.FamilyTemplateImage
import YesMetaZFC.SetTheory.Pmax.Parameter.HCExternalImage
import YesMetaZFC.Model.Forcing.Extension.Choice

/-! # K5：实际外部小泛型中的带参数 HC 初等性 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Relative Descriptive LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l K

/-- 给定原树族的实际名字预算，地面 HC 到真实小泛型扩张 HC 保持
    包含参数谓词的每个有限公式。扩张谓词由同一棵原正树投影得到。 -/
theorem co_family_hc_image_l {ω Ω Λ A W τ : M.Domain}
    (d : Co_family_budget_d CM ω Ω Λ A) (hw : M.IsOmega ω) (oβ : M.IsOrdinal d.β)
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
    ∃ A', (∀ x, E.mem x A' ↔ Tp_projection_d J (e ω) (e ω) (e d.Q) (e d.F) (e d.Tpos) x) ∧
      (∀ x, E.mem (e x) A' ↔ M.mem x A) ∧
      ∀ n (φ : Kh_form_m n) (v : Fin n → M.Domain), (∀ i, Kh_counted_d ω (v i)) →
        (Kh_truth_d A (Kh_counted_d ω) φ v ↔ Kh_truth_d A' (Kh_counted_d (e ω)) φ (e ∘ v)) := by
  let E := extension_l M Z B R B G
  let ZE := preserves_zf_l O Z gen
  let CE : E.Models ZFC := preserves_zfc_l O CM gen
  let KE := ZF.modelsKP ZE
  let J := kp_pair_l KE
  obtain ⟨C,A',_,_,ba,sub',_,_,_,_,base,_,old,_,templates⟩ :=
    co_family_template_image_l CM d hw oβ pow size τβ O gen e gb ei ef ec μβ vp wp wsize
  have real x : M.mem x d.B ↔ Fn0_d ω ω x :=
    (d.baire.2 x).trans ⟨fn0_of_function_l K,fn0_function_l K⟩
  have real' x : E.mem x C ↔ Fn0_d (e ω) (e ω) x :=
    (ba.2 x).trans ⟨fn0_of_function_l KE,fn0_function_l KE⟩
  have sub : M.MemberSubset A d.B := fun x h => (d.baire.2 x).mpr
    (((d.pos_eq x).mp h).elim fun _ h => h.2.2.1)
  have mem {a b : M.Domain} := image_member_l e ei ef (a := a) (b := b)
  obtain ⟨o,hz,ow⟩ := hw.1.1
  have zero' x : ¬ E.mem x (e o) := fun h => (ef o x).mp h |>.elim fun a h => hz a h.1
  obtain ⟨f,g,index⟩ := kc_index_exists_l Z hw
  have index' := index.image_l Z ZE e ei ef hw
  refine ⟨A',fun x => (base x).1,old,?_⟩
  intro n φ v hv
  have codes (i : Fin n) : ∃ b, Fn0_d ω ω b ∧ Kh_name_d ω o f g b (v i) := by
    obtain ⟨T,h,cv⟩ := hv i
    obtain ⟨b,D,F,bin,iso⟩ := kc_object_encode_l Z hw ow index cv
    exact ⟨b,bin.1,D,T,F,iso⟩
  obtain ⟨r,hr⟩ := Classical.axiomOfChoice codes
  let m := n+2
  let w : Fin m → M.Domain := Fin.cases f (Fin.cases g r)
  let t (i : Fin n) : Fin m := i.succ.succ
  let p : Fin m := 0
  let q : Fin m := 1
  let η := kc_hc_compile_m φ p q t
  have wB : ∀ i, M.mem (w i) d.B :=
    Fin.cases ((real f).mpr index.fst) (Fin.cases ((real g).mpr index.snd) (fun i => (real _).mpr (hr i).1))
  have wC i : E.mem ((e ∘ w) i) C := (real' _).mpr
    ((rq_fn_image_l Z ZE e ei ef ω ω (w i)).mp ((real _).mp (wB i)))
  have iso (i : Fin n) : Kh_name_d (e ω) (e o) (e f) (e g) (e (r i)) (e (v i)) := by
    obtain ⟨D,T,F,iso⟩ := (hr i).2
    exact ⟨e D,e T,e F,iso.image_l Z ZE e ei ef⟩
  obtain ⟨T,S,tW,sW,Tg,Te,_⟩ := templates m η
  have cmp := co_family_old_template_l CM ZE e ei ef d hw ba.1 tW Tg w wB
  have localTruth := kc_hc_compile_truth_l Z hw (ZFC.dc_l I CM hw) hz ow real sub φ p q t w v index
    (fun i => (hr i).2)
  have extTruth := kc_hc_compile_truth_l ZE ba.1 (ZFC.dc_l J CE ba.1) zero' (mem.mpr ow) real' sub'
    φ p q t (e ∘ w) (e ∘ v) index' iso
  exact localTruth.symm.trans (cmp.symm.trans ((Te.value_l CE (e ∘ w) wC).trans extTruth))

end YesMetaZFC.SetTheory.Pmax
