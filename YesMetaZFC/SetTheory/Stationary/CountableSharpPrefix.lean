import YesMetaZFC.SetTheory.Stationary.CountableSharpSmall
import YesMetaZFC.Model.Forcing.Collapse.ProductStepCoherence

/-! # 各实际有限前缀的共同扩张给出对称实数合并等式 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (z : M.Models ZF) (z' : N.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP z)

noncomputable def Cr_prefix_images_d (i : M.Domain → N.Domain) (ω η P R o : M.Domain)
    (G : M.Domain → Prop) (K : N.Domain → Prop)
    (f : (extension_l M z P R P G).Domain → (extension_l N z' (i P) (i R) (i P) K).Domain) : Prop :=
  ∀ n C S b, M.mem n ω → n ≠ o → Fp_stage_d z ω η n C S b →
    let H := fun p => M.mem p C ∧ G p
    let L := fun p => N.mem p (i C) ∧ K p
    let X := extension_l M z C S C H
    let Y := extension_l N z' (i C) (i S) (i C) L
    ∃ j : X.Domain → Y.Domain, Function.Injective j ∧ Function.Surjective j ∧
      (∀ a x, Y.mem x (j a) ↔ ∃ b, X.mem b a ∧ j b = x) ∧
      (∀ a, Gval_d M C S C H ω a → Gval_d N (i C) (i S) (i C) L (i ω) (j a)) ∧
      ∀ a u, (∃ τ, Qval_d M C S C H τ a ∧ Qval_d M P R P G τ u) ↔
        ∃ σ, Qval_d N (i C) (i S) (i C) L σ (j a) ∧ Qval_d N (i P) (i R) (i P) K σ (f u)

/-- 长度零的名字实际补长到长度一，保留原全扩张中的值并反射实数性质。 -/
private theorem rp_positive_l {ω η P R W o one : M.Domain} (hw : M.IsOmega ω)
    (ho : ∀ x, ¬ M.mem x o) (h₁ : M.mem one ω) (ne : one ≠ o)
    (fa : M.IsSetFunctionFromTo I η ω W) (p : Fp_product_d z ω η P R)
    {G : M.Domain → Prop} (g : Generic_d M P R P G)
    {x : (extension_l M z P R P G).Domain} (real : Rp_value_d z ω η P R G x) :
    ∃ n C S b, M.mem n ω ∧ n ≠ o ∧ Fp_stage_d z ω η n C S b ∧
      let H := fun p => M.mem p C ∧ G p
      let X := extension_l M z C S C H
      ∃ j : M.Domain → X.Domain, (∀ a, Gval_d M C S C H a (j a)) ∧
        ∃ τ a, Qval_d M C S C H τ a ∧ Qval_d M P R P G τ x ∧ Fn0_d (j ω) (j ω) a := by
  classical
  obtain_dep ⟨n,C,S,b,hn,stage,k,kg,τ,a,vτ,vx,fn⟩ := real
  by_cases e : n = o
  · subst n
    obtain_dep ⟨D,T,d,later⟩ := p.stage_l z hw h₁ fa
    obtain_dep ⟨σ,ns,vs⟩ := Fp_prefix_d.name_extend_l z hw hn h₁ fa p stage.stage later.stage
      (fun i hi => (ho i hi).elim) g (qval_name_l vτ) vx
    obtain_dep ⟨h,l,li,lf,lv,lg⟩ := later.stage.extension_l z p hw h₁ fa g
    obtain_dep ⟨a',va'⟩ := name_value_l (R := T) (z := D) (U := fun p => M.mem p D ∧ G p) ns
    obtain_dep ⟨q,hq⟩ := h.inhabited
    let OD := later.stage.order_l z
    obtain_dep ⟨j,jc,_,_⟩ := check_map_l OD z h hq
    have jg s := (gval_check_map_l OD z h hq j jc s (j s)).mpr rfl
    have fx := Rp_value_d.function_l z hw fa p g (l ∘ j) (fun s => lg s _ (jg s))
      ⟨o,C,S,b,hn,stage,k,kg,τ,a,vτ,vx,fn⟩
    have eq := qval_unique_l (lv a' σ va') vs
    let zD := preserves_zf_l OD z h
    let zP := preserves_zf_l (p.order_l z) z g
    let ρ : Env _ 2 := ⟨Fin.cases a' (fun _ => j ω),fun _ => a'⟩
    have fx' : Fn0_d (l (j ω)) (l (j ω)) (l a') := eq.symm ▸ fx
    have moved := (fn0_sat_l zP.1 (image_env_l l ρ) (.bound 1) (.bound 1) .newest).mpr fx'
    have fn' := (fn0_sat_l zD.1 ρ (.bound 1) (.bound 1) .newest).mp
      ((delta0_image_l l li lf (fn0_delta_l (.bound 1 : Term 2) (.bound 1) .newest) ρ).mpr moved)
    exact_pack ⟨one,D,T,d,h₁,ne,later,j,jg,σ,a',va',vs,fn'⟩
  · exact_pack ⟨n,C,S,b,hn,e,stage,k,kg,τ,a,vτ,vx,fn⟩

/-- 每个有限前缀都在同一全扩张图中按原名字取值时，实数并逐点得到精确对应。 -/
theorem cr_prefix_reals_l {ω η P R W o one : M.Domain} (hw : M.IsOmega ω)
    (empty : ∀ x, ¬ M.mem x o) (h₁ : M.mem one ω) (ne : one ≠ o)
    (fa : M.IsSetFunctionFromTo I η ω W) (p : Fp_product_d z ω η P R)
    (i : M.Domain → N.Domain) (ii : Function.Injective i)
    (ifull : ∀ a x, N.mem x (i a) ↔ ∃ b, M.mem b a ∧ i b = x)
    (hiω : N.IsOmega (i ω))
    {G : M.Domain → Prop} {K : N.Domain → Prop}
    (g : Generic_d M P R P G) (k : Generic_d N (i P) (i R) (i P) K)
    (f : (extension_l M z P R P G).Domain → (extension_l N z' (i P) (i R) (i P) K).Domain)
    (fi : Function.Injective f) (onto : Function.Surjective f) (matchPrefix : Cr_prefix_images_d z z' i ω η P R o G K f) :
    ∀ y, Rp_value_d z' (i ω) (i η) (i P) (i R) K y ↔
      ∃ x, Rp_value_d z ω η P R G x ∧ f x = y := by
  let X := extension_l M z P R P G
  let Y := extension_l N z' (i P) (i R) (i P) K
  have p' := p.ground_image_l z z' i ii ifull hw hiω fa
  have fn := image_function_l (hEN := z'.1) (hPN := KP.exists_pair (ZF.modelsKP z')) i ii ifull fa
  have stageMove n (hn : M.mem n ω) (ne : n ≠ o) C S b (s : Fp_stage_d z ω η n C S b) (u : X.Domain) :
      let H := fun p => M.mem p C ∧ G p
      let L := fun p => N.mem p (i C) ∧ K p
      let E := extension_l M z C S C H
      let F := extension_l N z' (i C) (i S) (i C) L
      (∃ j : M.Domain → E.Domain,
        (∀ a, Gval_d M C S C H a (j a)) ∧ ∃ τ a, Qval_d M C S C H τ a ∧
          Qval_d M P R P G τ u ∧ Fn0_d (j ω) (j ω) a) ↔
      (∃ j : N.Domain → F.Domain,
        (∀ a, Gval_d N (i C) (i S) (i C) L a (j a)) ∧
          ∃ τ a, Qval_d N (i C) (i S) (i C) L τ a ∧
            Qval_d N (i P) (i R) (i P) K τ (f u) ∧ Fn0_d (j (i ω)) (j (i ω)) a) := by
    let H := fun p => M.mem p C ∧ G p
    let L := fun p => N.mem p (i C) ∧ K p
    let E := extension_l M z C S C H
    let F := extension_l N z' (i C) (i S) (i C) L
    have s' := s.ground_image_l z z' i ii ifull hw hiω fa hn
    obtain_dep ⟨gE,_,_,_,_,_⟩ := s.stage.extension_l z p hw hn fa g
    obtain_dep ⟨gF,_,_,_,_,_⟩ := s'.stage.extension_l z' p' hiω ((image_member_l i ii ifull).mpr hn) fn k
    let OE := s.stage.order_l z
    let OF := s'.stage.order_l z'
    let zE := preserves_zf_l OE z gE
    let zF := preserves_zf_l OF z' gF
    obtain_dep ⟨j,ji,jo,jf,jw,values⟩ := matchPrefix n C S b hn ne s
    obtain_dep ⟨pE,hpE⟩ := gE.inhabited
    obtain_dep ⟨pF,hpF⟩ := gF.inhabited
    obtain_dep ⟨jp,hp,_,_⟩ := check_map_l OE z gE hpE
    obtain_dep ⟨jq,hq,_,_⟩ := check_map_l OF z' gF hpF
    have jpg a := (gval_check_map_l OE z gE hpE jp hp a (jp a)).mpr rfl
    have jqg a := (gval_check_map_l OF z' gF hpF jq hq a (jq a)).mpr rfl
    have omega : j (jp ω) = jq (i ω) := (jw _ (jpg ω)).unique_l OF z' gF (jqg (i ω))
    have real a : Fn0_d (jp ω) (jp ω) a ↔ Fn0_d (jq (i ω)) (jq (i ω)) (j a) := by
      let ρ : Env E 2 := ⟨Fin.cases a (fun _ => jp ω),fun _ => a⟩
      have left := fn0_sat_l zE.1 ρ (.bound 1) (.bound 1) .newest
      have right := fn0_sat_l zF.1 (image_env_l j ρ) (.bound 1) (.bound 1) .newest
      rw [← omega]
      exact left.symm.trans ((delta0_image_l j ji jf (fn0_delta_l (.bound 1 : Term 2) (.bound 1) .newest) ρ).trans right)
    constructor
    · rintro ⟨s,sg,τ,a,ta,tu,ha⟩
      have eq := (sg ω).unique_l OE z gE (jpg ω)
      obtain_dep ⟨σ,sa,su⟩ := (values a u).mp ⟨τ,ta,tu⟩
      exact_pack ⟨jq,jqg,σ,j a,sa,su,(real a).mp (eq ▸ ha)⟩
    · rintro ⟨s,sg,τ,a,ta,tu,ha⟩
      obtain ⟨b,rfl⟩ := jo a
      have eq := (sg (i ω)).unique_l OF z' gF (jqg (i ω))
      obtain_dep ⟨σ,sa,su⟩ := (values b u).mpr ⟨τ,ta,tu⟩
      exact_pack ⟨jp,jpg,σ,b,sa,su,(real b).mpr (eq ▸ ha)⟩
  intro y
  obtain ⟨x,rfl⟩ := onto y
  constructor
  · intro real
    have empty' y (hy : N.mem y (i o)) : False := by
      obtain_dep ⟨x,hx,_⟩ := (ifull o y).mp hy
      exact empty x hx
    obtain_dep ⟨n',C',S',b',hn',ne',stage',tail⟩ := rp_positive_l z' hiω empty'
      ((image_member_l i ii ifull).mpr h₁) (fun eq => ne (ii eq)) fn p' k real
    obtain ⟨n,hn,rfl⟩ := (ifull ω n').mp hn'
    obtain_dep ⟨C,S,b,stage⟩ := p.stage_l z hw hn fa
    obtain_dep ⟨eC,eS,eb⟩ := (stage.ground_image_l z z' i ii ifull hw hiω fa hn).unique_l z' stage'
    subst C' S' b'
    exact ⟨x,⟨n,C,S,b,hn,stage,(stageMove n hn (fun eq => ne' (congrArg i eq)) C S b stage x).mpr tail⟩,rfl⟩
  · rintro ⟨x',real,eq⟩
    have e : x' = x := fi eq
    subst x'
    obtain_dep ⟨n,C,S,b,hn,ne',stage,tail⟩ := rp_positive_l z hw empty h₁ ne fa p g real
    exact_pack ⟨i n,i C,i S,i b,(image_member_l i ii ifull).mpr hn,
      stage.ground_image_l z z' i ii ifull hw hiω fa hn,(stageMove n hn ne' C S b stage x).mp tail⟩

/-! ## SH8 与 SH9 的实际联合扩张 -/
variable (zC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l zC
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "ext" => YesMetaZFC.Model.Forcing.Internal.extension_l

/-- 对给定小泛型和其后的全乘积泛型，构造地面的全乘积泛型及逐前缀相同的实数并。 -/
theorem cr_small_common_l {ω η P R W o one κ Q T b : M.Domain}
    (hw : M.IsOmega ω) (ho : M.mem o ω) (empty : ∀ x, ¬ M.mem x o)
    (h₁ : M.mem one ω) (succ : M.SuccessorOf one o)
    (fa : M.IsSetFunctionFromTo J η ω W) (row : Entry_d M o κ η)
    (card : M.IsUncountableCardinal J ω κ) (size : M.CardinalLessOrEqual J Q κ)
    (p : Fp_product_d Z ω η P R) (O : Cond_order_d M Q T Q)
    (top : ∀ q, M.mem q Q → Entry_d M q b T)
    {S : M.Domain → Prop} (g : Generic_d M Q T Q S) (hb : S b)
    (i : M.Domain → (ext M Z Q T Q S).Domain) (ii : Function.Injective i)
    (ifull : ∀ a x, (ext M Z Q T Q S).mem x (i a) ↔ ∃ y, M.mem y a ∧ i y = x)
    (checks : ∀ a t, Check_d M b a t → Qval_d M Q T Q S t (i a))
    {K : (ext M Z Q T Q S).Domain → Prop}
    (k : Generic_d (ext M Z Q T Q S) (i P) (i R) (i P) K) :
    let E := ext M Z Q T Q S
    let ZE := preserves_zf_l O Z g
    let Y := ext E ZE (i P) (i R) (i P) K
    ∃ G : M.Domain → Prop, Generic_d M P R P G ∧
      ∃ f : (ext M Z P R P G).Domain → Y.Domain, Function.Injective f ∧ Function.Surjective f ∧
        (∀ a y, Y.mem y (f a) ↔ ∃ x, (ext M Z P R P G).mem x a ∧ f x = y) ∧
        (∀ a x, Gval_d M P R P G a x ↔ Gval_d E (i P) (i R) (i P) K (i a) (f x)) ∧
        (∀ y, Rp_value_d ZE (i ω) (i η) (i P) (i R) K y ↔
          ∃ x, Rp_value_d Z ω η P R G x ∧ f x = y) := by
  let E := ext M Z Q T Q S
  let ZE := preserves_zf_l O Z g
  let Y := ext E ZE (i P) (i R) (i P) K
  let OP := p.order_l Z
  have hw' := image_omega_l (hEN := ZE.1) i ii ifull Z (internal_foundation_l O Z g) hw
    (fun t => KP.difference_exists_d (ZF.modelsKP ZE) t (i ω))
  obtain_dep ⟨A,B,joint,OA⟩ := product_order_l Z O OP
  obtain_dep ⟨gen,f,fm,fi,fo,fg,prefix'⟩ := joint.step_prefix_l Z hw fa O top p OA g hb i ii ifull checks k
  obtain_dep ⟨G,h,j,jm,ji,jo,jg,prefix₀⟩ := fp_first_coherent_l zC hw ho empty h₁ succ fa row card size
    O (g.proper b hb).1 top p joint OA gen
  have full a y : Y.mem y (f (j a)) ↔ ∃ x, (ext M Z P R P G).mem x a ∧ f (j x) = y := by
    obtain ⟨u,rfl⟩ := (fo.comp jo) y
    exact ((fm (j u) (j a)).symm.trans (jm u a).symm).trans
      ⟨fun r => ⟨u,r,rfl⟩,fun ⟨v,hv,eq⟩ => ((fi.comp ji) eq) ▸ hv⟩
  have coherent : Cr_prefix_images_d Z ZE i ω η P R o G K (f ∘ j) := by
    intro n C T v hn ne stage
    obtain_dep ⟨D,V,ps,OD,hC,hD,e,em,ei,eo,eg,ev⟩ := prefix₀ n C T v hn ne stage
    obtain_dep ⟨l,lm,li,lo,lg,lv⟩ := prefix' n C T D V hn stage.stage ps OD
    have inc := li.comp ei
    have onto := lo.comp eo
    refine_pack ⟨l ∘ e,inc,onto,?_,fun a h => (lg ω _).mp ((eg ω _).mp h),?_⟩
    · intro a y
      obtain ⟨x,rfl⟩ := onto y
      exact ((lm (e x) (e a)).symm.trans (em x a).symm).trans
        ⟨fun r => ⟨x,r,rfl⟩,fun ⟨w,hw,eq⟩ => inc eq ▸ hw⟩
    · intro a u
      exact (ev a u).trans (lv (e a) (j u))
  have ne : one ≠ o := fun eq => empty o (eq ▸ succ.predecessor_mem)
  exact_pack ⟨G,h,f ∘ j,fi.comp ji,fo.comp jo,full,fun a x => (jg a x).trans (fg a (j x)),
    cr_prefix_reals_l Z ZE hw empty h₁ ne fa p i ii ifull hw' h k (f ∘ j) (fi.comp ji) (fo.comp jo) coherent⟩

end YesMetaZFC.SetTheory.Stationary
