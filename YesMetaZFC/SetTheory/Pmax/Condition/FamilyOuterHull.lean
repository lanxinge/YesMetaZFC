import YesMetaZFC.SetTheory.Pmax.Condition.FamilyTemplateImage
import YesMetaZFC.SetTheory.Pmax.Parameter.HCExternalImage
import YesMetaZFC.Model.Forcing.Extension.Choice
import YesMetaZFC.SetTheory.Pmax.Parameter.HCAnalytic
import YesMetaZFC.SetTheory.Stationary.CountableSharpWoodin

section _merged_0_FamilyHCImage
/-! # K5：实际外部小泛型中的带参数 HC 初等性 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Relative Descriptive LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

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
  obtain_dep ⟨C,A',_,_,ba,sub',_,_,_,_,base,_,old,_,templates⟩ :=
    co_family_template_image_l CM d hw oβ pow size τβ O gen e gb ei ef ec μβ vp wp wsize
  have real x : M.mem x d.B ↔ Fn0_d ω ω x :=
    (d.baire.2 x).trans ⟨fn0_of_function_l K,fn0_function_l K⟩
  have real' x : E.mem x C ↔ Fn0_d (e ω) (e ω) x :=
    (ba.2 x).trans ⟨fn0_of_function_l KE,fn0_function_l KE⟩
  have sub : M.MemberSubset A d.B := fun x h => (d.baire.2 x).mpr
    (((d.pos_eq x).mp h).elim fun _ h => h.2.2.1)
  have mem {a b : M.Domain} := image_member_l e ei ef (a := a) (b := b)
  obtain_dep ⟨o,hz,ow⟩ := hw.1.1
  have zero' x : ¬ E.mem x (e o) := fun h => (ef o x).mp h |>.elim fun a h => hz a h.1
  obtain_dep ⟨f,g,index⟩ := kc_index_exists_l Z hw
  have index' := index.image_l Z ZE e ei ef hw
  refine ⟨A',fun x => (base x).1,old,?_⟩
  intro n φ v hv
  have codes (i : Fin n) : ∃ b, Fn0_d ω ω b ∧ Kh_name_d ω o f g b (v i) := by
    obtain_dep ⟨T,h,cv⟩ := hv i
    obtain_dep ⟨b,D,F,bin,iso⟩ := kc_object_encode_l Z hw ow index cv
    exact_pack ⟨b,bin.1,D,T,F,iso⟩
  obtain_dep ⟨r,hr⟩ := Classical.axiomOfChoice codes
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
    obtain_dep ⟨D,T,F,iso⟩ := (hr i).2
    exact ⟨e D,e T,e F,iso.image_l Z ZE e ei ef⟩
  obtain_dep ⟨T,S,tW,sW,Tg,Te,_⟩ := templates m η
  have cmp := co_family_old_template_l CM ZE e ei ef d hw ba.1 tW Tg w wB
  have localTruth := kc_hc_compile_truth_l Z hw (ZFC.dc_l I CM hw) hz ow real sub φ p q t w v index
    (fun i => (hr i).2)
  have extTruth := kc_hc_compile_truth_l ZE ba.1 (ZFC.dc_l J CE ba.1) zero' (mem.mpr ow) real' sub'
    φ p q t (e ∘ w) (e ∘ v) index' iso
  exact localTruth.symm.trans (cmp.symm.trans ((Te.value_l CE (e ∘ w) wC).trans extTruth))

end YesMetaZFC.SetTheory.Pmax
end _merged_0_FamilyHCImage

section _merged_1_FamilyOuterHull
/-! # 同一个外部小泛型中的准备 Woodin 和实际遗传片段 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Relative Descriptive LargeCardinal Stationary Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 给定实际准备 Woodin 与低秩偏序，计算所需的两份名字幂集界。 -/
theorem Co_family_budget_d.forcing_names_l {ω Ω Λ A V B : M.Domain}
    (d : Co_family_budget_d CM ω Ω Λ A) (hw : M.IsOmega ω) (hΛ : M.IsOrdinal Λ)
    (hV : V_d I d.η V) (bV : M.mem B V) :
    ∃ W τ Y W' μ, M.IsOrdinal d.β ∧ M.IsPowerSetOf W ω ∧ M.CardinalLessOrEqual I W τ ∧ M.mem τ d.β ∧
      M.IsCartesianProduct I Y ω B ∧ M.IsPowerSetOf W' Y ∧ M.CardinalLessOrEqual I W' μ ∧ M.mem μ d.β := by
  obtain_dep ⟨w,U,hω,wη,reg,strong,_,_⟩ := d.woodin
  have eq := Z.1.eq_of_same_members _ _ fun x => ⟨hω.2 ω hw.1 x,hw.2 w hω.1 x⟩
  subst w
  have wV := ZF.v_ordinal_mem_l I Z hV wη
  obtain_dep ⟨Y,prod⟩ := ZF.exists_cartesianProduct Z I ω B
  obtain_dep ⟨W,pow⟩ := ZF.exists_powerSet Z ω
  obtain_dep ⟨W',pow'⟩ := ZF.exists_powerSet Z Y
  have lim := reg.isLimitOrdinal
  have YV := ZF.v_product_mem_l I Z hV lim wV bV prod
  obtain_dep ⟨τ,τη,size⟩ := ZFC.inaccessible_member_small_l CM hw wη reg strong hV (v_power_mem_l I hV lim wV pow)
  obtain_dep ⟨μ,μη,size'⟩ := ZFC.inaccessible_member_small_l CM hw wη reg strong hV (v_power_mem_l I hV lim YV pow')
  have oβ := hΛ.mem d.bound
  have ηβ := oβ.transitive d.χ d.measure_lt d.η d.prepare_lt
  exact_pack ⟨W,τ,Y,W',μ,oβ,pow,size,oβ.transitive d.η ηβ τ τη,prod,pow',size',oβ.transitive d.η ηβ μ μη⟩

/-- 从强迫的实际秩界起选准备预算。两份地面幂集都由同一个准备 Woodin 界住，
    因此可直接供 K5 的整族提升和随后的小壳构造使用。 -/
theorem co_family_forcing_budget_l {ω Ω Λ m B₀ K₀ A ξ V₀ B R : M.Domain}
    (hw : M.IsOmega ω) (hΩ : M.IsHartogsNumber I Ω ω) (hΛ : M.IsOrdinal Λ) (ξΛ : M.mem ξ Λ)
    (cof : ∀ a, M.mem a Λ → ∃ b, M.mem b Λ ∧ M.mem a b ∧ Woodin_d I b)
    (Λm : M.mem Λ m) (meas : Measurable_d I m) (acc : Acc M.mem m)
    (ba : Baire_d I ω B₀) (tc : Tc_d B₀ K₀) (la : La_d K₀ A) (aB : M.MemberSubset A B₀)
    (rank : V_d I ξ V₀) (bV : M.mem B V₀) (rV : M.mem R V₀) :
    ∃ (d : Co_family_budget_d CM ω Ω Λ A) (V W τ Y W' μ : M.Domain),
      Acc M.mem d.η ∧ V_d I d.η V ∧ M.mem B V ∧ M.mem R V ∧ M.IsOrdinal d.β ∧
      M.IsPowerSetOf W ω ∧ M.CardinalLessOrEqual I W τ ∧ M.mem τ d.β ∧
      M.IsCartesianProduct I Y ω B ∧ M.IsPowerSetOf W' Y ∧ M.CardinalLessOrEqual I W' μ ∧ M.mem μ d.β := by
  obtain ⟨d,ξη⟩ := co_family_budget_above_l CM hw hΩ hΛ ξΛ cof Λm meas acc ba tc la aB
  obtain_dep ⟨_,V,_,_,reg,_,hV,_⟩ := d.woodin
  have toV := ZF.v_mono_l I Z rank hV (reg.isCardinal.1.transitive.memberSubset ξη)
  obtain_dep ⟨W,τ,Y,W',μ,oβ,pow,size,τβ,prod,pow',size',μβ⟩ := d.forcing_names_l CM hw hΛ hV (toV B bV)
  have ηβ := oβ.transitive d.χ d.measure_lt d.η d.prepare_lt
  have ηm := meas.1.1.transitive Λ Λm d.η (hΛ.transitive d.β d.bound d.η ηβ)
  exact_pack ⟨d,V,W,τ,Y,W',μ,acc.inv ηm,hV,toV B bV,toV R rV,oβ,pow,size,τβ,prod,pow',size',μβ⟩

/-- 实际外部准备片段只使用低于原准备 Woodin 的偏序。扩张自己的 ω₁、
    实数域和带参数壳都在原 χ 的字面像中重新构造。 -/
theorem co_family_outer_hull_l {ω Ω Λ A V : M.Domain}
    (d : Co_family_budget_d CM ω Ω Λ A) (hw : M.IsOmega ω) (acc : Acc M.mem d.η)
    (rank : V_d I d.η V)
    {B R b : M.Domain} (bV : M.mem B V) (rV : M.mem R V)
    (O : Cond_order_d M B R B) {G : M.Domain → Prop} (gen : Generic_d M B R B G)
    (e : M.Domain → (extension_l M Z B R B G).Domain) (gb : G b) (ei : Function.Injective e)
    (ef : ∀ a x, (extension_l M Z B R B G).mem x (e a) ↔ ∃ c, M.mem c a ∧ e c = x)
    (ec : ∀ a t, Check_d M b a t → Qval_d M B R B G t (e a)) :
    let E := extension_l M Z B R B G
    let ZE := preserves_zf_l O Z gen
    let J := kp_pair_l (ZF.modelsKP ZE)
    ∃ Ω' C c R' P B', E.IsHartogsNumber J Ω' (e ω) ∧
      E.mem Ω' (e d.χ) ∧ Woodin_d J (e d.η) ∧
      E.IsRegularCardinal J (e d.χ) ∧ E.IsStrongLimitCardinal J (e d.χ) ∧
      H_d J (e d.χ) C ∧ Smem_d J c C R' ∧ E.CardinalLessOrEqual J C (e d.χ) ∧
      E.IsPowerSetOf P (e d.η) ∧ E.CardinalLess J P (e d.χ) ∧
      Baire_d J (e ω) B' ∧ E.CardinalLessOrEqual J B' (e d.χ) ∧
      ∀ A', E.MemberSubset A' B' → E.mem A' C := by
  let E := extension_l M Z B R B G
  let ZE := preserves_zf_l O Z gen
  let CE := preserves_zfc_l O CM gen
  let KE := ZF.modelsKP ZE
  let J := kp_pair_l KE
  have mem {a c : M.Domain} := image_member_l e ei ef (a := a) (b := c)
  obtain_dep ⟨w,V₀,hw₀,wη,reg,strong,_,_⟩ := d.woodin
  have eq := Z.1.eq_of_same_members _ _ fun x => ⟨hw₀.2 ω hw.1 x,hw.2 w hw₀.1 x⟩
  subst w
  obtain_dep ⟨μ,μη,small⟩ := ZFC.inaccessible_member_small_l CM hw wη reg strong rank bV
  have μχ := d.regular.isCardinal.1.transitive d.η d.prepare_lt μ μη
  have wd := cr_small_woodin_l CM hw d.woodin rank acc bV rV bV O gen gb e ei ef ec
  obtain_dep ⟨reg',strong'⟩ := small_inaccessible_l CM hw d.omega_lt small μχ d.regular d.strong O gen gb e ei ef ec
  have hω := image_omega_l (hEN := ZE.1) e ei ef Z (internal_foundation_l O Z gen) hw
    (fun x => KP.difference_exists_d KE x (e ω))
  have wχ := mem.mpr d.omega_lt
  have ηχ := mem.mpr d.prepare_lt
  obtain ⟨Ω',isΩ⟩ := ZF.exists_hartogsNumber ZE J (e ω)
  obtain_dep ⟨_,_,_,_,_,Ωη⟩ := Prep.woodin_inaccessible_above_omega1_l CE hω isΩ wd
  have Ωχ := reg'.isCardinal.1.transitive (e d.η) ηχ Ω' Ωη
  obtain_dep ⟨C,rc⟩ := ZF.v_exists_l J ZE reg'.isCardinal.1
  have layer := ZFC.inaccessible_hereditary_l J CE hω wχ reg' strong' rc
  have wC := ZF.v_ordinal_mem_l J ZE rc wχ
  obtain_dep ⟨c,R',src⟩ := il_smem_exists_l KE ⟨e ω,wC⟩
  obtain_dep ⟨f,enum⟩ := ZFC.inaccessible_enumeration_l J CE hω wχ reg' strong' rc
  obtain_dep ⟨g,inv⟩ := ZF.exists_inverseBijection ZE J enum
  obtain_dep ⟨P,pow⟩ := ZF.exists_powerSet ZE (e d.η)
  obtain_dep ⟨B',ba⟩ := baire_exists_l J ZE hω
  have bC := ZF.v_function_space_mem_l J ZE rc reg'.isLimitOrdinal wC (fun _ h => h) ba.2
  have includeB : E.MemberSubset B' C := ZF.h_transitive_l J ZE layer B' bC
  obtain_dep ⟨j,jj⟩ := ZF.exists_inclusionInjection ZE J includeB
  exact_pack ⟨Ω',C,c,R',P,B',isΩ,Ωχ,wd,reg',strong',layer,src,⟨g,inv.1⟩,pow,strong'.2 _ ηχ P pow,
    ba,ZF.exists_compositionInjection ZE J jj inv.1,fun A' h =>
      ZF.h_subsets_l J ZE reg'.isLimitOrdinal layer bC A' h⟩

/-- 提升已经选定的实际树族。对同一个高度检验谓词应用 K5 的解析性句子，
    得到扩张自己的完整准备预算。 -/
theorem co_family_budget_image_l {ω Ω Λ A V W τ Y W' μ B R b : M.Domain}
    (d : Co_family_budget_d CM ω Ω Λ A) (hw : M.IsOmega ω) (hΩ : M.IsHartogsNumber I Ω ω)
    (ad : Acc M.mem d.η) (rank : V_d I d.η V) (bV : M.mem B V) (rV : M.mem R V)
    (oβ : M.IsOrdinal d.β) (pow : M.IsPowerSetOf W ω) (size : M.CardinalLessOrEqual I W τ) (τβ : M.mem τ d.β)
    (prod : M.IsCartesianProduct I Y ω B) (pow' : M.IsPowerSetOf W' Y)
    (size' : M.CardinalLessOrEqual I W' μ) (μβ : M.mem μ d.β)
    (O : Cond_order_d M B R B) {G : M.Domain → Prop} (gen : Generic_d M B R B G)
    (e : M.Domain → (extension_l M Z B R B G).Domain) (gb : G b) (ei : Function.Injective e)
    (ef : ∀ a x, (extension_l M Z B R B G).mem x (e a) ↔ ∃ c, M.mem c a ∧ e c = x)
    (ec : ∀ a t, Check_d M b a t → Qval_d M B R B G t (e a)) :
    let E := extension_l M Z B R B G
    let ZE := preserves_zf_l O Z gen
    let CE := preserves_zfc_l O CM gen
    let J := kp_pair_l (ZF.modelsKP ZE)
    ∃ (Ω' A' : E.Domain)
      (d' : Co_family_budget_d CE (e ω) Ω' (e Λ) A'),
      E.IsHartogsNumber J Ω' (e ω) ∧ d'.η = e d.η ∧ d'.χ = e d.χ ∧
      (∀ x, E.mem x A' ↔ Tp_projection_d J (e ω) (e ω) (e d.Q) (e d.F) (e d.Tpos) x) ∧
      (∀ x, E.mem (e x) A' ↔ M.mem x A) ∧
      ∀ n (φ : Kh_form_m n) (v : Fin n → M.Domain), (∀ i, Hmem_d I Ω (v i)) →
        (Kh_truth_d A (Hmem_d I Ω) φ v ↔ Kh_truth_d A' (Hmem_d J Ω') φ (e ∘ v)) := by
  let X := extension_l M Z B R B G
  let CE : X.Models ZFC := preserves_zfc_l O CM gen
  let ZE : X.Models ZF := preserves_zf_l O Z gen
  let J := kp_pair_l (ZF.modelsKP ZE)
  have mem {a b : M.Domain} := image_member_l e ei ef (a := a) (b := b)
  obtain_dep ⟨Ω',C,c,R',P,B',isΩ,Ωχ,wd,reg,strong,hC,src,enum,power,pη,bb,bsize,inside⟩ :=
    co_family_outer_hull_l CM d hw ad rank bV rV O gen e gb ei ef ec
  obtain_dep ⟨B₁,A',E',U',b₁,subA,subE,pool,cntU,trees,base,aneg,old,_,templates⟩ :=
    co_family_template_image_l CM d hw oβ pow size τβ O gen e gb ei ef ec μβ prod pow' size'
  have bEq := ZE.1.eq_of_same_members B₁ B' fun x => (b₁.2 x).trans (bb.2 x).symm
  subst B₁
  obtain_dep ⟨A₁,aRead,_,truth⟩ :=
    co_family_hc_image_l CM d hw oβ pow size τβ O gen e gb ei ef ec μβ prod pow' size'
  have aEq := ZE.1.eq_of_same_members A₁ A' fun x => (aRead x).trans (base x).1.symm
  subst A₁
  let test := d.test_budget_l CM
  obtain_dep ⟨E₁,eRead,_,eTruth⟩ :=
    co_family_hc_image_l CM test hw oβ pow size τβ O gen e gb ei ef ec μβ prod pow' size'
  have eEq := ZE.1.eq_of_same_members E₁ E' fun x => (eRead x).trans (base x).2.symm
  subst E₁
  obtain_dep ⟨B₂,E₂,_,_,b₂,_,_,_,_,_,eBase,eNeg,_,_,eTemplates⟩ :=
    co_family_template_image_l CM test hw oβ pow size τβ O gen e gb ei ef ec μβ prod pow' size'
  have bEq := ZE.1.eq_of_same_members B₂ B' fun x => (b₂.2 x).trans (bb.2 x).symm
  subst B₂
  have eEq := ZE.1.eq_of_same_members E₂ E' fun x => (eBase x).1.trans (base x).2.symm
  subst E₂
  have digits := kq_digits_image_l Z ZE e ei ef d.n_pair
  have words := image_fseq_l Z ZE e ei ef hw bb.1 d.real_words
  obtain_dep ⟨f,nf⟩ := d.count_words
  have cnt : X.CardinalLessOrEqual J (e d.Fω) (e ω) := ⟨e f,image_injection_l
    (hEN := ZE.1) (hPN := KP.exists_pair (ZF.modelsKP ZE)) e ei ef nf⟩
  have no : ¬ An_d J (e ω) (e d.Fω) B' (e d.Jω) E' := by
    obtain_dep ⟨L,lp,_⟩ := d.n_pair
    have lp' := image_product_l (hEN := ZE.1) (hPN := KP.exists_pair (ZF.modelsKP ZE)) e ei ef lp
    have subset : M.MemberSubset d.E d.B := fun x h =>
      (d.baire.2 x).mpr (((d.test_eq x).mp h).elim fun _ b => b.2.2.1)
    obtain_dep ⟨sv,sat⟩ := kh_analytic_truth_l CM hw hΩ d.baire d.real_words d.count_words lp d.n_pair subset
    obtain_dep ⟨_,sat'⟩ := kh_analytic_truth_l CE bb.1 isΩ bb words cnt lp' digits subE
    intro h
    apply d.nonanalytic
    apply sat.mp
    apply (eTruth 4 kh_analytic_m _ sv).mpr
    exact (show (e ∘ fun i : Fin 4 => [ω,d.Fω,L,d.Jω].get i) =
        (fun i : Fin 4 => [e ω,e d.Fω,e L,e d.Jω].get i) by
      funext i
      exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun j => Fin.elim0 j))) i) ▸ sat'.mpr h
  obtain_dep ⟨w,wi⟩ := ZF.exists_inclusionInjection ZE J (reg.isCardinal.1.transitive.memberSubset (mem.mpr d.omega_lt))
  obtain_dep ⟨u,ui⟩ := d.count_trees
  let d' : Co_family_budget_d CE (e ω) Ω' (e Λ) A' := {
    η := e d.η, χ := e d.χ, β := e d.β, C := C, c := c, R := R', power := P,
    B := B', P := e d.P, Q := e d.Q, F := e d.F, W := e d.W, U := U',
    Tpos := e d.Tpos, Tneg := e d.Tneg, Te := e d.Te, Se := e d.Se, E := E', Fω := e d.Fω, Jω := e d.Jω,
    woodin := wd, omega_lt := mem.mpr d.omega_lt, first_lt := Ωχ, prepare_lt := mem.mpr d.prepare_lt,
    measure_lt := mem.mpr d.measure_lt, bound := mem.mpr d.bound, regular := reg, strong := strong,
    layer := hC, parameter_mem := inside A' subA, test_mem := inside E' subE, source := src,
    enumerate := enum, infinite := ⟨reg.isCardinal,⟨w,wi⟩⟩, pow := power, pow_size := pη,
    baire := bb, real_size := bsize,
    pair := image_product_l (hEN := ZE.1) (hPN := KP.exists_pair (ZF.modelsKP ZE)) e ei ef d.pair,
    words := image_fseq_l Z ZE e ei ef hw bb.1 d.words, real_words := words, count_words := cnt,
    n_pair := digits, nonanalytic := no, count_trees := ⟨e u,image_injection_l
      (hEN := ZE.1) (hPN := KP.exists_pair (ZF.modelsKP ZE)) e ei ef ui⟩,
    count_measures := cntU, pool := pool, tree := fun T h => (trees T h).1, represent := fun T h => (trees T h).2,
    pos := mem.mpr d.pos, neg := mem.mpr d.neg, test := mem.mpr d.test, test_neg := mem.mpr d.test_neg,
    pos_eq := fun x => (base x).1, test_eq := fun x => (base x).2,
    complement := fun x hx => (base x).1.symm.trans (aneg x hx),
    test_complement := fun x hx => (base x).2.symm.trans (eNeg x hx),
    templates := fun n φ => by
      obtain_dep ⟨T,S,t,s,_,t',c⟩ := templates n φ
      exact ⟨e T,e S,mem.mpr t,mem.mpr s,c,t'⟩,
    test_templates := fun n φ => by
      obtain_dep ⟨T,S,t,s,_,t',c⟩ := eTemplates n φ
      exact ⟨e T,e S,mem.mpr t,mem.mpr s,c,t'⟩ }
  obtain_dep ⟨g,ig⟩ := ZF.exists_identityBijection Z I ω
  obtain_dep ⟨h,ih⟩ := ZF.exists_identityBijection ZE J (e ω)
  have wΩ := (hΩ.2 ω (hw.isOrdinal K)).mpr ⟨g,ig.1⟩
  have wΩ' := (isΩ.2 (e ω) (bb.1.isOrdinal (ZF.modelsKP ZE))).mpr ⟨h,ih.1⟩
  have small : Kh_counted_d ω = Hmem_d I Ω := funext fun x => propext (kc_cover_hmem_l Z (x := x) hΩ wΩ)
  have small' : Kh_counted_d (e ω) = Hmem_d J Ω' := funext fun x => propext (kc_cover_hmem_l ZE (x := x) isΩ wΩ')
  exact_pack ⟨Ω',A',d',isΩ,rfl,rfl,fun x => (base x).1,old,small ▸ small' ▸ truth⟩

/-- 原偏序的一个地面秩界同时确定原树族、名字预算及其在同一扩张中的解释。 -/
theorem co_hc_small_forcing_l {ω Ω Λ m B₀ K₀ A ξ V₀ B R b : M.Domain}
    (hw : M.IsOmega ω) (hΩ : M.IsHartogsNumber I Ω ω) (hΛ : M.IsOrdinal Λ) (ξΛ : M.mem ξ Λ)
    (cof : ∀ a, M.mem a Λ → ∃ b, M.mem b Λ ∧ M.mem a b ∧ Woodin_d I b)
    (Λm : M.mem Λ m) (meas : Measurable_d I m) (acc : Acc M.mem m)
    (ba : Baire_d I ω B₀) (tc : Tc_d B₀ K₀) (la : La_d K₀ A) (aB : M.MemberSubset A B₀)
    (rank : V_d I ξ V₀) (bV : M.mem B V₀) (rV : M.mem R V₀)
    (O : Cond_order_d M B R B) {G : M.Domain → Prop} (gen : Generic_d M B R B G)
    (e : M.Domain → (extension_l M Z B R B G).Domain) (gb : G b) (ei : Function.Injective e)
    (ef : ∀ a x, (extension_l M Z B R B G).mem x (e a) ↔ ∃ c, M.mem c a ∧ e c = x)
    (ec : ∀ a t, Check_d M b a t → Qval_d M B R B G t (e a)) :
    let E := extension_l M Z B R B G
    let ZE := preserves_zf_l O Z gen
    let CE := preserves_zfc_l O CM gen
    let J := kp_pair_l (ZF.modelsKP ZE)
    ∃ (d : Co_family_budget_d CM ω Ω Λ A) (Ω' A' : E.Domain)
      (d' : Co_family_budget_d CE (e ω) Ω' (e Λ) A'),
      E.IsHartogsNumber J Ω' (e ω) ∧ d'.η = e d.η ∧ d'.χ = e d.χ ∧
      (∀ x, E.mem x A' ↔ Tp_projection_d J (e ω) (e ω) (e d.Q) (e d.F) (e d.Tpos) x) ∧
      (∀ x, E.mem (e x) A' ↔ M.mem x A) ∧
      ∀ n (φ : Kh_form_m n) (v : Fin n → M.Domain), (∀ i, Hmem_d I Ω (v i)) →
        (Kh_truth_d A (Hmem_d I Ω) φ v ↔ Kh_truth_d A' (Hmem_d J Ω') φ (e ∘ v)) := by
  obtain_dep ⟨d,V,W,τ,Y,W',μ,ad,rV',bV',rV₁,oβ,pow,size,τβ,prod,pow',size',μβ⟩ :=
    co_family_forcing_budget_l CM hw hΩ hΛ ξΛ cof Λm meas acc ba tc la aB rank bV rV
  exact ⟨d,co_family_budget_image_l CM d hw hΩ ad rV' bV' rV₁ oβ pow size τβ prod pow' size' μβ
    O gen e gb ei ef ec⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_1_FamilyOuterHull
