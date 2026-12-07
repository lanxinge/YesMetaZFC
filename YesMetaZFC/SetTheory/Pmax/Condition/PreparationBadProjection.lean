import YesMetaZFC.SetTheory.Pmax.Prep.WoodinSemiproperBudgetStep
import YesMetaZFC.SetTheory.Pmax.Prep.WoodinSemiproperClub

/-! # 联合半适当反射中的实际坏壳投影 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Prep Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

section
variable (I₀ : kpair_convention_l.Interpretation M)

/-- 投影只读取初段中实际构造的坏壳集合，逐点记录编号初段的原像。 -/
set_predicate Co_bad_projection_d / co_bad_projection_m (κ H D f T) in M using I₀, (Extensional M) :=
  ⟪Formula.satisfies_isBijectionFromTo_iff(f,κ,H) ∧ Oc_stationary_d(κ,T) ∧
    ∀ α, α ∈ T ↔ α ∈ κ ∧ ∃ Y ∈ D, ∀ x, x ∈ Y ↔ ∃ ξ ∈ α, Formula.satisfies_orderedPairMem_iff(ξ,x,f)⟫

/-- 原初段的坏壳集逐成员记录，供后段力迫引用这一确定的对象。 -/
set_predicate Co_bad_catalog_d / co_bad_catalog_m (ω κ H A D) in M using I₀, (Extensional M) :=
  ⟪∀ Y, Y ∈ D ↔ Sp_bad_hull_d(ω,κ,H,A,Y)⟫

end

/-- 后续扩张保持平稳性时，投影仍逐点读取原先的坏壳集合。 -/
theorem co_bad_projection_image_l {N : Structure.{u}}
    (Z : M.Models ZF) (ZN : N.Models ZF)
    (j : M.Domain → N.Domain) (inj : Function.Injective j)
    (full : ∀ a y, N.mem y (j a) ↔ ∃ x, M.mem x a ∧ j x = y)
    {κ H D f T : M.Domain} (proj : Co_bad_projection_d (kp_pair_l (ZF.modelsKP Z)) κ H D f T)
    (stat : Oc_stationary_d (j κ) (j T)) :
    Co_bad_projection_d (kp_pair_l (ZF.modelsKP ZN)) (j κ) (j H) (j D) (j f) (j T) := by
  let I := kp_pair_l (ZF.modelsKP Z)
  let J := kp_pair_l (ZF.modelsKP ZN)
  obtain_dep ⟨bij,_,read⟩ := proj
  have edges (ξ x : N.Domain) :
      N.PairMember J ξ x (j f) ↔ ∃ a b, M.PairMember I a b f ∧ j a = ξ ∧ j b = x :=
    image_entries_l j full bij.1.1.1.1 ξ x
  have finj : N.IsSetInjectionFromTo J (j f) (j κ) (j H) := image_injection_l j inj full bij.1
  have onto : N.IsSetSurjectiveOnto J (j f) (j κ) (j H) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := (full H x).mp hx
    obtain_dep ⟨ξ,hξ,h⟩ := bij.2 y hy
    exact ⟨j ξ,(image_member_l j inj full).mpr hξ,(edges _ _).mpr ⟨ξ,y,h,rfl,rfl⟩⟩
  have slice (α Y : M.Domain) :
      (∀ x, N.mem x (j Y) ↔ ∃ ξ, N.mem ξ (j α) ∧ N.PairMember J ξ x (j f)) ↔
      (∀ x, M.mem x Y ↔ ∃ ξ, M.mem ξ α ∧ M.PairMember I ξ x f) := by
    constructor
    · intro s x
      constructor
      · intro hx
        obtain_dep ⟨ξ,hξ,edge⟩ := (s (j x)).mp ((image_member_l j inj full).mpr hx)
        obtain_dep ⟨a,b,hab,rfl,hb⟩ := (edges ξ (j x)).mp edge
        exact ⟨a,(image_member_l j inj full).mp hξ,inj hb ▸ hab⟩
      · rintro ⟨ξ,hξ,edge⟩
        exact (image_member_l j inj full).mp ((s (j x)).mpr
          ⟨j ξ,(image_member_l j inj full).mpr hξ,(edges _ _).mpr ⟨ξ,x,edge,rfl,rfl⟩⟩)
    · intro s x
      constructor
      · intro hx
        obtain ⟨y,hy,rfl⟩ := (full Y x).mp hx
        obtain_dep ⟨ξ,hξ,edge⟩ := (s y).mp hy
        exact ⟨j ξ,(image_member_l j inj full).mpr hξ,(edges _ _).mpr ⟨ξ,y,edge,rfl,rfl⟩⟩
      · rintro ⟨ξ,hξ,edge⟩
        obtain_dep ⟨a,b,hab,rfl,rfl⟩ := (edges ξ x).mp edge
        exact (image_member_l j inj full).mpr ((s b).mpr
          ⟨a,(image_member_l j inj full).mp hξ,hab⟩)
  refine ⟨⟨finj,onto⟩,stat,fun α => ⟨?_,?_⟩⟩
  · intro hα
    obtain ⟨a,ha,rfl⟩ := (full T α).mp hα
    obtain_dep ⟨ak,Y,YD,hs⟩ := (read a).mp ha
    exact ⟨(image_member_l j inj full).mpr ak,j Y,(image_member_l j inj full).mpr YD,(slice a Y).mpr hs⟩
  · rintro ⟨hα,Y,YD,hs⟩
    obtain ⟨a,ak,rfl⟩ := (full κ α).mp hα
    obtain ⟨X,XD,rfl⟩ := (full D Y).mp YD
    exact (image_member_l j inj full).mpr ((read a).mpr ⟨ak,X,XD,(slice a X).mp hs⟩)

/-- 在原坏壳载体的幂集中实际分离，定义对任意四个参数总是有值。 -/
theorem co_bad_catalog_exists_l (Z : M.Models ZF) (ω κ H A : M.Domain) :
    ∃ D, Co_bad_catalog_d (kp_pair_l (ZF.modelsKP Z)) ω κ H A D := by
  let I := kp_pair_l (ZF.modelsKP Z)
  obtain_dep ⟨P,hP⟩ := ZF.exists_powerSet Z H
  let ρ : Env M 4 := (((⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push κ).push H).push A
  let φ : UnarySchema 4 := {
    code := closedₛ sp_bad_hull_m (𝒞 := kpair_convention_l) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  obtain_dep ⟨D,hD⟩ := ZF.separation_exists_d Z φ ρ P
  exact ⟨D,fun Y => (hD Y).trans ((and_congr (hP Y) (readₛ sp_bad_hull_sat_l I Z.1 (ρ.push Y) ..)).trans
    ⟨And.right,fun h => ⟨h.1,h⟩⟩)⟩

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 在初段模型分离出整份坏壳集合。该集合在指定的真实 Hχ 上平稳。 -/
theorem co_bad_hull_set_l {ω κ ℓ W χ H A : M.Domain} (hw : M.IsOmega ω)
    (ord : M.IsOrdinal κ) (wκ : M.mem ω κ) (add : M.IsOrdinalAddition I ℓ κ ω) (core : V_d I ℓ W)
    (sub : ∀ B, M.mem B A → M.MemberSubset B κ) (bad : ¬ Sp_semiproper_d I ω κ A)
    (reg : M.IsRegularCardinal I χ) (wχ : M.mem ω χ) (hH : H_d I χ H) (WH : M.mem W H) :
    ∃ D, Co_bad_catalog_d I ω κ H A D ∧
      ∀ C, Cc_club_d I ω H C → ∃ Y, M.mem Y C ∧ M.mem Y D := by
  obtain_dep ⟨D,spec⟩ := co_bad_catalog_exists_l Z ω κ H A
  refine ⟨D,spec,fun C hC => ?_⟩
  obtain_dep ⟨Y,YC,bY⟩ := sp_bad_hchi_forall_stationary_l CM hw ord wκ add core sub bad reg wχ hH WH hC
  exact ⟨Y,YC,(spec Y).mpr bY⟩

/-- 一根覆盖 H 的后段坐标足以产生 NS2 的实际编号与平稳投影。
    计算使用原坏壳的检查值，故每个命中的壳可沿原地面嵌入回收。 -/
theorem co_lcoll_bad_projection_l {ω κ J B R b H D μ : M.Domain} (hw : M.IsOmega ω)
    (hκ : M.IsHartogsNumber I κ ω) (κH : M.MemberSubset κ H) (hμ : M.mem μ J)
    (size : M.CardinalLessOrEqual I H μ) (col : Lcoll_on_d I ω κ J B R)
    (O : Cond_order_d M B R B) {G : M.Domain → Prop} (g : Generic_d M B R B G) (bg : G b)
    (e : M.Domain → (extension_l M Z B R B G).Domain) (ei : Function.Injective e)
    (ef : ∀ a y, (extension_l M Z B R B G).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (ev : ∀ a s, Check_d M b a s → Qval_d M B R B G s (e a))
    (members : ∀ Y, M.mem Y D → M.MemberSubset Y H ∧ M.CardinalLessOrEqual I Y ω)
    (stat : ∀ C, Cc_club_d I ω H C → ∃ Y, M.mem Y C ∧ M.mem Y D) :
    let E := extension_l M Z B R B G
    let IE := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l (preserves_zfc_l O CM g)))
    ∃ f T : E.Domain, Co_bad_projection_d IE (e κ) (e H) (e D) f T := by
  let E := extension_l M Z B R B G
  have close := (lcoll_on_closed_l CM hw col).1
  obtain_dep ⟨CE,wE,kE,_,_⟩ := lcoll_on_preserves_omega1_stationary_l CM O hw hκ close g bg e ei ef ev
  let ZE := ZFC.models_zf_l CE
  let IE := kp_pair_l (ZF.modelsKP ZE)
  obtain_dep ⟨i,ii⟩ := size
  have im_inj {f A Z₀} (h : M.IsSetInjectionFromTo I f A Z₀) :
      E.IsSetInjectionFromTo IE (e f) (e A) (e Z₀) := image_injection_l e ei ef h
  obtain_dep ⟨j,jj⟩ := lcoll_on_collapse_l CM O hw hκ col g bg e ei ef ev hμ
  have upper : E.CardinalLessOrEqual IE (e H) (e κ) := ZF.exists_compositionInjection ZE IE (im_inj ii) jj
  obtain_dep ⟨k,kk⟩ := ZF.exists_inclusionInjection Z I κH
  obtain_dep ⟨f,ff⟩ := ZF.equinumerous_of_cardinalLessOrEqual ZE IE ⟨e k,im_inj kk⟩ upper
  have memE X (hX : E.mem X (e D)) : E.MemberSubset X (e H) ∧ E.CardinalLessOrEqual IE X (e ω) := by
    obtain ⟨Y,YD,rfl⟩ := (ef D X).mp hX
    obtain_dep ⟨sub,i,ii⟩ := members Y YD
    refine ⟨fun x hx => ?_,e i,im_inj ii⟩
    obtain ⟨a,ha,rfl⟩ := (ef Y x).mp hx
    exact (image_member_l e ei ef).mpr (sub a ha)
  obtain_dep ⟨T,sT,read⟩ := bij_cc_to_oc_stationary_l CE wE kE ff memE
    (fun C hC => closed_preserves_cc_stationary_l O CM g hw close bg e ei ef ev members stat hC)
  exact ⟨f,T,ff,sT,read⟩

end YesMetaZFC.SetTheory.Pmax
