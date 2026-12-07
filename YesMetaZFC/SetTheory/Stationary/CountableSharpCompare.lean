import YesMetaZFC.SetTheory.Stationary.CountableSharpSH12
import YesMetaZFC.SetTheory.Stationary.CountableSharpWoodin
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalUltrapowerInaccessible
import YesMetaZFC.Model.Forcing.Ground.Inaccessible
import YesMetaZFC.Model.Forcing.Ground.RankAcc
import YesMetaZFC.SetTheory.Stationary.CountableSharpAbsoluteness

section _merged_0_CountableSharpExtensionBudget
/-! # SH12 在实际小扩张中的秩、基数及名字预算 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (zC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l zC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zC))

/-- 从同一上方可测基数取得比较高度，覆盖任意给定的低秩地面参数和序数界。 -/
theorem sh12_comparison_height_l {ω m W P R ξ : M.Domain}
    (hw : M.IsOmega ω) (meas : Measurable_d I m) (rank : V_d I m W)
    (pW : M.mem P W) (rW : M.mem R W) (ξm : M.mem ξ m) :
    ∃ α V, M.mem ξ α ∧ M.mem α m ∧ M.mem ω α ∧ M.IsRegularCardinal I α ∧
      M.IsStrongLimitCardinal I α ∧ V_d I α V ∧ M.mem P V ∧ M.mem R V := by
  obtain_dep ⟨θ,V,θm,rV,h⟩ := ZF.v_list_bound_l I Z rank (meas.regular_l I Z).isLimitOrdinal [P,R]
    (fun a ha => by
      rcases (by simpa using ha : a = P ∨ a = R) with rfl | rfl
      · exact pW
      · exact rW)
  obtain_dep ⟨D,points,up⟩ := measurable_inaccessible_reflect_l zC hw meas
  have done {β} (βm : M.mem β m) (along : ∀ a, M.IsOrdinal a → M.mem β a → M.mem ξ a ∧ M.mem θ a) :
      ∃ α V, M.mem ξ α ∧ M.mem α m ∧ M.mem ω α ∧ M.IsRegularCardinal I α ∧
        M.IsStrongLimitCardinal I α ∧ V_d I α V ∧ M.mem P V ∧ M.mem R V := by
    obtain_dep ⟨α,αD,βa⟩ := up β βm
    obtain_dep ⟨αm,above,reg,strong⟩ := (points α).mp αD
    obtain ⟨ξa,θa⟩ := along α reg.isCardinal.1 βa
    obtain_dep ⟨V',rV'⟩ := ZF.v_exists_l I Z reg.isCardinal.1
    have sub := ZF.v_mono_l I Z rV rV' (reg.isCardinal.1.transitive.memberSubset θa)
    exact_pack ⟨α,V',ξa,αm,above,reg,strong,rV',sub P (h P (by simp)),sub R (h R (by simp))⟩
  rcases meas.1.1.wellOrder.linear.compare θ θm ξ ξm with eq | lt | gt
  · exact done ξm (fun _ _ h => ⟨h,Z.1.eq_of_same_members _ _ eq ▸ h⟩)
  · exact done ξm (fun _ a h => ⟨h,a.transitive ξ h θ lt⟩)
  · exact done θm (fun _ a h => ⟨a.transitive θ h ξ gt,h⟩)

/-- 同一不可达秩层界住实数、原乘积和对称实数名的支撑。地面与实际扩张共用此构造。 -/
theorem sh12_rank_budget_l {ω η L ρ m W α U P R σ A : M.Domain}
    (hw : M.IsOmega ω) (fn : M.IsSetFunctionFromTo I η ω L)
    (woodin : ∀ i d, Rd_entry_d i d η → Woodin_d I d)
    (inc : ∀ i j a b, M.SuccessorOf j i → Rd_entry_d i a η → Rd_entry_d j b η → M.mem a b)
    (lim : M.IsLimitOrdinal ρ) (bound : ∀ i a, Rd_entry_d i a η → M.mem a ρ)
    (below : M.mem ρ m) (meas : Measurable_d I m) (rW : V_d I m W)
    (αm : M.mem α m) (wα : M.mem ω α) (reg : M.IsRegularCardinal I α)
    (strong : M.IsStrongLimitCardinal I α) (rU : V_d I α U)
    (pU : M.mem P U) (r₀ : M.mem R U) (prod : Fp_product_d Z ω η P R)
    (name : Rp_name_d Z ω η P σ) (ba : Baire_d I ω A) :
    ∃ ν S, Sh12_budget_d Z ω η L ρ m W P R σ A α ν S := by
  obtain_dep ⟨c,C,src,th⟩ := zc_inaccessible_l zC hw wα reg strong rU
  have wU := ZF.v_ordinal_mem_l I Z rU wα
  have aU := ZF.v_function_space_mem_l I Z rU reg.isLimitOrdinal wU (fun _ h => h) ba.2
  have σU := name.rank_mem_l Z src rU reg.isLimitOrdinal (ZFC.models_zf_l (th.native_l I Z hw)) wU pU prod
  obtain_dep ⟨S,sU,sσ,supp⟩ := np_small_support_l Z rU reg.isLimitOrdinal σU name.name
  have size {x : M.Domain} (hx : M.mem x U) := ZFC.inaccessible_member_small_l zC hw wα reg strong rU hx
  obtain_dep ⟨a,aa,ai⟩ := size aU
  obtain_dep ⟨p,pp,pi⟩ := size pU
  obtain_dep ⟨s,ss,si⟩ := size sU
  obtain_dep ⟨ν,hν,_,an,pn⟩ := ZF.common_cardinal_l I Z reg.isCardinal.1 wα aa pp
  obtain_dep ⟨ν',hν',_,nn,sn⟩ := ZF.common_cardinal_l I Z reg.isCardinal.1 wα hν ss
  have comp {X a b : M.Domain} (h : M.CardinalLessOrEqual I X a) (k : M.CardinalLessOrEqual I a b) :
      M.CardinalLessOrEqual I X b := by
    obtain_dep ⟨f,hf⟩ := h
    obtain_dep ⟨g,hg⟩ := k
    exact ZF.exists_compositionInjection Z I hf hg
  have sub := ZF.v_mono_l I Z rU rW (meas.1.1.transitive.memberSubset αm)
  exact ⟨ν',S,⟨hw,fn,woodin,inc,lim,bound,below,rW,meas,prod,name,sub _ pU,sub _ r₀,ba,wα,αm,reg,hν',
    comp (comp pi pn) nn,comp (comp ai an) nn,supp,sub _ sU,sσ,comp si sn⟩⟩

/-- 从地面 Woodin 序列和原偏序的实际秩界构造完整的扩张预算。 -/
theorem sh12_extension_budget_l {ω η L ρ m α V P R Q T z b μ θ U₀ : M.Domain}
    (hw : M.IsOmega ω) (fn : M.IsSetFunctionFromTo I η ω L)
    (woodin : ∀ i d, Rd_entry_d i d η → Woodin_d I d)
    (inc : ∀ i j a b, M.SuccessorOf j i → Rd_entry_d i a η → Rd_entry_d j b η → M.mem a b)
    (lim : M.IsLimitOrdinal ρ) (bound : ∀ i a, Rd_entry_d i a η → M.mem a ρ)
    (below : M.mem ρ m) (meas : Measurable_d I m) (acc : Acc M.mem m)
    (αm : M.mem α m) (wα : M.mem ω α) (reg : M.IsRegularCardinal I α)
    (strong : M.IsStrongLimitCardinal I α) (rank : V_d I α V)
    (pV : M.mem P V) (rV : M.mem R V) (product : Fp_product_d Z ω η P R)
    (μa : M.mem μ α) (small : M.CardinalLessOrEqual I Q μ) (O : Cond_order_d M Q T z)
    (rank₀ : V_d I θ U₀) (q₀ : M.mem Q U₀) (t₀ : M.mem T U₀) (z₀ : M.mem z U₀)
    (low : ∀ i d, Rd_entry_d i d η → M.MemberSubset θ d)
    {G : M.Domain → Prop} (g : Generic_d M Q T z G) (gb : G b)
    (e : M.Domain → (extension_l M Z Q T z G).Domain) (ei : Function.Injective e)
    (ef : ∀ a x, (extension_l M Z Q T z G).mem x (e a) ↔ ∃ b, M.mem b a ∧ e b = x)
    (ec : ∀ a s, Check_d M b a s → Qval_d M Q T z G s (e a)) :
    let E := extension_l M Z Q T z G
    let CE := preserves_zfc_l O zC g
    let ZE := ZFC.models_zf_l CE
    ∀ {σ : E.Domain}, Rp_name_d ZE (e ω) (e η) (e P) σ →
      ∃ W A ν S, Acc E.mem W ∧ Sh12_budget_d ZE (e ω) (e η) (e L) (e ρ) (e m) W
        (e P) (e R) σ A (e α) ν S := by
  let E := extension_l M Z Q T z G
  let CE := preserves_zfc_l O zC g
  let ZE := ZFC.models_zf_l CE
  let J := kp_pair_l (ZF.modelsKP ZE)
  let kp := ZF.modelsKP ZE
  dsimp only
  intro σ rname
  have eg a := (gval_check_map_l O Z g gb e ec a (e a)).mpr rfl
  have ωE := image_omega_l (hEN := ZE.1) e ei ef Z (internal_foundation_l O Z g) hw
    (fun x => KP.difference_exists_d kp x (e ω))
  have em {a b : M.Domain} : E.mem (e a) (e b) ↔ M.mem a b := image_member_l e ei ef
  obtain_dep ⟨regE,strongE⟩ := small_inaccessible_l zC hw wα small μa reg strong O g gb e ei ef ec
  have αE := em.mpr αm
  have wE := em.mpr wα
  have μm := meas.1.1.transitive α αm μ μa
  have mE := (cr_small_measure_l zC hw O μm small meas g e ei ef eg).1
  obtain_dep ⟨U,rU⟩ := ZF.v_exists_l J ZE regE.isCardinal.1
  obtain_dep ⟨W,rW⟩ := ZF.v_exists_l J ZE mE.1.1
  have old := image_rank_member_l Z ZE e ei ef (acc.inv αm) rank rU
  have fnE : E.IsSetFunctionFromTo J (e η) (e ω) (e L) := image_function_l e ei ef fn
  have product' := product.ground_image_l Z ZE e ei ef hw ωE fn
  obtain_dep ⟨A,reals⟩ := baire_exists_l J ZE ωE
  have rho : E.IsLimitOrdinal (e ρ) := by
    let ξ : Env M 1 := ⟨fun _ => ρ,fun _ => ρ⟩
    exact (KP.limit0_sat_l kp (image_env_l e ξ) .newest).mp
      ((delta0_image_l e ei ef (KP.limit0_delta_l .newest) ξ).mp
        ((KP.limit0_sat_l (ZF.modelsKP Z) ξ .newest).mpr lim))
  have incE (i j a b : E.Domain) (s : E.SuccessorOf j i)
      (ia : Rd_entry_d i a (e η)) (jb : Rd_entry_d j b (e η)) : E.mem a b := by
    obtain_dep ⟨i,a,ia',rfl,rfl⟩ := (image_entries_l e ef fn.1.1 i a).mp ia
    obtain_dep ⟨j,b,jb',rfl,rfl⟩ := (image_entries_l e ef fn.1.1 j b).mp jb
    let ξ : Env M 2 := ⟨Fin.cases j (fun _ => i),fun _ => j⟩
    have su := (KP.succ0_sat_l Z.1 ξ (.bound 0) (.bound 1)).mp
      ((delta0_image_l e ei ef (KP.succ0_delta_l ..) ξ).mpr
        ((KP.succ0_sat_l ZE.1 (image_env_l e ξ) (.bound 0) (.bound 1)).mpr s))
    exact em.mpr (inc i j a b su ia' jb')
  have boundE (i a : E.Domain) (ia : Rd_entry_d i a (e η)) : E.mem a (e ρ) := by
    obtain_dep ⟨i,a,ia',_,rfl⟩ := (image_entries_l e ef fn.1.1 i a).mp ia
    exact em.mpr (bound i a ia')
  have woodinE (i a : E.Domain) (ia : Rd_entry_d i a (e η)) : Woodin_d J a := by
    obtain_dep ⟨i,a,ia',_,rfl⟩ := (image_entries_l e ef fn.1.1 i a).mp ia
    have w := woodin i a ia'
    obtain_dep ⟨_,V',_,_,_,_,rv,_⟩ := w
    have sub := ZF.v_mono_l I Z rank₀ rv (low i a ia')
    have am := meas.1.1.transitive ρ below a (bound i a ia')
    exact cr_small_woodin_l zC hw (woodin i a ia') rv (acc.inv am) (sub _ q₀) (sub _ t₀) (sub _ z₀) O g gb e ei ef ec
  obtain_dep ⟨ν,S,budget⟩ := sh12_rank_budget_l CE ωE fnE woodinE incE rho boundE (em.mpr below)
    mE rW αE wE regE strongE rU (old P pV) (old R rV) product' rname reals
  exact_pack ⟨W,A,ν,S,image_rank_acc_l ZE e ef acc rW,budget⟩

end YesMetaZFC.SetTheory.Stationary
end _merged_0_CountableSharpExtensionBudget

section _merged_1_CountableSharpCompare
/-! # SH11 对两侧完整实数 sharp 的逐码比较 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

/-- 两套实际 SH12 预算分别给出完整实数 sharp 及其全内部长度项秩。
    SH11 在每个旧码上比较两侧的任务资格和实际短层的 sharp 公式真值。 -/
theorem Sh12_budget_d.compare_l (CM : M.Models ZFC) (CN : N.Models ZFC)
    (e : M.Domain → N.Domain) (ei : Function.Injective e)
    (ef : ∀ a x, N.mem x (e a) ↔ ∃ b, M.mem b a ∧ e b = x)
    {ω η L ρ m W P R σ A α μ S : M.Domain}
    {η' L' ρ' m' W' σ' A' μ' S' : N.Domain}
    (b : Sh12_budget_d (ZFC.models_zf_l CM) ω η L ρ m W P R σ A α μ S)
    (b' : Sh12_budget_d (ZFC.models_zf_l CN) (e ω) η' L' ρ' m' W'
      (e P) (e R) σ' A' (e α) μ' S')
    (acc : Acc M.mem W) (acc' : Acc N.mem W')
    (top : ∀ r, Cr_top_d ω α P R σ r ↔ Cr_top_d (e ω) (e α) (e P) (e R) σ' (e r)) :
    ∃ J J' D D', Cr_task_domain_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω A J ∧
      Cr_task_domain_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CN))) (e ω) A' J' ∧
      Cr_sharp_club_d (ZFC.models_zf_l CM) ω A α D ∧
      Cr_sharp_club_d (ZFC.models_zf_l CN) (e ω) A' (e α) D' ∧
      Cr_long_d CM ω A (fun r => M.mem r D) ∧
      Cr_long_d CN (e ω) A' (fun r => N.mem r D') ∧
      Cr_sharp_decision_d ω α P R σ J D ∧
      Cr_sharp_decision_d (e ω) (e α) (e P) (e R) σ' J' D' ∧
      (∀ r, M.mem r D ↔ Cr_top_d ω α P R σ r) ∧
      (∀ r, N.mem r D' ↔ Cr_top_d (e ω) (e α) (e P) (e R) σ' r) ∧
      (∀ r, (M.mem r J ↔ N.mem (e r) J') ∧
        (Cr_sharp_d (ZFC.models_zf_l CM) ω A α r ↔
          Cr_sharp_d (ZFC.models_zf_l CN) (e ω) A' (e α) (e r))) ∧
      Sp_inter_d (e J) D' (e D) := by
  let Z := ZFC.models_zf_l CM
  let Z' := ZFC.models_zf_l CN
  obtain_dep ⟨J,C,t,c,d,long,law⟩ := b.sharp_l CM acc
  obtain_dep ⟨J',C',t',c',d',long',law'⟩ := b'.sharp_l CN acc'
  have task := t.image_mem_iff_l Z Z' e ei ef b.reals b'.reals t'
  obtain_dep ⟨point,trace⟩ := d.compare_l Z Z' e ef d' task top
  exact_pack ⟨J,J',C,C',t,t',c,c',long,long',d,d',law,law',fun r =>
    ⟨(task r).symm,(c.read_l Z b.regular r).trans ((point r).trans (c'.read_l Z' b'.regular (e r)).symm)⟩,trace⟩

end YesMetaZFC.SetTheory.Stationary
end _merged_1_CountableSharpCompare
