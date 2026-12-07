import YesMetaZFC.Model.Forcing.Ground.Ordinals
import YesMetaZFC.Model.Forcing.Proper.Hereditary.Cardinal
import YesMetaZFC.SetTheory.Card.PowerBound
import YesMetaZFC.SetTheory.Card.BoundedComparison
import YesMetaZFC.SetTheory.DependentChoice

/-! # 小力迫后的幂集大小及不可达性 -/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.InnerModel
universe u
variable {M : Structure.{u}} (zC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l zC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zC))

/-- 任意扩张子集由检查名的直接子名和原条件组成的幂集库覆盖。
    检查名的递归支撑只用于取值。幂集库大小只计直接子名。 -/
theorem small_check_power_l {B R z b β : M.Domain} (O : Cond_order_d M B R z)
    {G : M.Domain → Prop} (g : Generic_d M B R z G) (gb : G b)
    (e : M.Domain → (extension_l M Z B R z G).Domain) (ei : Function.Injective e)
    (ef : ∀ a y, (extension_l M Z B R z G).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (ec : ∀ a t, Check_d M b a t → Qval_d M B R z G t (e a))
    {Y : (extension_l M Z B R z G).Domain} (power : (extension_l M Z B R z G).IsPowerSetOf Y (e β)) :
    let E := extension_l M Z B R z G
    let J := kp_pair_l (ZF.modelsKP (preserves_zf_l O Z g))
    ∃ C T K, M.CardinalLessOrEqual I C β ∧ M.IsCartesianProduct I T C B ∧
      M.IsPowerSetOf K T ∧ E.CardinalLessOrEqual J Y (e K) := by
  let E := extension_l M Z B R z G
  let CE := preserves_zfc_l O zC g
  let ZE := ZFC.models_zf_l CE
  let J := kp_pair_l (ZF.modelsKP ZE)
  have bp := (g.proper b gb).1
  obtain_dep ⟨t,ct,⟨S,ts,supp⟩,_⟩ := zf_check_l M Z bp β
  let σ : Env M 1 := ⟨fun _ => b,fun _ => b⟩
  let φ : BinarySchema 1 := {code := closedₛ check_m (.bound 2) (.bound 1) .newest}
  have sat x a : φ.denote σ x a ↔ Check_d M b x a := readₛ check_sat_l M Z.1 ..
  have total x (_ : M.mem x β) : ∃ a, φ.denote σ x a := by
    obtain_dep ⟨a,ca,_,_⟩ := zf_check_l M Z bp x
    exact ⟨a,(sat x a).mpr ca⟩
  have uniq x (_ : M.mem x β) a c (ha : φ.denote σ x a) (hc : φ.denote σ x c) : a = c :=
    check_unique_l M Z.1 (check_ind_l M Z) b x a c ((sat x a).mp ha) ((sat x c).mp hc)
  obtain_dep ⟨C,cs⟩ := ZF.exists_functionalImageOn Z φ σ β total uniq
  have read a : M.mem a C ↔ ∃ x, M.mem x β ∧ Check_d M b x a :=
    (cs a).trans (exists_congr fun x => and_congr_right fun _ => sat x a)
  obtain_dep ⟨f,fn,ff⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ σ (source := β) (target := C)
    total uniq (fun x a hx ha => (cs a).mpr ⟨x,hx,ha⟩)
  have size := ZFC.surjection_bound_l I zC fn
    (fun a ha => (cs a).mp ha |>.imp fun x hx => ⟨hx.1,(ff x a).mpr hx⟩)
  have child {a c} (at₀ : Entry_d M a c t) : M.mem a C := by
    obtain_dep ⟨p,ap,pt⟩ := at₀
    obtain_dep ⟨x,y,hx,cy,pair⟩ := (check_mem_l M Z.1 (check_ind_l M Z) ct p).mp pt
    have eq := kpair_injective_l M ap pair
    exact (read a).mpr ⟨x,hx,eq.1.symm ▸ cy⟩
  have cS : M.MemberSubset C S := by
    intro a ha
    obtain_dep ⟨x,hx,ca⟩ := (read a).mp ha
    obtain_dep ⟨p,ap⟩ := (I).total a b
    have pt := (check_mem_l M Z.1 (check_ind_l M Z) ct p).mpr ⟨x,a,hx,ca,ap⟩
    exact (supp_entry_l M supp ts ⟨p,ap,pt⟩).1
  obtain_dep ⟨T,prod⟩ := ZF.exists_cartesianProduct Z I C B
  obtain_dep ⟨K,kp⟩ := ZF.exists_powerSet Z T
  obtain_dep ⟨L,ls⟩ := KP.exists_unionOfTwo (ZF.modelsKP Z) K S
  have ll : Supp_d M B L := by
    intro a ha p hp
    rcases (ls a).mp ha with hk | hs
    · obtain_dep ⟨x,hx,d,hd,code⟩ := (prod p).mp ((kp a).mp hk p hp)
      exact ⟨x,d,code,(ls x).mpr (.inr (cS x hx)),hd⟩
    · obtain_dep ⟨x,d,code,hx,hd⟩ := supp a hs p hp
      exact ⟨x,d,code,(ls x).mpr (.inr hx),hd⟩
  have inL (a : M.Domain) (ha : M.mem a K) : M.mem a L := (ls a).mpr (.inl ha)
  have byName (a : M.Domain) (ha : M.mem a K) : Name_d M B a := ⟨L,inL a ha,ll⟩
  obtain_dep ⟨F,_,values⟩ := support_values_l Z O g bp ll e ec
  have cover {a : M.Domain} (ha : M.mem a K) {x : E.Domain} (ax : Qval_d M B R z G a x) : E.mem x Y := by
    apply (power x).mpr
    intro y hy
    obtain_dep ⟨v,d,⟨p,vd,pa⟩,_,vy⟩ := (qval_mem_l O Z g ax).mp hy
    obtain_dep ⟨x,hx,c,hc,code⟩ := (prod p).mp ((kp a).mp ha p pa)
    have eq := (kpair_injective_l M vd code).1
    subst x
    obtain_dep ⟨x,hx,cv⟩ := (read v).mp hx
    exact (qval_unique_l vy (ec x v cv)).symm ▸ (image_member_l e ei ef).mpr hx
  have surj {x : E.Domain} (hx : E.mem x Y) : ∃ a, M.mem a K ∧ Qval_d M B R z G a x := by
    obtain_dep ⟨a,_,ax⟩ := value_name_l x
    obtain_dep ⟨q,nq,components,sub,qx⟩ := normalize_name_l O Z g supp ts ax (ec β t ct) ((power x).mp hx)
    have qK : M.mem q K := (kp q).mpr (fun p hp => by
      obtain_dep ⟨x,d,_,hd,code⟩ := components p hp
      obtain_dep ⟨c,xct,_⟩ := sub x d ⟨p,code,hp⟩
      exact (prod p).mpr ⟨x,child xct,d,hd,code⟩)
    exact ⟨q,qK,qx⟩
  let ψ : BinarySchema 1 := {code := closedₛ rd_entry0_m (.bound 1) .newest (.bound 2)}
  let ν : Env E 1 := ⟨fun _ => F,fun _ => F⟩
  have edge a x : ψ.denote ν a x ↔ Entry_d E a x F := readₛ rd_entry0_sat_l ZE.1 ..
  have reads {a : M.Domain} (ha : M.mem a K) {x : E.Domain} :
      ψ.denote ν (e a) x ↔ Qval_d M B R z G a x := by
    refine (edge _ _).trans ((values _ _).trans ⟨?_,fun h => ⟨a,inL a ha,rfl,h⟩⟩)
    rintro ⟨c,_,eq,cx⟩
    exact ei eq ▸ cx
  obtain_dep ⟨f,fn,law⟩ := ZF.exists_setFunctionFromTo_of_denote ZE J ψ ν (source := e K) (target := Y)
    (fun a ha => by
      obtain ⟨q,hq,rfl⟩ := (ef K a).mp ha
      obtain_dep ⟨x,qx⟩ := name_value_l (R := R) (z := z) (U := G) (byName q hq)
      exact ⟨x,(reads hq).mpr qx⟩)
    (fun a ha x y xv yv => by
      obtain ⟨q,hq,rfl⟩ := (ef K a).mp ha
      exact qval_unique_l ((reads hq).mp xv) ((reads hq).mp yv))
    (fun a x ha ax => by
      obtain ⟨q,hq,rfl⟩ := (ef K a).mp ha
      exact cover hq ((reads hq).mp ax))
  refine_pack ⟨C,T,K,size,prod,kp,ZFC.surjection_bound_l J CE fn ?_⟩
  intro x hx
  obtain_dep ⟨q,hq,qx⟩ := surj hx
  have ha := (image_member_l e ei ef).mpr hq
  exact ⟨e q,ha,(law _ _).mpr ⟨ha,(reads hq).mpr qx⟩⟩

/-- 小偏序保持不可达性，大小界直接施加于偏序，无须指定顶元或移植到坍塌序。 -/
theorem small_inaccessible_l {ω δ μ B R z b : M.Domain} (hw : M.IsOmega ω) (above : M.mem ω δ)
    (small : M.CardinalLessOrEqual I B μ) (μδ : M.mem μ δ)
    (reg : M.IsRegularCardinal I δ) (strong : M.IsStrongLimitCardinal I δ)
    (O : Cond_order_d M B R z) {G : M.Domain → Prop} (g : Generic_d M B R z G) (gb : G b)
    (e : M.Domain → (extension_l M Z B R z G).Domain) (ei : Function.Injective e)
    (ef : ∀ a y, (extension_l M Z B R z G).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (ec : ∀ a t, Check_d M b a t → Qval_d M B R z G t (e a)) :
    let E := extension_l M Z B R z G
    let J := kp_pair_l (ZF.modelsKP (preserves_zf_l O Z g))
    E.IsRegularCardinal J (e δ) ∧ E.IsStrongLimitCardinal J (e δ) := by
  let E := extension_l M Z B R z G
  let ZE := preserves_zf_l O Z g
  let J := kp_pair_l (ZF.modelsKP ZE)
  have regE := small_regular_l O zC g hw above μδ small gb e ei ef ec reg
  refine ⟨regE,regE.isCardinal,fun a ha Y pow => ?_⟩
  obtain ⟨β,βδ,rfl⟩ := (ef δ a).mp ha
  obtain_dep ⟨ν,νδ,inf,μν,βν⟩ := ZF.common_cardinal_l I Z reg.isCardinal.1 above μδ βδ
  obtain_dep ⟨C,T,K,cs,prod,kp,ys⟩ := small_check_power_l zC O g gb e ei ef ec pow
  obtain_dep ⟨i,ii⟩ := cs
  obtain_dep ⟨j,ji⟩ := βν
  obtain_dep ⟨f,fi⟩ := small
  obtain_dep ⟨h,hi⟩ := μν
  have cn := ZF.exists_compositionInjection Z I ii ji
  have bn := ZF.exists_compositionInjection Z I fi hi
  obtain_dep ⟨ξ,ξδ,k,ki⟩ := ZF.strong_power_bound_l I Z strong νδ (ZF.infinite_product_l I Z hw inf cn bn prod) kp
  obtain_dep ⟨t,ht⟩ := ys
  obtain_dep ⟨v,hv⟩ := ZF.exists_compositionInjection ZE J ht (image_injection_l e ei ef ki)
  have ξe := (image_member_l e ei ef).mpr ξδ
  obtain_dep ⟨w,hw⟩ := ZF.exists_inclusionInjection ZE J (regE.isCardinal.1.transitive.memberSubset ξe)
  refine ⟨ZF.exists_compositionInjection ZE J hv hw,fun eq => ?_⟩
  obtain_dep ⟨a,ha⟩ := eq.symm ZE J
  exact ZF.cardinal_not_le_member_l J ZE regE.isCardinal ξe
    (ZF.exists_compositionInjection ZE J ha.1 hv)

end YesMetaZFC.Model.Forcing.Internal
