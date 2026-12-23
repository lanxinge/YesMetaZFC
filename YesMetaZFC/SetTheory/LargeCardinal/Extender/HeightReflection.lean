import YesMetaZFC.SetTheory.LargeCardinal.Extender.ReflectionImage
import YesMetaZFC.SetTheory.LargeCardinal.Extender.CompleteReflection

/-! # 从真基数高度的传递模型得到有 Woodin 的内模型
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X c e R j d f i x a b A V t p w m U θ : M.Domain}

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

include CM in
/-- 塔在模型中已有序数关系码。只把这个码送到外部，并不要求整个
传递模型是某个 Jensen 层。只需模型覆盖一个比给定反射高度更大的真实基数。 -/
theoremₛ ek_high_l (tr : M.TransitiveSet X)
    (ne : Nonempty {x // M.mem x X}) (m : (rt_model_l X ne).Models ZFC)
    (card : M.IsCardinal I θ) (sub : M.MemberSubset θ X)
    {w d c : (rt_model_l X ne).Domain} (dt : M.mem d.val θ)
    (tower : Ek_tower_d w d c)
    (pass : ∀ A, (∀ t, (rt_model_l X ne).mem t A → Eg_tuple_d w d t) → Ek_check_d w d c A) :
    Im_woodin_d Z := by
  rcases ek_cutoff_l CM card with wd | bound
  · exact wd
  let U := rt_model_l X ne
  let e : U.Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ eq => Subtype.ext eq
  have full := rt_model_full_l tr ne
  have l := ZF.modelsKP (ZFC.models_zf_l m)
  haveₛ⟨ω,hw,_⟩ := KPi.exists_omega_l (ZF.models_kpi_l Z)
  have ew : M.IsOmega (e w) := (KP.kp_omega_image_eq_l l k e ei full tower.omega hw).symm ▸ hw
  have high := tower.image_l l k e ei full ew
  haveₛ⟨f,bij⟩ := tower.enumeration_l m
  haveₛ⟨R,rel,code⟩ := wc_pullback_l (ZFC.models_zf_l m) tower.transitive bij
  have seed : Ek_seed_d d R c f := by
    refine ⟨tower.limit.1,?_,(co_inj0_iff_l l).mpr bij.1,code⟩
    intro p pr
    haveₛ⟨i,j,tag⟩ := rel.1 p pr
    haveₛ⟨id',jd⟩ := rel.2 i j ⟨p,tag,pr⟩
    exact ⟨i,id',j,jd,tag⟩
  have up : Ek_seed_d (e d) (e R) (e c) (e f) := by
    transferₛ from seed via e using [ek_seed_delta_l] reading ek_seed_sat_l
  haveₛ⟨b,bt,V,lv,A,av,words,bad⟩ := (bound _ _ _ dt high).1 _ _ _ up
  have vx := rt_ja_value_mem_l Z tr ne l R.property (sub _ bt) lv
  let a : U.Domain := ⟨A,tr _ vx _ av⟩
  have tests t (ta : U.mem t a) : Eg_tuple_d w d t := by
    have ta' : M.mem (e t) A := ta
    transferₛ from (words (e t) ta') via e using [eg_tuple_delta_l]
  exact (bad ((pass a tests).image_l l Z e ei full ew high.transitive (high.closed_l k))).elim

include CM in
/-- 高度恰为背景基数时，任取闭句给出的那座塔。 -/
theoremₛ Ek_complete_d.height_l (tr : M.TransitiveSet X)
    (ne : Nonempty {x // M.mem x X}) (m : (rt_model_l X ne).Models ZFC)
    (ht : Ra_height_d θ X) (card : M.IsCardinal I θ)
    (all : Ek_complete_d (M := rt_model_l X ne)) : Im_woodin_d Z := by
  haveₛ⟨d,w,c,tower,pass⟩ := all
  have ord : M.IsOrdinal d.val :=
    (KP.kp_ord_image_l (ZF.modelsKP (ZFC.models_zf_l m)) k Subtype.val
      (fun _ _ h => Subtype.ext h) (rt_model_full_l tr ne)).mp tower.limit.1
  exact ek_high_l CM tr ne m card (fun i h => ((ht i).mp h).1)
    ((ht _).mpr ⟨d.property,ord⟩) tower pass

end YesMetaZFC.SetTheory.LargeCardinal
