import YesMetaZFC.SetTheory.Pmax.Condition.AlmostDisjointNorm
import YesMetaZFC.SetTheory.InnerModel.Recursion.Composition

/-! # 原规范族沿实际迭代箭头的运输与末行比较 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Relative LargeCardinal Model.Forcing.Internal
universe u v w
variable {M : Structure.{u}} {L : Structure.{v}} {N : Structure.{w}}

/-- 原条件的整图证书由实际迭代箭头运输。五个参数都使用该箭头的实际条目。 -/
theorem co_ad_norm_smap_l (Z : M.Models ZF) {ω c d X Y R S j : M.Domain} (hw : M.IsOmega ω)
    (src : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R) (dst : Smdl_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y j)
    (k : (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.2.1).Models KP)
    (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.2.1) 5)
    (η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := S) dst.2.1) 5)
    (rows : ∀ i, Rd_entry_d (ρ.bound i).val (η.bound i).val j) :
    Co_ad_norm_d (ρ.bound 0) (ρ.bound 1) (ρ.bound 2) (ρ.bound 3) (ρ.bound 4) ↔
      Co_ad_norm_d (η.bound 0) (η.bound 1) (η.bound 2) (η.bound 3) (η.bound 4) := by
  let φ := co_ad_norm_m (.bound (0 : Fin 5)) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
  have hc : φ.FreeClosed := co_ad_norm_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl
  have l := map.native_models_l Z hw src dst k
  exact (co_ad_norm_sat_l k ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).symm.trans
    ((smap_source_l (kp_pair_l (ZF.modelsKP Z)) Z hw src dst map φ hc ρ η rows).trans
      (co_ad_norm_sat_l l η (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)))

/-- 在同一共同背景中比较两份原图。种子、初始分块和每一项的递归值都由同一判据确定。 -/
theorem co_ad_norm_unique_l (Z : M.Models ZF) (wf : WellFounded M.mem) {ω κ a x G J : M.Domain}
    (ord : M.IsOrdinal κ) (aκ : M.MemberSubset a κ) (xκ : M.MemberSubset x κ)
    (g : Co_ad_norm_d ω κ a x G) (j : Co_ad_norm_d ω κ a x J) : G = J := by
  let k := ZF.modelsKP Z
  let K : M.Models KPi := KPi.models_iff_l.mpr ⟨k,fun _ _ h z => wf.induction z h⟩
  obtain_dep ⟨S,O,s,B,F,seed,order,tag,base,fn,read⟩ := g
  obtain_dep ⟨T,V,t,C,H,seed',order',tag',base',fn',read'⟩ := j
  have ST := co_parameter_seed_unique_l k.1 seed seed'
  subst T
  have OV := co_seed_order_unique_l k.1 order order'
  subst V
  have st := (kp_pair_l k).unique tag tag'
  subst t
  have idf (u v : M.Domain) : M.mem v (id u) ↔ ∃ z, M.mem z u ∧ id z = v :=
    ⟨fun h => ⟨v,h,rfl⟩,fun ⟨_,h,e⟩ => e ▸ h⟩
  have hb := base
  have hc := base'
  obtain_dep ⟨_,_,D,_,_,b,_,_⟩ := base
  obtain_dep ⟨_,_,E,_,_,c,_,_⟩ := base'
  have BC : B = C := b.ext_l k.1 c fun i hi => by
    obtain_dep ⟨r,_,ir⟩ := b.2.1 i hi
    obtain_dep ⟨q,_,iq⟩ := c.2.1 i hi
    have eq := k.1.eq_of_same_members r q fun n =>
      ((co_ad_base_cell_l Z k id Function.injective_id idf hb ir).2 n).trans
        ((co_ad_base_cell_l Z k id Function.injective_id idf hc iq).2 n).symm
    exact ⟨r,ir,eq.symm ▸ iq⟩
  subst C
  obtain_dep ⟨O',o,wo⟩ := co_seed_order_l k ord seed
  have eq := co_seed_order_unique_l k.1 o order
  have single := co_ad_step_unique_l K wf tag (co_parameter_seed_transitive_l ord aκ xκ seed)
    (eq ▸ wo) order.1 (fn0_function_l k b).1 (ω := ω) (κ := κ)
  apply fn.ext_l k.1 fn'
  intro i hi
  obtain_dep ⟨r,hr,ir⟩ := fn.2.1 i hi
  obtain_dep ⟨q,hq,iq⟩ := fn'.2.1 i hi
  have rq := rc_value_unique_l K co_ad_step_s _ single (read i hi r hr ir) (read' i hi q hq iq)
  exact ⟨r,ir,rq.symm ▸ iq⟩

/-- 两条实际历史的末行只需共同的序数、参数和实数像，原规范族的像便相同。 -/
theorem co_ad_norm_agree_l (Z : M.Models ZF) (wf : WellFounded M.mem) (k : L.Models KP) (l : N.Models KP)
    (e : L.Domain → M.Domain) (f : N.Domain → M.Domain)
    (ei : Function.Injective e) (fi : Function.Injective f)
    (ef : ∀ x y, M.mem y (e x) ↔ ∃ z, L.mem z x ∧ e z = y)
    (ff : ∀ x y, M.mem y (f x) ↔ ∃ z, N.mem z x ∧ f z = y)
    {ω κ a x G : L.Domain} {v η b y J : N.Domain} (same : e ω = f v ∧ e κ = f η ∧ e a = f b ∧ e x = f y)
    (ord : L.IsOrdinal κ) (aκ : L.MemberSubset a κ) (xκ : L.MemberSubset x κ)
    (g : Co_ad_norm_d ω κ a x G) (j : Co_ad_norm_d v η b y J) : e G = f J := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨ew,ek,ea,ex⟩ := same
  have h := co_ad_norm_image_l l kp f fi ff j
  rw [←ew,←ek,←ea,←ex] at h
  have up {p q : L.Domain} (s : L.MemberSubset p q) : M.MemberSubset (e p) (e q) := by
    intro z zp
    obtain ⟨r,rp,rfl⟩ := (ef p z).mp zp
    exact (image_member_l e ei ef).mpr (s r rp)
  exact co_ad_norm_unique_l Z wf (image_ordinal_l e ei ef k.1 (fun _ => KP.mem_minimal_exists_d kp) ord)
    (up aκ) (up xκ) (co_ad_norm_image_l k kp e ei ef g) h

end YesMetaZFC.SetTheory.Pmax
