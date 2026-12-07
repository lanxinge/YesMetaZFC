import YesMetaZFC.SetTheory.Pmax.Condition.PreparationBadProjection
import YesMetaZFC.Model.SetTheory.Embedding.SubstructureImage
import YesMetaZFC.SetTheory.Pmax.Prep.WoodinSemiproperNiceSet
import YesMetaZFC.Model.Forcing.Proper.Hereditary.Correspondence

section _merged_0_PreparationBadHullAbsolute
/-! # 保留旧集合子集的扩张中，坏壳目录逐成员绝对 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Prep Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}
variable (Z : M.Models ZF) (ZN : N.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "KN" => ZF.modelsKP ZN
local_alias "I" => kp_pair_l K
local_alias "J" => kp_pair_l KN

variable (e : M.Domain → N.Domain) (inj : Function.Injective e)
  (full : ∀ x y, N.mem y (e x) ↔ ∃ a, M.mem a x ∧ e a = y)
  (powers : ∀ a b, N.MemberSubset b (e a) → ∃ x, e x = b)

include inj full powers

/-- 旧乘积的每个新子图都能回拉，故两个旧集合之间的单射界绝对。 -/
private theorem co_image_card_iff_l {A B : M.Domain} :
    M.CardinalLessOrEqual I A B ↔ N.CardinalLessOrEqual J (e A) (e B) := by
  refine ⟨fun ⟨f,ff⟩ => ⟨e f,image_injection_l e inj full ff⟩,?_⟩
  rintro ⟨g,gg⟩
  have mem {x y} : N.mem (e x) (e y) ↔ M.mem x y := image_member_l e inj full
  obtain_dep ⟨P,hP⟩ := ZF.exists_cartesianProduct Z I A B
  have prod : N.IsCartesianProduct J (e P) (e A) (e B) := image_product_l e inj full hP
  have gP : N.MemberSubset g (e P) := by
    intro q hq
    obtain_dep ⟨a,b,h⟩ := gg.1.1.1 q hq
    exact (prod q).mpr ⟨a,gg.1.input_mem_of_pairMember ⟨q,h,hq⟩,
      b,gg.1.output_mem_of_pairMember ⟨q,h,hq⟩,h⟩
  obtain ⟨f,rfl⟩ := powers P g gP
  have edge a b : M.PairMember I a b f ↔ N.PairMember J (e a) (e b) (e f) :=
    image_entry_iff_l e inj full (KP.exists_pair K) ZN.1 a b f
  refine ⟨f,⟨⟨?_,fun a b c ab ac => inj (gg.1.1.2 _ _ _ ((edge a b).mp ab) ((edge a c).mp ac))⟩,?_,?_⟩,
    fun a b c ac bc => inj (gg.2 _ _ _ ((edge a c).mp ac) ((edge b c).mp bc))⟩
  · intro p hp
    obtain_dep ⟨a,b,ab⟩ := (gg.1.1.1 (e p) (mem.mpr hp))
    have ent : N.PairMember J a b (e f) := ⟨e p,ab,mem.mpr hp⟩
    obtain ⟨x,_,rfl⟩ := (full A a).mp (gg.1.input_mem_of_pairMember ent)
    obtain ⟨y,_,rfl⟩ := (full B b).mp (gg.1.output_mem_of_pairMember ent)
    obtain_dep ⟨q,hq⟩ := (I).total x y
    have eq := inj (kpair_unique_l N ZN.1 (image_kpair_l e full hq) ab)
    exact ⟨x,y,eq ▸ hq⟩
  · intro a
    constructor
    · intro aa
      obtain_dep ⟨b,bB,h⟩ := gg.1.2.2 (e a) (mem.mpr aa)
      obtain ⟨x,_,rfl⟩ := (full B b).mp bB
      exact ⟨x,(edge a x).mpr h⟩
    · rintro ⟨b,h⟩
      exact mem.mp (gg.1.input_mem_of_pairMember ((edge a b).mp h))
  · intro a aa
    obtain_dep ⟨b,bB,h⟩ := gg.1.2.2 (e a) (mem.mpr aa)
    obtain ⟨x,hx,rfl⟩ := (full B b).mp bB
    exact ⟨x,hx,(edge a x).mpr h⟩

private theorem co_image_capture_iff_l {κ A Y : M.Domain} :
    Sp_capture_d κ A Y ↔ Sp_capture_d (e κ) (e A) (e Y) := by
  have mem {a b} : N.mem (e a) (e b) ↔ M.mem a b := image_member_l e inj full
  constructor
  · rintro ⟨B,b,ba,by',spec,bb⟩
    refine_pack ⟨e B,e b,mem.mpr ba,mem.mpr by',fun x => ⟨?_,?_⟩,mem.mpr bb⟩
    · intro xb
      obtain ⟨c,cb,rfl⟩ := (full b x).mp xb
      exact ⟨mem.mpr ((spec c).mp cb).1,mem.mpr ((spec c).mp cb).2⟩
    · rintro ⟨xy,xκ⟩
      obtain ⟨c,cy,rfl⟩ := (full Y x).mp xy
      exact mem.mpr ((spec c).mpr ⟨cy,mem.mp xκ⟩)
  · rintro ⟨B,b,ba,by',spec,bb⟩
    obtain ⟨W,wA,rfl⟩ := (full A B).mp ba
    obtain ⟨d,rfl⟩ := powers κ b (fun x h => ((spec x).mp h).2)
    exact_pack ⟨W,d,wA,mem.mp by',fun x => mem.symm.trans ((spec (e x)).trans (and_congr mem mem)),mem.mp bb⟩

/-- 旧载体内的保迹扩壳存在性在同一成员满嵌入下双向保持。 -/
private theorem co_image_hull_exists_iff_l {ω κ c H R A X : M.Domain}
    (hw : M.IsOmega ω) (hwN : N.IsOmega (e ω)) (src : Smem_d I c H R) :
    (∃ Y, Sp_hull_ext_d I ω κ c H R A X Y) ↔
      ∃ Y, Sp_hull_ext_d J (e ω) (e κ) (e c) (e H) (e R) (e A) (e X) Y := by
  have mem {a b} : N.mem (e a) (e b) ↔ M.mem a b := image_member_l e inj full
  have sub {a b} : N.MemberSubset (e a) (e b) ↔ M.MemberSubset a b := image_subset_iff_l e inj full
  have trace (Y : M.Domain) :
      (∀ ξ, M.mem ξ κ → (M.mem ξ Y ↔ M.mem ξ X)) ↔
      (∀ ξ, N.mem ξ (e κ) → (N.mem ξ (e Y) ↔ N.mem ξ (e X))) := by
    refine ⟨fun h ξ ξκ => ?_,fun h ξ ξκ => mem.symm.trans ((h (e ξ) (mem.mpr ξκ)).trans mem)⟩
    obtain ⟨α,ακ,rfl⟩ := (full κ ξ).mp ξκ
    exact mem.trans ((h α ακ).trans mem.symm)
  constructor
  · rintro ⟨Y,yH,cnt,xy,tr,⟨d,S,ss,el⟩,cap⟩
    exact_pack ⟨e Y,sub.mpr yH,(co_image_card_iff_l Z ZN e inj full powers).mp cnt,sub.mpr xy,(trace Y).mp tr,
      ⟨e d,e S,image_ssub_l e inj full K KN ss,(image_selem_iff_l e inj full Z ZN hw hwN ss).mp el⟩,
      (co_image_capture_iff_l e inj full powers).mp cap⟩
  · rintro ⟨Y,yH,cnt,xy,tr,⟨d,S,ss,el⟩,cap⟩
    obtain ⟨U,rfl⟩ := powers H Y yH
    obtain_dep ⟨x,xU⟩ := ss.target.2.1
    obtain_dep ⟨u,uU,_⟩ := (full U x).mp xU
    obtain_dep ⟨c₀,R₀,sub₀⟩ := smdl_substructure_l I Z src.1 (sub.mp yH) ⟨u,uU⟩
    have src' := image_smem_l e inj full K KN src
    have sub₀' := image_ssub_l e inj full K KN sub₀
    obtain_dep ⟨ceq,_⟩ := smem_unique_l J ZN.1 (smem_sub_l J src' sub₀') (smem_sub_l J src' ss)
    exact_pack ⟨U,sub.mp yH,(co_image_card_iff_l Z ZN e inj full powers).mpr cnt,sub.mp xy,(trace U).mpr tr,
      ⟨c₀,R₀,sub₀,(image_selem_iff_l e inj full Z ZN hw hwN sub₀).mpr (ceq.symm ▸ el)⟩,
      (co_image_capture_iff_l e inj full powers).mpr cap⟩

/-- 原壳层的坏壳断言在保留旧集合子集的实际扩张中绝对。 -/
theorem co_bad_hull_image_iff_l {ω κ H A X : M.Domain}
    (hw : M.IsOmega ω) (hwN : N.IsOmega (e ω)) :
    Sp_bad_hull_d I ω κ H A X ↔ Sp_bad_hull_d J (e ω) (e κ) (e H) (e A) (e X) := by
  have sub := image_subset_iff_l e inj full (a := X) (b := H)
  have cnt := co_image_card_iff_l Z ZN e inj full powers (A := X) (B := ω)
  refine and_congr sub.symm (and_congr cnt ?_)
  constructor
  · intro neg c R sm bad
    obtain_dep ⟨x,hx⟩ := sm.1.2.1
    obtain_dep ⟨u,hu,_⟩ := (full H x).mp hx
    obtain_dep ⟨c₀,R₀,ms,rel⟩ := smdl_membership_l I Z ⟨u,hu⟩
    have src : Smem_d I c₀ H R₀ := ⟨ms,rel⟩
    obtain_dep ⟨ceq,Req⟩ := smem_unique_l J ZN.1 (image_smem_l e inj full K KN src) sm
    exact neg c₀ R₀ src ((co_image_hull_exists_iff_l Z ZN e inj full powers hw hwN src).mpr
      (ceq.symm ▸ Req.symm ▸ bad))
  · intro neg c R sm bad
    exact neg (e c) (e R) (image_smem_l e inj full K KN sm)
      ((co_image_hull_exists_iff_l Z ZN e inj full powers hw hwN sm).mp bad)

/-- 同一实际目录随幂闭值域比较保持精确成员规格。 -/
theorem co_bad_catalog_image_iff_l {ω κ H A D : M.Domain}
    (hw : M.IsOmega ω) (hwN : N.IsOmega (e ω)) :
    Co_bad_catalog_d I ω κ H A D ↔ Co_bad_catalog_d J (e ω) (e κ) (e H) (e A) (e D) := by
  constructor
  · intro d X
    constructor
    · intro h
      obtain ⟨Y,yD,rfl⟩ := (full D X).mp h
      exact (co_bad_hull_image_iff_l Z ZN e inj full powers hw hwN).mp ((d Y).mp yD)
    · intro h
      obtain ⟨Y,rfl⟩ := powers H X h.1
      exact (image_member_l e inj full).mpr
        ((d Y).mpr ((co_bad_hull_image_iff_l Z ZN e inj full powers hw hwN).mpr h))
  · intro d X
    exact (image_member_l e inj full).symm.trans ((d (e X)).trans
      (co_bad_hull_image_iff_l Z ZN e inj full powers hw hwN).symm)

end YesMetaZFC.SetTheory.Pmax
end _merged_0_PreparationBadHullAbsolute

section _merged_1_PreparationBadHullRankGeneric
/-! # 坏壳目录在源秩层泛型扩张中的精确读值 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Prep Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 实际限制扩张的值域是外层的遗传小集合。旧集合的所有外层子集都能回拉。 -/
theorem co_bad_rank_generic_l {ω χ W B R z b : M.Domain} (hw : M.IsOmega ω)
    (wχ : M.mem ω χ) (rχ : M.IsRegularCardinal I χ) (hered : H_d I χ W)
    (trans : M.TransitiveSet W) (nn : Nonempty {x // M.mem x W})
    (ZW : (rt_model_l W nn).Models ZF) (bW : M.mem B W) (rW : M.mem R W) (zW : M.mem z W)
    (O : Cond_order_d M B R z) {G : M.Domain → Prop}
    (g : Generic_d M B R z G) (bg : G b) :
    let N := rt_model_l W nn
    let B₀ : N.Domain := ⟨B,bW⟩
    let R₀ : N.Domain := ⟨R,rW⟩
    let z₀ : N.Domain := ⟨z,zW⟩
    let G₀ : N.Domain → Prop := fun x => G x.val
    let F := extension_l N ZW B₀ R₀ z₀ G₀
    let E := extension_l M Z B R z G
    ∃ O₀ : Cond_order_d N B₀ R₀ z₀, ∃ g₀ : Generic_d N B₀ R₀ z₀ G₀,
      ∃ j : F.Domain → E.Domain, ∃ w : E.Domain,
        E.IsOmega w ∧ (∀ t, Check_d M b ω t → Qval_d M B R z G t w) ∧
        (∀ a, j a = w → F.IsOmega a) ∧
        (∀ a, Name_d M B a.val → ∀ y, Qval_d N B₀ R₀ z₀ G₀ a y →
          Qval_d M B R z G a.val (j y)) ∧
        ∀ a k H A D, j a = w →
          (Co_bad_catalog_d (kp_pair_l (ZF.modelsKP (preserves_zf_l O₀ ZW g₀))) a k H A D ↔
           Co_bad_catalog_d (kp_pair_l (ZF.modelsKP (preserves_zf_l O Z g))) (j a) (j k) (j H) (j A) (j D)) := by
  intro N B₀ R₀ z₀ G₀ F E
  obtain_dep ⟨O₀,g₀,j,inj,_,full,ran,_,vals⟩ := rt_extension_embed_l Z O g trans nn ZW bW rW zW
  let ZF₀ := preserves_zf_l O₀ ZW g₀
  let ZE := preserves_zf_l O Z g
  obtain_dep ⟨e,hv,he,hi⟩ := check_map_l O Z g bg
  obtain ⟨H₀,hH₀⟩ := ng_set_l O Z g W
  have ⟨reg,hH⟩ := h_generic_l O CM g hw rχ wχ hered bW bg e hi he hv hH₀
  have powers : ∀ a x, E.MemberSubset x (j a) → ∃ y, j y = x := fun a x sub =>
    (ran x).mpr ((hH₀ x).mp (ZF.h_subsets_l _ ZE reg.isLimitOrdinal hH
      ((hH₀ (j a)).mpr ((ran (j a)).mp ⟨a,rfl⟩)) x sub))
  have imageω {a : F.Domain} (wa : F.IsOmega a) : E.IsOmega (j a) :=
    image_omega_l (hEN := ZE.1) j inj full ZF₀ (internal_foundation_l O Z g) wa
      (fun T => KP.difference_exists_d (ZF.modelsKP ZE) T (j a))
  have ew : E.IsOmega (e ω) :=
    image_omega_l (hEN := ZE.1) e hi he Z (internal_foundation_l O Z g) hw
      (fun T => KP.difference_exists_d (ZF.modelsKP ZE) T (e ω))
  obtain ⟨v,vω⟩ := ZF.exists_omega ZF₀
  have ve : j v = e ω := ZE.1.eq_of_same_members _ _ (fun x =>
    ⟨(imageω vω).2 (e ω) ew.1 x,ew.2 (j v) (imageω vω).1 x⟩)
  have omega a (ha : j a = e ω) : F.IsOmega a := (inj (ha.trans ve.symm)).symm ▸ vω
  exact_pack ⟨O₀,g₀,j,e ω,ew,hv ω,omega,vals,fun a k H A D ha =>
    co_bad_catalog_image_iff_l ZF₀ ZE j inj full powers (omega a ha) (ha.symm ▸ ew)⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_1_PreparationBadHullRankGeneric
