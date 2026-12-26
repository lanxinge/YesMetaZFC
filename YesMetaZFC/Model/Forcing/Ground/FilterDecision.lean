import YesMetaZFC.Model.Forcing.Collapse.ProductRegular
open scoped YesMetaZFC.Tactic.Slim

/-! # 逐侧判定的下拉

稠密要求只涉及 ω 与条件域的积。对成员的子集封闭即可将它们
收回较小模型。判定使用同一标签表，不要求在大模型中重算力迫关系。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.InnerModel SetTheory.Descriptive
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (hM : M.Models ZF) (hN : N.Models ZF)
  (e : M.Domain → N.Domain) (inj : Function.Injective e)
  (full : ∀ a y, N.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y)
  (sub : ∀ a y, N.MemberSubset y (e a) → ∃ b, e b = y)
local_alias "I" => kp_pair_l (ZF.modelsKP hM)
local_alias "J" => kp_pair_l (ZF.modelsKP hN)
include hM hN inj full

theoremₛ ul_filter_image_l {P R H} (h : Ul_filter_d P R H) :
    Ul_filter_d (e P) (e R) (e H) := by
  have edge := image_entry_iff_l e inj full (KP.exists_pair (ZF.modelsKP hM)) hN.1
  obtain ⟨a,ha,_⟩ := h.2.1
  refine ⟨(image_subset_iff_l e inj full).mpr h.1,⟨e a,(image_member_l e inj full).mpr ha,id⟩,?_,?_⟩
  · intro x hx y hy xy
    obtain ⟨b,hb,rfl⟩ := (full H x).mp hx
    obtain ⟨c,hc,rfl⟩ := (full P y).mp hy
    exact (image_member_l e inj full).mpr (h.2.2.1 b hb c hc ((edge b c R).mpr xy))
  · intro x hx y hy
    obtain ⟨b,hb,rfl⟩ := (full H x).mp hx
    obtain ⟨c,hc,rfl⟩ := (full H y).mp hy
    obtain ⟨d,hd,db,dc⟩ := h.2.2.2 b hb c hc
    exact ⟨e d,(image_member_l e inj full).mpr hd,(edge d b R).mp db,(edge d c R).mp dc⟩

include sub

theoremₛ ul_read_image_l {ω L H x} (read : Ul_read_d ω L H x) : Ul_read_d (e ω) (e L) (e H) (e x) := by
  have edge := image_entry_iff_l e inj full (KP.exists_pair (ZF.modelsKP hM)) hN.1
  intro m hm t ft
  obtain ⟨n,hn,rfl⟩ := (full ω m).mp hm
  obtain ⟨s,fs,rfl⟩ := image_fn_pull_l hM hN e inj full sub ft
  refine (image_subset_iff_l e inj full).trans ((read n hn s fs).trans ⟨?_,?_⟩)
  · rintro ⟨p,hp,ps⟩
    exact ⟨e p,(image_member_l e inj full).mpr hp,(edge p s L).mp ps⟩
  · rintro ⟨q,hq,qs⟩
    obtain ⟨p,hp,rfl⟩ := (full H q).mp hq
    exact ⟨p,hp,(edge p s L).mpr qs⟩

theoremₛ ul_side_pull_l {ω A P R L p} (side : Ul_side_d (e ω) (e A) (e P) (e R) (e L) (e p)) :
    Ul_side_d ω A P R L p := by
  obtain ⟨D,dense,safe⟩ := side
  have edge := image_entry_iff_l e inj full (KP.exists_pair (ZF.modelsKP hM)) hN.1
  letₛ X := ⟪ω × P⟫ using I
  have prod : N.IsCartesianProduct J (e X) (e ω) (e P) := image_product_l e inj full hX
  letₛ C := ⟪z ∈ (e X) | z ∈ D⟫
  obtain ⟨E,eq⟩ := sub X C (fun z hz => ((hC z).mp hz).1)
  have test i q (hi : M.mem i ω) (hq : M.mem q P) : Rd_entry_d i q E ↔ Rd_entry_d (e i) (e q) D := by
    rw [show Rd_entry_d i q E ↔ Rd_entry_d (e i) (e q) (e E) from edge i q E,eq]
    constructor
    · rintro ⟨v,pair,hv⟩
      exact ⟨v,pair,((hC v).mp hv).2⟩
    · rintro ⟨v,pair,hv⟩
      exact ⟨v,pair,(hC v).mpr ⟨(prod v).mpr ⟨_,(image_member_l e inj full).mpr hi,
        _,(image_member_l e inj full).mpr hq,pair⟩,hv⟩⟩
  refine ⟨E,?_,?_⟩
  · intro i hi q hq
    obtain ⟨y,hy,yq,iy⟩ := dense (e i) ((image_member_l e inj full).mpr hi) (e q) ((image_member_l e inj full).mpr hq)
    obtain ⟨r,hr,rfl⟩ := (full P y).mp hy
    exact ⟨r,hr,(edge r q R).mpr yq,(test i r hi hr).mpr iy⟩
  · intro H filter hp meets x fx read
    have hit : Ul_meets_d (e ω) (e H) D := by
      intro n hn
      obtain ⟨i,hi,rfl⟩ := (full ω n).mp hn
      obtain ⟨q,hq,iq⟩ := meets i hi
      exact ⟨e q,(image_member_l e inj full).mpr hq,(test i q hi (filter.1 q hq)).mp iq⟩
    have fn : Fn0_d (e ω) (e ω) (e x) := by
      transferₛ from fx via [delta0_image_l e inj full] using [hM.1,hN.1] reading fn0_sat_l
    exact (image_member_l e inj full).mp (safe (e H) (ul_filter_image_l hM hN e inj full filter)
      ((image_member_l e inj full).mpr hp) hit (e x) fn (ul_read_image_l hM hN e inj full sub read))

end YesMetaZFC.Model.Forcing.Internal
