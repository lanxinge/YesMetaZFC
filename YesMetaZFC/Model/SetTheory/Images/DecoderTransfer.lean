import YesMetaZFC.SetTheory.Descriptive.Coding.DecoderRules
import YesMetaZFC.Model.Forcing.Ground.TreeShift
import YesMetaZFC.Model.Forcing.Ground.CheckPool
open scoped YesMetaZFC.Tactic.Slim

/-! # 在成员满嵌入上运输同一张编码表

只运输已证的解码方程。较大模型可以使用自己的 AD，
获胜策略码与各行输出仍由原实数逐个读回。
-/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (hM : M.Models ZF) (hN : N.Models ZF)
  (e : M.Domain → N.Domain) (ei : Function.Injective e)
  (ef : ∀ a y, N.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y)
local_alias "I" => kp_pair_l (ZF.modelsKP hM)
local_alias "J" => kp_pair_l (ZF.modelsKP hN)
include ei ef

theoremₛ Alt_d.image_l {ω L R} (clock : Alt_d I ω L R) :
    Alt_d J (e ω) (e L) (e R) := by
  have left := image_entries_l e ef clock.first.1.1.1
  have right := image_entries_l e ef clock.second.1.1.1
  refine ⟨image_injection_l e ei ef clock.first,image_injection_l e ei ef clock.second,?_,?_,?_,?_⟩
  · intro z hz
    obtainₛ a,ha := ⟪∅[M]⟫
    have eq : e a = z := hN.1.eq_of_empty_l (fun y hy => by
      obtain ⟨x,hx,_⟩ := (ef a y).mp hy
      exact ha x hx) hz
    exact (left z z).mpr ⟨a,a,clock.zero _ ha,eq,eq⟩
  · intro n i j hi hj
    obtain ⟨a,b,ab,rfl,rfl⟩ := (left n i).mp hi
    obtain ⟨c,d,cd,eq,rfl⟩ := (right _ j).mp hj
    have ec := ei eq
    subst c
    exact image_successor_l (hEN := hN.1) e ei ef hM.1 (clock.same a b d ab cd)
  · intro n m i j succ ni mj
    obtain ⟨a,b,ab,rfl,rfl⟩ := (right n i).mp ni
    obtain ⟨c,d,cd,rfl,rfl⟩ := (left m j).mp mj
    exact image_successor_l (hEN := hN.1) e ei ef hM.1
      (clock.next a c b d ((image_successor_iff_l (ZF.modelsKP hM) hN.1 e ei ef).mpr succ) ab cd)
  · intro n m i j nm ni mj
    obtain ⟨a,b,ab,rfl,rfl⟩ := (right n i).mp ni
    obtain ⟨c,d,cd,rfl,rfl⟩ := (left m j).mp mj
    exact (image_member_l e ei ef).mpr (clock.earlier a c b d ((image_member_l e ei ef).mp nm) ab cd)

theoremₛ Alt_base_d.image_l {ω B F E V L R} (base : Alt_base_d I ω B F E V L R)
    (space : Baire_d J (e ω) (e B)) : Alt_base_d J (e ω) (e B) (e F) (e E) (e V) (e L) (e R) := by
  refine ⟨space,image_fseq_l hM hN e ei ef base.baire.1 space.1 base.space,
    image_injection_l e ei ef base.number,?_,base.clock.image_l hM hN e ei ef⟩
  intro n
  constructor
  · intro hn
    obtain ⟨i,hi,rfl⟩ := (ef V n).mp hn
    obtain ⟨a,b⟩ := (base.turns i).mp hi
    exact ⟨(image_member_l e ei ef).mpr a,(image_even_l hM hN e ei ef base.baire.1).mp b⟩
  · rintro ⟨hn,even⟩
    obtain ⟨i,hi,rfl⟩ := (ef ω n).mp hn
    exact (image_member_l e ei ef).mpr ((base.turns i).mpr
      ⟨hi,(image_even_l hM hN e ei ef base.baire.1).mpr even⟩)

theoremₛ re_image_iff_l {E x y} : Re_d I E x y ↔ Re_d J (e E) (e x) (e y) := by
  have edge := image_entry_iff_l e ei ef (KP.exists_pair (ZF.modelsKP hM)) hN.1
  constructor
  · intro h
    refine ⟨?_,fun i v => ⟨?_,?_⟩⟩
    · intro z hz
      obtain ⟨p,hp,rfl⟩ := (ef y z).mp hz
      obtain ⟨a,b,hp⟩ := h.1 p hp
      exact ⟨e a,e b,image_kpair_l e ef hp⟩
    · intro iv
      obtain ⟨a,b,ab,rfl,rfl⟩ := (image_entries_l e ef h.1 i v).mp iv
      obtain ⟨j,aj,jb⟩ := (h.2 a b).mp ab
      exact ⟨e j,(edge a j E).mp aj,(edge j b x).mp jb⟩
    · rintro ⟨j,ij,jv⟩
      obtain ⟨a,b,ab,rfl,rfl⟩ := image_entry_pull_l (ZF.modelsKP hM) hN.1 e ei ef ij
      obtain ⟨c,d,cd,eq,rfl⟩ := image_entry_pull_l (ZF.modelsKP hM) hN.1 e ei ef jv
      exact (edge a d y).mp ((h.2 a d).mpr ⟨b,ab,ei eq ▸ cd⟩)
  · intro h
    refine ⟨?_,fun i v => (edge i v y).trans ((h.2 _ _).trans ⟨?_,?_⟩)⟩
    · intro z hz
      obtain ⟨a,b,p⟩ := h.1 (e z) ((image_member_l e ei ef).mpr hz)
      obtain ⟨x,y,h,_⟩ := image_kpair_pull_l (ZF.modelsKP hM) hN.1 e ei ef p
      exact ⟨x,y,h⟩
    · rintro ⟨j,ij,jv⟩
      obtain ⟨a,b,ab,eq,rfl⟩ := image_entry_pull_l (ZF.modelsKP hM) hN.1 e ei ef ij
      exact ⟨b,ei eq ▸ ab,(edge b v x).mpr jv⟩
    · rintro ⟨j,ij,jv⟩
      exact ⟨e j,(edge i j E).mp ij,(edge j v x).mp jv⟩

theoremₛ reply_image_iff_l {ω B F E V L R r u v} {b : Bool} :
    Alt_reply_d I b ω B F E V L R r u v ↔
    Alt_reply_d J b (e ω) (e B) (e F) (e E) (e V) (e L) (e R) (e r) (e u) (e v) := by
  have follows w : Gs_follows_d b ω F E V r w ↔
      Gs_follows_d b (e ω) (e F) (e E) (e V) (e r) (e w) := by
    transferₛ via [delta0_image_l e ei ef] using [hM.1,hN.1,b] reading gs_follows_sat_l
  constructor
  · rintro ⟨w,hw,left,right,hit⟩
    exact ⟨e w,(image_member_l e ei ef).mpr hw,(re_image_iff_l hM hN e ei ef).mp left,
      (re_image_iff_l hM hN e ei ef).mp right,(follows w).mp hit⟩
  · rintro ⟨t,ht,left,right,hit⟩
    obtain ⟨w,hw,rfl⟩ := (ef B t).mp ht
    exact ⟨w,hw,(re_image_iff_l hM hN e ei ef).mpr left,
      (re_image_iff_l hM hN e ei ef).mpr right,(follows w).mpr hit⟩

end YesMetaZFC.SetTheory.Descriptive

namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (hM : M.Models ZF) (hN : N.Models ZF)
  (e : M.Domain → N.Domain) (ei : Function.Injective e)
  (ef : ∀ a y, N.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y)
local_alias "I" => kp_pair_l (ZF.modelsKP hM)
local_alias "J" => kp_pair_l (ZF.modelsKP hN)
include hM hN ei ef

theoremₛ mc_hit_image_l {H c i y} : Mc_hit_d H c i y ↔ Mc_hit_d (e H) (e c) (e i) (e y) := by
  constructor
  · rintro ⟨p,pair,cp⟩
    exact ⟨e p,image_kpair_l e ef pair,(image_entry_iff_l e ei ef (KP.exists_pair (ZF.modelsKP hM)) hN.1 _ _ _).mp cp⟩
  · rintro ⟨q,pair,cq⟩
    obtain ⟨a,b,ab,ea,rfl⟩ := image_entry_pull_l (ZF.modelsKP hM) hN.1 e ei ef cq
    exact ⟨b,(image_kpair_iff_l (ZF.modelsKP hM) hN.1 e ei ef).mpr pair,ei ea ▸ ab⟩

theoremₛ mc_flow_image_l {ω B F E V L R H r Q α i y} :
    Mc_flow_d I ω B F E V L R H r Q α i y ↔ Mc_flow_d J (e ω) (e B) (e F) (e E) (e V)
      (e L) (e R) (e H) (e r) (e Q) (e α) (e i) (e y) := by
  have edge := image_entry_iff_l e ei ef (KP.exists_pair (ZF.modelsKP hM)) hN.1
  constructor
  · rintro ⟨a,ha,u,hu,au,v,hv,reply,hit⟩
    exact ⟨e a,(image_member_l e ei ef).mpr ha,e u,(image_member_l e ei ef).mpr hu,(edge a u Q).mp au,
      e v,(image_member_l e ei ef).mpr hv,(reply_image_iff_l hM hN e ei ef).mp reply,
      (mc_hit_image_l hM hN e ei ef).mp hit⟩
  · rintro ⟨b,hb,x,hx,bx,y',hy,reply,hit⟩
    obtain ⟨a,ha,rfl⟩ := (ef α b).mp hb
    obtain ⟨u,hu,rfl⟩ := (ef B x).mp hx
    obtain ⟨v,hv,rfl⟩ := (ef B y').mp hy
    exact ⟨a,ha,u,hu,(edge a u Q).mpr bx,v,hv,(reply_image_iff_l hM hN e ei ef).mpr reply,
      (mc_hit_image_l hM hN e ei ef).mpr hit⟩

theoremₛ Mc_rules_d.image_l {ω B F E V L R γ H} (rules : Mc_rules_d I ω B F E V L R γ H) :
    Mc_rules_d J (e ω) (e B) (e F) (e E) (e V) (e L) (e R) (e γ) (e H) := by
  have edge := image_entry_iff_l e ei ef (KP.exists_pair (ZF.modelsKP hM)) hN.1
  have hit c i y := mc_hit_image_l hM hN e ei ef (H := H) (c := c) (i := i) (y := y)
  refine ⟨?_,?_,?_⟩
  · intro c a z hc ha hz
    obtain ⟨u,hu,rfl⟩ := (ef B c).mp hc
    obtain ⟨b,hb,rfl⟩ := (ef γ a).mp ha
    obtain ⟨x,hx,rfl⟩ := (ef B z).mp hz
    obtain ⟨d,hd,add⟩ := rules.insert u b x hu hb hx
    refine ⟨e d,(image_member_l e ei ef).mpr hd,?_⟩
    intro j t hj ht
    obtain ⟨i,hi,rfl⟩ := (ef γ j).mp hj
    obtain ⟨y,hy,rfl⟩ := (ef B t).mp ht
    exact (hit d i y).symm.trans ((add i y hi hy).trans
      (or_congr (hit u i y) (and_congr ei.eq_iff.symm ei.eq_iff.symm)))
  · intro s hs
    obtain ⟨r,hr,rfl⟩ := (ef B s).mp hs
    obtain ⟨c,hc,first⟩ := rules.first r hr
    refine ⟨e c,(image_member_l e ei ef).mpr hc,?_⟩
    intro j t hj ht
    obtain ⟨i,hi,rfl⟩ := (ef γ j).mp hj
    obtain ⟨y,hy,rfl⟩ := (ef B t).mp ht
    refine (hit c i y).symm.trans ((first i y hi hy).trans ⟨?_,?_⟩)
    · rintro ⟨u,v,hu,hv,reply,h⟩
      exact ⟨e u,e v,(image_member_l e ei ef).mpr hu,(image_member_l e ei ef).mpr hv,
        (reply_image_iff_l hM hN e ei ef).mp reply,(hit u i y).mp h⟩
    · rintro ⟨a,b,ha,hb,reply,h⟩
      obtain ⟨u,hu,rfl⟩ := (ef B a).mp ha
      obtain ⟨v,hv,rfl⟩ := (ef B b).mp hb
      exact ⟨u,v,hu,hv,(reply_image_iff_l hM hN e ei ef).mpr reply,(hit u i y).mpr h⟩
  · intro s hs
    obtain ⟨r,hr,rfl⟩ := (ef B s).mp hs
    obtain ⟨Q,total,scan,c,hc,all⟩ := rules.second r hr
    have move a u (eq : ∀ i y, M.mem i γ → M.mem y B →
        (Mc_hit_d H u i y ↔ Mc_flow_d I ω B F E V L R H r Q a i y)) :
        ∀ i y, N.mem i (e γ) → N.mem y (e B) → (Mc_hit_d (e H) (e u) i y ↔
          Mc_flow_d J (e ω) (e B) (e F) (e E) (e V) (e L) (e R) (e H) (e r) (e Q) (e a) i y) := by
      intro j t hj ht
      obtain ⟨i,hi,rfl⟩ := (ef γ j).mp hj
      obtain ⟨y,hy,rfl⟩ := (ef B t).mp ht
      exact (hit u i y).symm.trans ((eq i y hi hy).trans (mc_flow_image_l hM hN e ei ef))
    refine ⟨e Q,?_,?_,e c,(image_member_l e ei ef).mpr hc,move γ c all⟩
    · intro b hb
      obtain ⟨a,ha,rfl⟩ := (ef γ b).mp hb
      obtain ⟨u,hu,au⟩ := total a ha
      exact ⟨e u,(image_member_l e ei ef).mpr hu,(edge a u Q).mp au⟩
    · intro b v hb hv bv
      obtain ⟨a,ha,rfl⟩ := (ef γ b).mp hb
      obtain ⟨u,hu,rfl⟩ := (ef B v).mp hv
      exact move a u (scan a u ha hu ((edge a u Q).mpr bv))

end YesMetaZFC.SetTheory.Descriptive
