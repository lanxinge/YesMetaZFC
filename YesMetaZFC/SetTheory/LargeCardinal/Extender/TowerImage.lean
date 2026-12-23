import YesMetaZFC.SetTheory.LargeCardinal.Extender.TowerPreimage
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHeightImage

/-! # 传递包含下的后继层塔
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}
variable (k : M.Models KP) (l : N.Models KP)
    (e : M.Domain → N.Domain) (ei : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
include k l ei full
variable {ω d δ H C θ : M.Domain}

private theoremₛ ek_height_image_l (h : Ra_height_d θ H) : Ra_height_d (e θ) (e H) := by
  have p := ra_height_part_iff_l.mpr h
  apply ra_height_part_iff_l.mp
  transferₛ from p via e using [ra_height_part_delta_l] reading ra_height_part_sat_l

private theoremₛ ek_agree_image_l (h : Ra_agree_d d H C) :
    Ra_agree_d (e d) (e H) (e C) := by
  have mem {a b : M.Domain} := KP.kp_mem_image_l e ei full (x := a) (a := b)
  refine ⟨mem.mpr h.index,KP.kp_sub_image_l e full h.sub,?_,?_⟩
  · intro x xh
    haveₛ⟨a,ah,rfl⟩ := (full _ _).mp xh
    haveₛ⟨T,f,th,tr,at',fh,fn,onto⟩ := h.small a ah
    refine ⟨e T,e f,mem.mpr th,?_,mem.mpr at',mem.mpr fh,?_,?_⟩
    · transferₛ from tr via e
    · transferₛ from fn via e
    intro y yt
    haveₛ⟨b,bt,rfl⟩ := (full _ _).mp yt
    haveₛ⟨i,ib⟩ := onto b bt
    exact ⟨e i,by transferₛ from ib via e⟩
  intro R rc sub
  haveₛ⟨A,ac,rfl⟩ := (full _ _).mp rc
  exact mem.mpr (h.power A ac fun x xa => mem.mp (sub _ (mem.mpr xa)))

/-- 遗传大小见证来自 C，其中的传递集已包含给定对象。
即使目标中这个对象起初任意，也可以先沿两次隶属取原像。 -/
theoremₛ Ek_level_d.image_l (h : Ek_level_d ω C d θ H) :
    Ek_level_d (e ω) (e C) (e d) (e θ) (e H) := by
  have mem {a b : M.Domain} := KP.kp_mem_image_l e ei full (x := a) (a := b)
  refine ⟨mem.mpr h.above,(ek_card_image_l k l e ei full).mp h.index,mem.mpr h.lt,
    (ek_card_image_l k l e ei full).mp h.card,(KP.kp_limit_image_l k l e ei full).mp h.limit,
    ?_,?_,ek_height_image_l k l e ei full h.height,mem.mpr h.mem,?_,
    ek_agree_image_l k l e ei full h.agree,?_⟩
  · transferₛ from h.transitive via e
  · have delta {n} (a : Term n) : (rd_closed_m a).IsDelta0 := rd_step_delta_l ..
    transferₛ from h.closed via e using [delta] reading rd_closed_sat_l
  · transferₛ from h.numbers via e using [ra_local_size_delta_l] reading ra_local_size_sat_l
  have delta {n} (d C x : Term n) : (ra_hered_m d C x).IsDelta0 :=
    .existsMem _ (.conj (Formula.isTransitive_delta0 _) (.conj (.mem ..)
      (.existsMem _ (co_inj0_delta_l ..))))
  have eq (x : M.Domain) : Ra_hered_d d C x ↔ Ra_hered_d (e d) (e C) (e x) := by
    transferₛ via e using [delta] reading ra_hered_sat_l
  intro x
  constructor
  · intro xh
    haveₛ⟨a,ah,rfl⟩ := (full _ _).mp xh
    exact (eq a).mp ((h.hereditary _).mp ah)
  intro small
  haveₛ⟨T,tc,_,xt,_⟩ := id small
  haveₛ⟨U,_,rfl⟩ := (full _ _).mp tc
  haveₛ⟨a,_,rfl⟩ := (full _ _).mp xt
  exact mem.mpr ((h.hereditary _).mpr ((eq a).mpr small))

theoremₛ Ek_tower_d.image_l (hw : N.IsOmega (e ω)) (tower : Ek_tower_d ω δ C) :
    Ek_tower_d (e ω) (e δ) (e C) := by
  refine ⟨hw,(KP.kp_limit_image_l k l e ei full).mp tower.limit,?_,
    ek_height_image_l k l e ei full tower.height,?_⟩
  · transferₛ from tower.transitive via e
  intro x xc
  haveₛ⟨a,ac,rfl⟩ := (full _ _).mp xc
  haveₛ⟨d,θ,H,h,ah⟩ := tower.cover a ac
  exact ⟨e d,e θ,e H,h.image_l k l e ei full,(KP.kp_mem_image_l e ei full).mpr ah⟩

end YesMetaZFC.SetTheory.LargeCardinal
