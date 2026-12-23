import YesMetaZFC.SetTheory.LargeCardinal.Extender.ReflectionTower
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateImageUnion
import YesMetaZFC.Model.SetTheory.TransitiveImage

/-! # 后继层塔沿传递包含映射向下绝对
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}
variable (k : M.Models KP) (l : N.Models KP)
    (e : M.Domain → N.Domain) (ei : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
include k l ei full
variable {ω Y j d f g i x y a b r δ n z h H w C T U θ : M.Domain}

theoremₛ ek_card_image_l : Ra_card_d d C ↔ Ra_card_d (e d) (e C) := by
  have delta {n} (d C : Term n) : (ra_card_m d C).IsDelta0 :=
    .conj (.mem ..) (.conj (KP.ord0_delta_l ..)
      (.forallMem _ (.neg (.existsMem _ (co_inj0_delta_l ..)))))
  transferₛ via e using [delta] reading ra_card_sat_l

private theoremₛ ek_height_pull_l (height : Ra_height_d (e θ) (e H)) : Ra_height_d θ H := by
  intro x
  exact (KP.kp_mem_image_l e ei full).symm.trans ((height _).trans
    (and_congr (KP.kp_mem_image_l e ei full) (KP.kp_ord_image_l k l e ei full).symm))

/-- 枚举的图与取值界都来自旧层，满射性中用到的下标由定义域给界。 -/
private theoremₛ ek_agree_pull_l (h : Ra_agree_d (e d) (e H) (e C)) : Ra_agree_d d H C := by
  have mem {a b : M.Domain} := KP.kp_mem_image_l e ei full (x := a) (a := b)
  refine ⟨mem.mp h.index,fun _ hx => mem.mp (h.sub _ (mem.mpr hx)),?_,
    fun _ rc sub => mem.mp (h.power _ (mem.mpr rc) (KP.kp_sub_image_l e full sub))⟩
  intro x xh
  haveₛ⟨U,g,uh,tr,xu,gh,fg,onto⟩ := h.small _ (mem.mpr xh)
  haveₛ⟨T,th,rfl⟩ := (full _ _).mp uh
  haveₛ⟨f,fh,rfl⟩ := (full _ _).mp gh
  refine ⟨T,f,th,?_,mem.mp xu,fh,?_,?_⟩
  · transferₛ from tr via e
  · transferₛ from fg via e
  intro y yt
  haveₛ⟨j,jy⟩ := onto _ (mem.mpr yt)
  haveₛ⟨i,_,rfl⟩ := (full _ _).mp (fg.bound_l jy).1
  exact ⟨i,by transferₛ from jy via e⟩

theoremₛ Ek_level_d.preimage_l (h : Ek_level_d (e ω) (e C) (e d) (e θ) (e H)) :
    Ek_level_d ω C d θ H := by
  have mem {a b : M.Domain} := KP.kp_mem_image_l e ei full (x := a) (a := b)
  refine ⟨mem.mp h.above,(ek_card_image_l k l e ei full).mpr h.index,mem.mp h.lt,
    (ek_card_image_l k l e ei full).mpr h.card,(KP.kp_limit_image_l k l e ei full).mpr h.limit,
    ?_,?_,ek_height_pull_l k l e ei full h.height,mem.mp h.mem,?_,
    ek_agree_pull_l k l e ei full h.agree,?_⟩
  · transferₛ from h.transitive via e
  · intro r x y z xh yh zh w value
    apply mem.mp
    apply h.closed r _ _ _ (mem.mpr xh) (mem.mpr yh) (mem.mpr zh)
    transferₛ from value via e reading rd_graph_sat_l
  · transferₛ from h.numbers via e using [ra_local_size_delta_l] reading ra_local_size_sat_l
  intro x
  have delta {n} (d C x : Term n) : (ra_hered_m d C x).IsDelta0 :=
    .existsMem _ (.conj (Formula.isTransitive_delta0 _) (.conj (.mem ..)
      (.existsMem _ (co_inj0_delta_l ..))))
  have eq : Ra_hered_d d C x ↔ Ra_hered_d (e d) (e C) (e x) := by
    transferₛ via e using [delta] reading ra_hered_sat_l
  exact mem.symm.trans ((h.hereditary _).trans eq.symm)

/-- 只要像中有载体，所有后继层、层高与下方基数均已有原像。
不需要内模型知道产生这些层的树和谓词。 -/
theoremₛ Ek_tower_d.preimage_l (hw : M.IsOmega ω) (tower : Ek_tower_d (e ω) (e δ) (e C)) :
    Ek_tower_d ω δ C := by
  refine ⟨hw,(KP.kp_limit_image_l k l e ei full).mpr tower.limit,?_,
    ek_height_pull_l k l e ei full tower.height,?_⟩
  · transferₛ from tower.transitive via e
  intro x xc
  haveₛ⟨a,b,Y,h,xy⟩ := tower.cover _ ((KP.kp_mem_image_l e ei full).mpr xc)
  haveₛ⟨d,_,rfl⟩ := (full _ _).mp h.index.1
  haveₛ⟨θ,_,rfl⟩ := (full _ _).mp h.card.1
  haveₛ⟨H,_,rfl⟩ := (full _ _).mp h.mem
  exact ⟨d,θ,H,h.preimage_l k l e ei full,(KP.kp_mem_image_l e ei full).mp xy⟩

end YesMetaZFC.SetTheory.LargeCardinal
