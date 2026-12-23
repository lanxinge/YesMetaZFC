import YesMetaZFC.SetTheory.LargeCardinal.Extender.ReflectionCutoff
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateInternalCode

/-! # 可见层自行选择编号并在已反射的高度界内取得反例
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}
section
variable (k : M.Models KP) (Z : N.Models ZF)
    (e : M.Domain → N.Domain) (ei : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
local_alias "l" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
variable {ω θ : M.Domain} {δ C β P Y : N.Domain}
include k Z ei full

variable {d c r : M.Domain}

/-- 把已选出的单个低层连同失败关系送出。见证保留在原像中，
不要求较高模型与原模型对全部失败关系作相同判断。 -/
theoremₛ Ek_low_d.out_l (tower : Ek_tower_d (e ω) (e d) (e c))
    (low : Ek_low_d ω d c r θ) :
    ∃ b U A, N.mem (e b) (e θ) ∧ InnerModel.Ja_value_d (e r) (e b) (e U) ∧
      N.mem (e A) (e U) ∧ (∀ t, N.mem t (e A) → Eg_tuple_d (e ω) (e d) t) ∧
        ¬ Ek_check_d (e ω) (e d) (e c) (e A) := by
  haveₛ⟨b,bt,U,lev,A,au,words,fail⟩ := low
  refine ⟨b,U,A,(KP.kp_mem_image_l e ei full).mpr bt,lev.image_l e ei full,
    (KP.kp_mem_image_l e ei full).mpr au,?_,
    fun h => fail (h.preimage_l k Z e ei full tower.omega tower.transitive (tower.closed_l l))⟩
  intro t ta
  haveₛ⟨s,sa,rfl⟩ := (full _ _).mp ta
  transferₛ from (words _ sa) via e using [eg_tuple_delta_l]

/-- 较小模型只需保留高度界公式。编号在可见层 Y 内选出，故关系和整张图
都能回到较小模型。取到的失败关系向外仍然失败。允许 θ 在外部已经可数。 -/
theoremₛ Ek_cutoff_d.visible_l (hw : M.IsOmega ω) (bound : Ek_cutoff_d θ)
    (tower : Ek_tower_d (e ω) δ C) (dt : N.mem δ (e θ))
    (ob : N.IsOrdinal β) (ly : InnerModel.Ja_value_d P β Y) (cy : N.mem C Y)
    (ne : Nonempty {x // N.mem x Y}) (kp : (rt_model_l Y ne).Models KP)
    (sep : Sep_schema_d (rt_model_l Y ne)) (sub : N.MemberSubset (e θ) Y)
    (inside : ∀ x, N.mem x Y → ∃ u, e u = x) :
    ∃ A, N.mem A Y ∧ (∀ t, N.mem t A → Eg_tuple_d (e ω) δ t) ∧ ¬ Ek_check_d (e ω) δ C A := by
  haveₛ⟨a,f,ay,oa,fy,bij⟩ := ja_internal_bijection_l Z ob ly ne kp sep cy
  haveₛ⟨R,ry,rel,code⟩ := ja_membership_code_l Z ob ly cy tower.transitive ay fy bij
  have seed : Ek_seed_d a R C f := by
    refine ⟨oa,?_,(co_inj0_iff_l l).mpr bij.1,code⟩
    intro p pr
    haveₛ⟨i,j,tag⟩ := rel.1 p pr
    haveₛ⟨ia,ja⟩ := rel.2 i j ⟨p,tag,pr⟩
    exact ⟨i,ia,j,ja,tag⟩
  haveₛ⟨d,dd,rfl⟩ := (full _ _).mp dt
  haveₛ⟨c,rfl⟩ := inside _ cy
  haveₛ⟨i,rfl⟩ := inside _ ay
  haveₛ⟨g,rfl⟩ := inside _ fy
  haveₛ⟨r,rfl⟩ := inside _ ry
  have small : Ek_seed_d i r c g := by
    transferₛ from seed via e using [ek_seed_delta_l] reading ek_seed_sat_l
  have low := (bound _ _ _ dd (tower.preimage_l k l e ei full hw)).1 _ _ _ small
  haveₛ⟨b,U,A,bt,lev,au,words,fail⟩ := low.out_l k Z e ei full tower
  have ty := ja_value_trans_l K ly
  have uy := rt_ja_value_mem_l Z ty ne kp ry (sub _ bt) lev
  exact ⟨e A,ty _ uy _ au,words,fail⟩

end

variable (CM : M.Models ZFC)
local_alias "z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP z)
variable {w h X Q b W D : M.Domain}

/-- 未取壳时以恒等包含使用同一个判据，背景基数可以恰为层的高度。 -/
theoremₛ Ek_tower_d.visible_l (tower : Ek_tower_d w D X) (ob : M.IsOrdinal b)
    (ly : InnerModel.Ja_value_d Q b W) (cy : M.mem X W)
    (ne : Nonempty {x // M.mem x W}) (kp : (rt_model_l W ne).Models KP)
    (sep : Sep_schema_d (rt_model_l W ne))
    (card : M.IsCardinal I h) (dt : M.mem D h) (sub : M.MemberSubset h W) :
    Im_woodin_d z ∨ ∃ A, M.mem A W ∧ (∀ t, M.mem t A → Eg_tuple_d w D t) ∧
      ¬ Ek_check_d w D X A := by
  exact (ek_cutoff_l CM card).imp_right fun bound =>
    bound.visible_l (ZF.modelsKP z) z id Function.injective_id
      (fun a x => ⟨fun h => ⟨x,h,rfl⟩,fun ⟨_,h,eq⟩ => eq ▸ h⟩)
      tower.omega tower dt ob ly cy ne kp sep sub (fun _ _ => ⟨_,rfl⟩)

end YesMetaZFC.SetTheory.LargeCardinal
