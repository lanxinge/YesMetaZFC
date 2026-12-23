import YesMetaZFC.SetTheory.LargeCardinal.Extender.ReflectionHull

/-! # 在壳中认回被动初段及其低反例
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω c e d P x b δ A t D p w C U N θ K : M.Domain}

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z

/-- 只要求参数和 δ 在壳里。在小模型中重新计算 Jδ[P]，再用层级的
绝对性认回 C。反例和它的出现高度都属于壳，谓词有界于 C 时还有基数界。 -/
theoremₛ Ek_hull_d.predicate_l (keep : Ek_hull_d N) (tr : M.TransitiveSet N)
    (ne : Nonempty {x // M.mem x N}) (l : (rt_model_l N ne).Models KP)
    (tower : Ek_tower_d ω δ C) (dn : M.mem δ N) (pn : M.mem P N)
    (lc : InnerModel.Ja_value_d P δ C) :
    Im_woodin_d Z ∨ ∃ θ b U A, M.mem δ θ ∧ Ra_card_d θ N ∧ M.mem b N ∧ M.IsOrdinal b ∧
      (M.MemberSubset P C → M.mem b θ) ∧
      InnerModel.Ja_value_d P b U ∧ M.mem A N ∧ M.mem A U ∧
      (∀ t, M.mem t A → Eg_tuple_d ω δ t) ∧ ¬ Ek_check_d ω δ C A := by
  rcases keep.available_l CM tr ne l with wd | ⟨above,bounds⟩
  · exact .inl wd
  haveₛ⟨θ,dt,card⟩ := above δ dn tower.limit.1
  let D := rt_model_l N ne
  let w : D.Domain := ⟨ω,tr _ dn _ (tower.omega_lt_l k)⟩
  let d : D.Domain := ⟨δ,dn⟩
  let p : D.Domain := ⟨P,pn⟩
  let e : D.Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ eq => Subtype.ext eq
  have full := rt_model_full_l tr ne
  haveₛ⟨c,lev⟩ := ja_value_exists_l (rt_model_kpi_l Z tr ne l) p d
  have eq := ja_value_unique_l K (lev.image_l e ei full) lc
  have high : Ek_tower_d (e w) (e d) (e c) := eq.symm ▸ tower
  have low := high.preimage_l l k e ei full (rt_omega_l tr ne Z.1 w tower.omega)
  haveₛ⟨ν,ord,sub,hit⟩ := (bounds θ card w d c dt low).2 p lev
  haveₛ⟨b,U,A,bt,lu,au,words,no⟩ := hit.out_l l Z e ei full high
  have ob := (KP.kp_ord_image_l l k e ei full).mp (ord.mem (show D.mem b ν from bt))
  refine .inr ⟨θ,b.val,U.val,A.val,dt,card,b.property,ob,?_,lu,A.property,au,words,eq ▸ no⟩
  intro pc
  exact sub (fun x xp => (show M.mem x.val (e c) from eq.symm ▸ pc x.val xp)) b bt

end YesMetaZFC.SetTheory.LargeCardinal
