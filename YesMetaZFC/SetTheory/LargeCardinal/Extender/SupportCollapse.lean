import YesMetaZFC.SetTheory.LargeCardinal.Extender.SupportDifference
import YesMetaZFC.SetTheory.Collapse.RelationCongruence

/-! # 有限支撑商的坍塌与原子真值
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y R d P x y a b r z t h H F q p u J L G : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

variable (hw : M.IsOmega ω) (base : Ew_source_d k ω d L H F)
    (sep : Ew_separates_d ω d L P X F)
    (raw : Ew_raw_d ω d L P X F G R) (col : Wc_map_d G R Y J)
include Z hw base sep raw col

/-- 前驱集相同的名字在大集上取值相同，故在另一条边的左端也能互换。 -/
theoremₛ Ew_raw_d.member_l (px : Rd_entry_d p x J) (qy : Rd_entry_d q y J) :
    M.mem x y ↔ Ew_cmp_d false ω d L F p q := by
  have pg := (col.function.bound_l px).1
  have qg := (col.function.bound_l qy).1
  refine (col.member_l Z ?_ px qy).symm.trans
    ((raw.edge _ _).trans (and_iff_right pg |>.trans (and_iff_right qg)))
  intro a b ag bg same u ug au
  have na := (raw.node a).mp ag
  have eq := sep.ext_l Z hw base na ((raw.node b).mp bg) (by
    intro r nr
    have rg := (raw.node r).mpr nr
    have tr := same r rg
    rwa [raw.edge,raw.edge,and_iff_right rg,and_iff_right rg,and_iff_right ag,and_iff_right bg] at tr)
  exact (raw.edge _ _).mpr ⟨bg,ug,na.left_l Z eq base hw ((raw.edge _ _).mp au).2.2⟩

theoremₛ Ew_raw_d.subset_l (px qy) : M.MemberSubset x y ↔ Ew_sub_d ω d L F p q := by
  have np := (raw.node p).mp (col.function.bound_l px).1
  have nq := (raw.node q).mp (col.function.bound_l qy).1
  constructor
  · intro sub
    apply sep _ _ np nq
    intro r nr rp
    haveₛ⟨z,_,rz⟩ := col.function.2.1 _ ((raw.node _).mpr nr)
    exact (raw.member_l Z hw base sep col rz qy).mp
      (sub _ ((raw.member_l Z hw base sep col rz px).mpr rp))
  intro imp z zx
  haveₛ⟨r,_,rz⟩ := col.onto _ (col.transitive _ (col.function.bound_l px).2 _ zx)
  exact (raw.member_l Z hw base sep col rz qy).mpr
    (imp.predecessor_l Z base hw np ((raw.member_l Z hw base sep col rz px).mp zx))

theoremₛ Ew_raw_d.equal_l (px qy) : x = y ↔ Ew_cmp_d true ω d L F p q := by
  constructor
  · intro eq
    apply sep.ext_l Z hw base ((raw.node p).mp (col.function.bound_l px).1)
      ((raw.node q).mp (col.function.bound_l qy).1)
    intro r nr
    haveₛ⟨z,_,rz⟩ := col.function.2.1 _ ((raw.node _).mpr nr)
    rw [← raw.member_l Z hw base sep col rz px,← raw.member_l Z hw base sep col rz qy,eq]
  intro h
  have fg {p q x y} (px : Rd_entry_d p x J) (qy : Rd_entry_d q y J)
      (eq : Ew_cmp_d true ω d L F p q) : M.MemberSubset x y := by
    apply (raw.subset_l Z hw base sep col px qy).mpr
    exact ((ew_cmp_iff_l true).mp eq).mono_l fun _ _ same _ _ a b _ mem => same _ _ a b ▸ mem
  exact Z.1.eq_of_same_members x y fun t => ⟨fg px qy h t,fg qy px h.symm_l t⟩

end YesMetaZFC.SetTheory.LargeCardinal
