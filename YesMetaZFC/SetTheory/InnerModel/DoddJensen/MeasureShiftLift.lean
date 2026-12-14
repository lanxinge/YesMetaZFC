import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureShiftSupport
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderPresentation

/-! # 实际历史上每个尾段移位的复制图
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ X U α L Q G K V o c R δ Y W d T j N B : M.Domain}
  (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
open Ideal

variable (l : M.Models KP) in
/-- 在根像上不动，临界点按指标移位。 -/
set_predicate Dj_seed_shift_d / dj_seed_shift_m (δ Y W B N f g) in M using l, l.1 :=
  ⟪Ra_fin_map0_d(Y,W,Y,W,g) ∧ rd_entry0_sat_l(δ,δ,g) ∧ (∀ x ∈ B, rd_entry0_sat_l(x,x,g)) ∧
    ∀ i j x y, rd_entry0_sat_l(i,j,f) → rd_entry0_sat_l(i,x,N) → rd_entry0_sat_l(j,y,N) →
      rd_entry0_sat_l(x,y,g)⟫

namespace Dj_history_d
variable (h : Dj_history_d k κ X U α L Q G K V)
  (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x o)
  (so : Dj_at_d Q K V o κ X U c R) (top : Dj_at_d Q K V δ δ Y W d T)
  (oj : It_map_d G o δ j)
include h top

variable (ux : M.MemberSubset U X) (suc : M.SuccessorOf α δ) (reg : M.IsRegularCardinal I δ)
  (rn : M.IsRestrictionOf I N K δ) (ran : M.IsRangeOf I B j)
include ux suc reg rn ran zero so oj

theoremₛ seed_shift_l {i l f} (s : Ot_shift_d I δ i l f) :
    ∃ g, Dj_seed_shift_d k δ Y W B N f g := by
  have il := s.1
  have ld := s.2.1
  have od := reg.isCardinal.1
  have id' := od.transitive l ld i il
  have oa := h.diagram.order.ordinal
  have da := suc.predecessor_mem
  have ia := oa.transitive δ da i id'
  have oi := (oa.compare_eq_l Z.1 ((h.index_domain o).mpr ⟨κ,so.1⟩) ia).imp_right
    (fun t => t.resolve_right (zero i))
  obtain_dep ⟨a,A,P,c₁,R₁,si⟩ := h.at_l ia
  obtain_dep ⟨b,B',Q',c₂,R₂,sl⟩ := h.at_l (oa.transitive δ da l ld)
  obtain_dep ⟨p,op⟩ := h.map_l ((h.index_domain o).mpr ⟨κ,so.1⟩) ia oi
  obtain_dep ⟨q,iq⟩ := h.map_l ia da (.inr id')
  obtain_dep ⟨f',u,v,r,left,right,du,dv,edges⟩ := ot_gap_reindex_l I Z reg il ld suc
  obtain rfl := s.unique_l I Z od r
  obtain_dep ⟨g,base,fixed,seeds⟩ := h.copy_tail_l Z ux si sl top il ld left right du dv iq
  obtain_dep ⟨_,_,_,_,src,dst,map⟩ := base.graph
  refine ⟨g, (ra_fin_map_iff_l k).mpr (map.fin_map_l k src dst base.trans base.trans), base.move, ?_, ?_⟩
  · intro y yb
    obtain_dep ⟨x,xy⟩ := (ran y).mp yb
    obtain_dep ⟨t,ta,xt⟩ := (h.arrow_function_l op so si).2.2 x
      ((h.arrow_function_l oj so top).input_mem_of_pairMember xy)
    obtain_dep ⟨z,_,tz⟩ := (h.arrow_function_l iq si top).2.2 t ta
    have eq := (h.arrow_function_l oj so top).1.2 x z y (h.diagram.comp o i δ p q j op iq oj x t z xt tz) xy
    exact eq ▸ fixed t z tz
  · intro x y l' r' xy xl yr
    obtain ⟨xd,xp⟩ := (rn.2 x l').mp xl
    have yq := ((rn.2 y r').mp yr).2
    by_cases gt : M.mem x i
    · have eq := (s.map_l I).1.2 x y x xy (s.fix_l I gt)
      subst y
      obtain rfl := h.index_function.2 x l' r' xp yq
      exact fixed _ _ (h.fixed_l Z iq si.1 (h.index_lt_l Z gt xp si.1))
    have le := (od.compare_eq_l Z.1 id' xd).imp_right (fun t => t.resolve_right gt)
    obtain_dep ⟨m,mx⟩ := (left.range x).mpr ⟨oa.transitive δ da x xd,le⟩
    obtain_dep ⟨t,_,mt⟩ := right.inject.1.2.2 m (left.inject.1.input_mem_of_pairMember mx)
    have md := (left.order _ _ _ _ mx du).mpr xd
    have ty := (s.map_l I).1.2 _ _ _ (edges _ _ _ md mx mt) xy
    exact seeds m x t l' r' md mx mt xp (ty.symm ▸ yq)

end Dj_history_d

end YesMetaZFC.SetTheory.InnerModel
