import YesMetaZFC.SetTheory.LargeCardinal.Extender.ShiftCoordinates
import YesMetaZFC.SetTheory.LargeCardinal.Extender.GeneratedEdge

/-! # 由实际方块恢复支撑图与正测试 -/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y j d P x a b V D F u B L Q s T U W : M.Domain}
variable {π C τ v y n l δ κ : M.Domain}
variable {D' F' L' Q' j' : M.Domain}

private set_predicate Ew_inter_d / ew_inter_m (D T Q) in M :=
  ⟪∀ x ∈ D, x ∈ T → x ∈ Q⟫

private theoremₛ ew_inter_delta_l {l} (D T Q : Term l) : (ew_inter_m D T Q).IsDelta0 :=
  .forallMem _ (.imp (.mem ..) (.mem ..))

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (src : Eg_edge_d k ω X U j d L F)
    (dst : Eg_edge_d k ω Y V j' δ L' F')
    (map : M.IsSetFunctionFromTo I π X Y) (vert : Ra_delta_map_d k U V τ)
    (sq : ∀ x u y v, Rd_entry_d x u j → Rd_entry_d x y π → Rd_entry_d u v τ → Rd_entry_d y v j')
    (bound : ∀ x y, M.mem x L → Rd_entry_d x y τ → M.mem y L')
include Z hw src dst map vert sq bound

omit src map vert sq bound in
/-- 在新输入域上截取测试。只验证像中落在新输入域的点，允许输入界严格缩小。 -/
theoremₛ Eg_edge_d.restrict_hit_l (nw : M.mem n ω) (ha : Co_inj0_d n L' a)
    (tv : Rd_entry_d T W j') (aw : M.mem a W) :
    ∃ Q, Eg_hit_d F' a Q ∧ M.MemberSubset Q T := by
  have map' := dst.map
  have fn := map'.inject.1
  have ty := fn.input_mem_of_pairMember tv
  haveₛ⟨κ,crit,sub⟩ := dst.critical
  haveₛ⟨D,D',dy,sp,dd,sq⟩ := dst.src.spaces_l Z hw map' crit.image nw
  have cl := dst.src.closed
  haveₛ⟨P,py,diff⟩ := cl.exists_l k .diff dy ty dy
  haveₛ⟨Q,qy,cut⟩ := cl.exists_l k .diff dy py dy
  have qt : M.MemberSubset Q T := by
    intro x xq
    haveₛ⟨xd,xp⟩ := (cut x).mp xq
    exact Classical.byContradiction fun no => xp ((diff x).mpr ⟨xd,no⟩)
  have agree : Ew_inter_d D T Q :=
    fun x xd xt => (cut x).mpr ⟨xd,fun xp => ((diff x).mp xp).2 xt⟩
  chaseₛ [fn] at Q as ⟨Q',_,qq⟩
  have high : Ew_inter_d D' W Q' := by
    transferₛ from agree via map'.delta using [dd,tv,qq,ew_inter_delta_l] reading ew_inter_sat_l
  have ad := (sq a).mpr (ha.1.mono_target_l sub)
  exact ⟨Q,(dst.trace n nw a ha Q qy).mpr
    ⟨fun x xq => (sp x).mp ((cut x).mp xq).1,Q',qq,high a ad aw⟩,qt⟩

/-- 从原始生成边的交换方块恢复测度相容性。支撑图就是上方复制图的限制。
此处连两个输入界的比较都不必预设。 -/
theoremₛ Eg_edge_d.square_push_l :
    ∃ s, Co_inj0_d L L' s ∧ M.IsRestrictionOf I s τ L ∧ Ew_push_d ω L L' F F' π s := by
  haveₛ⟨s,inj,res⟩ := ew_coordinates_l Z vert src.hull.low bound
  refine ⟨s,inj,res,?_⟩
  intro n a b T W nw ha ab tw hit
  have moved := ew_moved_sequence_l Z vert hw src.target src.hull.closed
    src.hull.low (src.hull.low _ src.above) res nw ha.1 ab
  haveₛ⟨_,B,tb,aB⟩ := (src.trace n nw a ha T (map.input_mem_of_pairMember tw)).mp hit
  haveₛ⟨C,_,bc⟩ := vert.inject.1.2.2 _ (src.map.inject.1.output_mem_of_pairMember tb)
  refine dst.restrict_hit_l Z hw nw (ew_move_inj_l k ha inj ab) (sq T B W C tb tw bc) ?_
  transferₛ from aB via vert.delta using [moved,bc] reading Formula.satisfies_mem_iff

end YesMetaZFC.SetTheory.LargeCardinal
