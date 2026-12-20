import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveRegular
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateLocalOperations

/-! # 移位固定缺口和各级无参数运算

低表 x 固定，且恰在 W 的下一层出现。若移位提高 W 的层号，
它的像就包含 x，违背原来 x ∉ W。固定点对有限基及谓词截取封闭，
因此只要 W 固定，所有程序图便逐张固定。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω η B j θ T V a W Y P F n v x y g : M.Domain}
  (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

theoremₛ Ra_delta_map_d.fixed_low_l (m : Ra_delta_map_d k T T g) (xy : Rd_entry_d x y g)
    (vv : Rd_entry_d v v g) (fix : ∀ z, M.mem z v → Rd_entry_d z z g)
    (small : Ra_bounded_d v x) : y = x := by
  rcases small with sub | rel
  · have yv : M.MemberSubset y v := by
      transferₛ from sub via m.delta using [xy,vv] reading Formula.satisfies_subset_iff
    have same z (zv : M.mem z v) : M.mem z x ↔ M.mem z y := by
      transferₛ via m.delta using [fix z zv,xy] reading Formula.satisfies_mem_iff
    exact Z.1.eq_of_same_members y x fun z =>
      ⟨fun zy => (same z (yv z zy)).mpr zy,fun zx => (same z (sub z zx)).mp zx⟩
  apply m.fixed_relation_l Z xy vv fix
  constructor
  · intro p px
    obtain_dep ⟨b,_,c,_,tag⟩ := rel p px
    exact ⟨b,c,tag⟩
  · rintro b c ⟨p,tag,px⟩
    obtain_dep ⟨_,bv,_,cv,tag'⟩ := rel p px
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag tag'
    exact ⟨bv,cv⟩

/-- 非满自嵌入的不动点不必传递。 -/
theoremₛ Ra_fin_map_d.fixed_closed_l {C} (fin : Ra_fin_map_d k T V T V g)
    (cl : Ra_closed_d V T) (read : ∀ x, M.mem x C ↔ Rd_entry_d x x g) : Ra_closed_d V C := by
  have mem x (xc : M.mem x C) := fin.inject.1.input_mem_of_pairMember ((read _).mp xc)
  constructor
  · intro op x y z xc yc zc w val
    have wt := cl.1 op x y z (mem x xc) (mem y yc) (mem z zc) w val
    obtain_dep ⟨u,_,wu⟩ := fin.inject.1.2.2 w wt
    have hit := fin.rud op ((read _).mp xc) ((read _).mp yc) ((read _).mp zc) wu val
    exact (read w).mpr (rd_fun_unique_l Z.1 hit val ▸ wu)
  · intro x xc y cut
    obtain_dep ⟨z,_,yz⟩ := fin.inject.1.2.2 y (cl.2 x (mem x xc) y cut)
    exact (read y).mpr (ra_cut_unique_l Z.1 (fin.cut ((read _).mp xc) yz cut) cut ▸ yz)

variable (gap : Dj_active_gap_d η B θ T V a W Y)
  (m : Dj_base_d k θ T V θ T V g) (oe : M.IsOrdinal η) (fix : ∀ i, M.mem i η → Rd_entry_d i i g)
include gap m oe fix

theoremₛ Dj_active_gap_d.fixed_l : Rd_entry_d W W g := by
  have wt := gap.inside W (ja_step_spec_l K gap.step).2.2
  obtain_dep ⟨b,ob,lt⟩ := m.level
  have cl := ja_value_closed_l K ob lt
  have at' := ra_index_mem_l K gap.ordinal gap.level wt m.trans cl.1
  obtain_dep ⟨d,_,ad⟩ := (m.inject_l Z).1.2.2 a at'
  obtain_dep ⟨Q,_,wq⟩ := (m.inject_l Z).1.2.2 W wt
  obtain_dep ⟨_,_,_,_,sx,sy,map⟩ := m.graph
  obtain ⟨od,lq⟩ := map.level_l I Z sx sy m.trans m.trans cl ad wq gap.ordinal gap.level
  have delta : Ra_delta_map_d k T T g := ⟨m.inject_l Z,fun {_ _} => m.delta_l Z⟩
  rcases KP.ordinal_trichotomy_l k gap.ordinal od with rfl | up | down
  · exact ja_value_unique_l K lq gap.level ▸ wq
  · obtain_dep ⟨v,ve,x,xy,small,out⟩ := gap.new
    obtain_dep ⟨y,_,edge⟩ := delta.inject.1.2.2 x (gap.inside x xy)
    have xx := delta.fixed_low_l Z edge (fix _ ve) (fun z zv => fix z (oe.transitive v ve z zv)) small
    subst y
    have xq := (ja_value_equation_l K lq x).mpr ⟨a,up,W,gap.level,Y,gap.step,xy⟩
    exact (out (gap.old v ve x ((map.mem_l k sx sy edge wq).mpr xq) small)).elim
  · exact (KP.mem_irrefl_d k d (delta.ordinal_le_l Z m.trans ad gap.ordinal d down)).elim

theoremₛ Dj_active_gap_d.program_l (t : Ra_measured_m k ω θ V W Y P)
    (nf : Rd_entry_d n F P) : Rd_entry_d F F g := by
  obtainₛ C,cut := ⟪x ∈ T | rd_entry0_sat_l(x,x,g)⟫
  have read x : M.mem x C ↔ Rd_entry_d x x g :=
    (cut x).trans (and_iff_right_of_imp fun h => (m.inject_l Z).1.input_mem_of_pairMember h)
  obtain_dep ⟨_,ob,lt⟩ := m.level
  obtain_dep ⟨_,_,_,_,sx,sy,map⟩ := m.graph
  have fin := map.fin_map_l k sx sy m.trans m.trans
  have cl := fin.fixed_closed_l Z (ja_value_closed_l K ob lt) read
  exact (read F).mp (t.local_l Z cl ((read _).mpr (gap.fixed_l Z m oe fix)) ((read _).mpr m.move) nf)

end YesMetaZFC.SetTheory.InnerModel
