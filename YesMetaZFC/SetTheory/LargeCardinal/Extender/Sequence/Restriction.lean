import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.Owner
import YesMetaZFC.SetTheory.LargeCardinal.Extender.RestrictedEdge

/-! # 在供体的内部后继层上重读扩张子
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y S j d γ P a A V n D F m B L T U W N X' π : M.Domain}
variable {θ K C : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

omit Z in
/-- 两个源在所有有限幂子集上相同，则把给定的索引图限制到小源，
各支撑上的滤子逐项不变，测度图本身也不必更换。 -/
theoremₛ Es_family_d.restrict_l (l : M.Models KP)
    (map : Ra_delta_map_d l X Y j) (seq : Fseq_space_d (kp_pair_l l) ω L S)
    (fam : Es_family_d (kp_pair_l l) j d L S F) (small : Ea_subset_d ω d X V)
    (res : M.IsRestrictionOf (kp_pair_l l) π j V) : Es_family_d (kp_pair_l l) π d L S F := by
  have test {a U} (au : Rd_entry_d a U F) :
      ∃ n D, Fn0_d n L a ∧ Ep_space_d d n D ∧ Ed_filter_d (kp_pair_l l) π a D U := by
    haveₛ⟨as',m,D,fa,sp,meas⟩ := (fam.2.2 _ _).mp au
    haveₛ⟨n,nw,fn⟩ := (seq _).mp as'
    obtain rfl := fa.domain_eq_l l.1 (fn0_of_function_l l fn)
    refine ⟨m,D,fa,sp,fun B => (meas B).trans (and_congr_right fun bd => exists_congr fun C =>
      and_congr_left fun _ => ⟨fun bc => (res.2 _ _).mpr ⟨?_,bc⟩,
        fun bc => ((res.2 _ _).mp bc).2⟩)⟩
    exact small m D B nw sp bd (map.inject.1.input_mem_of_pairMember bc)
  refine ⟨fam.1,fam.2.1,fun a U => ⟨fun au => ⟨(fam.2.2 _ _ |>.mp au).1,test au⟩,?_⟩⟩
  rintro ⟨as',value⟩
  haveₛ⟨B,ab⟩ := (fam.2.1 a).mp as'
  exact es_value_unique_l (kp_pair_l l) l.1 value (test ab) ▸ ab

/-- 在供体算出的 d⁺ 层取限制。得到真正的初等图及临界点，
并且同一测度图仍可直接用于被动层上的全部内部测试。 -/
theoremₛ Eg_record_d.restrict_l (hw : M.IsOmega ω)
    (row : Eg_record_d k ω P L d F X) (og : M.IsOrdinal γ)
    (ln : InnerModel.Ja_value_d P γ N) (acc : Ra_acceptable_d k P γ)
    (inside : M.mem L N) (large : ¬ Ra_number_d d N L) :
    M.mem L γ ∧ M.mem X N ∧ M.mem ω d ∧ Ra_card_d d N ∧
      ∃ θ V W π S, M.IsLimitOrdinal θ ∧ InnerModel.Ja_value_d P θ V ∧
        Ra_agree_d d V N ∧ Eg_edge_d k ω V W π d L F ∧
          Fseq_space_d I ω L S ∧ Es_family_d I π d L S F ∧
          M.mem d θ ∧ Ra_card_d θ N ∧ Ra_local_size_d d θ V ∧ M.MemberSubset V X := by
  haveₛ⟨lg,xn,wd,card,θ,V,lt,_,lv,vx,agree,_,dt,ct,num⟩ := row.owner_l Z hw og ln acc inside large
  haveₛ⟨ol,lx,_,valid⟩ := row.level_l Z
  haveₛ⟨X',Y,j,_,S,lx',_,edge,_,_,_,seq,fam,_⟩ := valid.edge_l Z hw
  obtain rfl := ja_value_unique_l K lx lx'
  have sub := ja_value_trans_l K ln _ xn
  have low : Ra_agree_d d V X :=
    ⟨agree.index,vx,agree.small,fun T tx => agree.power T (sub _ tx)⟩
  haveₛ⟨W,π,res,next,_⟩ := edge.restrict_l Z hw lt.1 lv low
  have pow := low.powers_l Z hw lt.1 lv (ja_value_closed_l K ol lx).1
  exact ⟨lg,xn,wd,card,θ,V,W,π,S,lt,lv,agree,next,seq,
    fam.restrict_l k edge.map seq (fun n D A nw sp ad => (pow n D A nw sp ad).mpr) res,dt,ct,num,vx⟩

end YesMetaZFC.SetTheory.LargeCardinal
