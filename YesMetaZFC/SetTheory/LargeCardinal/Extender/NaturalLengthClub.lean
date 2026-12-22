import YesMetaZFC.SetTheory.LargeCardinal.Extender.GeneratedFragment
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrdinalLayer
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaProjection
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHighHull

/-! # 旧高度恰为自然长度

若没有短 club，首个缺失级只能是第零行。其失败给出的旧集合 Y 已在
较早层中，故 Y 所见的所有支撑被同一个 δ 界住。此后任何完整限制片
若属于原始载体，截回 Y 就会恢复缺失的集合。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω X Y c e R S j d d' γ γ' f f' g g' P P' i x y a b r δ : M.Domain}
variable {A V n z t h H D D' F F' q p u v w : M.Domain}
variable {α β η χ μ l m u' v' w' E E' B B' C J L Q s T c' r : M.Domain}

variable {U W κ ν ρ : M.Domain}

include Z in
theoremₛ Eg_piece_d.local_l (lim : M.IsLimitOrdinal χ) (lu : InnerModel.Ja_value_d A χ U)
    (ht : Ra_height_d χ U) (piece : Eg_piece_d ω χ F V R) (yu : M.mem Y U) :
    ∃ δ, M.mem δ χ ∧ ∀ γ, M.mem γ χ → M.MemberSubset δ γ →
      ∀ P, Eg_piece_d ω γ F V P → ∀ p, M.mem p Y → (M.mem p R ↔ M.mem p P) := by
  obtain_dep ⟨δ,W,dc,_,⟨_,_,lw,height⟩,yw,_⟩ := ja_layer_pair_l Z lim lu ht yu yu
  have tr := ja_value_trans_l K lw
  refine ⟨δ,dc,?_⟩
  intro γ gc dg P small p py
  constructor
  · intro pr
    obtain_dep ⟨n,nw,a,inj,x,xv,tag,hit⟩ := (piece p).mp pr
    have aw := (tag.mem_l M tr (tr Y yw p py)).1
    have fn := (co_inj0_iff_l k).mp inj
    refine (small p).mpr ⟨n,nw,a,(co_inj0_iff_l k).mpr ⟨⟨fn.1.1,fn.1.2.1,?_⟩,fn.2⟩,x,xv,tag,hit⟩
    intro i ni
    obtain_dep ⟨z,zc,iz⟩ := fn.1.2.2 i ni
    have zw := (rd_entry_transitive_l tr aw iz).2
    exact ⟨z,dg z ((height z).mpr ⟨zw,lim.1.mem zc⟩),iz⟩
  · intro pp
    obtain_dep ⟨n,nw,a,inj,x,xv,tag,hit⟩ := (small p).mp pp
    have fn := (co_inj0_iff_l k).mp inj
    exact (piece p).mpr ⟨n,nw,a,(co_inj0_iff_l k).mpr
      ⟨fn.1.mono_target_l I (lim.1.transitive _ gc),fn.2⟩,x,xv,tag,hit⟩

theoremₛ Eg_piece_d.club_or_absent_l (hw : M.IsOmega ω)
    (lim : M.IsLimitOrdinal χ) (lu : InnerModel.Ja_value_d A χ U) (ht : Ra_height_d χ U)
    (kc : M.mem κ χ) (num : Ra_local_size_d κ χ U)
    (s : Ra_power_cut_d A χ U κ β X) (piece : Eg_piece_d ω χ F V R)
    (hs : Spred_d I c U R S) (drop : Rth_drop_d k ω c U χ κ n D ρ) :
    (∃ J, Ra_approach_d k κ χ U J) ∨
      (Num_d 0 n ∧ ∃ δ, M.mem δ χ ∧ ∀ γ, M.mem γ χ → M.MemberSubset δ γ →
        ∀ P, Eg_piece_d ω γ F V P → ¬ M.mem P X) := by
  rcases drop.club_or_cut_l Z hw hs lim lu ht kc num with club | ⟨zero,Y,yu,Q,cut,out⟩
  · exact .inl club
  obtain_dep ⟨δ,dc,agree⟩ := piece.local_l Z lim lu ht yu
  obtain_dep ⟨T,f,_,tr,yt,fu,fn⟩ := ja_container_l Z hw lim lu ht kc num yu
  have ux := ja_value_mono_l K s.above lu s.level
  have cl := (ja_value_closed_l K s.ordinal s.level).1
  refine .inr ⟨zero,δ,dc,?_⟩
  intro γ gc dg P low px
  have cap : Ra_cut_d P Y Q := ra_cut_iff_l.mpr fun p =>
    (ra_cut_iff_l.mp cut p).trans (and_congr_right (agree γ gc dg P low p))
  have qx := (cl.with_pred_l k px).2 _ (ux Y yu) Q cap
  exact out (s.subset_l Z lim.1 lu ((ht κ).mp kc).1 fu fn qx
    (fun p pq => tr Y yt p ((ra_cut_iff_l.mp cut p).mp pq).1))

end YesMetaZFC.SetTheory.LargeCardinal
