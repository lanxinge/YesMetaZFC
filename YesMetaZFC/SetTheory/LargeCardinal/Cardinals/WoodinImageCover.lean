import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinLowImage
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.RankCover

/-! # 同一强目标的覆盖窗口位于临界秩像中

搬运 Vκ 的实际历史；已覆盖的低阶段在这份像历史中仍取真实 Vβ。
因此每个窗口对象都由原根方程进入 j(Vκ)，无需预设目标内部幂集正确。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

theorem Wd_closed_strength_d.image_cover_l {ω δ κ L X R A V N S B i κ' K K' : M.Domain}
    (strong : Wd_closed_strength_d hZF ω κ L X R A V N S B i κ')
    (hω : M.IsOmega ω) (rank : V_d I δ X) (limit : M.IsLimitOrdinal δ)
    (rankV : V_d I L V) (rankK : V_d I κ K) (imageK : Rd_entry_d K K' i) :
    M.MemberSubset V K' := by
  obtain_dep ⟨_,_,_,_,map,_,_⟩ := strong.models
  have hkδ := ZF.v_ordinal_height_l hZF rank strong.critical.ordinal strong.critical.source
  obtain_dep ⟨H,F,Q,H',F',_,_,iq,_,_,_,_,cert,read⟩ := ed_hierarchy_l hZF hω rank limit
    strong.embedding strong.transitive hkδ strong.critical.image rankK
  have eq := map.1.1.1.2 K Q K' iq imageK
  subst Q
  have hK'N := map.1.1.output_mem_of_pairMember imageK
  have fn := (cert K' hK'N).2.1
  intro x hx
  obtain_dep ⟨β,P,hβ,hP,sub⟩ := (ZF.v_unfold_l I hZF rankV x).mp hx
  have hPV := ZF.v_mem_l I hZF hP rankV hβ
  have coverP : M.MemberSubset P N := fun y hy => strong.cover y (v_transitive_l I rankV P hPV y hy)
  have edge := read β P (strong.above β hβ) hP coverP
  exact ((cert x (strong.cover x hx)).2.2.2).mpr
    ⟨β,strong.above β hβ,P,(fn.bound_l edge).2,edge,sub⟩

end YesMetaZFC.SetTheory.LargeCardinal
