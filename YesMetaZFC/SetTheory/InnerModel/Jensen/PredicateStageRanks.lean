import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateStageHistory
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateStageLabels
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFiniteNumber

/-! # 低域上阶段真例的实际序数标记
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R j f i x y a δ A V n h D v α β B L T U : M.Domain}
variable {W σ I₀ θ K C : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {kind : Ru_kind M} {Φ Ψ : M.Domain → M.Domain → Prop}
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) (cl : Ra_closed_d B X)
    (ht : Ra_height_d θ X) (layer : Rg_level_d k ω c X θ n D σ)
    (prior : Rk_prev_d k ω c X θ D kind)
    (name : Ru_def_d hs kind (n := 2) (fun v => Φ (v 0) (v 1)))
    (matrix : Rs_def_d hs (n := 2) (fun v => Ψ (v 0) (v 1)))
include Z hw oa lx hs cl ht layer prior name matrix
variable (lb : M.IsLimitOrdinal β) (lu : Ja_value_d C β U)
    (hu : Ra_height_d σ U) (ux : M.MemberSubset U X)
    (dv : M.mem W U)
include lb lu hu ux dv

/-- 在任意低域 W 上，同时取得截至 δ 的真例集和每个真例的首次成功阶段。
标签的比较针对完整的成功关系，不依赖于后续是否还有新真例。 -/
theoremₛ Rk_prev_d.ranks_l (ds : M.mem δ σ) :
    ∃ T V f, M.mem T X ∧ M.mem V X ∧ M.mem f X ∧
      (∀ x, M.mem x T ↔ M.mem x W ∧ Rst_seen_d k ω X D σ Φ Ψ δ x) ∧
      Rst_ranks_d k ω X D σ Φ Ψ T V f := by
  have tr := ja_value_trans_l K lx
  have wx := ux _ dv
  have dx := ux _ ((hu _).mp ds).1
  have lim := hu.nonempty_limit_l Z lb.1 lu ((hu _).mp ds).1
  haveₛ⟨I₀,ix,inc,fixed⟩ := ja_inclusion_l Z oa lx wx wx (fun _ h => h)
  have graph := prior.ready.internal_l Z hw oa lx hs cl ix
  have fn := fn0_of_function_l k (inc.1.mono_target_l I (tr _ wx))
  haveₛ⟨L,le,record⟩ := prior.history_l Z hw oa lx hs cl ht layer name matrix lb lu hu ux dv graph fn ds
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ set! (x δ L) ⟪⌜rd_entry0_m⌝ₚ(δ,x,L)⟫
    delta0 := deltaₛ rd_entry0_delta_l .. }
  let env := envₛ[δ,L]
  have sat x : φ.toUnarySchema.denote env x ↔ Rd_entry_d δ x L := readₛ rd_entry0_sat_l Z.1 ..
  haveₛ⟨T,tx,sep⟩ := ja_separation_l Z oa lx wx φ env (by rowₛ)
  have member x : M.mem x T ↔ M.mem x W ∧ Rd_entry_d δ x L :=
    (sep x).trans (and_congr Iff.rfl (sat x))
  obtainₛ V,succ := ⟪succₛ(δ)⟫
  have vs := oc_succ_in_lim_l k lim ds succ
  have vx := rd_succ_closed_l k cl.1 dx succ
  have ov := lim.1.mem vs
  haveₛ⟨f,fx,tags,read⟩ := rst_first_l Z oa lx tx vx ov le
    (fun x h => ⟨δ,succ.predecessor_mem,((member _).mp h).2⟩)
  have law {x i} (xt : M.mem x T) (iv : M.mem i V) :=
    record x x (fixed x ((member _).mp xt).1) i
      (((succ i).mp iv).imp_right (Z.1.eq_of_same_members _ _))
  refine ⟨T,V,f,tx,vx,fx,fun x => (member x).trans (and_congr_right fun xw =>
    record x x (fixed _ xw) δ (.inr rfl)),ov,tags,?_⟩
  intro x y xt yt lt i iv fi j jv fj
  haveₛ⟨_,_,_,first⟩ := (read _ _).mp fi
  have seen := (law yt jv).mp ((read _ _).mp fj).2.2.1
  haveₛ⟨a,aj,hit⟩ := lt.down_l Z lim.1 (lim.1.transitive _ vs _ jv) seen
  have av := ov.transitive _ jv _ aj
  rcases KP.ordinal_trichotomy_l k (ov.mem iv) (ov.mem av) with eq | h | h
  · exact eq.symm ▸ aj
  · exact (ov.mem jv).transitive _ aj _ h
  exact (first _ h ((law xt av).mpr hit)).elim

end YesMetaZFC.SetTheory.InnerModel
