import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateUniformEvaluation
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateUniformQuery

/-! # 在下一行判定任意名字的单值性
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R i y a A n z t h D p u v w α η B Q σ : M.Domain}
variable {θ K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (ht : Ra_height_d θ X) (hs : Spred_d I c X B R) (cl : Ra_closed_d B X)
    (layer : Rg_level_d k ω c X θ n D σ) {g : Ru_kind M}
    (prior : Rk_prev_d k ω c X θ D g) {Φ : M.Domain → M.Domain → Prop}
    (test : Ru_def_d hs g (n := 2) (fun v => Φ (v 0) (v 1)))
include Z hw oa lx hs cl layer prior test

/-- 到下一行只需问一次“这个名字有两个值吗”。把名字放到可变参数中，
编号始终取零，因而不需要把名字本身编号到投射以下。 -/
private theoremₛ rk_unique_l :
    Rg_def_d hs D σ (n := 2) (fun v => ¬ Rk_many_d X Φ (v 0) (v 1)) := by
  have tr := ja_value_trans_l K lx
  haveₛ⟨_,_,_,_,_,height,sub⟩ := layer.initial
  have wx := sub _ ((height _).mp layer.wide).1
  have wx' := tr ω wx
  haveₛ⟨z,_,zw⟩ := hw.1.1
  have zx := wx' _ zw
  have many := (prior.ready.pure_rules_l Z hw oa lx hs cl).many_l Z tr test
  have swap := (prior.ready.rules_l Z hw oa lx hs cl).rename many
    (fun i => ([1,0] : List (Fin 2)).get i)
  haveₛ⟨a,t,ax,tx,read⟩ := prior.query_l Z hw oa lx hs cl
    (Φ := fun i y => Rk_many_d X Φ y i) swap
  have ask : Rs_def_d hs (n := 5) (fun v => KPair_d M (v 0) a (v 3) ∧
      Rd_triple_d (v 2) ω (v 0) (v 1) ∧ ¬ Rd_entry_d z t (v 1)) := by
    refine rs_delta_l Z hs tr envₛ[a,ω,z,t] (by rowₛ)
      (set! (p Q w u _ a ω z t) ⟪⌜kpair0_m⌝ₚ(p,a,u) ∧ ⌜rd_triple0_m⌝ₚ(w,ω,p,Q) ∧
        ¬ ⌜rd_entry0_m⌝ₚ(z,t,Q)⟫)
      (.conj (kpair0_delta_l ..) (.conj (rd_triple0_delta_l ..) (.neg (rd_entry0_delta_l ..))))
      (by closedₛ) ?_
    intro η
    simp only [Formula.satisfies_conj_iff,Formula.satisfies_neg_iff,kpair0_sat_l Z.1,
      rd_triple0_sat_l Z.1,rd_entry0_sat_l Z.1]
    rfl
  refine ⟨_,ask.exists_l.exists_l,fun v inside => ⟨?_,?_⟩⟩
  · intro no
    haveₛ⟨p,px,key⟩ := cl.1.pair_l k ax (inside 0)
    haveₛ⟨Q,qx,hit⟩ := layer.theory.unfold_l.2.1.2 _ layer.wide _ px
    haveₛ⟨w,tag⟩ := pc_triple_exists_l k ω p Q
    exact ⟨w,⟨ω,layer.wide,p,px,Q,qx,hit,tag⟩,Q,qx,p,px,key,tag,
      fun yes => no ((read _ (inside 0) _ key _ _ (hw.isOrdinal k) wx' hit _ zw).mp yes)⟩
  rintro ⟨w,⟨_,_,_,_,_,_,hit,tag⟩,Q,_,p,_,key,tag',no⟩
  obtain ⟨rfl,rfl,rfl⟩ := tag.unique_l tag'
  exact fun yes => no ((read _ (inside 0) _ key _ _ (hw.isOrdinal k) wx' hit _ zw).mpr yes)

include ht

theoremₛ Rk_prev_d.single_l :
    Rg_def_d hs D σ (n := 2) (fun v => ∀ y, M.mem y X → (Φ (v 0) y ↔ y = v 1)) := by
  have yes := prior.raise_l Z hw oa lx hs cl layer test
  have no := rk_unique_l Z hw oa lx hs cl layer prior test
  refine (yes.and_l Z hw oa lx ht hs cl layer no).congr_l fun v inside => ⟨?_,?_⟩
  · rintro ⟨hit,one⟩ y yx
    exact ⟨fun h => Classical.byContradiction fun ne => one ⟨v 1,inside 1,y,yx,ne,hit,h⟩,
      fun eq => eq.symm ▸ hit⟩
  intro one
  refine ⟨(one _ (inside 1)).mpr rfl,?_⟩
  rintro ⟨w,wx,y,yx,ne,left,right⟩
  exact ne (((one y yx).mp right).trans ((one w wx).mp left).symm)

end YesMetaZFC.SetTheory.InnerModel
