import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateStageTest
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaFibers

/-! # 变动高参数的同时成功判定
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R f i x y a A V n z h D F q p v α β E B : M.Domain}
variable {T U W G N σ κ θ K O C : M.Domain}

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
    (dv : M.mem W U) (graph : Ru_graph_d k ω c X kind F) (fn : Fn0_d W X F)
include lb lu hu ux dv graph

/-- 对一张同级代表图 F，在投射层内的小域 V 上同时制表。
取值 F(i) 可以任意高，只给输入和候选低码组成的矩形编号。 -/
theoremₛ Rk_prev_d.good_family_l (vu : M.mem V U) :
    ∃ G, M.mem G X ∧ Fn0_d W X G ∧ ∀ i O, Rd_entry_d i O G ↔ M.mem i W ∧
      ∀ a, M.mem a O ↔ M.mem a V ∧ ∃ x, M.mem x X ∧ ∃ p, M.mem p X ∧
        Rd_entry_d i x F ∧ KPair_d M p V x ∧ Rk_good_d X Φ Ψ a p := by
  have tr := ja_value_trans_l K lx
  have vx := ux _ vu
  have ot := (ht.nonempty_limit_l Z oa lx vx).1
  have rules := prior.ready.rules_l Z hw oa lx hs cl
  have pair : Rs_def_d hs (n := 4) (fun z => KPair_d M (z 0) V (z 1)) :=
    rs_delta_l Z hs tr envₛ[V] (by rowₛ)
      (set! (p x _ _ V) ⟪⌜kpair0_m⌝ₚ(p,V,x)⟫)
      (kpair0_delta_l ..) (by closedₛ) (fun _ => kpair0_sat_l Z.1 ..)
  have value := rules.rename (prior.ready.entry_l Z hw oa lx hs cl graph)
    (fun i => ([3,1] : List (Fin 4)).get i)
  have test := rules.rename ((prior.ready.pure_rules_l Z hw oa lx hs cl).good_l Z tr name
    (prior.ready.first_l Z hw oa lx hs matrix))
    (fun i => ([2,0] : List (Fin 4)).get i)
  have ask := rules.ex (rules.ex (rules.conj value (rules.conj
    (prior.ready.first_l Z hw oa lx hs pair) test)))
  exact prior.fibers_l Z hw oa lx hs cl ot layer.theory lb lu hu ux vu dv
    (Φ := fun a i => ∃ x, M.mem x X ∧ ∃ p, M.mem p X ∧
      Rd_entry_d i x F ∧ KPair_d M p V x ∧ Rk_good_d X Φ Ψ a p) ask

include fn

/-- 多值检验、候选成员与实际真值三列都和高实参无关。
因此只需把第一列换成上面的整族。 -/
theoremₛ Rk_prev_d.grid_l (vu : M.mem V U) (fx : M.mem f X) (ks : M.mem κ σ) (inj : Co_inj0_d V κ f) :
    ∃ G N E T, M.mem G X ∧ Fn0_d W X G ∧ M.mem N X ∧ M.mem E X ∧ M.mem T X ∧
      ∀ i x O, Rd_entry_d i x F → Rd_entry_d i O G →
        ∃ p, KPair_d M p V x ∧ Rk_data_d k ω c X σ kind Φ Ψ O N E T V p f κ := by
  have vx := ux _ vu
  haveₛ⟨G,gx,fg,read⟩ := prior.good_family_l Z hw oa lx hs cl ht layer name matrix lb lu hu ux dv graph vu
  haveₛ⟨_,N,E,T,_,nx,ex,tx,_,many,mem,truth⟩ :=
    prior.data_exists_l Z hw oa lx hs cl name matrix ht layer vx fx ks inj
  refine ⟨G,N,E,T,gx,fg,nx,ex,tx,fun i x O ix io => ?_⟩
  have xx := (fn.bound_l ix).2
  haveₛ⟨p,px,key⟩ := cl.1.pair_l k vx xx
  refine ⟨p,key,⟨ks,inj,fun a => ((read i O).mp io).2 a |>.trans
    (and_congr_right fun _ => ⟨?_,fun h => ⟨x,xx,p,px,ix,key,h⟩⟩)⟩,many,mem,truth⟩
  rintro ⟨y,_,q,_,iy,tag,good⟩
  obtain rfl := (fn0_function_l k fn).1.2 _ _ _ ix iy
  exact I.unique tag key ▸ good

end YesMetaZFC.SetTheory.InnerModel
