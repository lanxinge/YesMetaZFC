import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateUniformSection
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFibers

/-! # 任意正次数投射以下的截面族
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R f g P i y r A V n z h D p v α β E B T : M.Domain}
variable {U W σ θ K C : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) (cl : Ra_closed_d B X)
include Z hw oa lx hs cl
variable {kind : Ru_kind M} (prior : Rk_prev_d k ω c X θ E kind)
    (ot : M.IsOrdinal θ) (lev : Rth_level_d k ω c X θ n E σ)
    (lb : M.IsLimitOrdinal β) (ly : Ja_value_d C β V) (ht : Ra_height_d σ V)
    (sub : M.MemberSubset V X)
include prior ot lev lb ly ht sub

/-- 投射层中任意一个小矩形上的本级关系，在源里有一张同时列出
全部截面的函数图。大小界只用在矩形上，不用在定义关系的参数上。 -/
theoremₛ Rk_prev_d.fibers_l (tv : M.mem T V) (dv : M.mem D V)
    {Φ : M.Domain → M.Domain → Prop}
    (test : Ru_def_d hs kind (n := 2) (fun v => Φ (v 0) (v 1))) :
    ∃ f, M.mem f X ∧ Fn0_d D X f ∧
      ∀ i y, Rd_entry_d i y f ↔ M.mem i D ∧ (∀ z, M.mem z y ↔ M.mem z T ∧ Φ z i) := by
  have tr := ja_value_trans_l K lx
  have cv := (ja_value_closed_l K lb.1 ly).1
  haveₛ⟨P,pv,prod⟩ := ja_prod_l k cv tv dv
  haveₛ⟨U,r,g,uv,tu,pu,rs,gv,inj⟩ := ja_earlier_number_l Z hw lb ly ht pv
  haveₛ⟨h,hv,code⟩ := ja_restrict_injection_l Z lb.1 ly gv pv ((ht _).mp rs).1 inj (tu _ pu)
  have key : Rs_def_d hs (n := 3) (fun v => KPair_d M (v 2) (v 0) (v 1)) := by
    exact rs_delta_l Z hs (n := 3) tr envₛ[D] (by rowₛ [sub _ dv])
      (set! (z i p _) ⟪⌜kpair0_m⌝ₚ(p,z,i)⟫) (kpair0_delta_l ..) (by closedₛ)
      (fun _ => kpair0_sat_l Z.1 ..)
  let Ψ := fun p => ∃ i, M.mem i X ∧ ∃ z, M.mem z X ∧ KPair_d M p z i ∧ Φ z i
  have rules := prior.ready.rules_l Z hw oa lx hs cl
  have rel : Ru_def_d hs kind (n := 2) (fun v => Ψ (v 0)) :=
    rules.ex (rules.ex (rules.conj (prior.ready.first_l Z hw oa lx hs (key.reindex_l Fin.castSucc))
      (rules.rename test fun i => i.castSucc.castSucc)))
  haveₛ⟨W,ex,_,_,read⟩ := prior.slice_exists_l Z hw oa lx hs cl ot lev (Φ := fun p _ => Ψ p)
    rel (sub _ dv) (sub _ hv) (sub _ ((ht _).mp rs).1) rs ((co_inj0_iff_l k).mpr code)
  haveₛ⟨f,fx,fn,graph⟩ := ja_fiber_graph_l Z oa lx (sub _ dv) ex
  refine ⟨f,fx,fn,fun i y => (graph _ _).trans (and_congr_right fun id' => ?_)⟩
  refine forall_congr' fun z => iff_congr Iff.rfl ?_
  constructor
  · rintro ⟨p,tag,pe⟩
    haveₛ⟨pp,_,_,_,_,pair,ok⟩ := (read p).mp pe
    haveₛ⟨_,zt,_,_,key'⟩ := (prod p).mp pp
    obtain ⟨rfl,rfl⟩ := I.injective tag pair
    obtain ⟨rfl,rfl⟩ := I.injective tag key'
    exact ⟨zt,ok⟩
  rintro ⟨zt,ok⟩
  haveₛ⟨p,pair⟩ := I.total z i
  exact ⟨p,pair,(read p).mpr ⟨(prod _).mpr ⟨z,zt,i,id',pair⟩,i,tr _ (sub _ dv) _ id',
    z,tr _ (sub _ tv) _ zt,pair,ok⟩⟩

end YesMetaZFC.SetTheory.InnerModel
