import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateStageTest

/-! # 一次整表查询同时允许两种阶段判决
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R S f x a A V n h D p v α β η E B T U : M.Domain}
variable {N σ κ θ K O l : M.Domain}

/-- 在给定域对一对输入和阶段作出肯定或否定判决。表的正确性由一份
本级查询认证，所有否定都在有界域内。 -/
def Rst_state_d (l : M.Models KP) (ω c X σ : M.Domain) (g : Ru_kind M)
    (Φ Ψ : M.Domain → M.Domain → Prop) (o : Bool) (η x : M.Domain) : Prop :=
  ∃ κ, M.mem κ X ∧ ∃ f, M.mem f X ∧ ∃ V, M.mem V X ∧ ∃ p, M.mem p X ∧
  ∃ T, M.mem T X ∧ ∃ E, M.mem E X ∧ ∃ N, M.mem N X ∧ ∃ O, M.mem O X ∧
    (M.TransitiveSet V ∧ Rk_domain_d ω V κ ∧ M.mem η V ∧ M.IsOrdinal η ∧ KPair_d M p V x) ∧
    (if o then Rst_check_d ω O N E T V η else ¬ Rst_check_d ω O N E T V η) ∧
    Rk_data_d l ω c X σ g Φ Ψ O N E T V p f κ

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {g : Ru_kind M} {Φ Ψ : M.Domain → M.Domain → Prop}
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) (cl : Ra_closed_d B X)
    (ht : Ra_height_d θ X) (layer : Rg_level_d k ω c X θ n D σ)
    (prior : Rk_prev_d k ω c X θ D g)
    (name : Ru_def_d hs g (n := 2) (fun v => Φ (v 0) (v 1)))
    (matrix : Rs_def_d hs (n := 2) (fun v => Ψ (v 0) (v 1)))
include Z hw oa lx hs cl ht layer prior name matrix

theoremₛ Rk_prev_d.state_l (o : Bool) (xx : M.mem x X) :
    Rst_state_d k ω c X σ g Φ Ψ o η x ↔
      M.mem η σ ∧ (if o then Rst_seen_d k ω X D σ Φ Ψ η x else ¬ Rst_seen_d k ω X D σ Φ Ψ η x) := by
  have tr := ja_value_trans_l K lx
  have ot := (ht.nonempty_limit_l Z oa lx xx).1
  have os := layer.theory.unfold_l.2.1.ordinal_l ot
  constructor
  · rintro ⟨κ,_,f,_,V,vx,p,_,T,_,E,_,N,_,O,_,⟨tv,dom,ev,oe,pair⟩,test,data⟩
    have eq := data.stage_l Z hw ot layer.theory prior tv dom vx tr xx pair (tv _ ev)
    exact ⟨os.transitive _ data.1.1 _ (dom.2.2 η ev oe),by rwa [← eq]⟩
  rintro ⟨es,yes⟩
  haveₛ⟨B,β,U,lb,lu,hu,ux⟩ := layer.initial
  haveₛ⟨V,S,κ,f,vu,_,ks,fu,ev,⟨a,ord,lv⟩,dom,inj⟩ :=
    rk_domain_l Z hw lb.1 lu lb lu hu (fun _ h => h) ((hu _).mp es).1
  have vx := ux _ vu
  have tv := (ra_order_coherence_l K ord lv).1
  haveₛ⟨p,px,pair⟩ := cl.1.pair_l k vx xx
  haveₛ⟨O,N,E,T,ox,nx,ex,tx,data⟩ := prior.data_exists_l Z hw oa lx hs cl name matrix ht layer
    px (ux _ fu) ks inj
  have eq := data.stage_l Z hw ot layer.theory prior tv dom vx tr xx pair (tv _ ev)
  exact ⟨κ,ux _ ((hu _).mp ks).1,f,ux _ fu,V,vx,p,px,T,tx,E,ex,N,nx,O,ox,
    ⟨tv,dom,ev,os.mem es,pair⟩,by rwa [eq],data⟩

end YesMetaZFC.SetTheory.InnerModel
