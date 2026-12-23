import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateUniformMinimum

/-! # 最小成功码与核验初段无关
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c S d f i x a b A V n z t h D q p u w α : M.Domain}
variable {β E L T N σ κ θ K O : M.Domain}

variable {g : Ru_kind M} {Φ Ψ : M.Domain → M.Domain → Prop}

def Rk_value_d (X : M.Domain) (Φ : M.Domain → M.Domain → Prop) (a w : M.Domain) : Prop :=
  ∃ i, M.mem i X ∧ ∃ u, M.mem u X ∧ KPair_d M a i u ∧ Φ u w

theoremₛ Rk_success_d.value_l (sx : M.MemberSubset σ X)
    (good : Rk_success_d X D σ Φ Ψ x a w) (zx : M.mem z X) : Rk_value_d X Φ a z ↔ z = w := by
  obtain ⟨_,_,i,is',u,ux,key,val,single,_⟩ := good
  refine ⟨?_,fun h => h.symm ▸ (show Rk_value_d X Φ a w from ⟨i,sx _ is',u,ux,key,val⟩)⟩
  rintro ⟨_,_,_,_,tag,yes⟩
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M key tag
  exact single _ zx yes

theoremₛ Rk_success_d.input_l (good : Rk_success_d X D σ Φ Ψ x a w) : Rg_input_d X D σ w := by
  obtain ⟨_,_,i,is',_,_,_,_,_,q,qx,t,tx,hit,key⟩ := good
  exact ⟨i,is',q,qx,t,tx,hit,key⟩

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (ht : Ra_height_d θ X) (lev : Rth_level_d k ω c X θ n D σ)
    (prior : Rk_prev_d k ω c X θ D g) (xx : M.mem x X)
include Z hw oa lx ht lev prior xx

/-- 全局构造序端延拓每个初段序。比选中者早的码都已经查过，
从而任意两个合格初段选出的码相同。 -/
theoremₛ Rk_pick_d.least_l (ob : M.IsOrdinal β) (ord : Ra_order_value_d A β X L)
    (pick : Rk_pick_d k ω c X A σ g Φ Ψ a x) :
    (∃ w, Rk_success_d X D σ Φ Ψ x a w) ∧
    ∀ b, Rd_entry_d b a L → ∀ w, ¬ Rk_success_d X D σ Φ Ψ x b w := by
  obtain ⟨κ,_,f,_,S,_,V,vx,p,_,T,_,E,_,N,_,O,_,⟨⟨d,od,hv⟩,dom⟩,⟨pair,av,yes,first⟩,data⟩ := pick
  have early := ra_order_inside_l K od ob hv ord vx
  have ot := (ht.nonempty_limit_l Z oa lx xx).1
  have pass {b} (bv : M.mem b V) := data.pass_l Z hw ot lev prior (ra_order_coherence_l K od hv).1
    dom.1 dom.2.1 vx (ja_value_trans_l K lx) xx pair dom.2.2 bv
  refine ⟨(pass av).mp yes,fun b ba w good => ?_⟩
  haveₛ⟨bv,lt⟩ := (early.2 _ _ av).mp ba
  exact first b bv lt ((pass bv).mpr ⟨w,good⟩)

theoremₛ Rk_pick_d.unique_l (ax : M.mem a X) (bx : M.mem b X)
    (pick : Rk_pick_d k ω c X A σ g Φ Ψ a x) (more : Rk_pick_d k ω c X A σ g Φ Ψ b x) : a = b := by
  haveₛ⟨_,L,ob,ord⟩ := ja_order_rep_l Z oa lx
  haveₛ⟨⟨w,hw'⟩,first⟩ := pick.least_l Z hw oa lx ht lev prior xx ob ord
  haveₛ⟨⟨z,hz⟩,second⟩ := more.least_l Z hw oa lx ht lev prior xx ob ord
  have wo := (ra_order_coherence_l K ob ord).2.1
  rcases (wo.linear.2.2 _ ax _ bx).imp_left (Z.1.eq_of_same_members a b) with eq | lt | gt
  · exact eq
  · exact (second _ lt _ hw').elim
  exact (first _ gt _ hz).elim

end YesMetaZFC.SetTheory.InnerModel
