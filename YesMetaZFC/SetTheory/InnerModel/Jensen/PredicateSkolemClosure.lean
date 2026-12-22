import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMeasuredSkolem
import YesMetaZFC.SetTheory.FinitaryHullCardinal

/-! # 规范壳的有界见证、谓词切取和大小

Skolem 见证只需一个默认参数。壳本身可以不传递，种子集合也只需包含于原层。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω A a X γ L c R H u κ S : M.Domain}

namespace Ra_sw_closed_d
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal a) (lx : Ja_value_d A a X)
    (og : M.IsOrdinal γ) (ord : Ra_order_value_d A γ X L)
    (model : Spred_d I c X A R) (h : Ra_sw_closed_d k ω A X L H) (uh : M.mem u H)
include hw oa lx og ord model h uh

theoremₛ bounded_l {n} (φ : Delta0UnarySchema n) (ρ : Env M n)
    (par : ∀ i, M.mem (ρ.bound i) H) {x} (xx : M.mem x X) (ok : φ.denote ρ x) :
    ∃ y, M.mem y H ∧ φ.denote ρ y := by
  let η : Env (smdl_structure_l I (R := R) model.1.2.1) n :=
    ⟨fun i => ⟨ρ.bound i,h.1 _ (par i)⟩,fun _ => ⟨u,h.1 _ uh⟩⟩
  have read (y : {x // M.mem x X}) :
      Formula.satisfies (η.push y) (pr_base_m φ.code.erase) ↔ φ.denote ρ y.val := by
    rw [pr_base_sat_l I k model (ja_value_trans_l K lx) _ _ φ.delta0,UnarySchema.denote_iff]
    exact Formula.closed_env_l _ φ.code.closed (funext (Fin.cases rfl (fun _ => rfl)))
  obtain_dep ⟨y,yh,sat⟩ := h.host_witness_l Z hw oa lx og ord model (fun _ _ => Iff.rfl) uh
    (.bounded (.pure φ.delta0)) (pr_base_closed_l _ φ.code.closed) η par ⟨⟨x,xx⟩,(read _).mpr ok⟩
  exact ⟨y.val,yh,(read y).mp sat⟩

end Ra_sw_closed_d

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

/-- 只以外部单射控制种子，即可得到同一界内的相对闭集。 -/
theoremₛ ja_small_closed_l (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal I ω κ)
    (oa : M.IsOrdinal a) (lx : Ja_value_d A a X) (sx : M.MemberSubset S X)
    (us : M.mem u S) (sm : M.CardinalLessOrEqual I S κ) :
    ∃ H, M.MemberSubset S H ∧ M.MemberSubset H X ∧ Ra_closed_d A H ∧ M.CardinalLessOrEqual I H κ := by
  obtain_dep ⟨V,cut⟩ := ra_cut_exists_l k A X
  have lv := ja_value_trace_l K oa lx cut
  obtain_dep ⟨e,R,model⟩ := spred_exists_l I Z ⟨u,sx u us⟩ (fun x h => (cut.1 x h).1)
  obtain_dep ⟨γ,L,H,og,ord,h⟩ := ra_sw_hull_exists_l Z oa hw lv sx
  obtain_dep ⟨_,_,_,_,fn,_,_,_,_,_,_,closed⟩ := h.chain_l Z hw og ord
  have cl := (h.2.1.relative_l Z hw oa lv model og ord (h.1 u us)).1
  refine ⟨H,h.1,h.2.1.1,?_,ZFC.fc_hull_bound_l I C hw inf fn inf.2 sm closed⟩
  apply (ra_closed_congr_l (A := V) (B := A) ?_).mp cl
  intro x xh y yx
  exact (ra_cut_iff_l.mp cut y).trans (and_iff_right (ja_value_trans_l K lx x (h.2.1.1 x xh) y yx))

end YesMetaZFC.SetTheory.InnerModel
