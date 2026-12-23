import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaFibers

/-! # 正次数图的有界截取
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R f g x y A V n z t D u v α β E B T σ θ : M.Domain}
variable {K C : M.Domain}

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

/-- 正次数图在低矩形上截取逐点交。整张原图可以在层外，
而 t ↦ f(t) ∩ C 的图已是层内集合。 -/
theoremₛ Rk_prev_d.intersections_l (dv : M.mem D V) (tv : M.mem T V)
    (af : Ru_graph_d k ω c X kind f) (ff : Fn0_d D X f) :
    ∃ g, M.mem g X ∧ Fn0_d D X g ∧ ∀ t x y, Rd_entry_d t x f → Rd_entry_d t y g →
      ∀ z, M.mem z y ↔ M.mem z T ∧ M.mem z x := by
  let Φ := fun z t => ∃ x, M.mem x X ∧ M.mem z x ∧ Rd_entry_d t x f
  have test : Ru_def_d hs kind (n := 2) (fun v => Φ (v 0) (v 1)) := by
    have mem : Rs_def_d hs (n := 3) (fun v => M.mem (v 1) (v 0)) :=
      rs_delta_l Z hs (n := 3) (ja_value_trans_l K lx) envₛ[D] (by rowₛ [sub _ dv])
        (set! (x z _ _) ⟪z ∈ x⟫) (.mem ..) (by closedₛ) (fun _ => Iff.rfl)
    have rules := prior.ready.rules_l Z hw oa lx hs cl
    have rel := rules.rename (prior.ready.entry_l Z hw oa lx hs cl af) (Fin.cases (2 : Fin 3) (fun _ => 0))
    exact rules.ex (rules.conj (prior.ready.first_l Z hw oa lx hs mem) rel)
  haveₛ⟨g,gx,fn,read⟩ := prior.fibers_l Z hw oa lx hs cl ot lev lb ly ht sub tv dv (Φ := Φ) test
  refine ⟨g,gx,fn,fun t x y tx ty z => (((read _ _).mp ty).2 z).trans (and_congr_right fun _ => ?_)⟩
  exact ⟨fun ⟨u,_,zu,tu⟩ => (fn0_function_l k ff).1.2 _ _ _ tu tx ▸ zu,
    fun zx => ⟨x,(ff.bound_l tx).2,zx,tx⟩⟩

end YesMetaZFC.SetTheory.InnerModel
