import YesMetaZFC.SetTheory.LargeCardinal.Extender.ActiveSuccessor
import YesMetaZFC.SetTheory.LargeCardinal.Extender.IndexedFragments
import YesMetaZFC.Model.SetTheory.Internal.BoundedUpdate

/-! # 接行后继收集整份有界支撑片段

对每个低测试 x 分别读取原活动谓词的成功包。整个旧载体在后继中
已是集合，故所有证人可以在同一次有界分离中搜索。测试池用 J_b 本身。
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

variable {U W ξ ζ : M.Domain}

variable (o : Extensional M) in
private set_predicate Eg_full_code_d / eg_full_code_m (ω X V H ζ w) in M using o :=
  ⟪∃ n ∈ ω, ∃ a ∈ X, Co_inj0_d(n,ζ,a) ∧ ∃ x ∈ V, kpair0_sat_l(w,a,x) ∧
    ∃ t ∈ X, ∃ i ∈ X, ∃ j ∈ X, Se_quad_d(t,i,j,a,x) ∧ ∃ q ∈ H, ra_tag_sat_l[1] (X,q,t)⟫

private theoremₛ eg_full_code_delta_l {n} (ω X V H ζ w : Term n) :
    (eg_full_code_m ω X V H ζ w).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (co_inj0_delta_l ..) (.existsMem _ (.conj (kpair0_delta_l ..)
    (.existsMem _ (.existsMem _ (.existsMem _ (.conj (se_quad_delta_l ..)
      (.existsMem _ (.existsMem _ (.conj (num0_delta_l ..) (kpair0_delta_l ..))))))))))))

include Z in
theoremₛ Eg_active_d.full_l (hw : M.IsOmega ω) (ob : M.IsOrdinal β)
    (lx : InnerModel.Ja_value_d A β X) (ht : Ra_height_d β X) (wx : M.mem ω X)
    (bb : M.mem b β) (lv : InnerModel.Ja_value_d A b V)
    (trace : Eg_trace_d ω d β X j F)
    (star : ∀ n, M.mem n ω → ∀ a, Co_inj0_d n β a → ∀ x, M.mem x V → Eg_arity_d d n x →
      (Eg_hit_d F a x ↔ ∃ ξ γ, Eg_star_d ω A A d b χ β F ξ γ a x))
    (act : Eg_active_d ω A X d b χ β F H) (app : Ra_append_d X H β P) (step : Ja_step_d P X T)
    (zb : M.mem ζ β) : ∃ R, M.mem R T ∧ Eg_piece_d ω ζ F V R := by
  have lp := act.level_l Z ob lx ht app
  have out : ¬ M.mem β X := fun h => KP.mem_irrefl_d k β ((ht β).mpr ⟨h,ob⟩)
  have hx : M.MemberSubset H X := fun q h => ((act q).mp h).1
  have hT := app.mem_l Z out act.tags_l ob lp ht hx step
  obtain_dep ⟨α,oa,ba⟩ := KP.ordinal_successor_l k ob
  obtain_dep ⟨U,lu⟩ := ja_value_exists_l K P α
  obtain rfl := ja_step_unique_l K step (ja_successor_l K ob ba lp lu)
  have ⟨_,sub,xt⟩ := ja_step_spec_l K step
  have tr := ja_value_trans_l K lx
  have cl := (ja_value_closed_l K ob lx).1
  have vx := ja_value_mem_l K bb lv lx
  have zx := ((ht ζ).mp zb).1
  let φ : Delta0UnarySchema 5 := {
    code := closedₛ eg_full_code_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest
    delta0 := deltaₛ eg_full_code_delta_l .. }
  let η : Env M 5 := ⟨fun i => [ω,X,V,H,ζ].get i,fun _ => X⟩
  have sat w : φ.toUnarySchema.denote η w ↔ Eg_full_code_d ω X V H ζ w := readₛ eg_full_code_sat_l Z.1 ..
  obtain_dep ⟨R,rt,read⟩ := ja_separation_l Z oa lu xt φ η
    (Fin.cases (sub _ wx) (Fin.cases xt (Fin.cases (sub _ vx)
      (Fin.cases hT (Fin.cases (sub _ zx) (fun i => i.elim0))))))
  refine ⟨R,rt,fun w => (read w).trans ⟨?_,?_⟩⟩
  · rintro ⟨_,yes⟩
    obtain_dep ⟨n,nw,a,_,inj,x,xv,ax,t,tx,i,_,l,_,code,q,qh,tag⟩ := (sat w).mp yes
    have hit := (act.star_l k (hx _ qh) tx tag tr (se_quad_l.mp code)).mp qh
    obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,good⟩ := hit
    exact ⟨n,nw,a,inj,x,xv,ax,good⟩
  · rintro ⟨n,nw,a,inj,x,xv,ax,hit⟩
    have fn := (co_inj0_iff_l k).mp inj
    have ab := (co_inj0_iff_l k).mpr ⟨fn.1.mono_target_l I (ob.transitive ζ zb),fn.2⟩
    have xx := tr _ vx _ xv
    have aX := rd_finite_seq_mem_l Z hw cl wx nw (fn.1.mono_target_l I (tr _ zx))
    have arity := ((trace n nw a ab x xx).mp hit).1
    obtain_dep ⟨i,l,part⟩ := (star n nw a ab x xv arity).mp hit
    have ix := ((ht i).mp (ob.transitive b bb i part.2.1)).1
    have ll := ((ht l).mp part.2.2.1).1
    obtain_dep ⟨v,vX,pair⟩ := cl.pair_l k aX xx
    obtain_dep ⟨t,trip⟩ := pc_triple_exists_l k i l v
    have code : Rd_quad_d t i l a x := ⟨v,pair,trip⟩
    have tx := cl .triple i l v ix ll vX t (rd_triple_value_l Z.1 trip)
    obtain_dep ⟨q,qx,tag⟩ := cl.tag_l k 1 tx
    have qh := (act.star_l k qx tx tag tr code).mpr part
    exact ⟨cl .opair a x a aX xx aX w (rd_opair_value_l Z.1 ax),
      (sat w).mpr ⟨n,nw,a,aX,inj,x,xv,ax,t,tx,i,ix,l,ll,se_quad_l.mpr code,q,qh,tag⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal
