import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParameterProgram
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeLast

/-! # 一级定义在本级生成中的使用
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R d P i y A n z t h D q p u v w α E B : M.Domain}
variable {T ρ σ θ K l : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 一级单值定义也能在任一有合法输入的高次语言中使用。
重读默认值的第一项，第二项只需有一份见证。 -/
theoremₛ Rp_gen_d.raise_l (hs : Spred_d I c X B R) (tr : M.TransitiveSet X) (cl : Rd_closed_d X)
    (input : Rg_input_d X D σ w) (wx : M.mem w X)
    (gen : Rp_gen_d ω ρ hs .one p) : Rp_gen_d ω ρ hs (.step θ n D σ) p := by
  intro y yx
  haveₛ⟨P,Px,fin,sub,Φ,test,one⟩ := gen _ yx
  let Ψ := fun z P v => ∃ q, M.mem q X ∧ ∃ t, M.mem t X ∧ KPair_d M v q t ∧ Φ z P q
  have rules := rp_closed_l hs
  have tag : Rp_form_d hs (l := 5) (fun z => KPair_d M (z 4) (z 1) (z 0)) :=
    rp_delta_l Z hs tr (set! (t q _ _ v) ⟪⌜kpair0_m⌝ₚ(v,q,t)⟫)
      (kpair0_delta_l ..) (by closedₛ) (fun _ => kpair0_sat_l Z.1 ..)
  let arg : Fin 3 → Fin 5 := fun i => [2,3,1].get i
  have rel : Rp_form_d hs (l := 3) (fun v => Ψ (v 0) (v 1) (v 2)) :=
    rules.ex (rules.ex (rules.conj tag (rules.rename test arg)))
  refine ⟨P,Px,fin,sub,Ψ,rel,fun z zx => Iff.trans ?_ (one _ zx)⟩
  constructor
  · rintro ⟨v,_,⟨u,_,pair⟩,q,qx,t,_,key,hit⟩
    exact ⟨q,qx,(I.injective key pair).1,hit⟩
  rintro ⟨q,qx,eq,hit⟩
  change q = p at eq
  subst q
  haveₛ⟨v,vx,pair⟩ := cl.pair_l k qx wx
  exact ⟨v,vx,⟨w,input,pair⟩,p,qx,w,wx,pair,hit⟩

/-- 源的一级单值生成在每个实际投射层上都给出相应的本级生成。 -/
theoremₛ Ra_r1_gen_d.top_l (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) (cl : Ra_closed_d B X) {g : Ru_kind M}
    (top : Ru_top_d k ω c X θ d n E ρ g) (px : M.mem p X)
    (gen : Ra_r1_gen_d k ω c X ρ p) : Rp_gen_d ω ρ hs g p := by
  haveₛ⟨_,_,_,lb,lv,height,sub⟩ := top.layer.initial
  have lim := height.nonempty_limit_l Z lb.1 lv ((height _).mp top.layer.wide).1
  have low : M.MemberSubset ρ X := fun _ h => sub _ ((height _).mp h).1
  have first := gen.pure_l Z hw oa lx hs cl lim low px
  cases g with
  | one => exact first
  | step _ _ D σ =>
    haveₛ⟨ht,stage⟩ := top.prior.ready
    have ot := (ht.nonempty_limit_l Z oa lx px).1
    haveₛ⟨T,tx,hit⟩ := stage.layer.theory.unfold_l.2.1.2 _ stage.layer.wide _ px
    haveₛ⟨w,key⟩ := pc_triple_exists_l k ω p T
    have input : Rg_input_d X D σ w := ⟨ω,stage.layer.wide,p,px,T,tx,hit,key⟩
    exact first.raise_l Z hs (ja_value_trans_l K lx) cl.1 input
      (input.mem_l Z cl.1 fun _ h => ((ht _).mp (stage.layer.theory.unfold_l.2.1.sub_l ot _ h)).1)

end YesMetaZFC.SetTheory.InnerModel
