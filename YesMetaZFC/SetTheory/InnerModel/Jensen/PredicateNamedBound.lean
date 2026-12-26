import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateNamedRequest
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicatePartialBound

/-! # 用局部成功见证推出短 club -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R j g i b A h D p α β E B Q U G : M.Domain}
variable {ρ σ ν θ K C τ v y n l δ κ : M.Domain}

variable (l : M.Models KP) in
/-- 对不同的输出，可以使用不同的程序和不同的理论输入。
只固定本行参数 p 和前行命名参数 h。 -/
set_predicate Rpi_reach_d / rpi_reach_m (ω c X θ n κ ν) in M using l,l.1,(kp_pair_l l) :=
  ⟪∃ p ∈ X, ∃ h ∈ X, ∀ b ∈ ν, ∃ y ∈ ν, b ∈ y ∧ Rpi_named_d(ω,c,X,θ,n,κ,p,h,y)⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (wk : M.mem ω κ) (lk : M.IsLimitOrdinal κ)
    (lim : M.IsLimitOrdinal ν) (lu : Ja_value_d A ν U) (hu : Ra_height_d ν U)
    (kn : M.mem κ ν) (num : Ra_local_size_d κ ν U)
    (cut : Ra_power_cut_d A ν U κ α X) (acc : Ra_acceptable_d k A α)
    (ht : Ra_height_d θ X) (hs : Spred_d I c X B R) (cl : Ra_closed_d B X)
    (old : Rs_def_d hs (n := 2) (fun v => Ra_cut_d A (v 0) (v 1)))
    (first : Rth_first_d k ω c X B θ U ν κ n G ρ)
include Z hw wk lk lim lu hu kn num cut acc ht hs cl old first

/-- 只对确实使用了可命名见证的输出给界。没有短 club 时，
任意固定的两份参数能这样到达的旧序数都不共尾。 -/
theoremₛ Rth_first_d.named_bound_l (px : M.mem p X) (hx : M.mem h X) :
    (∃ C, Ra_approach_d k κ ν U C) ∨ ∃ b, M.mem b ν ∧
      ∀ y, M.mem y ν → Rpi_named_d k ω c X θ n κ p h y → M.mem y b := by
  rcases (fillₛ first.obstruction_l via []) with club | ⟨i,inn,step,D,σ,st,ns,lev,_⟩ | bound
  · exact .inl club
  case inr.inr =>
    haveₛ⟨b,bn,small⟩ := bound p px
    exact .inr ⟨b,bn,fun y yn hit => small y yn hit.term_l⟩
  have oa := cut.ordinal
  have lx := cut.level
  have tr := ja_value_trans_l K lx
  have wn := lim.1.transitive _ kn _ wk
  have ot := (ht.nonempty_limit_l Z oa lx px).1
  have high : Rth_above_d k ω c X θ ω i := fun j ji E τ g =>
    (first.lower j ((hw.isOrdinal k).mem first.drop.1.unfold_l.1 |>.transitive _ inn _ ji)
      _ _ g).1 _ wn
  have layer := lev.layer_l Z hw oa lx ht hs cl old high (ns _ wn)
  haveₛ⟨_,β,Y,lb,ly,hy,yx⟩ := lev.prefix_l Z hw oa lx ht hs cl old high layer.wide
  haveₛ⟨g,at',prior⟩ := layer.prev_l Z hw oa lx hs cl ht old high
  have sy : M.MemberSubset σ Y := fun _ h => ((hy _).mp h).1
  have ls := hy.nonempty_limit_l Z lb.1 ly (sy _ layer.wide)
  have ux := ja_value_mono_l K cut.above lu lx
  have ku := ((hu _).mp kn).1
  haveₛ⟨δ,dn,E,le,ke⟩ := (ja_limit_l K lim lu _).mp ku
  have eu := ja_value_mem_l K dn le lu
  have name := rp_value_l Z hs tr g hx
  have test := rp_request_l Z hs tr px
  rcases prior.partial_bound_l Z hw oa lx hs cl ht acc old layer high lim lu hu kn num cut ns
      lb ly hy yx name test eu (Φ := Rp_value_d k hs g h) (Ψ := Rp_request_d k hs p) with
    club | ⟨b,bn,small⟩
  · exact .inl club
  refine .inr ⟨b,bn,?_⟩
  intro y yn hit
  have kx : M.MemberSubset κ X := tr _ (ux _ ku)
  haveₛ⟨Q,qe,success,unique⟩ := hit.request_l Z hw oa lx hs cl ot lk kx
    (ja_value_closed_l K (lim.1.mem dn) le).1 (ja_value_trans_l K le _ ke)
    step lev st ls sy (ja_value_closed_l K lb.1 ly).1 yx at' (ux _ ((hu _).mp yn).1)
  exact small Q qe y yn success unique

theoremₛ Rth_first_d.reach_l (reach : Rpi_reach_d k ω c X θ n κ ν) :
    ∃ C, Ra_approach_d k κ ν U C := by
  haveₛ⟨p,px,h,hx,hit⟩ := reach
  rcases first.named_bound_l Z hw wk lk lim lu hu kn num cut acc ht hs cl old px hx with
    club | ⟨b,bn,bound⟩
  · exact club
  haveₛ⟨y,yn,by',yes⟩ := hit b bn
  have yb := bound y yn yes
  exact (KP.mem_irrefl_d k b ((lim.1.mem bn).transitive _ yb _ by')).elim

end YesMetaZFC.SetTheory.InnerModel
