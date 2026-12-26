import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTermBound

/-! # 首次缺表时只需比较相邻的两行 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R i b A h D p α B U G ρ σ ν θ K C : M.Domain}
variable {v q y n w l κ : M.Domain}

variable (l : M.Models KP) in
/-- 首个低投射处，每个固定参数能单值命中的旧序数都有严格上界。 -/
set_predicate Rpi_bounded_d / rpi_bounded_m (ω c X θ n κ ν) in M using l,l.1,(kp_pair_l l) :=
  ⟪∀ p ∈ X, ∃ b ∈ ν, ∀ y ∈ ν, Rpi_term_d(ω,c,X,θ,n,κ,p,y) → y ∈ b⟫

variable (l : M.Models KP) in
/-- 只有紧邻的前行会有这一障碍。其投射在旧高度以上但严格低于作用高度，
任取参数，都有一份合法的整表输入没有可用的单值定义。 -/
set_predicate Rpi_uncovered_d / rpi_uncovered_m (ω c X θ n ν) in M using l,l.1,(kp_pair_l l) :=
  ⟪∃ i ∈ n, KP.succ0_sat_l(n,i) ∧ ∃ D, ∃ σ ∈ θ, ν ⊆ σ ∧ Rth_level_d(ω,c,X,θ,i,D,σ) ∧
    ∀ p ∈ X, ∃ w, Rg_input_d(X,D,σ,w) ∧ ¬ Rpi_term_d(ω,c,X,θ,i,σ,p,w)⟫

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

/-- 短 club 不存在时，缺口定位在前一行的合法输入或本行的序数输出。 -/
theoremₛ Rth_first_d.obstruction_l :
    (∃ C, Ra_approach_d k κ ν U C) ∨
      Rpi_uncovered_d k ω c X θ n ν ∨ Rpi_bounded_d k ω c X θ n κ ν := by
  apply Classical.or_iff_not_imp_left.mpr
  intro no
  apply Classical.or_iff_not_imp_left.mpr
  intro enough
  have inputs : Rpi_inputs_d k ω c X θ n := by
    intro i inn step D σ lev
    apply Classical.or_iff_not_imp_left.mpr
    intro ne
    have st := (lev.unfold_l.2.1.1.resolve_left ne).1
    apply Classical.byContradiction
    intro none
    refine enough ⟨i,inn,step,D,σ,st,(first.lower i inn D σ lev).1,lev,?_⟩
    intro p px
    apply Classical.byContradiction
    intro all
    exact none ⟨p,px,fun w hit => Classical.byContradiction fun out => all ⟨w,hit,out⟩⟩
  intro p px
  exact (fillₛ first.term_bound_l via []).resolve_left no

/-- 若两行都有生成参数，就能排除两个障碍。后继次数只需它的直接前行，
投射达到全高时连这个条件也省去。 -/
theoremₛ Rth_first_d.generators_l
    (prior : ∀ i, M.SuccessorOf n i → ∀ D σ, M.mem σ θ → M.MemberSubset ν σ →
      Rth_level_d k ω c X θ i D σ → ∃ p, M.mem p X ∧ Rpi_gen_d k ω c X θ i σ p)
    (px : M.mem p X) (gen : Rpi_gen_d k ω c X θ n κ p) :
    ∃ C, Ra_approach_d k κ ν U C := by
  rcases (fillₛ first.obstruction_l via []) with club | ⟨i,_,step,D,σ,st,ns,lev,none⟩ | bound
  · exact club
  · haveₛ⟨q,qx,all⟩ := prior _ step _ _ st ns lev
    haveₛ⟨w,hit,out⟩ := none q qx
    have ot := (ht.nonempty_limit_l Z cut.ordinal cut.level px).1
    have sx : M.MemberSubset σ X := fun _ h => ((ht _).mp (ot.transitive _ st _ h)).1
    exact (out (all _ (hit.mem_l Z cl.1 sx))).elim
  haveₛ⟨b,bn,small⟩ := bound p px
  have bx := ja_value_mono_l K cut.above lu cut.level _ ((hu _).mp bn).1
  exact (KP.mem_irrefl_d k b (small b bn (gen b bx))).elim

end YesMetaZFC.SetTheory.InnerModel
