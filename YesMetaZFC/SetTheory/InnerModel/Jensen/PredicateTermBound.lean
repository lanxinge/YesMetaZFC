import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateBasisBound
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParameterRowGeneration
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFirstTheory

/-! # 首个低投射级的序数单值输出必有界或给出短 club -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R j g i a b r A V h D F p u α m E : M.Domain}
variable {B Q s U G ρ σ ν θ K C z τ v q y n w l δ : M.Domain}
variable {κ : M.Domain}

variable (l : M.Models KP) in
/-- 前一行若不在全高度，只要求一个参数能为每个合法的理论输入命名。 -/
set_predicate Rpi_inputs_d / rpi_inputs_m (ω c X θ n) in M using l,l.1,(kp_pair_l l) :=
  ⟪∀ i ∈ n, KP.succ0_sat_l(n,i) → ∀ D σ, Rth_level_d(ω,c,X,θ,i,D,σ) →
    Formula.satisfies_extensionalEq_iff_eq(σ,θ) ∨ ∃ p ∈ X, ∀ w, Rg_input_d(X,D,σ,w) → Rpi_term_d(ω,c,X,θ,i,σ,p,w)⟫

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

/-- 在任一内部次数上，先由上一行的名字得到投影，再约束本行的单值输出。
零行直接用存在式的名字。不需要所有低级逐个生成整个载体。 -/
theoremₛ Rth_first_d.term_bound_l (inputs : Rpi_inputs_d k ω c X θ n) (px : M.mem p X) :
    (∃ C, Ra_approach_d k κ ν U C) ∨ ∃ b, M.mem b ν ∧
      ∀ y, M.mem y ν → Rpi_term_d k ω c X θ n κ p y → M.mem y b := by
  have oa := cut.ordinal
  have lx := cut.level
  have ot := (ht.nonempty_limit_l Z oa lx px).1
  have ux := ja_value_mono_l K cut.above lu lx
  have ku := ((hu _).mp kn).1
  have low : M.MemberSubset κ X := fun _ h => ux _ (ja_value_trans_l K lu _ ku _ h)
  rcases first.drop.1.unfold_l.2.2 with ⟨zero,_⟩ | ⟨i,inn,D,σ,succ,lev,_⟩
  · rcases cut.sigma_bound_l Z hw lim lu hu kn num hs cl px ku with club | ⟨b,bn,bound⟩
    · exact .inl club
    refine .inr ⟨b,bn,?_⟩
    rintro y yn ⟨a,i,s,⟨m,F,r,l,code,iw,lw,fn⟩,one⟩
    refine bound _ yn _ _ _ _ _ _ _ code iw lw fn fun z zx => Iff.trans ?_ (one z zx)
    refine ⟨fun h => ⟨p,px,.inl ⟨zero,rfl⟩,h⟩,?_⟩
    rintro ⟨u,_,⟨_,rfl⟩ | ⟨j,_,_,_,step,_⟩,h⟩
    · exact h
    exact (zero _ step.predecessor_mem).elim
  have ns := (first.lower i inn _ _ lev).1
  have ws := ns _ (lim.1.transitive _ kn _ wk)
  have high : Rth_above_d k ω c X θ ω i := fun j ji E τ g =>
    (first.lower j ((hw.isOrdinal k).mem first.drop.1.unfold_l.1 |>.transitive _ inn _ ji)
      _ _ g).1 _ (lim.1.transitive _ kn _ wk)
  have layer := lev.layer_l Z hw oa lx ht hs cl old high ws
  have basis : Rk_basis_d k ω A θ D σ hs := by
    rcases inputs _ inn succ _ _ lev with eq | ⟨q,qx,names⟩
    · exact layer.height_basis_l Z hw oa lx hs cl ht old high eq
    haveₛ⟨g,at',prior⟩ := layer.prev_l Z hw oa lx hs cl ht old high
    haveₛ⟨_,_,_,lb,lv,hv,vx⟩ := layer.initial
    have ls := hv.nonempty_limit_l Z lb.1 lv ((hv _).mp ws).1
    have sx : M.MemberSubset σ X := fun _ h => vx _ ((hv _).mp h).1
    exact layer.terms_basis_l Z hw oa lx hs cl ht old high prior qx
      fun w input => (rpi_term_l Z hw ot oa lx hs cl ls sx at').mp (names w input)
  haveₛ⟨δ,dn,V,lv,kv⟩ := (ja_limit_l K lim lu κ).mp ku
  have vu := ja_value_mem_l K dn lv lu
  have lang : Ru_at_d k ω c X θ n (.step θ i D σ) := ⟨rfl,succ,lev⟩
  have test := rp_value_l Z hs (ja_value_trans_l K lx) (.step θ i D σ) px
  rcases basis.bound_l Z hw oa lx hs cl ht acc old layer high lim lu hu kn num cut ns test vu
      (Φ := Rp_value_d k hs (.step θ i D σ) p) with club | ⟨b,bn,bound⟩
  · exact .inl club
  refine .inr ⟨b,bn,?_⟩
  intro y yn term
  have h := (rpi_term_l Z hw ot oa lx hs cl lk low lang).mp term
  haveₛ⟨Q,_,fin,sub,one⟩ := h.uniform_l Z hw oa lx hs cl lk low
  have qv := rd_finite_mem_l Z hw (ja_value_closed_l K (lim.1.mem dn) lv).1 kv fin
    fun z h => ja_value_trans_l K lv _ kv _ (sub _ h)
  have yx := ux _ ((hu _).mp yn).1
  exact bound Q qv y yn ((one _ yx).mpr rfl) (fun z zx => (one z zx).mp)

end YesMetaZFC.SetTheory.InnerModel
