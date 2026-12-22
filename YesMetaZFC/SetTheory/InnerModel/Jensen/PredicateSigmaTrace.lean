import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicatePureBound
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaSubstitution

/-! # 高层带参数 Σ₁ 关系在旧层的迹

对每个旧集合取一张到 κ 的单射。将这张图和原参数配对，
使一个公式列对所有编号同时判定原像是否满足给定的存在式。
只要第零行的 κ 理论在大层中，就可从这一列恢复旧域上的截面。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}
variable {C E L N d f g h l : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (hw : M.IsOmega ω) (hs : Spred_d I c X B R)
    {Φ : M.Domain → M.Domain → Prop} {φ : Formula 1 2}
    (pr : Pr_sigma1_d φ) (hc : φ.FreeClosed)
local_alias "N₀" => smdl_structure_l I (R := R) hs.1.2.1
variable (spec : ∀ η : Env N₀ 2, Formula.satisfies η φ ↔ Φ (η.bound 0).val (η.bound 1).val)
include hw hs pr hc spec

private theoremₛ rth_index_query_l (tr : M.TransitiveSet X) (cl : Rd_closed_d X) (wx : M.MemberSubset ω X) :
    ∃ t, M.mem t X ∧ Rth_query_d k ω c X t (fun i u =>
      ∃ x p f, KPair_d M u p f ∧ Rd_entry_d x i f ∧ Φ x p) := by
  let test : Formula 1 5 := .conj (kpair0_m (.bound 4) (.bound 1) (.bound 2))
    (rd_entry0_m .newest (.bound 3) (.bound 2))
  have d : test.IsDelta0 := .conj (kpair0_delta_l ..) (rd_entry0_delta_l ..)
  have ct : test.FreeClosed := by constructor <;> simp -implicitDefEqProofs
  let arg : Fin 2 → Term 5 := Fin.cases .newest (fun _ => .bound 1)
  have ca j : (arg j).freeSupport = [] := Fin.cases rfl (fun _ => rfl) j
  obtain_dep ⟨ψ,hψ,cψ,read⟩ := pr_s1_guard_l (.pure d) (pr_base_closed_l _ ct) (pr.bind_l arg)
    ((Definitional.Formula.freeClosed_bind_iff_of_closed arg ca φ).mpr hc)
  refine rth_query_l Z hw tr cl wx hs (φ := .existsE (.existsE (.existsE ψ)))
    (.existsE (.existsE (.existsE hψ))) cψ ?_
  intro η
  have row (f p x : N₀.Domain) :
      Formula.satisfies (((η.push f).push p).push x) ψ ↔
        (KPair_d M (η.bound 1).val p.val f.val ∧ Rd_entry_d x.val (η.bound 0).val f.val) ∧ Φ x.val p.val := by
    let σ := ((η.push f).push p).push x
    refine (read σ).trans (and_congr ?_ ?_)
    · rw [pr_base_sat_l I k hs tr _ _ d]
      simp only [test,Formula.satisfies_conj_iff,kpair0_sat_l Z.1,rd_entry0_sat_l Z.1]
      rfl
    · refine (Formula.satisfies_bind_closed_l ⟨φ,hc⟩ σ (.bound 4) arg).trans ?_
      exact spec _
  simp only [Formula.satisfies_exists_iff]
  constructor
  · rintro ⟨f,p,x,h⟩
    have ⟨⟨code,edge⟩,yes⟩ := (row f p x).mp h
    exact ⟨_,_,_,code,edge,yes⟩
  · rintro ⟨x,p,f,code,edge,yes⟩
    obtain ⟨px,fx⟩ := code.mem_l M tr (η.bound 1).property
    exact ⟨⟨f,fx⟩,⟨p,px⟩,⟨x,(rd_entry_transitive_l tr fx edge).1⟩,(row ..).mpr ⟨⟨code,edge⟩,yes⟩⟩

theoremₛ Rth_base_d.trace_l (lim : M.IsLimitOrdinal ν) (lu : Ja_value_d A ν U)
    (ht : Ra_height_d ν U) (kn : M.mem κ ν) (num : Ra_local_size_d κ ν U)
    (ux : M.MemberSubset U X) (old : ∀ W, M.mem W X → M.MemberSubset W κ → M.mem W U)
    (tr : M.TransitiveSet X) (cl : Rd_closed_d X)
    (base : Rth_base_d k ω c X θ D) (full : Rth_full_d X D κ)
    (px : M.mem p X) (defH : ∀ x, M.mem x U → (M.mem x H ↔ Φ x p)) : Ra_closed_d H U := by
  have ku := ((ht κ).mp kn).1
  have kx := ux _ ku
  have wu := ja_nat_subset_l Z hw lu ku
  obtain_dep ⟨t,tx,query⟩ := rth_index_query_l Z hw hs pr hc spec tr cl (fun x h => ux _ (wu x h))
  refine ⟨(ja_value_closed_l K lim.1 lu).1,?_⟩
  intro a au W cut
  obtain_dep ⟨C,g,_,tc,ac,gu,inj⟩ := ja_container_l Z hw lim lu ht kn num au
  obtain_dep ⟨f,fu,fn⟩ := ja_restrict_injection_l Z lim.1 lu gu au ku inj (tc a ac)
  obtain_dep ⟨u,uX,pair⟩ := cl.pair_l k px (ux _ fu)
  obtain_dep ⟨Q,qx,tab⟩ := full u uX
  obtain_dep ⟨E,ex,img⟩ := cl.exists_l k .fiber qx tx qx
  have read i : M.mem i E ↔ M.mem i κ ∧ ∃ x, Rd_entry_d x i f ∧ Φ x p := by
    refine (img i).trans ((query.base_l base tab (lim.1.mem kn) (tr κ kx)).trans (and_congr_right fun _ => ?_))
    refine ⟨?_,fun ⟨x,edge,yes⟩ => ⟨x,p,f,pair,edge,yes⟩⟩
    rintro ⟨x,_,_,tag,edge,yes⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair tag
    exact ⟨x,edge,yes⟩
  have eu := old E ex (fun i ie => ((read i).mp ie).1)
  apply ja_preimage_mem_l Z lim.1 lu fu eu
  intro x
  rw [ra_cut_iff_l.mp cut x]
  constructor
  · rintro ⟨xa,xh⟩
    obtain_dep ⟨i,ik,xi⟩ := fn.1.2.2 x xa
    exact ⟨i,(read i).mpr ⟨ik,x,xi,(defH x (ja_value_trans_l K lu a au x xa)).mp xh⟩,xi⟩
  · rintro ⟨i,ie,xi⟩
    obtain_dep ⟨_,y,yi,yes⟩ := (read i).mp ie
    have xa := fn.1.input_mem_of_pairMember xi
    exact ⟨xa,(defH _ (ja_value_trans_l K lu a au x xa)).mpr ((fn.2 y x i yi xi) ▸ yes)⟩

end YesMetaZFC.SetTheory.InnerModel
