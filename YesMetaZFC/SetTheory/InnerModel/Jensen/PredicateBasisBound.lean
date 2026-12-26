import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateBasisProjection
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateIndexedWitness

/-! # 任意正次数的低名字与短 club -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R i b A t h H D p α β E B T U W : M.Domain}
variable {σ ν θ K C z v q y n κ : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) (cl : Ra_closed_d B X)
include Z hw oa lx hs cl
variable (ht : Ra_height_d θ X) (acc : Ra_acceptable_d k A α)
    (old : Rs_def_d hs (n := 2) (fun v => Ra_cut_d A (v 0) (v 1)))
    (layer : Rg_level_d k ω c X θ n D σ) (high : Rth_above_d k ω c X θ ω n)
include ht acc old layer high
variable (basis : Rk_basis_d k ω A θ D σ hs)
    (lim : M.IsLimitOrdinal ν) (lu : Ja_value_d A ν U) (hu : Ra_height_d ν U)
    (kn : M.mem κ ν) (num : Ra_local_size_d κ ν U)
    (cut : Ra_power_cut_d A ν U κ α X) (ns : M.MemberSubset ν σ)
include basis lim lu hu kn num cut ns

/-- 对任意一个高一级关系，出自固定旧域的所有单值输出在 ν 下有共同界，
或直接得到短 club。对关系中的其余输入不要求单值。 -/
theoremₛ Rk_basis_d.bound_l {Φ : M.Domain → M.Domain → Prop}
    (def' : Rg_def_d hs D σ (n := 2) (fun v => Φ (v 0) (v 1))) (eu : M.mem E U) :
    (∃ C, Ra_approach_d k κ ν U C) ∨ ∃ b, M.mem b ν ∧
      ∀ t, M.mem t E → ∀ y, M.mem y ν → Φ t y →
        (∀ z, M.mem z X → Φ t z → z = y) → M.mem y b := by
  have tr := ja_value_trans_l K lx
  have ux := ja_value_mono_l K cut.above lu lx
  have ex := ux _ eu
  have tag : Rs_def_d hs (n := 3) (fun v => KPair_d M (v 2) (v 1) (v 0)) :=
    rs_delta_l Z hs (n := 3) tr envₛ[E] (by rowₛ)
      (set! (t y p _) ⟪⌜kpair0_m⌝ₚ(p,y,t)⟫) (kpair0_delta_l ..) (by closedₛ)
      (fun _ => kpair0_sat_l Z.1 ..)
  let Δ := fun p => ∃ y, M.mem y X ∧ ∃ t, M.mem t X ∧ KPair_d M p y t ∧ Φ t y
  have rel : Rg_def_d hs D σ (n := 1) (fun v => Δ (v 0)) :=
    (tag.guard_l (def'.reindex_l Fin.castSucc)).exists_l.exists_l
  haveₛ⟨β,Y,H,lb,ly,hy,yx,closed,proj⟩ :=
    basis.projection_l Z hw oa lx hs cl ht acc old layer high rel (Δ := Δ)
  have sx : M.MemberSubset σ X := fun _ h => yx _ ((hy _).mp h).1
  haveₛ⟨T,_,read⟩ := rel.set_l Z hw hs sx tr cl.1 (Φ := Δ)
  have columns z (zy : M.mem z Y) :=
    (read z).trans ((and_iff_right (yx _ zy)).trans (proj z zy))
  have nb := ja_index_le_of_ordinals_l Z hw lim.1 lb.1 lu ly
    fun i iu oi => ((hy _).mp (ns i ((hu i).mpr ⟨iu,oi⟩))).1
  have low : Ra_power_cut_d A ν U κ β Y := ⟨lb.1,nb,ly,fun W wy => cut.old W (yx _ wy)⟩
  rcases low.column_bound_l Z hw lim lu hu kn num lb closed columns eu with club | ⟨b,bn,bound⟩
  · exact .inl club
  refine .inr ⟨b,bn,?_⟩
  intro t te y yn yes single
  have yx' := ux _ ((hu _).mp yn).1
  have tx := tr _ ex _ te
  haveₛ⟨p,px,pair⟩ := cl.1.pair_l k yx' tx
  refine bound t te y yn ⟨p,pair,(read _).mpr ⟨px,y,yx',t,tx,pair,yes⟩⟩ ?_
  rintro z _ ⟨q,key,qt⟩
  haveₛ⟨_,_,zx,_,_,tag',hit⟩ := (read _).mp qt
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag' key
  exact single _ zx hit

/-- 高一级的单值关系只要无界地命中 ν 以下的序数即可。 -/
theoremₛ Rk_basis_d.club_l {Φ : M.Domain → M.Domain → Prop}
    (def' : Rg_def_d hs D σ (n := 2) (fun v => Φ (v 0) (v 1))) (eu : M.mem E U)
    (unbounded : ∀ b, M.mem b ν → ∃ y, M.mem y ν ∧ M.mem b y ∧
      ∃ t, M.mem t E ∧ ∀ z, M.mem z X → (Φ t z ↔ z = y)) :
    ∃ C, Ra_approach_d k κ ν U C := by
  rcases (fillₛ basis.bound_l via []) with club | ⟨b,bn,bound⟩
  · exact club
  haveₛ⟨y,yn,by',t,te,one⟩ := unbounded b bn
  have yx := ja_value_mono_l K cut.above lu lx _ ((hu _).mp yn).1
  have yb := bound t te y yn ((one _ yx).mpr rfl) (fun z h => (one z h).mp)
  exact (KP.mem_irrefl_d k b ((lim.1.mem bn).transitive _ yb _ by')).elim

end YesMetaZFC.SetTheory.InnerModel
