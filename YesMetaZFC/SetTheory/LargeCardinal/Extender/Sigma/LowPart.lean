import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.Factor

/-! # 次数比较与低层固定性
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d f g P x y a b r n z h H D F : M.Domain}
variable {q p u v w β B J L Q U W G Y₀ j₀ π G₀ J₀ K R₀ : M.Domain}

/-- 由同名对应得到的因子逐点固定低层商 W，并把零次对角图送到正次数对角图。 -/
structure Eu_factor_d (k : M.Models KP) (X W Y₀ J₀ j₀ Y J j f : M.Domain) : Prop where
  map : Ra_delta_map_d k Y₀ Y f
  names : ∀ x y, Rd_entry_d x y f ↔ ∃ p, Rd_entry_d p x J₀ ∧ Rd_entry_d p y J
  commute : Cp0_d X Y₀ Y j₀ f j
  fixed : ∀ x, M.mem x W → Rd_entry_d x x f

variable {kind : Ru_kind M}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z

variable (u1 : Eu_quot_d k ω c X B R d H P L F G Q Y J b U S kind)
variable (low : Ew_raw_d ω d L X X F G₀ R₀)
include Z u1 low

/-- 同一支撑商的两个次数在低层目标上一致。固定性使用低层的全部生成元，
因而覆盖 W 的每个元素。 -/
theoremₛ Eu_quot_d.compare_l (ob : M.IsOrdinal β) (lh : InnerModel.Ja_value_d D β H)
    (agree : Ra_agree_d d H X) (edge : Eg_edge_d k ω H W π d L F) :
    ∃ j Y₀ J₀ j₀ f, Eu_action_d k ω c X B R d H P L F G Q Y J b U S j kind ∧
      Wc_map_d G₀ R₀ Y₀ J₀ ∧ Ew_diag_d d L J₀ j₀ ∧ Ra_cofinal_d Y₀ j₀ ∧
      Eg_edge_d k ω X Y₀ j₀ d L F ∧ M.IsRestrictionOf I π j H ∧
      M.IsRestrictionOf I π j₀ H ∧ Eu_factor_d k X W Y₀ J₀ j₀ Y J j f := by
  haveₛ⟨_,_,oa,lx,old⟩ := u1.order
  have hw := u1.source.omega
  have sep := u1.source.separates_l Z u1.measures oa lx old
  have base := u1.measures.transfer_l Z (agree.powers_l Z hw ob lh (ja_value_closed_l K oa lx).1)
  haveₛ⟨j,act,res,_,read⟩ := u1.action_l Z edge
  haveₛ⟨Y₀,J₀,col⟩ := wc_map_exists_l Z (u1.zero_wf_l Z low)
  haveₛ⟨j₀,diag,co,src,res₀,_,read₀⟩ := low.extend_edge_l Z hw ob lh agree oa lx edge u1.measures col
  haveₛ⟨f,map,same⟩ := u1.factor_l Z low base col
  refine ⟨j,Y₀,J₀,j₀,f,act,col,diag,co,src,res,res₀,map,same,
    ⟨fn0_of_function_l k act.elementary.inject.1,?_⟩,?_⟩
  · intro x xx
    haveₛ⟨y,yy,xy⟩ := src.map.inject.1.2.2 x xx
    haveₛ⟨z,zy,xz⟩ := act.elementary.inject.1.2.2 x xx
    haveₛ⟨p,py,cp⟩ := diag xy
    haveₛ⟨q,qz,cq⟩ := act.diagonal xz
    haveₛ⟨w,_,yw⟩ := map.inject.1.2.2 _ yy
    haveₛ⟨r,ry,rw⟩ := (same _ _).mp yw
    have rp := (ew_cmp_iff_l true).mp
      ((low.equal_l Z hw base (ew_zero_separates_l Z hw oa lx (agree.sub _ agree.index) base) col ry py).mp rfl)
    have eq : w = z := by
      apply (u1.raw.equal_l Z hw u1.measures sep u1.collapse rw qz).mpr
      have nq := (u1.raw.node q).mp (u1.collapse.function.bound_l qz).1
      exact (ew_cmp_iff_l true).mpr (rp.mono_l fun e fe h u v ru qv =>
        (h u x ru (cp e fe)).trans (nq.unique_l k fe (cq e fe) qv))
    exact ⟨y,yy,z,zy,xy,eq ▸ yw,xz⟩
  intro x xw
  haveₛ⟨n,nw,a,inj,g,gh,fn,hit⟩ := (edge.hull.read _).mp xw
  haveₛ⟨p,code⟩ := pc_triple_exists_l k n a g
  have name : Eg_denote_d ω H π d L H p x := ⟨n,a,g,code,⟨nw,inj,gh,fn⟩,hit⟩
  exact (same _ _).mpr ⟨p,read₀ _ _ name,read _ _ name⟩

end YesMetaZFC.SetTheory.LargeCardinal
