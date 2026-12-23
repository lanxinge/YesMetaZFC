import YesMetaZFC.SetTheory.LargeCardinal.Extender.Seed.SortedName

/-! # 有限支撑超幂不增加低集合的成员
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y e R S j d d' f g P x y a A V n t h H F q : M.Domain}
variable {p u v w α χ B J Q s T U G Q' σ K ℓ : M.Domain}

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (ol : M.IsOrdinal ℓ)
    (oa : M.IsOrdinal α) (lx : InnerModel.Ja_value_d P α X)
    (base : Eo_seed_d I ω d X U) (fam : Eo_family_d k ω d ℓ X U F)
    (raw : Ew_raw_d ω d ℓ X X F G R) (col : Wc_map_d G R Y J)
include CM hw ol oa lx base fam raw col
variable (diag : Ew_diag_d d ℓ J j) (map : Ra_delta_map_d k X Y j)
    (lv : Ra_level_d A V) (emb : Ra_delta_map_d k X V σ) (crit : Wd_crit_d I X σ d d')
    (agree : Ra_agree_d χ X V) (seed : Ed_filter_d I σ d d U)
include diag map lv emb crit agree seed

/-- σ 是给出种子的原图，j 是任意长的支撑超幂。若 σ 固定 Q 和其中各点，
则 j(Q) 中每个点都来自 Q。先命中 Q，再用齐次性把相同的值读成常值名。 -/
theoremₛ Eo_family_d.small_l (qq : Rd_entry_d Q Q σ)
    (fix : ∀ v, M.mem v Q → Rd_entry_d v v σ)
    (image : Rd_entry_d Q Q' j) (xq : M.mem x Q') :
    ∃ v, M.mem v Q ∧ Rd_entry_d v x j := by
  have dx := crit.source
  have src := ja_generated_source_l Z hw oa lx dx
  have xy := col.transitive _ (map.inject.1.output_mem_of_pairMember image) _ xq
  haveₛ⟨p,pg,px⟩ := col.onto _ xy
  have node := (raw.node p).mp pg
  haveₛ⟨n,a,f,nw,fa,inc,fx,⟨S,sp,fn⟩,val⟩ := node.sorted_l Z hw ol src dx
  haveₛ⟨H,hu,same⟩ := seed.uniform_l Z oa lx emb crit hw lv agree qq fix nw fx
  have hit := (raw.test_l Z hw oa lx dx fam.source col diag px image).mp xq
  haveₛ⟨e,on,low⟩ := fam.along_l CM hw ol base hit hu nw fa.1
  haveₛ⟨s,cs⟩ := cp0_exists_l k fa.1 on.1
  haveₛ⟨v,vx,sv⟩ := fn.2.1 s ((sp s).mpr cs.1)
  have vq := low v (val _ on.1 _ cs _ sv)
  haveₛ⟨y,_,vy⟩ := map.inject.1.2.2 _ vx
  haveₛ⟨q,qy,const⟩ := diag vy
  haveₛ⟨g,u,w,h,pu,qw,eq,_⟩ := fam.compare_l CM hw ol oa lx dx base raw col px qy hu nw fa.1
  haveₛ⟨t,ct⟩ := cp0_exists_l k fa.1 h.1
  haveₛ⟨fs,is'⟩ := on.increasing_l Z crit.ordinal fa.1 inc cs
  haveₛ⟨ft,it⟩ := h.increasing_l Z crit.ordinal fa.1 inc ct
  have tv := (same s t fs ft is' it v vq).mp sv
  have uv := node.unique_l k h.1 pu (val _ h.1 _ ct _ tv)
  have wv := ((raw.node q).mp (col.function.bound_l qy).1).unique_l k h.1 qw (const g h.1)
  exact ⟨v,vq,(eq.mpr (uv.trans wv.symm)).symm ▸ vy⟩

/-- 原图逐点固定的传递部分，在任意支撑长度下仍逐点固定。 -/
theoremₛ Eo_family_d.fixed_l (tr : M.TransitiveSet B)
    (old : ∀ x, M.mem x B → Rd_entry_d x x σ) :
    ∀ x, M.mem x B → Rd_entry_d x x j := by
  obtainₛ T,read := ⟪x ∈ B | ¬ rd_entry0_sat_l(x,x,j)⟫ via₀ k
  intro x xb
  apply Classical.byContradiction
  intro bad
  haveₛ⟨u,ut,min⟩ := KP.mem_minimal_exists_d k ⟨x,(read _).mpr ⟨xb,bad⟩⟩
  haveₛ⟨ub,no⟩ := (read _).mp ut
  have uu := old u ub
  haveₛ⟨v,_,uv⟩ := map.inject.1.2.2 u (emb.inject.1.input_mem_of_pairMember uu)
  have fixed y (yu : M.mem y u) : Rd_entry_d y y j := Classical.byContradiction fun miss =>
    min y ((read _).mpr ⟨tr _ ub _ yu,miss⟩) yu
  have eq : u = v := by
    apply Z.1.eq_of_same_members
    intro y
    constructor
    · intro yu
      transferₛ from yu via map.delta using [fixed _ yu,uv]
    intro yv
    haveₛ⟨w,wu,wy⟩ := fam.small_l CM hw ol oa lx base raw col diag map lv emb crit agree seed
      uu (fun _ h => old _ (tr _ ub _ h)) uv yv
    exact map.inject.1.1.2 _ _ _ (fixed w wu) wy ▸ wu
  exact no (eq.symm ▸ uv)

end YesMetaZFC.SetTheory.LargeCardinal
