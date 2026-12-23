import YesMetaZFC.SetTheory.LargeCardinal.Extender.Seed.Column

/-! # 单种子支撑族的相干性
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X c e S d f g P i x a b r A V n t h H F q v : M.Domain}
variable {α m B J s T U W K ℓ : M.Domain}

/-- 每个支撑取对应的正集列，同时保留超滤性、相干性和源内性。 -/
structure Eo_family_d (l : M.Models KP) (ω d ℓ X U F : M.Domain) : Prop where
  source : Ew_source_d l ω d ℓ X F
  read : ∀ {n a V}, M.mem n ω → Fn0_d n ℓ a → Rd_entry_d a V F → Eo_column_d d ℓ X U n a V

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (od : M.IsOrdinal d) (ol : M.IsOrdinal ℓ)
    (oa : M.IsOrdinal α) (lx : InnerModel.Ja_value_d P α X)
    (dx : M.mem d X) (base : Eo_seed_d I ω d X U)
include CM hw od ol oa lx dx base

/-- 直接方向按位置图限制赋值。反向先在较小的支撑上判定 A，
再取一份同时满足两列要求的赋值确定判定的方向。 -/
theoremₛ Eo_seed_d.reindex_l (mw : M.mem m ω) (nw : M.mem n ω)
    (fq : Fn0_d m n q) (fa : Fn0_d n ℓ a) (ab : Cp0_d m n ℓ q a b)
    (ax : M.mem A X) (pull : Es_pull_d m n d q A B) :
    Eo_pos_d d ℓ U n a B ↔ Eo_pos_d d ℓ U m b A := by
  have sub i x (ix : Rd_entry_d i x b) : ∃ r, Rd_entry_d r x a :=
    ((ab.entry_l fq fa).mp ix).imp fun _ h => h.2
  constructor
  · rintro ⟨H,hu,pos⟩
    haveₛ⟨J,ju,same⟩ := base.decide_l Z hw od ol oa lx dx mw ab.1 ax
    haveₛ⟨T,tu,th,tj⟩ := base.base.meet H J hu ju
    haveₛ⟨e,h⟩ := base.sample.on_l CM hw ol nw fa tu
    haveₛ⟨s,cs⟩ := cp0_exists_l k fa h.1
    haveₛ⟨t,ct⟩ := cp0_exists_l k ab.1 h.1
    have ta := (eo_pull_eval_l Z fq fa ab pull h.1 cs ct).mp (pos _ (h.mono_l th) _ cs)
    exact ⟨J,ju,fun f g v cv => (same _ _ ((h.restrict_l sub).mono_l tj) g _ _ ct cv).mp ta⟩
  rintro ⟨H,hu,pos⟩
  refine ⟨H,hu,fun e h s cs => ?_⟩
  haveₛ⟨t,ct⟩ := cp0_exists_l k ab.1 h.1
  exact (eo_pull_eval_l Z fq fa ab pull h.1 cs ct).mpr (pos _ (h.restrict_l sub) _ ct)

theoremₛ Eo_seed_d.family_l (ne : ∃ x, M.mem x d) :
    ∃ F, Eo_family_d k ω d ℓ X U F := by
  haveₛ⟨F,fn,total,read⟩ := eo_family_l Z hw d ℓ X U
  have col {n a V} (_ : M.mem n ω) (fa : Fn0_d n ℓ a) (av : Rd_entry_d a V F) :
      Eo_column_d d ℓ X U n a V := by
    haveₛ⟨m,_,ga,c⟩ := read _ _ av
    exact ga.domain_eq_l Z.1 fa ▸ c
  have measures : Em_source_d ω d ℓ X F := by
    refine ⟨total,fn.2,?_⟩
    intro a V av
    haveₛ⟨n,nw,fa,c⟩ := read _ _ av
    haveₛ⟨S,space,h⟩ := c.ultra_l CM hw od ol oa lx dx base nw fa
    exact ⟨n,S,nw,fa,space,h⟩
  refine ⟨F,⟨ne,measures,?_,?_⟩,fun nw fa av => col nw fa av⟩
  · intro m n q a b V W A mw nw ax fq fa ab aw bv ar
    haveₛ⟨B,bx,pull⟩ := eo_pull_l Z hw oa lx dx mw nw fq ax
    have br : Eg_arity_d d n B := fun s h => ((pull s).mp h).1
    refine ⟨B,pull,?_⟩
    rw [col nw fa aw B,col mw ab.1 bv A,and_iff_right bx,and_iff_right br,
      and_iff_right ax,and_iff_right (show Eg_arity_d d m A from ar)]
    exact base.reindex_l CM hw od ol oa lx dx mw nw fq fa ab ax pull
  intro a V A av h
  haveₛ⟨_,_,_,c⟩ := read _ _ av
  exact ((c A).mp h).1

end YesMetaZFC.SetTheory.LargeCardinal
