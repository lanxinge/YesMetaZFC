import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.Names
import YesMetaZFC.SetTheory.LargeCardinal.Extender.SupportValuation

/-! # 共同支撑上的正次数真值表
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X c e R d f P i x y a b A n t h H D p v α m : M.Domain}
variable {B L Q σ θ K : M.Domain}

/-- 正次数代表采用实际缺表级给出的语言。H 是共同后继层，X 是作用段，
B 是在 X 上解释的谓词，允许与构造谓词不同。 -/
structure Eu_base_d (l : M.Models KP) (ω c X B R d H P : M.Domain) (kind : Ru_kind M) : Prop where
  omega : M.IsOmega ω
  model : Spred_d (kp_pair_l l) c X B R
  amenable : Ra_closed_d B X
  pool : Eu_pool_d l ω c X P kind
  ready : Ru_ready_d l ω c X d kind
  levels : ∃ A θ α, M.IsLimitOrdinal θ ∧ InnerModel.Ja_value_d A θ H ∧ Ra_height_d θ H ∧
    M.mem d θ ∧ Ra_local_size_d d θ H ∧ Ra_power_cut_d A θ H d α X

variable {kind : Ru_kind M}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z

variable (src : Eu_base_d k ω c X B R d H P kind)
include Z src
variable {l : Nat} {ps : Fin l → M.Domain} {Φ : (Fin l → M.Domain) → Prop}

theoremₛ Eu_base_d.internal_l : M.MemberSubset X P := by
  haveₛ⟨_,_,_,_,_,_,_,_,cut⟩ := src.levels
  exact fun _ fx => (src.pool _).mpr (src.ready.internal_l Z src.omega cut.ordinal cut.level
    src.model src.amenable fx)

theoremₛ Eu_base_d.first_l (test : Rs_def_d src.model Φ) : Ru_def_d src.model kind Φ := by
  haveₛ⟨_,_,_,_,_,_,_,_,cut⟩ := src.levels
  exact src.ready.first_l Z src.omega cut.ordinal cut.level src.model test

theoremₛ Eu_base_d.cut_l {Ψ : M.Domain → Prop} (dh : M.mem D H)
    (test : Ru_def_d src.model kind (n := 1) (fun v => Ψ (v 0))) :
    ∃ Q, M.mem Q H ∧ ∀ t, M.mem t Q ↔ M.mem t D ∧ Ψ t := by
  haveₛ⟨A,θ,α,lim,lh,ht,dt,size,cut⟩ := src.levels
  cases kind with
  | one =>
    haveₛ⟨_,pr,ds⟩ := src.ready
    exact pr.section_l Z src.model src.omega cut.ordinal cut.level src.amenable lim lh ht dt size
      (ja_value_mono_l K cut.above lh cut.level) cut.old ds dh test
  | step _ _ _ _ =>
    haveₛ⟨_,stage⟩ := src.ready
    exact stage.cut_l Z src.omega src.model src.amenable lim lh ht dt size cut dh test

/-- 同级关系代入一组正次数代表以后，在每个共同支撑上的真值集合
都属于低层 H。这里尚未对任何商作良基假设。 -/
theoremₛ Eu_base_d.section_l {fs : Fin l → M.Domain} (dh : M.mem D H)
    (defs : ∀ i, M.mem (fs i) P) (test : Ru_def_d src.model kind Φ) :
    ∃ Q, M.mem Q H ∧ ∀ t, M.mem t Q ↔ M.mem t D ∧
      ∃ v : Fin l → M.Domain, (∀ i, M.mem (v i) X) ∧
        (∀ i, Rd_entry_d t (v i) (fs i)) ∧ Φ v := by
  haveₛ⟨_,_,_,_,_,_,_,_,cut⟩ := src.levels
  have rules := src.ready.rules_l Z src.omega cut.ordinal cut.level src.model src.amenable
  have entry i := src.ready.entry_l Z src.omega cut.ordinal cut.level src.model src.amenable
    ((src.pool _).mp (defs i))
  exact src.cut_l Z dh (rules.values_l test entry)
    (Ψ := fun t => ∃ v : Fin l → M.Domain, (∀ i, M.mem (v i) X) ∧
      (∀ i, Rd_entry_d t (v i) (fs i)) ∧ Φ v)

/-- 指定额外支撑 b 后，所有名字可在同一支撑上用同级图表示。 -/
theoremₛ Eu_base_d.common_l (nodes : ∀ i, Eg_word_d ω P d L X (ps i))
    (mw : M.mem m ω) (key : Co_inj0_d m L b) :
    ∃ n a D, M.mem n ω ∧ Co_inj0_d n L a ∧ Eg_sub_d (M := M) b a ∧
      M.mem D H ∧ Ep_space_d d n D ∧ (∀ i, Ew_covers_d (ps i) a) ∧
      ∃ fs : Fin l → M.Domain, ∀ i, Ew_rep_d d L P X (ps i) n a (fs i) := by
  haveₛ⟨_,_,_,lt,lh,ht,dt,_,cut⟩ := src.levels
  have dh := ((ht _).mp dt).1
  have dx := ja_value_mono_l K cut.above lh cut.level _ dh
  haveₛ⟨n,a,nw,inj,ba,cov⟩ := ew_joint_l Z src.omega ps nodes mw key
  haveₛ⟨D,inside,sp⟩ := (ja_generated_source_l Z src.omega lt.1 lh dh).space n nw
  exact ⟨n,a,D,nw,inj,ba,inside,sp,cov,ew_tuple_l fun i =>
    src.pool.represent_l Z src.omega src.model src.ready cut.ordinal cut.level src.amenable dx (nodes i) nw inj (cov i)⟩

omit src in
/-- 给定元组与完整赋值相容时，逐点图和名字读出同一个值。 -/
theoremₛ Ew_rep_d.read_l (node : Eg_word_d ω P d L X p)
    (rep : Ew_rep_d d L P X p n a f) (fe : Fn0_d L d e) (ct : Cp0_d n L d a e t) :
    Ew_value_d d L p e x ↔ Rd_entry_d t x f := by
  refine ⟨fun h => ?_,rep.2.2 _ fe _ ct _⟩
  haveₛ⟨D,sp,fn⟩ := rep.2.1
  haveₛ⟨y,_,ty⟩ := fn.2.1 t ((sp _).mpr ct.1)
  exact node.unique_l k fe (rep.2.2 _ fe _ ct _ ty) h ▸ ty

end YesMetaZFC.SetTheory.LargeCardinal
