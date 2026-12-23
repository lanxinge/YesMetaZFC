import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.Atoms
import YesMetaZFC.SetTheory.LargeCardinal.Extender.SupportConstant

/-! # 正次数商的真实谓词
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S d f P x y a b A n z t h H F p u : M.Domain}
variable {v w α B J L Q T U G K : M.Domain}

/-- 一个名字在一张正测试上始终命中源谓词。 -/
set_predicate Eu_mark_d / eu_mark_m (ω d L F B p) in M using (Extensional M) :=
  ⟪∃ n a U T, n ∈ ω ∧ Co_inj0_d(n,L,a) ∧ rd_entry0_sat_l(a,U,F) ∧ T ∈ U ∧
    ∀ e, Fn0_d(L,d,e) → ∀ t, Cp0_d(n,L,d,a,e,t) → t ∈ T →
      ∀ x, Ew_value_d(d,L,p,e,x) → x ∈ B⟫

theoremₛ eu_mark_iff_l :
    Eu_mark_d ω d L F B p ↔
      Ew_big_d ω d L F (fun e => ∀ x, Ew_value_d d L p e x → M.mem x B) := Iff.rfl

/-- 任意源谓词的逐点解释与代表元选择无关。 -/
def Eu_marks_d (ω d L F J A V : M.Domain) : Prop :=
  ∀ p x, Rd_entry_d p x J → (M.mem x V ↔ Eu_mark_d ω d L F A p)

/-- 一个已坍塌的正次数商，保存原谓词、目标谓词及计算它们的名字图。 -/
structure Eu_quot_d (l : M.Models KP) (ω c X B R d H P L F G Q Y J b U S : M.Domain) (kind : Ru_kind M) : Prop where
  source : Eu_base_d l ω c X B R d H P kind
  order : ∃ A α, M.IsOrdinal α ∧ InnerModel.Ja_value_d A α X ∧
    Rs_def_d source.model (n := 2) (fun v => Ra_cut_d A (v 0) (v 1))
  measures : Ew_source_d l ω d L H F
  raw : Ew_raw_d ω d L P X F G Q
  collapse : Wc_map_d G Q Y J
  target : Spred_d (kp_pair_l l) b Y U S
  marks : Eu_marks_d ω d L F J B U

variable {kind : Ru_kind M}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z

include Z in
theoremₛ Ew_raw_d.predicate_l (hw : M.IsOmega ω) (base : Ew_source_d k ω d L H F)
    (sep : Ew_separates_d ω d L P X F)
    (raw : Ew_raw_d ω d L P X F G Q) (col : Wc_map_d G Q Y J) (B : M.Domain) :
    ∃ U, M.MemberSubset U Y ∧ Eu_marks_d ω d L F J B U := by
  obtainₛ U,cut := ⟪x ∈ Y | ∃ p ∈ G, rd_entry0_sat_l(p,x,J) ∧ Eu_mark_d(ω,d,L,F,B,p)⟫
  refine ⟨U,fun _ h => ((cut _).mp h).1,fun u y uy => ?_⟩
  obtain ⟨ug,yy⟩ := col.function.bound_l uy
  refine ⟨fun h => ?_,fun mark => (cut _).mpr ⟨yy,u,ug,uy,mark⟩⟩
  haveₛ⟨_,v,vg,vy,mark⟩ := (cut _).mp h
  have eq := (raw.equal_l Z hw base sep col vy uy).mp rfl
  apply eu_mark_iff_l.mpr
  have both := (eu_mark_iff_l.mp mark).and_l Z base hw ((ew_cmp_iff_l true).mp eq)
  refine both.mono_l fun e fe ok z uz => ?_
  haveₛ⟨w,_,vw,_⟩ := ((raw.node _).mp vg).value_l k fe
  have same : w = z := ok.2 w z vw uz
  exact same ▸ ok.1 _ vw

variable (src : Eu_base_d k ω c X B R d H P kind)
include Z src

/-- 以常值名字保证坍塌非空，再由原始关系上的谓词解释得到目标模型。 -/
theoremₛ Eu_base_d.quotient_l (oa : M.IsOrdinal α) (lx : InnerModel.Ja_value_d A α X)
    (old : Rs_def_d src.model (n := 2) (fun v => Ra_cut_d A (v 0) (v 1)))
    (base : Ew_source_d k ω d L H F) (raw : Ew_raw_d ω d L P X F G Q)
    (col : Wc_map_d G Q Y J) : ∃ b U S, Eu_quot_d k ω c X B R d H P L F G Q Y J b U S kind := by
  haveₛ⟨_,_,_,_,lh,ht,dt,_,bound⟩ := src.levels
  have dx := ja_value_mono_l K bound.above lh bound.level d ((ht d).mp dt).1
  haveₛ⟨p,⟨n,a,f,tag,nw,key,fx,fun'⟩,_⟩ :=
    (ja_generated_source_l Z src.omega oa lx dx).constant_l Z src.omega L dx
  have pg := (raw.node p).mpr ⟨n,a,f,tag,nw,key,src.internal_l Z _ fx,fun'⟩
  haveₛ⟨x,xy,_⟩ := col.function.2.1 _ pg
  haveₛ⟨U,sub,marks⟩ := raw.predicate_l Z src.omega base (src.separates_l Z base oa lx old) col B
  haveₛ⟨b,S,out⟩ := spred_exists_l I Z ⟨x,xy⟩ sub
  exact ⟨b,U,S,src,⟨A,α,oa,lx,old⟩,base,raw,col,out,marks⟩

end YesMetaZFC.SetTheory.LargeCardinal
