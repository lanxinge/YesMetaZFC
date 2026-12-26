import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.Values

/-! # 正次数商的关系判定
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X c e R d P i a n z t h H D F v w B L Q U Q' : M.Domain}
variable {K : M.Domain}

/-- 用单个正条件保证任意一次求值都满足给定关系。 -/
def Eu_true_d {l : Nat} (ω d L F : M.Domain) (ps : Fin l → M.Domain)
    (Φ : (Fin l → M.Domain) → Prop) : Prop :=
  Ew_big_d ω d L F fun e => ∀ v : Fin l → M.Domain, (∀ i, Ew_value_d d L (ps i) e (v i)) → Φ v

variable {kind : Ru_kind M}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z

variable (src : Eu_base_d k ω c X B R d H P kind)
include Z src
variable {l : Nat} {ps : Fin l → M.Domain} {Φ : (Fin l → M.Domain) → Prop}
    (base : Ew_source_d k ω d L H F) (nodes : ∀ i, Eg_word_d ω P d L X (ps i))
include base nodes

/-- 由同一份低层测试同时判定公式及其否定。否定不用再编为一级存在式，
只需在同一有限幂上取补。 -/
theoremₛ Eu_base_d.decide_l (test : Ru_def_d src.model kind Φ) :
    Eu_true_d ω d L F ps Φ ∨ Eu_true_d ω d L F ps (fun v => ¬ Φ v) := by
  haveₛ⟨z,zero,zw⟩ := src.omega.1.1
  have key : Co_inj0_d z L z := ⟨⟨fun _ h => (zero _ h).elim,fun _ h => (zero _ h).elim,
    fun _ h => (zero _ h).elim⟩,fun i h => (zero i h).elim⟩
  haveₛ⟨n,a,D,nw,inj,_,dh,sp,_,fs,rep⟩ := src.common_l Z nodes zw key
  haveₛ⟨U,au⟩ := base.measures.total _ _ nw inj.1
  have ultra := base.measures.at_l Z.1 au inj.1 sp
  haveₛ⟨Q,qh,read⟩ := src.section_l Z dh (fs := fs) (fun i => (rep i).1) test
  have sub : M.MemberSubset Q D := fun _ h => ((read _).mp h).1
  have eval e (fe : Fn0_d L d e) t (ct : Cp0_d n L d a e t)
      (v : Fin l → M.Domain) (val : ∀ i, Ew_value_d d L (ps i) e (v i)) :
      M.mem t Q ↔ Φ v := by
    have hit i := ((rep i).read_l Z (nodes i) fe ct).mp (val i)
    have fn i := (rep i).2.1.at_l Z.1 sp
    refine ⟨fun h => ?_,fun h => (read t).mpr ⟨(sp _).mpr ct.1,v,
      fun i => ((fn i).bound_l (hit i)).2,hit,h⟩⟩
    haveₛ⟨_,w,_,out,ok⟩ := (read t).mp h
    have eq : w = v := funext fun i => (fn0_function_l k (fn i)).1.2 _ _ _ (out i) (hit i)
    exact eq ▸ ok
  haveₛ⟨_,_,_,lt,lh,_⟩ := src.levels
  haveₛ⟨Q',qh',diff⟩ := (ja_value_closed_l K lt.1 lh).1.exists_l k .diff dh qh dh
  rcases ultra.decides Q Q' qh sub qh' diff with hit | miss
  · exact .inl ⟨n,a,U,Q,nw,inj,au,hit,fun e fe t ct tq v val => (eval e fe t ct v val).mp tq⟩
  exact .inr ⟨n,a,U,Q',nw,inj,au,miss,fun e fe t ct tq v val h =>
    ((diff _).mp tq).2 ((eval e fe t ct v val).mpr h)⟩

omit src in
theoremₛ Eu_true_d.not_l (pos : Eu_true_d ω d L F ps Φ)
    (neg : Eu_true_d ω d L F ps (fun v => ¬ Φ v)) (hw : M.IsOmega ω) : False := by
  haveₛ⟨e,fe,yes,no⟩ := Ew_big_d.compatible_l Z base hw pos neg
  haveₛ⟨v,h⟩ := ew_tuple_l fun i => (nodes i).value_l k fe
  exact no v (fun i => (h i).2.1) (yes v fun i => (h i).2.1)

end YesMetaZFC.SetTheory.LargeCardinal
