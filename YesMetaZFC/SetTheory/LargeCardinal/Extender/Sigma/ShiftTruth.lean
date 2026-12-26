import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.ShiftSection
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.Decision
import YesMetaZFC.SetTheory.LargeCardinal.Extender.ShiftMeasures

/-! # 测度正测试与正次数移位的双向真值
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S d d' g P P' i a b δ A V n z t h H : M.Domain}
variable {D F F' u v w B L Q s T U W Q' T' H' π L' K l : M.Domain}

private set_predicate Ej_disjoint_d / ej_disjoint_m (T Q) in M := ⟪∀ t ∈ T, t ∉ Q⟫

private theoremₛ ej_disjoint_delta_l {l} (T Q : Term l) : (ej_disjoint_m T Q).IsDelta0 :=
  .forallMem _ (.neg (.mem ..))

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {g h : Ru_kind M}
variable (shift : Ej_map_d k ω c X A R d H P e Y B S δ H' P' d' π g h)
include Z shift
variable {l : Nat} {ps qs : Fin l → M.Domain} {Φ Ψ : (Fin l → M.Domain) → Prop}
variable (base : Ew_source_d k ω d L H F) (inj : Co_inj0_d L L' s)
    (push : Ew_push_d ω L L' F F' π s)
include base inj push
variable (nodes : ∀ i, Eg_word_d ω P d L X (ps i)) (next : ∀ i, Eg_word_d ω P' δ L' Y (qs i))
    (move : ∀ i, Ej_move_d shift L L' s (ps i) (qs i))
include nodes next move

variable (test : Rj_def_d shift.src.model shift.dst.model π g h Φ Ψ)
include test

/-- 同一次测度二择给出两边一致的真值。反面只需移送补集与原集不交，
不要求否定公式仍在同一语言中。 -/
theoremₛ Ej_map_d.decide_l :
    (Eu_true_d ω d L F ps Φ ∧ Eu_true_d ω δ L' F' qs Ψ) ∨
    (Eu_true_d ω d L F ps (fun v => ¬ Φ v) ∧ Eu_true_d ω δ L' F' qs (fun v => ¬ Ψ v)) := by
  haveₛ⟨z,zero,zw⟩ := shift.src.omega.1.1
  have key : Co_inj0_d z L z := ⟨⟨fun _ h => (zero _ h).elim,fun _ h => (zero _ h).elim,
    fun _ h => (zero _ h).elim⟩,fun i h => (zero i h).elim⟩
  haveₛ⟨n,a,D,nw,ha,_,dh,sp,cov,u,rep⟩ := shift.src.common_l Z nodes zw key
  haveₛ⟨b,ab⟩ := cp0_exists_l k ha.1 inj.1
  have hb := ew_move_inj_l k ha inj ab
  haveₛ⟨Q,Q',qh,sub,qq,left,right⟩ := shift.section_l Z nodes next move base.nonempty inj.1 nw ha ab
    dh sp cov rep test
  haveₛ⟨U,au⟩ := base.measures.total _ _ nw ha.1
  have ultra := base.measures.at_l Z.1 au ha.1 sp
  haveₛ⟨_,_,_,lt,lh,_⟩ := shift.src.levels
  haveₛ⟨T,th,diff⟩ := (ja_value_closed_l K lt.1 lh).1.exists_l k .diff dh qh dh
  rcases ultra.decides Q T qh sub th diff with hit | miss
  · haveₛ⟨W,⟨V,bv,wv⟩,small⟩ := push nw ha ab qq ⟨U,au,hit⟩
    exact .inl ⟨⟨n,a,U,Q,nw,ha,au,hit,fun w fw t ct tq v val => (left w fw t ct v val).mp tq⟩,
      n,b,V,W,nw,hb,bv,wv,fun w fw t ct tw v val => (right w fw t ct v val).mp (small _ tw)⟩
  have map := shift.lang.map
  have tx := (shift.src.source_l Z).2 _ th
  chaseₛ [map.inject] at T as ⟨T',_,tt⟩
  have apart : Ej_disjoint_d T Q := fun t h => ((diff _).mp h).2
  have sep : Ej_disjoint_d T' Q' := by
    transferₛ from apart via map.delta using [tt,qq,ej_disjoint_delta_l] reading ej_disjoint_sat_l
  haveₛ⟨W,⟨V,bv,wv⟩,small⟩ := push nw ha ab tt ⟨U,au,miss⟩
  exact .inr ⟨⟨n,a,U,T,nw,ha,au,miss,fun w fw t ct ht v val yes =>
    apart t ht ((left w fw t ct v val).mpr yes)⟩,n,b,V,W,nw,hb,bv,wv,fun w fw t ct tw v val yes =>
      sep t (small _ tw) ((right w fw t ct v val).mpr yes)⟩

/-- 仅用源商的测度相容性，就能向前移送正次数真值。 -/
theoremₛ Ej_map_d.forward_l (yes : Eu_true_d ω d L F ps Φ) : Eu_true_d ω δ L' F' qs Ψ := by
  rcases shift.decide_l Z base inj push nodes next move test with h | h
  · exact h.2
  exact (yes.not_l Z base nodes h.1 shift.src.omega).elim

theoremₛ Ej_map_d.truth_l (target : Ew_source_d k ω δ L' H' F') :
    Eu_true_d ω d L F ps Φ ↔ Eu_true_d ω δ L' F' qs Ψ := by
  rcases shift.decide_l Z base inj push nodes next move test with h | h
  · exact iff_of_true h.1 h.2
  exact iff_of_false (fun yes => yes.not_l Z base nodes h.1 shift.src.omega)
    (fun yes => yes.not_l Z target next h.2 shift.dst.omega)

end YesMetaZFC.SetTheory.LargeCardinal
