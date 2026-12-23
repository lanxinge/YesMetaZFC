import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.Generation

/-! # 三元组名字的有界分解
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d P i x y a b r V z t h H F q : M.Domain}
variable {p u v w η B J L Q s T U G K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {kind : Ru_kind M} (uq : Eu_quot_d k ω c X B R d H P L F G Q Y J b U S kind)
include Z uq

/-- 把一个逐点为三元组的名字拆成三个值。取一个含商值的传递集，
便能把三个分量的存在都写成有界问题。 -/
theoremₛ Eu_quot_d.unpack_l (st : Rd_entry_d s t J)
    (triple : Ew_big_d ω d L F fun e => ∀ w, Ew_value_d d L s e w → ∃ i x z, Rd_triple_d w i x z) :
    ∃ a y T, M.mem a Y ∧ M.mem y Y ∧ M.mem T Y ∧ Rd_triple_d t a y T := by
  haveₛ⟨⟨_,_,_,_,_,_,_,ly⟩,_⟩ := uq.level_l Z
  haveₛ⟨V,vy,tv,tt⟩ := ja_transitive_enclosure_l Z ly (uq.collapse.function.bound_l st).2
  haveₛ⟨p,_,pv⟩ := uq.collapse.onto _ vy
  let ps : Fin 2 → M.Domain := fun i => [s,p].get i
  let v : Fin 2 → M.Domain := fun i => [t,V].get i
  have vals : ∀ i, Rd_entry_d (ps i) (v i) J := by rowₛ
  let Φ := fun u : Fin 2 → M.Domain => M.TransitiveSet (u 1) → M.mem (u 0) (u 1) →
    ∃ i, M.mem i (u 1) ∧ ∃ x, M.mem x (u 1) ∧ ∃ z, M.mem z (u 1) ∧ Rd_triple_d (u 0) i x z
  have read : Φ v ↔ Eu_true_d ω d L F ps Φ := by
    refine uq.read_l Z vals
      (set! (w V) ⟪⌜Formula.isTransitive⌝ₚ(V) → w ∈ V →
        ∃ i ∈ V, ∃ x ∈ V, ∃ z ∈ V, ⌜rd_triple0_m⌝ₚ(w,i,x,z)⟫)
      (.imp (Formula.isTransitive_delta0 _) (.imp (.mem ..) (.existsMem _
        (.existsMem _ (.existsMem _ (rd_triple0_delta_l ..)))))) (by closedₛ) ?_
    intro η
    simp only [Formula.satisfies_imp_iff,Formula.satisfies_isTransitive_iff,Formula.satisfies_mem_iff,
      Formula.satisfies_existsMem_iff,rd_triple0_sat_l Z.1]
    rfl
  have yes : Φ v := by
    refine read.mpr (triple.mono_l fun e fe hit u eval tr mem => ?_)
    haveₛ⟨i,x,z,h,pair,tag⟩ := hit _ (eval 0)
    haveₛ⟨iv,hv⟩ := tag.mem_l M tr mem
    haveₛ⟨xv,zv⟩ := pair.mem_l M tr hv
    exact ⟨i,iv,x,xv,z,zv,h,pair,tag⟩
  haveₛ⟨a,av,y,yv,T,Tv,tag⟩ := yes tv tt
  have sub := uq.collapse.transitive _ vy
  exact ⟨a,y,T,sub _ av,sub _ yv,sub _ Tv,tag⟩

/-- 分量名字共同代表原三元组。 -/
theoremₛ Eu_quot_d.triple_read_l (st : Rd_entry_d s t J) (pa : Rd_entry_d p a J)
    (qy : Rd_entry_d q y J) (rT : Rd_entry_d r T J) (tag : Rd_triple_d t a y T) :
    Ew_big_d ω d L F fun e => ∀ w i x z, Ew_value_d d L s e w → Ew_value_d d L p e i →
      Ew_value_d d L q e x → Ew_value_d d L r e z → Rd_triple_d w i x z := by
  let ps : Fin 4 → M.Domain := fun i => [s,p,q,r].get i
  let v : Fin 4 → M.Domain := fun i => [t,a,y,T].get i
  have vals : ∀ i, Rd_entry_d (ps i) (v i) J := by rowₛ
  have read := uq.read_l Z vals (set! (w i x z) ⟪⌜rd_triple0_m⌝ₚ(w,i,x,z)⟫)
    (rd_triple0_delta_l ..) (by closedₛ)
    (Φ := fun v => Rd_triple_d (v 0) (v 1) (v 2) (v 3)) (fun _ => rd_triple0_sat_l Z.1 ..)
  refine Ew_big_d.mono_l (read.mp tag) fun _ _ ok w i x z sw pi qx rz => ?_
  exact ok (fun j => [w,i,x,z].get j) (by rowₛ)

end YesMetaZFC.SetTheory.LargeCardinal
