import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.DefinableRelations

/-! # 逐点唯一指定的商对象
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S d P i x y a b r z t h H F q p v : M.Domain}
variable {w B J L Q U G K z' : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z

variable {kind : Ru_kind M}
variable (uq : Eu_quot_d k ω c X B R d H P L F G Q Y J b U S kind)
include Z uq

/-- 一个码在正条件上逐点指定代表 r 的值，就在商中唯一指定其坍塌值。 -/
theoremₛ Eu_relation_d.unique_l {Φ Ψ : M.Domain → M.Domain → Prop}
    (move : Eu_relation_d ω d L F J (l := 2) (fun v => Φ (v 0) (v 1)) (fun v => Ψ (v 0) (v 1)))
    (pw : Rd_entry_d p w J) (ry : Rd_entry_d r y J)
    (run : Ew_big_d ω d L F (fun e => ∀ v z, Ew_value_d d L p e v → M.mem z X →
      (Φ v z ↔ Ew_value_d d L r e z))) (zx : M.mem x Y) : Ψ w x ↔ x = y := by
  have hw := uq.source.omega
  haveₛ⟨_,_,oa,lx,old⟩ := uq.order
  have sep := uq.source.separates_l Z uq.measures oa lx old
  haveₛ⟨q,_,qx⟩ := uq.collapse.onto _ zx
  have node {p a} (pa : Rd_entry_d p a J) := (uq.raw.node _).mp (uq.collapse.function.bound_l pa).1
  let ps : Fin 2 → M.Domain := Fin.cases p (fun _ => q)
  have vals : ∀ i, Rd_entry_d (ps i) ([w,x].get i) J := by rowₛ
  refine (move vals).trans (Iff.trans ?_ ((uq.raw.equal_l Z hw uq.measures sep uq.collapse qx ry).trans
    (ew_cmp_iff_l true)).symm)
  constructor
  · intro yes
    refine (Ew_big_d.and_l Z uq.measures hw run yes).mono_l fun e fe h z t qz rt => ?_
    haveₛ⟨v,_,pv,_⟩ := (node pw).value_l k fe
    haveₛ⟨z',zx',_,unit⟩ := (node qx).value_l k fe
    have zx : M.mem z X := unit _ qz ▸ zx'
    exact (node ry).unique_l k fe ((h.1 _ _ pv zx).mp (h.2 (fun i => [v,z].get i) (by rowₛ))) rt
  intro yes
  refine (run.and_l Z uq.measures hw yes).mono_l fun e fe h v eval => ?_
  haveₛ⟨t,tx,rt,_⟩ := (node ry).value_l k fe
  have eq : v 1 = t := h.2 _ _ (eval 1) rt
  exact (h.1 (v 0) _ (eval 0) (eq.symm ▸ tx)).mpr (eq.symm ▸ rt)

end YesMetaZFC.SetTheory.LargeCardinal
