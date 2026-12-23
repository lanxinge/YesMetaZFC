import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.DefinableRelations
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.Witness

/-! # 逐点关系的存在量化
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S d P i x y b H F p v w B J L Q U : M.Domain}
variable {G K l : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {kind : Ru_kind M}
variable (uq : Eu_quot_d k ω c X B R d H P L F G Q Y J b U S kind)
include Z uq

/-- 一级矩阵在商中与逐点判定相符，则对首个变元取存在量词仍相符。 -/
theoremₛ Eu_relation_d.exists_l {l : Nat} {Φ Ψ : (Fin (l+1) → M.Domain) → Prop}
    (test : Rs_def_d uq.source.model Φ) (move : Eu_relation_d ω d L F J Φ Ψ) :
    Eu_relation_d (l := l) ω d L F J
      (fun v => ∃ x, M.mem x X ∧ Φ (Fin.cases x v))
      (fun v => ∃ y, M.mem y Y ∧ Ψ (Fin.cases y v)) := by
  intro ps v vals
  have row {p y} (py : Rd_entry_d p y J) :
      ∀ i, Rd_entry_d ((Fin.cases p ps : Fin (l+1) → M.Domain) i)
        ((Fin.cases y v : Fin (l+1) → M.Domain) i) J := Fin.cases py vals
  constructor
  · rintro ⟨y,yy,yes⟩
    haveₛ⟨p,pg,py⟩ := uq.collapse.onto _ yy
    refine Ew_big_d.mono_l ((move (row py)).mp yes) fun e fe good w read => ?_
    haveₛ⟨x,xx,px,_⟩ := ((uq.raw.node _).mp pg).value_l k fe
    exact ⟨x,xx,good (Fin.cases x w) (Fin.cases px read)⟩
  intro positive
  have nodes i := (uq.raw.node _).mp (uq.collapse.function.bound_l (vals i)).1
  haveₛ⟨_,_,oa,lx,old⟩ := uq.order
  haveₛ⟨p,np,hit⟩ := uq.source.witness_l Z uq.measures nodes oa lx old test positive
  haveₛ⟨y,yy,py⟩ := uq.collapse.function.2.1 _ ((uq.raw.node _).mpr np)
  exact ⟨y,yy,(move (row py)).mpr hit⟩

end YesMetaZFC.SetTheory.LargeCardinal
