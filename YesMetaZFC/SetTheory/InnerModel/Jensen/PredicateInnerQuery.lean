import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateInnerMaster

/-! # 上层对任意一次纯理论查询的有界判定 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω Y e d P i a b t h D p u β m B T G ρ σ : M.Domain}
variable {θ K z q n l : M.Domain}

/-- 零行直接读取主码。后继行只问一次前行的整表图 D，并且只准问投射 σ 以下。 -/
set_predicate Rth_step_query_d / rth_step_query_m (Y P n D σ a p z) in M using (Extensional M) :=
  ⟪(num0_sat_l[0] (n) ∧ Rth_at_d(P,a,p,z)) ∨
    (¬ num0_sat_l[0] (n) ∧ ∃ b ∈ σ, ∃ q ∈ Y, ∃ T ∈ Y, Rth_at_d(D,b,q,T) ∧
      ∃ u ∈ Y, Se_quad_d(u,p,b,q,T) ∧ Rth_at_d(P,a,u,z))⟫

theoremₛ rth_step_query_delta_l {d} (Y P n D σ a p z : Term d) :
    (rth_step_query_m Y P n D σ a p z).IsDelta0 :=
  .disj (.conj (num0_delta_l ..) (rth_at_delta_l ..))
    (.conj (.neg (num0_delta_l ..)) (.existsMem _ (.existsMem _ (.existsMem _
      (.conj (rth_at_delta_l ..) (.existsMem _ (.conj (se_quad_delta_l ..) (rth_at_delta_l ..))))))))

def Rth_preceding_d (l : M.Models KP) (ω e Y θ n D σ : M.Domain) : Prop :=
  Num_d 0 n ∨ ∃ m, M.SuccessorOf n m ∧ Rth_level_d l ω e Y θ m D σ

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (ob : M.IsOrdinal β) (ly : Ja_value_d B β Y)
    (ot : M.IsOrdinal θ) (ht : Ra_height_d θ Y)
    (read : ∀ b q z, M.mem b Y → M.mem q Y → M.mem z Y →
      (Rth_at_d P b q z ↔ Ra_mc_row_d k ω e Y b q z))
include Z hw ob ly ot ht read

/-- 内层可缺少 t。给定它的外部语义，查询只使用主码和前一张图。 -/
theoremₛ Rth_preceding_d.query_l (prev : Rth_preceding_d k ω e Y θ n D σ)
    (ay : M.mem a Y) (py : M.mem p Y) (zy : M.mem z Y)
    (table : Rth_table_d k ω e Y θ n a p t) :
    M.mem z t ↔ Rth_step_query_d Y P n D σ a p z := by
  rcases prev with zero | ⟨m,step,lev⟩
  · rcases table with ⟨_,base⟩ | ⟨i,low,_⟩
    · exact (base z).trans ((read a p z ay py zy).symm.trans
        ⟨fun h => .inl ⟨zero,h⟩,fun h => h.elim And.right fun h => (h.1 zero).elim⟩)
    exact (zero i low).elim
  have pos : ¬ Num_d 0 n := fun h => h _ step.predecessor_mem
  rcases table with ⟨zero,_⟩ | ⟨i,_,G,ρ,next,lower,row⟩
  · exact (pos zero).elim
  obtain rfl := step.predecessor_eq Z.1 (hw.members_areOrdinals k _ lev.unfold_l.1) next
  obtain ⟨rfl,rfl⟩ := lev.unique_l Z hw ot lower
  constructor
  · intro zt
    haveₛ⟨b,bs,q,qy,T,ty,hit,u,tag,yes⟩ := (row z).mp zt
    have by' := ((ht _).mp ((lev.entry_l Z hw ot).mp hit).1).1
    have uy := tag.closed_l k (ja_value_closed_l K ob ly).1 py by' qy ty
    exact .inr ⟨pos,b,bs,q,qy,T,ty,hit,u,uy,se_quad_l.mpr tag,(read a u z ay uy zy).mpr yes⟩
  rintro (⟨zero,_⟩ | ⟨_,b,bs,q,qy,T,ty,hit,u,uy,tag,yes⟩)
  · exact (pos zero).elim
  exact (row z).mpr ⟨b,bs,q,qy,T,ty,hit,u,se_quad_l.mp tag,(read a u z ay uy zy).mp yes⟩

end YesMetaZFC.SetTheory.InnerModel
