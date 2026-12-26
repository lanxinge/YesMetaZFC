import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParallelTrace

/-! # 小矩形上两坐标同时变化的截面
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {X Y c e R S j g P P' i A z h D D' q p u v B Q T : M.Domain}
variable {Q' T' K l : M.Domain}

private set_predicate Rj_cover_d / rj_cover_m (D T P) in M :=
  ⟪∀ u ∈ D, ∀ z ∈ T, ∃ p ∈ P, kpair0_sat_l(p,u,z)⟫

private theoremₛ rj_cover_delta_l {l} (D T P : Term l) : (rj_cover_m D T P).IsDelta0 :=
  .forallMem _ (.forallMem _ (.existsMem _ (kpair0_delta_l ..)))

private def rj_cells_d (X : M.Domain) (Φ : M.Domain → M.Domain → Prop) (p : M.Domain) : Prop :=
  ∃ z, M.mem z X ∧ ∃ u, M.mem u X ∧ KPair_d M p u z ∧ Φ u z

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {sx : Spred_d I c X A R} {sy : Spred_d I e Y B S}
    {g h : Ru_kind M} (lang : Rj_lang_d k X Y j g h)
    {Φ Ψ : M.Domain → M.Domain → Prop}
include Z lang

/-- 把一次截面取像同时用于整个矩形，实参 u 与理论条目 z 都允许是新元素。 -/
theoremₛ Rj_trace_d.rectangle_l (trace : Rj_trace_d sx sy j g h P P')
    (prod : M.IsCartesianProduct I P D T) (pp : Rd_entry_d P P' j)
    (dd : Rd_entry_d D D' j) (tt : Rd_entry_d T T' j) (qq : Rd_entry_d Q Q' j)
    (test : Rj_def_d sx sy j g h (l := 2) (fun v => Φ (v 0) (v 1)) (fun v => Ψ (v 0) (v 1)))
    (read : ∀ u, M.mem u D → ∀ z, M.mem z T → (Rd_entry_d u z Q ↔ Φ u z)) :
    ∀ u, M.mem u D' → ∀ z, M.mem z T' → (Rd_entry_d u z Q' ↔ Ψ u z) := by
  have map := lang.map
  have fn := map.inject.1
  have rect : Rj_cover_d D T P := by
    intro u ud z zt
    haveₛ⟨p,pair⟩ := I.total u z
    exact ⟨p,(prod p).mpr ⟨u,ud,z,zt,pair⟩,pair⟩
  have high : Rj_cover_d D' T' P' := by
    transferₛ from rect via map.delta using [dd,tt,pp,rj_cover_delta_l] reading rj_cover_sat_l
  have tag := (rj_pair_l Z lang.tx lang.ty sx sy).raise_l Z lang
  have both := (tag.and_l Z lang (test.rename_l (fun i => ([0,1] : List (Fin 3)).get i))).ex_l.ex_l
  have cut (p : M.Domain) (hp : M.mem p P) : M.mem p Q ↔ rj_cells_d X Φ p := by
    haveₛ⟨u,ud,z,zt,pair⟩ := (prod _).mp hp
    constructor
    · intro pq
      exact ⟨z,lang.tx _ (fn.input_mem_of_pairMember tt) _ zt,u,lang.tx _ (fn.input_mem_of_pairMember dd) _ ud,
        pair,(read u ud z zt).mp ⟨p,pair,pq⟩⟩
    rintro ⟨_,_,_,_,key,ok⟩
    obtain ⟨rfl,rfl⟩ := I.injective pair key
    haveₛ⟨q,tag',hit⟩ := (read u ud z zt).mpr ok
    exact I.unique tag' pair ▸ hit
  have target := trace (rj_cells_d X Φ) (rj_cells_d Y Ψ) _ _ qq both cut
  intro u ud z zt
  haveₛ⟨p,hp,pair⟩ := high u ud z zt
  constructor
  · rintro ⟨q,key,hit⟩
    haveₛ⟨_,_,_,_,tag',ok⟩ := (target p hp).mp (I.unique key pair ▸ hit)
    obtain ⟨rfl,rfl⟩ := I.injective pair tag'
    exact ok
  exact fun ok => ⟨p,pair,(target p hp).mpr ⟨z,lang.ty _ (fn.output_mem_of_pairMember tt) _ zt,
    u,lang.ty _ (fn.output_mem_of_pairMember dd) _ ud,pair,ok⟩⟩

end YesMetaZFC.SetTheory.InnerModel
