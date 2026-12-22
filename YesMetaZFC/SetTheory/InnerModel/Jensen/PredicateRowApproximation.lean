import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateApproachability

/-! # 有界矩形已在旧层时的短 club

一族有界初段覆盖 θ。为了在旧层中重建 club 的一段，
只需知道一块有界矩形上的成员关系，不必先在该层收集整族初段。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω A a X b Y θ κ V Q h L i x y : M.Domain}
variable {α β γ c D E U W C f g : M.Domain}
variable {B P p q r j u v w z ξ η : M.Domain}
variable {H R G t T : M.Domain}

open Ideal

set_predicate Ra_row_cut_d / ra_row_cut_m (R i a y) in M :=
  ⟪y ⊆ a ∧ ∃ j ∈ i, ∀ z ∈ a, z ∈ y ↔ ∃ r ∈ j, rd_entry0_sat_l(r,z,R)⟫

/-- 第 i 个前缀的并为 a 时，所有较早的前缀并都能从 i × a 上的限制读出。 -/
theoremₛ ra_row_cut_l (oi : M.IsOrdinal i) (un : Oc_row_union_d I θ P i a)
    (read : ∀ r z, M.mem r i → M.mem z a → (Rd_entry_d r z R ↔ Rd_entry_d r z P)) :
    Ra_row_cut_d R i a y ↔ ∃ j, M.mem j i ∧ Oc_row_union_d I θ P j y := by
  constructor
  · rintro ⟨sub,j,ji,all⟩
    refine ⟨j,ji,fun z => ?_⟩
    constructor
    · intro zy
      have za := sub z zy
      obtain_dep ⟨r,rj,rz⟩ := (all z za).mp zy
      exact ⟨((un z).mp za).1,r,rj,(read r z (oi.transitive j ji r rj) za).mp rz⟩
    · rintro ⟨zt,r,rj,rz⟩
      have ri := oi.transitive j ji r rj
      have za := (un z).mpr ⟨zt,r,ri,rz⟩
      exact (all z za).mpr ⟨r,rj,(read r z ri za).mpr rz⟩
  · rintro ⟨j,ji,u⟩
    refine ⟨fun z zy => ?_,j,ji,fun z za => ?_⟩
    · obtain_dep ⟨zt,r,rj,rz⟩ := (u z).mp zy
      exact (un z).mpr ⟨zt,r,oi.transitive j ji r rj,rz⟩
    · exact (u z).trans ((and_iff_right ((un z).mp za).1).trans
        (exists_congr fun r => and_congr_right fun rj => (read r z (oi.transitive j ji r rj) za).symm))

theoremₛ ja_rows_approach_l (oa : M.IsOrdinal α) (lx : Ja_value_d A α X) (ht : Ra_height_d θ X)
    (lk : M.IsLimitOrdinal κ) (ot : M.IsOrdinal θ) (sub : M.MemberSubset κ θ) (rows : Oc_rows_d I κ θ P)
    (old : ∀ i a, M.mem i κ → M.mem a θ → ∃ R, M.mem R X ∧
      ∀ r z, M.mem r i → M.mem z a → (Rd_entry_d r z R ↔ Rd_entry_d r z P)) :
    ∃ C, Ra_approach_d k κ θ X C := by
  obtain_dep ⟨C,club,short,cut⟩ := rows.club_l I Z lk ot
  refine ⟨C,club,short,fun ξ xt => ?_⟩
  obtain_dep ⟨i,a,ik,at',un,window⟩ := cut ξ xt
  obtain_dep ⟨R,rx,read⟩ := old i a ik at'
  let φ : Delta0UnarySchema 3 := {
    code := closedₛ ra_row_cut_m (.bound 1) (.bound 2) (.bound 3) .newest
    delta0 := deltaₛ .conj (.atom ..) (.existsMem _ (.forallMem _
      (.iff (.mem ..) (.existsMem _ (rd_entry0_delta_l ..))))) }
  let ρ : Env M 3 := ⟨fun j => [R,i,a].get j,fun _ => X⟩
  have sat y : φ.toUnarySchema.denote ρ y ↔ Ra_row_cut_d R i a y := readₛ ra_row_cut_sat_l Z.1 ..
  obtain_dep ⟨D,dx,sep⟩ := ja_separation_l Z oa lx ((ht ξ).mp xt).1 φ ρ
    (Fin.cases rx (Fin.cases ((ht i).mp (sub i ik)).1 (Fin.cases ((ht a).mp at').1 (fun j => j.elim0))))
  refine ⟨D,dx,fun y => (sep y).trans ?_⟩
  have test := (sat y).trans ((ra_row_cut_l Z (lk.1.mem ik) un read).trans (window y).symm)
  exact (and_congr_right fun _ => test).trans ⟨And.right,fun h => ⟨h.2,h⟩⟩

end YesMetaZFC.SetTheory.InnerModel
