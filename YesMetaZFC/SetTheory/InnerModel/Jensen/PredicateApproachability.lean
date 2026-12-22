import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGraphChain

/-! # 低子集一致时的可逼近性

给定一条共尾的递增部分图族，逐个阶段的整份历史在前驱 U 中。
从中取一个序型不超过 κ 的 club。每个真初段先由一份有界历史在 U 中分离，
再用 κ 子集的一致性降回旧层 X。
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
variable {B P p q r s j u v w z ξ η : M.Domain}
open Ideal

private set_predicate Ra_early_cut_d / ra_early_cut_m (κ v D i a y) in M :=
  ⟪y ⊆ a ∧ ∃ j ∈ i, ∀ z ∈ a, z ∈ y ↔ ∃ r ∈ j, Ra_seen_d(κ,v,D,r,z)⟫

variable (l : M.Models KP) in
set_predicate Ra_approach_d / ra_approach_m (κ θ X C) in M using (kp_pair_l l),l.1 :=
  ⟪Oc_club_d(θ,C) ∧ (∃ τ r, Or_subset_rank_d(C,τ,r) ∧ τ ⊆ κ) ∧
    ∀ ξ ∈ θ, ∃ E ∈ X, ∀ y, y ∈ E ↔ y ∈ C ∧ y ∈ ξ⟫

variable (lk : M.IsLimitOrdinal κ) (lim : M.IsLimitOrdinal θ)
  (t : Ra_chain_d k κ θ U B)
  (bound : ∀ p, M.mem p B → ∃ v, M.mem v θ ∧
    ∀ i y, M.mem i κ → M.mem y θ → Rd_entry_d i y p → M.mem y v)
include lk lim t bound

private theoremₛ Ra_chain_d.cut_l
    (read : ∀ i z, M.mem i κ → M.mem z θ → (Rd_entry_d i z P ↔ Ra_seen_d κ θ B i z))
    (ik : M.mem i κ) (at' : M.mem a θ) (un : Oc_row_union_d I θ P i a) :
    ∃ D v, M.mem D U ∧ M.mem v θ ∧ ∀ y,
      Ra_early_cut_d κ v D i a y ↔ ∃ j, M.mem j i ∧ Oc_row_union_d I θ P j y := by
  obtain_dep ⟨p,pb,l,lk',w,wt,lw,aw⟩ := t.cofinal a at'
  obtain_dep ⟨D,du,hist⟩ := t.history p pb
  obtain_dep ⟨v,vt,bd⟩ := bound p pb
  have high : Ra_reach_d κ θ p a := ⟨l,lk',w,wt,lw,(lim.1.mem wt).transitive a aw⟩
  have same r (ri : M.mem r i) z (za : M.mem z a) :
      Rd_entry_d r z P ↔ Ra_seen_d κ v D r z := by
    have rk := lk.1.transitive i ik r ri
    have no (h : Ra_seen_d κ θ B r a) : False :=
      KP.mem_irrefl_d k a ((un a).mpr ⟨at',r,ri,(read r a rk at').mpr h⟩)
    exact (read r z rk (lim.1.transitive a at' z za)).trans
      (t.local_l Z lim.1 pb hist vt bd high rk no ((lim.1.mem at').transitive z za))
  have sub {j z} (ji : M.mem j i) (zt : M.mem z θ) (h : ∃ r, M.mem r j ∧ Rd_entry_d r z P) : M.mem z a :=
    (un z).mpr ⟨zt,h.imp fun r e => ⟨(lk.1.mem ik).transitive j ji r e.1,e.2⟩⟩
  refine ⟨D,v,du,vt,fun y => ⟨?_,?_⟩⟩
  · rintro ⟨ya,j,ji,h⟩
    refine ⟨j,ji,fun z => ⟨fun zy => ?_,?_⟩⟩
    · have za := ya z zy
      obtain_dep ⟨r,rj,rz⟩ := (h z za).mp zy
      exact ⟨lim.1.transitive a at' z za,r,rj,(same r ((lk.1.mem ik).transitive j ji r rj) z za).mpr rz⟩
    · rintro ⟨zt,r,rj,rz⟩
      have za := sub ji zt ⟨r,rj,rz⟩
      exact (h z za).mpr ⟨r,rj,(same r ((lk.1.mem ik).transitive j ji r rj) z za).mp rz⟩
  · rintro ⟨j,ji,h⟩
    refine ⟨fun z zy => sub ji ((h z).mp zy).1 ((h z).mp zy).2,j,ji,fun z za => ?_⟩
    exact (h z).trans ((and_iff_right (lim.1.transitive a at' z za)).trans
      (exists_congr fun r => and_congr_right fun rj => same r ((lk.1.mem ik).transitive j ji r rj) z za))

omit bound in
theoremₛ Ra_power_cut_d.approach_l (hw : M.IsOmega ω)
    (oa : M.IsOrdinal a) (lx : Ja_value_d A a X) (ht : Ra_height_d θ X)
    (kt : M.mem κ θ) (small : Ra_local_size_d κ θ X) (s : Ra_power_cut_d A a X κ c U) :
    ∃ C, Ra_approach_d k κ θ X C := by
  have bounded p (pb : M.mem p B) :=
    s.bounded_l Z hw lk oa lx lim ht kt small (t.graph p pb).1 (t.graph p pb).2
  have kx := ((ht κ).mp kt).1
  have low x (xt : M.mem x θ) := ja_value_mono_l K s.above lx s.level x ((ht x).mp xt).1
  obtain_dep ⟨P,rows,read⟩ := t.rows_l Z lim.1 lim.2.1 bounded
  obtain_dep ⟨C,club,short,cut⟩ := rows.club_l I Z lk lim.1
  refine ⟨C,club,short,fun ξ ξt => ?_⟩
  obtain_dep ⟨i,r,ik,rt,un,window⟩ := cut ξ ξt
  obtain_dep ⟨D,v,du,vt,early⟩ := t.cut_l Z lk lim bounded read ik rt un
  let φ : Delta0UnarySchema 5 := {
    code := closedₛ ra_early_cut_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest
    delta0 := deltaₛ .conj (.atom ..) (.existsMem _ (.forallMem _
      (.iff (.mem ..) (.existsMem _ (ra_seen_delta_l ..))))) }
  let ρ : Env M 5 := ⟨fun j => [κ,v,D,i,r].get j,fun _ => κ⟩
  have sat y : φ.denote ρ y ↔ Ra_early_cut_d κ v D i r y := readₛ ra_early_cut_sat_l Z.1 ..
  have it := lim.1.transitive κ kt i ik
  obtain_dep ⟨E,eu,sep⟩ := ja_separation_l Z s.ordinal s.level (low ξ ξt) φ ρ
    (Fin.cases (low κ kt) (Fin.cases (low v vt) (Fin.cases du
      (Fin.cases (low i it) (Fin.cases (low r rt) (fun j => j.elim0))))))
  have ex := s.initial_l Z oa lx kx small ξt eu (fun y h => ((sep y).mp h).1)
  refine ⟨E,ex,fun y => (sep y).trans ?_⟩
  have eq := (sat y).trans ((early y).trans (window y).symm)
  exact (and_congr_right fun _ => eq).trans ⟨fun h => h.2,fun h => ⟨h.2,h⟩⟩

end YesMetaZFC.SetTheory.InnerModel
