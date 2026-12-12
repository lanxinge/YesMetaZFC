import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFiniteMapElementarity
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTraceSigma

/-! # 相对 Jensen 层之间的共尾嵌入

把目标的有限见证放在一个传递集合里，再用共尾性放入一个传递像界。
该界内的谓词由同一张图带来的迹表示，故有界初等性已经能够反射 Σ₁。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

set_predicate Ra_cofinal_d / ra_cofinal_m (Y j) in M using Z.1 :=
  ⟪∀ y ∈ Y, ∃ x z, rd_entry0_sat_l(x,z,j) ∧ y ∈ z⟫

namespace Ra_fin_map_d
variable {X A Y B j : M.Domain}

theorem cover_l (f : Ra_fin_map_d k X A Y B j) (lx : Ra_level_d A X) (ly : Ra_level_d B Y)
    (co : Ra_cofinal_d Y j) (L : List M.Domain) (hL : ∀ y ∈ L, M.mem y Y) (ne : ∃ y, M.mem y Y) :
    ∃ U V, Rd_entry_d U V j ∧ M.TransitiveSet U ∧ M.TransitiveSet V ∧ ∀ y ∈ L, M.mem y V := by
  obtain_dep ⟨_, _, hx⟩ := lx
  obtain_dep ⟨a, oa, hy⟩ := ly
  obtain_dep ⟨y, yy⟩ := ne
  obtain_dep ⟨T, ty, tt, _⟩ := ja_transitive_enclosure_l Z hy yy
  obtain_dep ⟨D, dy, td, _, all⟩ := rd_finite_enclosed_l k (ja_value_closed_l K oa hy).1 ty tt L
    (fun t ht => ja_transitive_enclosure_l Z hy (hL t ht))
  obtain_dep ⟨x, z, xz, dz⟩ := co D dy
  obtain_dep ⟨U, ux, tu, xu⟩ := ja_transitive_enclosure_l Z hx (f.inject.1.input_mem_of_pairMember xz)
  obtain_dep ⟨V, _, uv⟩ := f.inject.1.2.2 U ux
  have tv := f.transitive uv tu
  exact ⟨U, V, uv, tu, tv, fun t ht => tv D (tv z ((f.member xz uv).mp xu) D dz) t (all t ht)⟩

theorem sigma1_l {c R d S : M.Domain} (f : Ra_fin_map_d k X A Y B j)
    (lx : Ra_level_d A X) (ly : Ra_level_d B Y) (co : Ra_cofinal_d Y j)
    (sx : Spred_d I c X A R) (sy : Spred_d I d Y B S) :
    Spred_s1map_d I c R d S j sx.1 sy.1 := by
  obtain_dep ⟨a, oa, hx⟩ := lx
  obtain_dep ⟨b, ob, hy⟩ := ly
  have tx := ja_value_trans_l K hx
  have ty := ja_value_trans_l K hy
  have g := f.s0_l Z ⟨a, oa, hx⟩ ty sx sy
  refine ⟨f.inject, ?_⟩
  intro n p cp dp ρ η par
  refine ⟨g.sigma1_forward_l I dp cp ρ η par, ?_⟩
  intro h
  let r (i : Fin n) : Fin (n+2) := i.succ.succ
  let u : Term (n+2) := .bound 0
  let t : Term (n+2) := .bound 1
  obtain ⟨q, dq, cq, read⟩ := pr_trace_sigma_l I dp cp r u t rfl rfl
  obtain ⟨L, hit⟩ := (read k sy ty η).2 h
  let D : List {y // M.mem y Y} := List.append (List.ofFn η.bound) L
  obtain_dep ⟨U, V, uv, tu, tv, all⟩ :=
    f.cover_l Z ⟨a, oa, hx⟩ ⟨b, ob, hy⟩ co (D.map Subtype.val) (by
      intro y yy
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp yy
      exact v.property) sy.1.2.1
  have mem y (yd : y ∈ D) := all y.val (List.mem_map_of_mem yd)
  have into i := mem (η.bound i) (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
  have ux := f.inject.1.input_mem_of_pairMember uv
  have vy := f.inject.1.output_mem_of_pairMember uv
  obtain_dep ⟨P, cut⟩ := ra_cut_exists_l k A U
  obtain_dep ⟨Q, _, pq⟩ := f.inject.1.2.2 P ((ja_value_closed_l K oa hx).2 U ux P cut)
  let ξ : Env M (n+2) := ⟨Fin.cases U (Fin.cases P (fun i => (ρ.bound i).val)), fun _ => U⟩
  let ζ : Env M (n+2) := ⟨Fin.cases V (Fin.cases Q (fun i => (η.bound i).val)), fun _ => V⟩
  have src : Pr_trace_env_d I (hs := sx) r u t ρ ξ :=
    ⟨tu, tx U ux, fun i => ⟨rfl, (f.member (par i) uv).mpr (into i)⟩,
      fun x hx => (((ra_cut_iff_l.mp cut) x).trans (and_iff_right hx)).symm⟩
  have dst : Pr_trace_env_d I (hs := sy) r u t η ζ :=
    ⟨tv, ty V vy, fun i => ⟨rfl, into i⟩,
      fun x hx => (((ra_cut_iff_l.mp (f.cut uv pq cut)) x).trans (and_iff_right hx)).symm⟩
  exact (read k sx tx ρ).1 ξ src ((g.base_l I k sx sy tx ty dq cq ξ ζ
    (Fin.cases uv (Fin.cases pq par))).mpr (hit ζ dst fun y hy => mem y (List.mem_append_right _ hy)))

end Ra_fin_map_d
end YesMetaZFC.SetTheory.InnerModel
