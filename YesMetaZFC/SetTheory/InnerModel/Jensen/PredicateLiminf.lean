import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateClass
import YesMetaZFC.Model.SetTheory.Internal.FiniteRecordRelative

/-! # 最终稳定的 Jensen 初段

递归取核后，阶段不必互为端延伸。极限处只收取最终恒定的严格初段，
并拼接这些初段的实际谓词迹。这给出背景扩展器构造极限步所用的被动层。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

variable (k : M.Models KP) in
set_predicate Ra_archive_prefix_d / ra_archive_prefix_m (F i β X A) in M using k, k.1 :=
  ⟪∃ p, ∃ v : 3, rd_entry0_sat_l(i, p, F) ∧ rt_tuple_sat_l(v, p) ∧
    KP.ord0_sat_l(v[0] ) ∧ β ∈ v[0] ∧ Ja_value_d(v[2] , v[0] , v[1] ) ∧
    Ja_value_d(v[2] , β, X) ∧ Ra_cut_d(v[2] , X, A)⟫

variable (k : M.Models KP) in
set_predicate Ra_stable_d / ra_stable_m (θ F β X A) in M using k, k.1 :=
  ⟪∃ i ∈ θ, ∀ j ∈ θ, (Formula.satisfies_extensionalEq_iff_eq(i, j) ∨ i ∈ j) →
    Ra_archive_prefix_d(F, j, β, X, A)⟫

variable (k : M.Models KP) in
private set_predicate Ra_stable_index_d / ra_stable_index_m (θ F β) in M using k :=
  ⟪∃ X A, Ra_stable_d(θ, F, β, X, A)⟫

variable (k : M.Models KP) in
private set_predicate Ra_stable_member_d / ra_stable_member_m (θ F x) in M using k :=
  ⟪∃ β X A, Ra_stable_d(θ, F, β, X, A) ∧ x ∈ A⟫

variable (k : M.Models KP) in
set_predicate Ra_liminf_d / ra_liminf_m (θ F δ Y P) in M using k :=
  ⟪KP.ord0_sat_l(δ) ∧ Ja_value_d(P, δ, Y) ∧
    (∀ β X A, Ra_stable_d(θ, F, β, X, A) ↔ β ∈ δ ∧ Ja_value_d(P, β, X) ∧ Ra_cut_d(P, X, A)) ∧
    ∀ x, x ∈ P ↔ Ra_stable_member_d(θ, F, x)⟫

theorem Ra_stable_d.ordinal_l {θ F β X A : M.Domain} (p : Ra_stable_d θ F β X A) : M.IsOrdinal β := by
  obtain_dep ⟨i, hi, tail⟩ := p
  obtain_dep ⟨_, _, _, _, o, lt, _, _, _⟩ := tail i hi (.inl rfl)
  exact o.mem lt

/-- 一个稳定初段自动给出每个更短的稳定初段，谓词逐项限制。 -/
theorem Ra_stable_d.below_l (Z : M.Models ZF) {θ F γ Y B β : M.Domain}
    (h : Ra_stable_d θ F γ Y B) (lt : M.mem β γ) :
    ∃ X A, Ra_stable_d θ F β X A := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  have oγ := h.ordinal_l
  obtain_dep ⟨X, hx⟩ := ja_value_exists_l K B β
  obtain_dep ⟨A, ha⟩ := ra_cut_exists_l k B X
  obtain_dep ⟨i, hi, hs⟩ := h
  refine ⟨X, A, i, hi, fun j hj ij => ?_⟩
  obtain_dep ⟨p, v, jf, code, o, bound, level, hy, hb⟩ := hs j hj ij
  have hyB := ja_value_trace_l K oγ hy hb
  have xy := ja_value_mono_l K (oγ.transitive β lt) hx hyB
  have same t (ht : M.mem t X) : M.mem t B ↔ M.mem t (v 2) :=
    ((ra_cut_iff_l.mp hb) t).trans (and_iff_right (xy t ht))
  exact ⟨p, v, jf, code, o, o.transitive γ bound β lt, level,
    ja_value_congr_l K (oγ.mem lt) hx same, ra_cut_iff_l.mpr fun t =>
      ((ra_cut_iff_l.mp ha) t).trans (and_congr_right fun ht => same t ht)⟩

/-- 两个稳定初段可在同一尾阶段读取，并且小段的谓词确为大段的限制。 -/
theorem Ra_stable_d.compat_l (Z : M.Models ZF) {θ F β γ X A Y B : M.Domain}
    (o : M.IsOrdinal θ) (fn : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) F)
    (h : Ra_stable_d θ F β X A) (p : Ra_stable_d θ F γ Y B)
    (le : M.MemberSubset β γ) : M.MemberSubset X Y ∧ Ra_cut_d B X A := by
  let K := ZF.models_kpi_l Z
  obtain_dep ⟨i, hi, u⟩ := h
  obtain_dep ⟨j, hj, v⟩ := p
  obtain_dep ⟨t, ht, it, jt⟩ : ∃ t, M.mem t θ ∧ (i = t ∨ M.mem i t) ∧ (j = t ∨ M.mem j t) := by
    rcases o.compare_eq_l Z.1 hi hj with rfl | ij | ji
    · exact ⟨i, hi, .inl rfl, .inl rfl⟩
    · exact ⟨j, hj, .inr ij, .inl rfl⟩
    · exact ⟨i, hi, .inl rfl, .inr ji⟩
  obtain_dep ⟨p, w, tp, cp, _, _, _, hx, ha⟩ := u t ht it
  obtain_dep ⟨q, w', tq, cq, _, _, _, hy, hb⟩ := v t ht jt
  have eq := fn.2 t p q tp tq
  subst q
  have eq : w = w' := rt_tuple_inj_l cp cq
  subst w'
  have xy := ja_value_mono_l K le hx hy
  exact ⟨xy, ra_cut_iff_l.mpr fun x => ((ra_cut_iff_l.mp ha) x).trans
    (and_congr_right fun hx => (((ra_cut_iff_l.mp hb) x).trans (and_iff_right (xy x hx))).symm)⟩

theorem Ra_stable_d.unique_l (Z : M.Models ZF) {θ F β X A Y B : M.Domain}
    (o : M.IsOrdinal θ) (fn : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) F)
    (h : Ra_stable_d θ F β X A) (p : Ra_stable_d θ F β Y B) : X = Y ∧ A = B := by
  have ⟨xy, ab⟩ := h.compat_l Z o fn p (fun _ h => h)
  have ⟨yx, ba⟩ := p.compat_l Z o fn h (fun _ h => h)
  exact ⟨Z.1.eq_of_same_members X Y fun x => ⟨xy x, yx x⟩,
    Z.1.eq_of_same_members A B fun t => ⟨fun ha => (ab.1 t ha).2, fun hb => (ba.1 t hb).2⟩⟩

private theorem ra_stable_union_l (Z : M.Models ZF) {θ F δ P : M.Domain}
    (o : M.IsOrdinal θ) (fn : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) F)
    (od : M.IsOrdinal δ) (domain : ∀ β, M.mem β δ ↔ ∃ X A, Ra_stable_d θ F β X A)
    (pred : ∀ x, M.mem x P ↔ Ra_stable_member_d θ F x) :
    ∃ Y, Ra_liminf_d θ F δ Y P := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  obtain_dep ⟨Y, hy⟩ := ja_value_exists_l K P δ
  have sound {β X A : M.Domain} (h : Ra_stable_d θ F β X A) :
      M.mem β δ ∧ Ja_value_d P β X ∧ Ra_cut_d P X A := by
    have hd := (domain β).mpr ⟨X, A, h⟩
    have oβ := od.mem hd
    have trace : Ra_cut_d P X A := by
      apply ra_cut_iff_l.mpr
      intro x
      constructor
      · intro hx
        obtain_dep ⟨i, hi, read⟩ := h
        obtain_dep ⟨_, _, _, _, _, _, _, _, cut⟩ := read i hi (.inl rfl)
        exact ⟨(cut.1 x hx).1, (pred x).mpr ⟨β, X, A, ⟨i, hi, read⟩, hx⟩⟩
      · rintro ⟨hx, hP⟩
        obtain_dep ⟨γ, T, B, p, hb⟩ := (pred x).mp hP
        have hg := (domain γ).mpr ⟨T, B, p⟩
        rcases od.compare_eq_l Z.1 hd hg with rfl | lt | gt
        · exact (h.unique_l Z o fn p).2.symm ▸ hb
        · exact (h.compat_l Z o fn p ((od.mem hg).transitive β lt)).2.2 x hx hb
        · exact ((p.compat_l Z o fn h (oβ.transitive γ gt)).2.1 x hb).2
    obtain_dep ⟨i, hi, read⟩ := h
    obtain_dep ⟨p, v, ip, tag, o, lt, hv, hx, cut⟩ := read i hi (.inl rfl)
    have agree t (ht : M.mem t X) : M.mem t (v 2) ↔ M.mem t P :=
      (((ra_cut_iff_l.mp cut) t).trans (and_iff_right ht)).symm.trans
        (((ra_cut_iff_l.mp trace) t).trans (and_iff_right ht))
    exact ⟨hd, ja_value_congr_l K oβ hx agree, trace⟩
  refine ⟨Y, od, hy, fun β X A => ⟨sound, ?_⟩, pred⟩
  rintro ⟨hd, hX, hA⟩
  obtain_dep ⟨T, B, h⟩ := (domain β).mp hd
  have h' := sound h
  have eq := ja_value_unique_l K hX h'.2.1
  subst T
  exact (ra_cut_unique_l k.1 hA h'.2.2).symm ▸ h

/-- 有界阶段档案的所有最终稳定初段拼成一个实际被动 Jensen 层。 -/
theorem ra_liminf_exists_l (Z : M.Models ZF) {θ F : M.Domain}
    (o : M.IsOrdinal θ) (fn : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) F) :
    ∃ δ Y P, Ra_liminf_d θ F δ Y P := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  obtain_dep ⟨T, tr, ft, _⟩ := ZF.tc_exists_l I Z F
  have coords {i β X A : M.Domain} (h : Ra_archive_prefix_d F i β X A) :
      M.mem β T ∧ ∀ x, M.mem x A → M.mem x T := by
    obtain_dep ⟨p, v, ip, code, _, lt, _, _, cut⟩ := h
    have pt := (rd_entry_transitive_l tr ft ip).2
    have mem := Rt_tuple_d.members_l (show Rt_tuple_d (n := 2) v p from code) tr pt
    exact ⟨tr _ (mem 0) β lt, fun x hx => tr _ (mem 2) x (cut.1 x hx).2⟩
  have bound {β X A : M.Domain} (h : Ra_stable_d θ F β X A) :
      M.mem β T ∧ ∀ x, M.mem x A → M.mem x T := by
    obtain_dep ⟨i, hi, read⟩ := h
    exact coords (read i hi (.inl rfl))
  let ρ : Env M 2 := ⟨fun i => [θ, F].get i, fun _ => F⟩
  let f : UnarySchema 2 := {code := closedₛ ra_stable_index_m (.bound 1) (.bound 2) .newest}
  let g : UnarySchema 2 := {code := closedₛ ra_stable_member_m (.bound 1) (.bound 2) .newest}
  have read_f β : f.denote ρ β ↔ Ra_stable_index_d θ F β := by
    simp only [f, schema_eval, ra_stable_index_sat_l k]; rfl
  have read_g x : g.denote ρ x ↔ Ra_stable_member_d θ F x := by
    simp only [g, schema_eval, ra_stable_member_sat_l k]; rfl
  obtain_dep ⟨δ, hd⟩ := ZF.separation_exists_d Z f ρ T
  obtain_dep ⟨P, hp⟩ := ZF.separation_exists_d Z g ρ T
  have domain β : M.mem β δ ↔ ∃ X A, Ra_stable_d θ F β X A :=
    (hd β).trans ((and_congr_right fun _ => read_f β).trans
      ⟨And.right, fun h => ⟨h.elim fun _ h => h.elim fun _ p => (bound p).1, h⟩⟩)
  have pred x : M.mem x P ↔ Ra_stable_member_d θ F x :=
    (hp x).trans ((and_congr_right fun _ => read_g x).trans ⟨And.right, fun h => by
      obtain_dep ⟨β, X, A, h, hx⟩ := h
      exact ⟨(bound h).2 x hx, ⟨β, X, A, h, hx⟩⟩⟩)
  have trans : M.TransitiveSet δ := by
    intro γ hγ β lt
    obtain_dep ⟨Y, B, h⟩ := (domain γ).mp hγ
    exact (domain β).mpr (h.below_l Z lt)
  have od := KP.ordinal_of_transitive_l k trans fun β hβ => by
    obtain_dep ⟨_, _, p⟩ := (domain β).mp hβ
    exact p.ordinal_l
  obtain_dep ⟨Y, lim⟩ := ra_stable_union_l Z o fn od domain pred
  exact ⟨δ, Y, P, lim⟩

/-- 稳定初段完全确定极限的高度、载体和谓词。 -/
theorem Ra_liminf_d.unique_l (Z : M.Models ZF) {θ F δ Y P δ' Y' P' : M.Domain}
    (h : Ra_liminf_d θ F δ Y P) (p : Ra_liminf_d θ F δ' Y' P') : δ = δ' ∧ Y = Y' ∧ P = P' := by
  let K := ZF.models_kpi_l Z
  have domain {δ Y P : M.Domain} (h : Ra_liminf_d θ F δ Y P) (β : M.Domain) :
      M.mem β δ ↔ ∃ X A, Ra_stable_d θ F β X A := by
    refine ⟨fun hb => ?_, fun ⟨X, A, stable⟩ => ((h.2.2.1 β X A).mp stable).1⟩
    obtain_dep ⟨X, hx⟩ := ja_value_exists_l K P β
    obtain_dep ⟨A, ha⟩ := ra_cut_exists_l (ZF.modelsKP Z) P X
    exact ⟨X, A, (h.2.2.1 β X A).mpr ⟨hb, hx, ha⟩⟩
  have eδ := Z.1.eq_of_same_members δ δ' fun β => (domain h β).trans (domain p β).symm
  have eP := Z.1.eq_of_same_members P P' fun x => (h.2.2.2 x).trans (p.2.2.2 x).symm
  subst δ' P'
  exact ⟨rfl, ja_value_unique_l K h.2.1 p.2.1, rfl⟩

end YesMetaZFC.SetTheory.InnerModel
