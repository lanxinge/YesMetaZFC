import YesMetaZFC.SetTheory.Ideal.Club
import YesMetaZFC.SetTheory.Ord.Basic

/-! # 闭无界集在点两侧的相邻端点 -/

namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project

universe u
variable {M : Structure.{u}}

set_predicate Oc_gap_top_d / oc_gap_top_m (C x b) in M :=
  ⟪b ∈ C ∧ x ∈ b ∧
    ∀ v ∈ C, x ∈ v → (Formula.satisfies_extensionalEq_iff_eq(b,v) ∨ b ∈ v)⟫

set_predicate Oc_gap_base_d / oc_gap_base_m (C x a) in M :=
  ⟪a ∈ C ∧ (Formula.satisfies_extensionalEq_iff_eq(a,x) ∨ a ∈ x) ∧
    ∀ v ∈ C, (Formula.satisfies_extensionalEq_iff_eq(v,x) ∨ v ∈ x) →
      (Formula.satisfies_extensionalEq_iff_eq(v,a) ∨ v ∈ a)⟫

/-- 从闭无界集中读出严格上端点。若点不在首段，也读出其下端点。 -/
theorem oc_gap_l (Z : M.Models KP) {γ C x} (go : M.IsOrdinal γ)
    (club : Oc_club_d γ C) (xγ : M.mem x γ) :
    (∃ b, Oc_gap_top_d C x b) ∧
      ((∀ v, M.mem v C → M.mem x v) ∨ ∃ a, Oc_gap_base_d C x a) := by
  classical
  have sub := club.1.1
  let xo := go.mem xγ
  obtain ⟨s,sx⟩ := KP.exists_successor Z x
  obtain ⟨A,a⟩ := KP.difference_exists_d Z s C
  have above v : M.mem v A ↔ M.mem v C ∧ M.mem x v := by
    refine (a v).trans (and_congr_right fun vC => ?_)
    refine ⟨fun n => (go.compare_eq_l Z.1 (sub v vC) xγ).elim
      (fun e => (n ((sx v).mpr (Or.inr (e ▸ fun _ => Iff.rfl)))).elim)
      (fun h => h.resolve_left (fun vx => n ((sx v).mpr (Or.inl vx)))),?_⟩
    intro xv vs
    rcases (sx v).mp vs with vx | eq
    · balance [KP.mem_irrefl_d, xo.transitive]
    · exact KP.mem_irrefl_d Z x (Z.1.eq_of_same_members v x eq ▸ xv)
  have nonempty : ∃ v, M.mem v A :=
    (club.2 x xγ).imp fun v hv => (above v).mpr hv
  obtain ⟨b,bA,least⟩ := go.least_eq_l Z.1 (fun v hv => sub v ((above v).mp hv).1) nonempty
  refine ⟨⟨b,((above b).mp bA).1,((above b).mp bA).2,
    fun v vC xv => least v ((above v).mpr ⟨vC,xv⟩)⟩,?_⟩
  obtain ⟨D,d⟩ := KP.intersection_exists_d Z C s
  have below v : M.mem v D ↔ M.mem v C ∧ (v = x ∨ M.mem v x) :=
    (d v).trans (and_congr_right fun _ => (sx v).trans
      ⟨fun h => h.elim Or.inr (fun eq => Or.inl (Z.1.eq_of_same_members v x eq)),
        fun h => h.elim (fun eq => Or.inr (eq ▸ fun _ => Iff.rfl)) Or.inl⟩)
  by_cases hD : ∃ v, M.mem v D
  · obtain ⟨w,wD⟩ := hD
    obtain ⟨u,hu⟩ := KP.exists_union Z D
    have uSub : M.MemberSubset u x := fun v hv => by
      obtain ⟨t,tD,vt⟩ := (hu v).mp hv
      exact ((below t).mp tD).2.elim (fun e => e ▸ vt) (fun tx => xo.transitive t tx v vt)
    have uo := Structure.IsOrdinal.of_union Z hu (fun v hv => go.mem (sub v ((below v).mp hv).1))
    have ux : u = x ∨ M.mem u x := by
      rcases KP.ordinal_trichotomy_l Z uo xo with e | ux | xu
      · exact Or.inl e
      · exact Or.inr ux
      · exact (KP.mem_irrefl_d Z x (uSub x xu)).elim
    have uγ := ux.elim (fun e => e.symm ▸ xγ) (go.transitive x xγ u)
    have le v (vD : M.mem v D) : v = u ∨ M.mem v u := by
      rcases go.compare_eq_l Z.1 (sub v ((below v).mp vD).1) uγ with e | vu | uv
      · exact Or.inl e
      · exact Or.inr vu
      · exact (KP.mem_irrefl_d Z u ((hu u).mpr ⟨v,vD,uv⟩)).elim
    have uC : M.mem u C := by
      apply Classical.byContradiction
      intro n
      have wu := (le w wD).resolve_left (fun e => n (e ▸ ((below w).mp wD).1))
      apply n (club.1.2 u uγ ⟨⟨w,wu,((below w).mp wD).1⟩,?_⟩)
      intro v vu
      obtain ⟨t,tD,vt⟩ := (hu v).mp vu
      have tc := ((below t).mp tD).1
      exact ⟨t,(le t tD).resolve_left (fun e => n (e ▸ tc)),vt,tc⟩
    exact Or.inr ⟨u,uC,ux,fun v vc vx => le v ((below v).mpr ⟨vc,vx⟩)⟩
  · exact Or.inl fun v vc => (go.compare_eq_l Z.1 (sub v vc) xγ).elim
      (fun e => (hD ⟨v,(below v).mpr ⟨vc,Or.inl e⟩⟩).elim)
      (fun h => h.resolve_left (fun vx => hD ⟨v,(below v).mpr ⟨vc,Or.inr vx⟩⟩))



/-- 在同一个相邻区间中，上端点也恰是下端点之后的第一个闭集成员。 -/
theorem oc_gap_top_of_base_l (Z : M.Models KP) {γ C x a b}
    (go : M.IsOrdinal γ) (sub : M.MemberSubset C γ) (xγ : M.mem x γ)
    (lo : Oc_gap_base_d C x a) (hi : Oc_gap_top_d C x b) : Oc_gap_top_d C a b := by
  have ab := lo.2.1.elim (fun e => e.symm ▸ hi.2.1)
    (fun ax => (go.mem (sub b hi.1)).transitive x hi.2.1 a ax)
  refine ⟨hi.1,ab,fun v vc av => hi.2.2 v vc ?_⟩
  have le : ¬ (v = x ∨ M.mem v x) := fun vx =>
    (lo.2.2 v vc vx).elim (fun e => KP.mem_irrefl_d Z a (e ▸ av))
      (fun va => KP.mem_irrefl_d Z a ((go.mem (sub a lo.1)).transitive v va a av))
  exact (go.compare_eq_l Z.1 (sub v vc) xγ).elim
    (fun e => (le (Or.inl e)).elim) (fun h => h.resolve_left (fun vx => le (Or.inr vx)))

/-- 在累积点截断闭集后，该点以下的相邻区间逐点保留。 -/
theorem oc_gap_restrict_l (Z : M.Models KP) {γ β C D x}
    (go : M.IsOrdinal γ) (sub : M.MemberSubset C γ) (βγ : M.mem β γ) (xβ : M.mem x β)
    (acc : Oc_acc_d C β) (cut : ∀ v, M.mem v D ↔ M.mem v C ∧ M.mem v β) :
    (∀ b, Oc_gap_top_d C x b ↔ Oc_gap_top_d D x b) ∧
      (∀ a, Oc_gap_base_d C x a ↔ Oc_gap_base_d D x a) ∧
      ((∀ v, M.mem v C → M.mem x v) ↔ ∀ v, M.mem v D → M.mem x v) := by
  let bo := go.mem βγ
  have below {v} (h : v = x ∨ M.mem v x) : M.mem v β :=
    h.elim (fun e => e.symm ▸ xβ) (bo.transitive x xβ v)
  refine ⟨fun b => ⟨?_,?_⟩,fun a => ⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro top
    obtain ⟨v,vβ,xv,vc⟩ := acc.2 x xβ
    have bβ := (top.2.2 v vc xv).elim (fun e => e.symm ▸ vβ) (bo.transitive v vβ b)
    exact ⟨(cut b).mpr ⟨top.1,bβ⟩,top.2.1,fun v vd xv => top.2.2 v ((cut v).mp vd).1 xv⟩
  · intro top
    obtain ⟨bc,bβ⟩ := (cut b).mp top.1
    refine ⟨bc,top.2.1,fun v vc xv => ?_⟩
    rcases go.compare_eq_l Z.1 (sub v vc) βγ with e | vβ | βv
    · exact Or.inr (e.symm ▸ bβ)
    · exact top.2.2 v ((cut v).mpr ⟨vc,vβ⟩) xv
    · exact Or.inr ((go.mem (sub v vc)).transitive β βv b bβ)
  · intro bot
    exact ⟨(cut a).mpr ⟨bot.1,below bot.2.1⟩,bot.2.1,
      fun v vd vx => bot.2.2 v ((cut v).mp vd).1 vx⟩
  · intro bot
    exact ⟨((cut a).mp bot.1).1,bot.2.1,fun v vc vx => bot.2.2 v ((cut v).mpr ⟨vc,below vx⟩) vx⟩
  · exact fun first v vd => first v ((cut v).mp vd).1
  · intro first v vc
    rcases go.compare_eq_l Z.1 (sub v vc) βγ with e | vβ | βv
    · exact e.symm ▸ xβ
    · exact first v ((cut v).mpr ⟨vc,vβ⟩)
    · exact (go.mem (sub v vc)).transitive β βv x xβ
end YesMetaZFC.SetTheory.Ideal
