import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverStageIdentity
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverStageEscape

/-! # 对同一壳的首偏离层重放旧鼠与高临界点层

这里给的是任一相对首偏离层都须满足的结论，不假定 Jensen 层模型性。
高处读取失败会同时给出一个未能回收的旧成员及一个真正不在低部的 K 枚举。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω μ δ τ κ η B j A Q U S P E F X V T R : M.Domain}
  {Φ : List Lr_formula}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l

/-- 记录任意给定首偏离点的结论，并不要求输入给出一个偏离点。 -/
def Dj_floor_test_d (Z : M.Models ZF) {ω} (hw : M.IsOmega ω) (t : (dj_core_model_l Z ω).Domain)
    (R δ η E S j : M.Domain) : Prop :=
  let k := ZF.modelsKP Z
  let l := ZF.modelsKP (dj_core_zf_l Z hw)
  let D := dj_core_model_l Z ω
  let I := kp_pair_l k
  ∀ ⦃a H Y⦄, Ra_first_gap_d R η E a H Y →
    (∀ s, M.mem s S → ∃ b N U, M.IsOrdinal b ∧ M.mem δ b ∧ M.MemberSubset b a ∧
      M.MemberSubset N H ∧ Dj_target_d k δ s N U ∧ Dj_iterable_d k δ N U ∧
      Ja_value_d R b N ∧ Ra_cut_d R N U ∧ Dj_no_collapse_d k η N) ∧
    (∀ x (y : D.Domain), M.mem x E → Rd_entry_d x y.val j → Dj_lower_d l y → M.mem x H) ∧
    ((M.MemberSubset E H ∧ ∀ x, M.mem x E ↔ ∃ T f b, M.mem T H ∧ M.mem f H ∧
      M.mem b η ∧ M.TransitiveSet T ∧ M.mem x T ∧ M.IsSetInjectionFromTo I f T b) ∨
      ((∃ x, ∃ y : D.Domain, M.mem x E ∧ ¬ M.mem x H ∧ Rd_entry_d x y.val j ∧
        Dj_hered_d k ω t.val y.val ∧ ¬ Dj_lower_d l y) ∧ Dj_high_escape_d Z hw t))

noncomputable def dj_high_tests : List Lr_formula :=
  (⟨3,dj_stage_m .newest (.bound 1) (.bound 2),by simp -implicitDefEqProofs⟩ :
    Lr_formula) :: dj_rank_test :: dj_run_tests

variable (inf : M.IsInfiniteCardinal I ω μ) (hd : M.IsHartogsNumber I δ μ)
  (bad : Dj_failure_d k ω μ τ T)
local_alias "t" => (⟨τ,dj_core_ordinal_l Z τ bad.ordinal⟩ : D.Domain)
include hw inf hd bad

theoremₛ Dj_failure_d.high_reserve_l {A₀ L}
    (s : Dj_local_stage_d k ω δ X V) (club : Oc_club_filter_d δ L)
    (extra : M.CardinalLessOrEqual I A₀ μ) :
    ∃ A₁, M.CardinalLessOrEqual I A₁ μ ∧ M.MemberSubset A₀ A₁ ∧
      ∀ ⦃κ η B j A Q U S P E F Φ⦄,
        Dj_reduction_d Z hw hd.1 bad.ordinal μ κ η B j A Q U S P E F Φ →
        (∀ p ∈ dj_high_tests, p ∈ Φ) → (∀ y, M.mem y A₁ → ∃ x, Rd_entry_d x y j) →
        Dj_floor_test_d Z hw t L δ η E S j := by
  have ct := bad.cardinal_l Z hw inf.1.1
  obtain_dep ⟨d,Y,H,td,it,hy,lower⟩ := s.upper_l C hw ct
  obtainₛ B₀,b₀ := ⟪A₀ ∪ {d.val}⟫
  obtainₛ B₁,b₁ := ⟪B₀ ∪ {Y.val}⟫
  obtainₛ B₂,b₂ := ⟪B₁ ∪ {H.val}⟫
  have size := ZF.infinite_insert_l I Z hw inf (ZF.infinite_insert_l I Z hw inf
    (ZF.infinite_insert_l I Z hw inf extra b₀) b₁) b₂
  refine ⟨B₂,size,fun y h => (b₂ y).mpr (.inl ((b₁ y).mpr (.inl ((b₀ y).mpr (.inl h))))),?_⟩
  intro κ η B j A Q U S P E F Φ g read hit
  obtain_dep ⟨e,ed⟩ := hit d.val ((b₂ _).mpr (.inl ((b₁ _).mpr (.inl ((b₀ _).mpr (.inr rfl))))))
  obtain_dep ⟨X',xy⟩ := hit Y.val ((b₂ _).mpr (.inl ((b₁ _).mpr (.inr rfl))))
  obtain_dep ⟨V',vh⟩ := hit H.val ((b₂ _).mpr (.inr rfl))
  obtain_dep ⟨b,N,_,ob,_,_,_,_,_,lev,_,old,trace⟩ := g.upper_iterate_l C hw inf hd bad
    (d := d) (Y := Y) (H := H) (read _ (List.mem_cons_self ..))
    (read _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) club td it hy lower ed xy vh
  intro a P' Z' gap
  have replays := g.pool_floor_l C hw inf hd bad
    (fun p rp => read p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ rp))) club gap
  have pre := (dj_floor_bound_l Z gap ob lev old).2
  have lower_in x (y : D.Domain) (xe : M.mem x E) (xj : Rd_entry_d x y.val j) (low : Dj_lower_d l y) :=
    pre x ((trace x y xe xj).mpr low)
  refine ⟨replays,lower_in,?_⟩
  by_cases sub : M.MemberSubset E P'
  · exact .inl ⟨sub,g.floor_region_l C hw inf hd bad gap sub⟩
  right
  have m := g.toLr_map_d
  obtain_dep ⟨x,xe,out⟩ : ∃ x, M.mem x E ∧ ¬ M.mem x P' := by
    apply Classical.byContradiction
    intro no
    exact sub fun u hu => Classical.byContradiction fun np => no ⟨u,hu,np⟩
  obtain_dep ⟨y,xj⟩ := m.value_l (m.trans E (m.src_l g.part) x xe)
  have yf := (m.mem_l Z hw xj g.part).mp xe
  let v : D.Domain := ⟨y,g.largePart.transitive_l Z yf⟩
  have hv := (g.targetPart y).mp yf
  have missed : ¬ Dj_lower_d l v := fun low => out (lower_in x v xe xj low)
  exact ⟨⟨x,v,xe,out,xj,hv,missed⟩,
    (s.high_or_escape_l C hw ct).resolve_left (fun all => missed (all v hv))⟩

end YesMetaZFC.SetTheory.InnerModel
