import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSkolemGap

/-! # 第一个破坏小集截面的内部微后继

不在元理论中数步数。先把还原的任一小集沿层内的编号拉回，再在
模型的 ω 上分离、取最小反例。这个序号可以是外部非标准的。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω μ δ τ κ η B j A Q U S P E F T H Y R a : M.Domain}
  {Φ : List Lr_formula}

set_predicate Dj_local_trace_d / dj_local_trace_m (E t) in M :=
  ⟪∀ D ∈ E, ∀ X, Ra_cut_d(t,D,X) → X ∈ E⟫

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
include Z

theoremₛ dj_closed_cut_l {t D X} (cl : Rd_closed_d E) (te : M.mem t E) (de : M.mem D E)
    (cut : Ra_cut_d t D X) : M.mem X E := by
  obtain_dep ⟨V,ve,diff⟩ := cl.exists_l k .diff de te de
  obtain_dep ⟨W,we,back⟩ := cl.exists_l k .diff de ve de
  have eq : W = X := Z.1.eq_of_same_members _ _ fun i => by
    have h : M.mem i W ↔ M.mem i D ∧ ¬ M.mem i V := back i
    have b : M.mem i V ↔ M.mem i D ∧ ¬ M.mem i t := diff i
    rw [h,b,ra_cut_iff_l.mp cut i]
    exact and_congr_right fun u =>
      ⟨fun f => Classical.byContradiction fun n => f ⟨u,n⟩,fun v f => f.2 v⟩
  exact eq ▸ we

theoremₛ dj_trace_successor_l {V} (tr : M.TransitiveSet E) (eu : M.MemberSubset E U)
    (good : ∀ t, M.mem t U → Dj_local_trace_d E t) (su : M.SuccessorOf V U) :
    ∀ t, M.mem t V → Dj_local_trace_d E t := by
  intro t tv
  rcases (su t).mp tv with tu | eq
  · exact good t tu
  have eq' := Z.1.eq_of_same_members _ _ eq
  subst t
  intro D de X cut
  have eq' := Z.1.eq_of_same_members X D fun i =>
    (ra_cut_iff_l.mp cut i).trans ⟨fun h => h.1, fun u => ⟨u,eu i (tr D de i u)⟩⟩
  exact eq'.symm ▸ de

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal I ω μ) (hd : M.IsHartogsNumber I δ μ)
  (bad : Dj_failure_d k ω μ τ T)
  (g : Dj_reduction_d Z hw hd.1 bad.ordinal μ κ η B j A Q U S P E F Φ)
  (gap : Ra_first_gap_d R η E a H Y) (eh : M.MemberSubset E H)
include hw inf hd bad g gap eh

/-- 不需要 τ 为 K 的后继，也不需要一次给整个 E 编号。 -/
theoremₛ Dj_reduction_d.trace_start_l : ∀ t, M.mem t H → Dj_local_trace_d E t := by
  intro t th D de X cut
  obtain_dep ⟨L,f,b,_,fe,be,tr,dl,inj⟩ := g.part_inside_l C hw inf hd bad de
  have xh := dj_closed_cut_l Z (ja_value_closed_l K gap.ordinal gap.level).1 th (eh D de) cut
  have bh := eh b (((g.part_height_l C hw inf hd bad b).mp be).1)
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ Formula.existsMem (.bound 1) (rd_entry0_m .newest (.bound 1) (.bound 3))
    delta0 := deltaₛ .existsMem _ (rd_entry0_delta_l ..) }
  let ρ : Env M 2 := ⟨Fin.cases X (fun _ => f),fun _ => f⟩
  have read i : φ.denote ρ i ↔ ∃ z, M.mem z X ∧ Rd_entry_d z i f := by
    simp only [schema_read,φ,Formula.satisfies_existsMem_iff,rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨V,vh,sep⟩ := ja_separation_l Z gap.ordinal gap.level bh φ ρ
    (Fin.cases xh (fun _ => eh _ fe))
  have ve := gap.old be vh (.inl fun i iv => ((sep i).mp iv).1)
  let ψ : Delta0UnarySchema 2 := {
    code := closedₛ Formula.existsMem (.bound 1) (rd_entry0_m (.bound 1) .newest (.bound 3))
    delta0 := deltaₛ .existsMem _ (rd_entry0_delta_l ..) }
  let ξ : Env M 2 := ⟨Fin.cases V (fun _ => f),fun _ => f⟩
  have dec x : ψ.denote ξ x ↔ ∃ i, M.mem i V ∧ Rd_entry_d x i f := by
    simp only [schema_read,ψ,Formula.satisfies_existsMem_iff,rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨W,we,back⟩ := g.part_separation_l C hw inf hd bad de ψ ξ
    (Fin.cases ve (fun _ => fe))
  have eq : W = X := by
    apply Z.1.eq_of_same_members
    intro x
    rw [back,dec]
    constructor
    · rintro ⟨_,i,iv,xi⟩
      obtain_dep ⟨z,zx,zi⟩ := (read i).mp ((sep i).mp iv).2
      exact inj.2 z x i zi xi ▸ zx
    · intro xx
      have xd := (cut.1 x xx).1
      obtain_dep ⟨i,ib,xi⟩ := inj.1.2.2 x (tr D dl x xd)
      exact ⟨xd,i,(sep i).mpr ⟨ib,(read i).mpr ⟨x,xx,xi⟩⟩,xi⟩
  exact eq ▸ we

end YesMetaZFC.SetTheory.InnerModel
