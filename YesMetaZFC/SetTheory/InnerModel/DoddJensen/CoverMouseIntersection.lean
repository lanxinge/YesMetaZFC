import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureCofinal
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureCountable
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPredicateImage
import YesMetaZFC.SetTheory.Card.CountableUnion

/-! # 小集共尾的图把 club 测度送到可数完备测度

对每个目标正集，只询问一个源端小集合中的全部正集。把可数多份小集合合并，
在源端取一次公共点，再逐个搬运有界全称式。无须预先识别目标临界点的高度。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal
universe u
variable {M : Structure.{u}} {ω μ η D X U e Y V j F H : M.Domain}

variable (l : M.Models KP) in
private set_predicate Dj_cover_pos_d / dj_cover_pos_m (A i f U j μ) bound in M using l.1,(kp_pair_l l) :=
  ⟪A ⊆ U ∧ Formula.satisfies_cardinalLessOrEqual_iff(A,μ) ∧
    ∃ y B, rd_entry0_sat_l(i,y,f) ∧ rd_entry0_sat_l(A,B,j) ∧ y ∈ B⟫

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal I ω μ)
  (md : M.mem μ D) (wd : M.mem ω D) (reg : M.IsRegularCardinal I D)
  (club : Oc_club_filter_d D F) (st : Dj_stage_d D X U) (cut : Ra_cut_d F X U)
include hw md wd reg club st cut

/-- 以 μ 编号实际使用的源正集。空位补全集。 -/
private theoremₛ Dj_stage_d.small_meet_l (hu : M.MemberSubset H U) (sm : M.CardinalLessOrEqual I H μ) :
    ∃ x, M.mem x D ∧ ∀ A, M.mem A H → M.mem x A := by
  obtain_dep ⟨g,inj⟩ := sm
  let φ : BinarySchema 2 := ⟨closedₛ Formula.forallMem (.bound 2)
    (.imp (rd_entry0_m .newest (.bound 2) (.bound 4)) (Formula.extensionalEq .newest (.bound 1)))⟩
  let ρ : Env M 2 := ⟨Fin.cases H (fun _ => g),fun _ => H⟩
  have sat i A : φ.denote ρ i A ↔ ∀ B, M.mem B H → Rd_entry_d B i g → B = A := by
    simp only [φ,schema_eval,Formula.satisfies_forallMem_iff,Formula.satisfies_imp_iff,
      rd_entry0_sat_l Z.1,Formula.satisfies_extensionalEq_iff_eq Z.1]
    rfl
  obtain_dep ⟨P,fn,pick⟩ := ZFC.uniformize_formula_l I C φ ρ (X := μ) (Y := U) (by
    intro i _
    by_cases hit : ∃ A, Rd_entry_d A i g
    · obtain_dep ⟨A,ai⟩ := hit
      exact ⟨A,hu A (inj.1.input_mem_of_pairMember ai),(sat i A).mpr fun B _ bi => inj.2 B A i bi ai⟩
    · exact ⟨D,st.ultra.base.top,(sat i D).mpr fun B _ bi => (hit ⟨B,bi⟩).elim⟩)
  have pf := (fn0_of_function_l k fn).mono_target_l (C := F) fun _ h => (cut.1 _ h).2
  obtain_dep ⟨W,cw,all⟩ := oc_filter_small_inter_l C hw wd reg md club pf
  obtain_dep ⟨x,xw,_⟩ := cw.2 ω wd
  refine ⟨x,cw.1.1 x xw,?_⟩
  intro A ah
  obtain_dep ⟨i,im,ai⟩ := inj.1.2.2 A ah
  obtain_dep ⟨B,_,ib⟩ := fn.2.2 i im
  obtain rfl := (sat i B).mp (pick i B ib) A ah ai
  exact all i A ib x xw

include inf in
theoremₛ Dj_small_cofinal_d.countable_l (em : M.CardinalLessOrEqual I η μ)
    (delta : Ra_delta_map_d k X Y j) (map : Ra_fin_map_d k X U Y V j) (de : Rd_entry_d D e j)
    (small : Dj_small_cofinal_d k η Y j) (sub : M.MemberSubset V Y) : Dj_cc_d ω e V := by
  intro f fn
  let φ : BinarySchema 4 := ⟨closedₛ dj_cover_pos_m⟩
  let ρ : Env M 4 := ⟨Fin.cases f (Fin.cases U (Fin.cases j (fun _ => μ))),fun _ => f⟩
  have sat i A : φ.denote ρ i A ↔ Dj_cover_pos_d k A i f U j μ := readₛ dj_cover_pos_sat_l k _
  obtain_dep ⟨g,gn,pick⟩ := ZFC.uniformize_formula_l I C φ ρ (X := ω) (Y := X) (by
    intro i iw
    obtain_dep ⟨y,yv,iy⟩ := fn.2.1 i iw
    obtain_dep ⟨R,S,rs,ys,h,inj⟩ := small y (sub _ yv)
    obtain_dep ⟨A,B,left,ab,right⟩ := map.trace_image_l Z st rs
    have ar : M.MemberSubset A R := fun x hx => (left.1 x hx).1
    obtain_dep ⟨_,inc⟩ := ZF.exists_inclusionInjection Z I ar
    obtain_dep ⟨_,le⟩ := em
    have sm := ZF.exists_compositionInjection Z I inc inj
    obtain_dep ⟨_,ae⟩ := sm
    exact ⟨A,map.inject.1.input_mem_of_pairMember ab,(sat i A).mpr
      ⟨fun x hx => (left.1 x hx).2,ZF.exists_compositionInjection Z I ae le,y,B,iy,ab,right.2 y ys yv⟩⟩)
  obtainₛ R,ran := ⟪ranₛ(g)⟫ via Z,gn
  obtainₛ H,un := ⟪⋃ R⟫
  have col A (ar : M.mem A R) : M.MemberSubset A U ∧ M.CardinalLessOrEqual I A μ := by
    obtain_dep ⟨i,ia⟩ := (ran A).mp ar
    have h := (sat i A).mp (pick i A ia)
    exact ⟨h.1,h.2.1⟩
  have hu : M.MemberSubset H U := by
    intro x xh
    obtain_dep ⟨A,ar,xa⟩ := (un x).mp xh
    exact (col A ar).1 x xa
  have hm := ZFC.infinite_union_l I C hw inf (ZF.range_size_l I Z inf.1.1 inf.2 gn ran)
    un (fun A ar => (col A ar).2)
  obtain_dep ⟨x,xd,meet⟩ := st.small_meet_l C hw md wd reg club cut hu hm
  obtain_dep ⟨_,_,lx⟩ := st.level
  obtain_dep ⟨z,_,xz⟩ := map.inject.1.2.2 x (ja_value_trans_l (ZF.models_kpi_l Z) lx D st.index x xd)
  refine ⟨z,(map.member xz de).mp xd,?_⟩
  intro i y iy
  obtain_dep ⟨A,_,ia⟩ := gn.2.2 i (fn.bound_l iy).1
  obtain_dep ⟨_,_,y',B,iy',ab,yb⟩ := (sat i A).mp (pick i A ia)
  obtain rfl := (fn0_function_l k fn).1.2 i y y' iy iy'
  have law t (ta : M.mem t A) := meet t ((un t).mpr ⟨A,(ran A).mpr ⟨i,ia⟩,ta⟩)
  let ψ := Formula.forallMem (.newest : Term 2) (.mem (.bound 2) .newest)
  let σ (A x : M.Domain) : Env M 2 := ⟨Fin.cases A (fun _ => x),fun _ => x⟩
  have read A x : Formula.satisfies (σ A x) ψ ↔ ∀ t, M.mem t A → M.mem x t := by
    simp only [ψ,Formula.satisfies_forallMem_iff,Formula.satisfies_mem_iff]
    rfl
  have eq := delta.delta (φ := ψ) (.forallMem _ (.mem ..)) (by simp -implicitDefEqProofs [ψ,Definitional.Formula.FreeClosed])
    (σ A x) (σ B z) (Fin.cases ab (fun _ => xz))
  exact (read B z).mp (eq.mp ((read A x).mpr law)) y yb

end YesMetaZFC.SetTheory.InnerModel
