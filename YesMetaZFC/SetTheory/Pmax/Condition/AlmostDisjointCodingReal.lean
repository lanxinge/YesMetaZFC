import YesMetaZFC.SetTheory.Pmax.Condition.AlmostDisjointCodingTasks
import YesMetaZFC.SetTheory.Pmax.Condition.AlmostDisjointCodingCCC
import YesMetaZFC.SetTheory.Pmax.Condition.PreparationHereditaryMA

/-! # Martin 公理给出的实际编码实数 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Model.Forcing.Internal Internal Prep
universe u
variable {M : Structure.{u}} (K : M.Models KP)

set_predicate Co_code_cofinal0_d / co_code_cofinal0_m (ω y z) in M :=
  ⟪∀ n ∈ ω, ∃ m ∈ y, n ∈ m ∧ m ∈ z⟫

theorem co_code_cofinal0_delta_l {d} (ω y z : Term d) : (co_code_cofinal0_m ω y z).IsDelta0 :=
  .forallMem _ (.existsMem _ (.conj (.mem ..) (.mem ..)))

set_predicate Co_code_real_d / co_code_real_m (ω B Z y) in M :=
  ⟪y ⊆ ω ∧ ∀ i z, rd_entry0_sat_l(i,z,Z) → (i ∈ B ↔ Co_code_cofinal0_d(ω,y,z))⟫

set_predicate Co_code_real_member0_d / co_code_real_member0_m (V H m) in M :=
  ⟪∃ p ∈ H, ∃ s ∈ V, ∃ F ∈ V, kpair0_sat_l(p,s,F) ∧ m ∈ s⟫

/-- 滤子的实数是所有有限干的并。正任务给无界性，负任务把交限制在一个固定有限干。 -/
theorem co_code_filter_real_l {ω κ B V Y Z P R A H : M.Domain}
    (O : Co_code_poset_d K ω κ B Y Z P R) (wf : WellFounded M.mem) (hw : M.IsOmega ω)
    (wκ : M.MemberSubset ω κ) (pow : M.IsPowerSetOf V κ) (fn : Fn0_d κ Y Z)
    (tasks : ∀ i, M.mem i κ → ∀ n, M.mem n ω → ∃ D, M.mem D A ∧ Co_code_task0_d V B Y Z P i n D)
    (filter : Poset_filter_d M P R P H) (meet : ∀ D, M.mem D A → ∃ p, M.mem p H ∧ M.mem p D) :
    ∃ y, Co_code_real_d ω B Z y := by
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ co_code_real_member0_m (.bound 1) (.bound 2) .newest
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (.mem ..)))) }
  let ρ : Env M 2 := ⟨fun i => [V,H].get i,fun _ => H⟩
  obtain ⟨y,hy⟩ := KP.separation_exists_d K φ ρ ω
  have read m : M.mem m y ↔ M.mem m ω ∧ Co_code_real_member0_d V H m :=
    (hy m).trans (and_congr_right fun _ => readₛ co_code_real_member0_sat_l (hE := K.1) (ρ.push m) (.bound 1) (.bound 2) .newest)
  have hit i (iκ : M.mem i κ) n (nw : M.mem n ω) :
      ∃ p s F, M.mem p H ∧ KPair_d M p s F ∧ Co_code_cond_d K ω κ B s F ∧ Co_code_hit0_d B Y Z i n s F := by
    obtain ⟨D,dA,task⟩ := tasks i iκ n nw
    obtain ⟨p,pH,pD⟩ := meet D dA
    have pp := (filter.1 p pH).1
    obtain ⟨s,_,F,_,tag,h⟩ := (task.2 p pp).mp pD
    obtain ⟨t,G,tag',c⟩ := (O.point p).mp pp
    obtain ⟨rfl,rfl⟩ := (kp_pair_l K).injective tag tag'
    exact ⟨p,s,F,pH,tag,c,h⟩
  refine ⟨y,fun m my => ((read m).mp my).1,?_⟩
  intro i z iz
  have iκ := (fn.bound_l iz).1
  constructor
  · intro iB n nw
    obtain ⟨p,s,F,pH,tag,c,h⟩ := hit i iκ n nw
    rcases h with ⟨no,_⟩ | ⟨_,t,_,it,m,ms,nm,mt⟩
    · exact (no iB).elim
    · have eq := (fn0_function_l K fn).1.2 i t z it iz
      have sV := (pow s).mpr (fun r rs => wκ r (c.1 r rs))
      have FV := (pow F).mpr (fun a aF => (c.2.2.1 a aF).1)
      exact ⟨m,(read m).mpr ⟨c.1 m ms,p,pH,s,sV,F,FV,tag,ms⟩,nm,eq ▸ mt⟩
  · intro cof
    apply Classical.byContradiction
    intro no
    obtain ⟨n,_,nw⟩ := hw.1.1
    obtain ⟨p,s,F,pH,tag,c,h⟩ := hit i iκ n nw
    rcases h with ⟨_,iF⟩ | ⟨iB,_⟩
    · obtain ⟨L,hL⟩ := kp_finite_list_l K wf hw c.2.1
      obtain ⟨b,bw,bound⟩ := kp_list_omega_bound_l K hw L
      obtain ⟨m,my,bm,mz⟩ := cof b bw
      obtain ⟨mw,q,qH,t,_,J,_,qtag,mt⟩ := (read m).mp my
      obtain ⟨u,uH,up,uq⟩ := filter.2.2.2 p q pH qH
      have hu := (filter.1 u uH).1
      obtain ⟨a,G,utag,_⟩ := (O.point u).mp hu
      have hp := (filter.1 p pH).1
      have hq := (filter.1 q qH).1
      have ma := ((O.edge hu hq utag qtag).mp uq).1 m mt
      have ms : M.mem m s := by
        apply Classical.byContradiction
        intro mS
        exact ((O.edge hu hp utag tag).mp up).2.2 m ma mS i iF z (fn.bound_l iz).2 iz mz
      have mb := bound m ((hL m).mp ms) mw
      exact KP.mem_irrefl_d K b (((hw.isOrdinal K).mem bw).transitive m mb b bm)
    · exact no iB

/-- 在原模型内调用 MA，得到任意源模型序数子集的实际 U2 编码。 -/
theorem co_ad_ma_code_l (sep : Sep_schema_d M) (wf : WellFounded M.mem)
    {ω κ B V Y Z X C : M.Domain} (hw : M.IsOmega ω) (wκ : M.MemberSubset ω κ)
    (ord : M.IsOrdinal κ) (pow : M.IsPowerSetOf V κ) (fn : Fn0_d κ Y Z) (rows : Co_ad_rows_d ω Z)
    (grid : Oc_grid_d κ X)
    (idx : M.IsSetInjectionFromTo (kp_pair_l K) C X κ)
    (ma : Co_ma_le_d (kp_pair_l K) ω κ) :
    ∃ y, Co_code_real_d ω B Z y := by
  obtain ⟨P,R,O⟩ := co_code_poset_l K sep (B := B) (Y := Y) (Z := Z) hw wκ pow
  have ccc := co_code_ccc_l K O sep wf hw wκ pow
  obtain ⟨A,count,dense,tasks⟩ := co_code_tasks_l K O wf hw wκ ord pow fn rows grid idx
  obtain ⟨H,fil,meet⟩ := ma P R A O.inhabited O.order ccc count dense
  exact co_code_filter_real_l K O wf hw wκ pow fn tasks fil meet

end YesMetaZFC.SetTheory.Pmax
