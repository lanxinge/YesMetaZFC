import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveNormal

/-! # 沿坍塌列判定 Q 和 R 的图

给定一个候选输出，若它在每个足够晚的点上都满足有界读法，则它就是
该层实际程序的输出。低值读回的反向先越过候选序数，再取正纤维上的点。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω d U W Y P n l c F G x y z : M.Domain}

/-- 将答复 y 与列上每个足够晚的单点计算核对。 -/
def Dj_late_answer_d (ret : Bool) (l c W F x y : M.Domain) : Prop :=
  ∃ i, M.mem i l ∧ ∀ ⦃j z w⦄, M.mem j l → ¬ M.mem j i → Rd_entry_d j z c →
    Ra_section_d W F x z w → Dj_observe_d ret z x w y

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
variable (t : Ra_measured_m k ω d U W Y P) (nf : Rd_entry_d n F P)
include t nf

theoremₛ Ra_measured_m.section_l (xw : M.mem x W) (zd : M.mem z d) :
    ∃ w, M.mem w W ∧ Ra_section_d W F x z w := by
  obtain_dep ⟨p,pw,xz⟩ := (t.base_l Z).closed.pair_l k xw (t.tall z zd)
  obtain_dep ⟨w,ww,pw'⟩ := (t.bound_l Z nf).2.1 p pw
  exact ⟨w,ww,p,pw,xz,pw'⟩

private theoremₛ Ra_measured_m.positive_set_l (xw : M.mem x W) :
    ∃ A, M.mem A Y ∧ ∀ z, M.mem z A ↔ M.mem z d ∧ Ra_pos_d W F x z := by
  let φ : Delta0UnarySchema 3 := {
    code := closedₛ ra_pos_m (.bound 1) (.bound 2) (.bound 3) .newest
    delta0 := deltaₛ ra_pos_delta_l .. }
  let ρ : Env M 3 := ⟨Fin.cases W (Fin.cases F (fun _ => x)),fun _ => W⟩
  have sat i : φ.denote ρ i ↔ Ra_pos_d W F x i := readₛ ra_pos_sat_l Z.1 ..
  obtain_dep ⟨A,ay,cut⟩ := ja_separation_l Z t.next t.outer t.endpoint φ ρ
    (Fin.cases (t.inside_l Z) (Fin.cases (t.mem_l Z nf) (fun _ => (ja_step_spec_l K t.step).2.1 x xw)))
  exact ⟨A,ay,fun i => (cut i).trans (and_congr Iff.rfl (sat i))⟩

private theoremₛ Ra_measured_m.fiber_set_l (xw : M.mem x W) (yw : M.mem y W) :
    ∃ A, M.mem A Y ∧ ∀ z, M.mem z A ↔ M.mem z d ∧ Ra_section_d W F x z y := by
  let φ : Delta0UnarySchema 4 := {
    code := closedₛ ra_section_m (.bound 1) (.bound 2) (.bound 3) .newest (.bound 4)
    delta0 := deltaₛ ra_section_delta_l .. }
  let ρ : Env M 4 := ⟨Fin.cases W (Fin.cases F (Fin.cases x (fun _ => y))),fun _ => W⟩
  have sat i : φ.denote ρ i ↔ Ra_section_d W F x i y := readₛ ra_section_sat_l Z.1 ..
  have sub := (ja_step_spec_l K t.step).2.1
  obtain_dep ⟨A,ay,cut⟩ := ja_separation_l Z t.next t.outer t.endpoint φ ρ
    (Fin.cases (t.inside_l Z) (Fin.cases (t.mem_l Z nf) (Fin.cases (sub _ xw) (fun _ => sub _ yw))))
  exact ⟨A,ay,fun i => (cut i).trans (and_congr Iff.rfl (sat i))⟩

namespace Dj_late_answer_d
variable (col : Fn0_d l d c) (read : Dj_tail_read_d l c d U Y) (xw : M.mem x W)
include col read xw

theoremₛ quant_l (q : Ra_qgraph_d d U W F G) (ans : Dj_late_answer_d false l c W F x y) :
    Rd_entry_d x y G := by
  obtain_dep ⟨u,_,xu⟩ := q.1.2.1 x xw
  obtain_dep ⟨i,il,tail⟩ := ans
  have fn := fn0_function_l k (t.bound_l Z nf)
  have eq : u = y := by
    apply Z.1.eq_of_same_members
    intro a
    refine (q.2 x u xu a).trans ⟨?_,?_⟩
    · rintro ⟨_,rfl,A,au,test⟩
      obtain_dep ⟨j,z,jl,ji,jz,za⟩ := read.meet au il
      obtain_dep ⟨w,_,v⟩ := t.section_l Z nf xw (col.bound_l jz).2
      have hit := tail jl ji jz v
      obtain_dep ⟨_,_,tag,pw⟩ := v
      obtain_dep ⟨b,bw⟩ := (Ra_pos_d.read_l (t.base_l Z).trans fn tag pw).mp ((test z).mp za).2
      exact ((hit.resolve_right (fun f => f.1 b bw)).2 _).mpr (.inl rfl)
    · intro ay
      have yes {j z} (jl : M.mem j l) (ji : ¬ M.mem j i) (jz : Rd_entry_d j z c) :
          a = x ∧ Ra_pos_d W F x z := by
        obtain_dep ⟨w,_,v⟩ := t.section_l Z nf xw (col.bound_l jz).2
        have hit := (tail jl ji jz v).resolve_right (fun f => f.2 a ay)
        obtain_dep ⟨_,_,tag,pw⟩ := v
        refine ⟨((hit.2 a).mp ay).elim id id,(Ra_pos_d.read_l (t.base_l Z).trans fn tag pw).mpr ?_⟩
        exact Classical.byContradiction fun no => hit.1 fun b bw => no ⟨b,bw⟩
      obtain_dep ⟨z,_,iz⟩ := col.2.1 i il
      have ax := (yes il (KP.mem_irrefl_d k i) iz).1
      obtain_dep ⟨A,at',test⟩ := t.positive_set_l Z nf xw
      refine ⟨ax.symm ▸ xw,ax,A,read.accept at' ⟨fun z za => ((test z).mp za).1,i,il,?_⟩,test⟩
      intro j jl ji
      obtain_dep ⟨w,wd,jw⟩ := col.2.1 j jl
      exact ⟨w,(test w).mpr ⟨wd,(yes jl ji jw).2⟩,jw⟩
  exact eq ▸ xu

theoremₛ return_l (ol : M.IsOrdinal l)
    (inc : ∀ ⦃i j z w⦄, M.mem i j → Rd_entry_d i z c → Rd_entry_d j w c → M.mem z w)
    (cof : ∀ a, M.mem a d → ∃ j z, M.mem j l ∧ Rd_entry_d j z c ∧ M.mem a z)
    (g : Ra_rgraph_d d U W F G) (ans : Dj_late_answer_d true l c W F x y) : Rd_entry_d x y G := by
  obtain_dep ⟨u,_,xu⟩ := g.1.2.1 x xw
  obtain_dep ⟨i,il,tail⟩ := ans
  have eq : u = y := by
    apply Z.1.eq_of_same_members
    intro a
    refine (g.2 x u xu a).trans ⟨?_,?_⟩
    · rintro ⟨_,ad,A,au,test⟩
      obtain_dep ⟨m,v,ml,mv,av⟩ := cof a ad
      have both : ∃ j z, M.mem j l ∧ ¬ M.mem j i ∧ ¬ M.mem j m ∧ Rd_entry_d j z c ∧ M.mem z A := by
        rcases ol.compare_eq_l Z.1 il ml with rfl | lt | gt
        · obtain_dep ⟨j,z,jl,ji,jz,za⟩ := read.meet au il
          exact ⟨j,z,jl,ji,ji,jz,za⟩
        · obtain_dep ⟨j,z,jl,jm,jz,za⟩ := read.meet au ml
          exact ⟨j,z,jl,fun ji => jm ((ol.mem ml).transitive _ lt _ ji),jm,jz,za⟩
        · obtain_dep ⟨j,z,jl,ji,jz,za⟩ := read.meet au il
          exact ⟨j,z,jl,ji,fun jm => ji ((ol.mem il).transitive _ gt _ jm),jz,za⟩
      obtain_dep ⟨j,z,jl,ji,jm,jz,za⟩ := both
      have az : M.mem a z := by
        rcases ol.compare_eq_l Z.1 ml jl with rfl | lt | gt
        · exact (fn0_function_l k col).1.2 _ _ _ mv jz ▸ av
        · exact (t.ordinal.mem (col.bound_l jz).2).transitive v (inc lt mv jz) a av
        · exact (jm gt).elim
      have hit := (tail jl ji jz ((test z).mp za).2).resolve_right fun h => h.1 az
      exact (hit.2 a).mpr (.inl rfl)
    · intro ay
      have yes {j z} (jl : M.mem j l) (ji : ¬ M.mem j i) (jz : Rd_entry_d j z c) :
          M.mem a z ∧ Ra_section_d W F x z a := by
        obtain_dep ⟨w,_,v⟩ := t.section_l Z nf xw (col.bound_l jz).2
        have hit := (tail jl ji jz v).resolve_right (fun f => f.2 a ay)
        obtain rfl := ((hit.2 a).mp ay).elim id id
        exact ⟨hit.1,v⟩
      obtain_dep ⟨z,zd,iz⟩ := col.2.1 i il
      have ad := t.ordinal.transitive z zd a (yes il (KP.mem_irrefl_d k i) iz).1
      obtain_dep ⟨A,at',test⟩ := t.fiber_set_l Z nf xw (t.tall _ ad)
      refine ⟨t.tall _ ad,ad,A,read.accept at' ⟨fun z za => ((test z).mp za).1,i,il,?_⟩,test⟩
      intro j jl ji
      obtain_dep ⟨w,wd,jw⟩ := col.2.1 j jl
      exact ⟨w,(test w).mpr ⟨wd,(yes jl ji jw).2⟩,jw⟩
  exact eq ▸ xu

end Dj_late_answer_d
end YesMetaZFC.SetTheory.InnerModel
