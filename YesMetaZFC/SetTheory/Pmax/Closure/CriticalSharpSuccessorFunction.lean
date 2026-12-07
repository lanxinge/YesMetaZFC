import YesMetaZFC.SetTheory.Pmax.Closure.CriticalSharpNext
import YesMetaZFC.SetTheory.Pmax.Closure.WeakClub

/-! # 后一不可分辨元函数及其极限点调度集合 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Ideal Stationary
universe u
variable {M : Structure.{u}}

set_predicate Cl_ind_next_d / cl_ind_next_m (C a b) in M :=
  ⟪b ∈ C ∧ a ∈ b ∧ (∀ c ∈ b, c ∈ C → ¬ a ∈ c)⟫

variable (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

include Z in
/-- 实际的后继点函数图。该读法只使用原俱乐部和有界量词。 -/
theorem cl_ind_next_graph_l {Ω C : M.Domain} (o : M.IsOrdinal Ω) (club : Oc_club_d Ω C) :
    ∃ f, Fn0_d Ω Ω f ∧ ∀ a b, Rd_entry_d a b f ↔ M.mem a Ω ∧ Cl_ind_next_d C a b := by
  let φ : BinarySchema 1 := {code := closedₛ cl_ind_next_m (.bound 2) (.bound 1) .newest}
  let ρ : Env M 1 := ⟨fun _ => C,fun _ => C⟩
  have sat a b : φ.denote ρ a b ↔ Cl_ind_next_d C a b := readₛ cl_ind_next_sat_l ((ρ.push a).push b) ..
  have unique a b c (b₀ : Cl_ind_next_d C a b) (c₀ : Cl_ind_next_d C a c) : b = c := by
    rcases o.wellOrder.linear.compare b (club.1.1 b b₀.1) c (club.1.1 c c₀.1) with eq | bc | cb
    · exact Z.1.eq_of_same_members b c eq
    · exact (c₀.2.2 b bc b₀.1 b₀.2.1).elim
    · exact (b₀.2.2 c cb c₀.1 c₀.2.1).elim
  obtain_dep ⟨f,ff,read⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := Ω) (target := Ω)
    (fun a ha => by
      let ψ : Delta0UnarySchema 1 := {code := .mem 1 0,delta0 := .mem ..}
      obtain_dep ⟨D,hd⟩ := KP.separation_exists_d K ψ ⟨fun _ => a,fun _ => a⟩ C
      have test b : M.mem b D ↔ M.mem b C ∧ M.mem a b := hd b
      obtain_dep ⟨c,hc,ac⟩ := club.2 a ha
      obtain_dep ⟨b,hb,least⟩ := o.wellOrder.least D (fun b hb => club.1.1 b ((test b).mp hb).1)
        ⟨c,(test c).mpr ⟨hc,ac⟩⟩
      obtain_dep ⟨bC,ab⟩ := (test b).mp hb
      refine ⟨b,(sat a b).mpr ⟨bC,ab,fun c cb cC ac => ?_⟩⟩
      rcases least c ((test c).mpr ⟨cC,ac⟩) with eq | bc
      · exact KP.mem_irrefl_d K b ((Z.1.eq_of_same_members b c eq).symm ▸ cb)
      · exact KP.mem_irrefl_d K b ((o.mem (club.1.1 b bC)).transitive c cb b bc))
    (fun a _ b c hb hc => unique a b c ((sat a b).mp hb) ((sat a c).mp hc))
    (fun a b _ hb => club.1.1 b ((sat a b).mp hb).1)
  exact ⟨f,fn0_of_function_l K ff,fun a b => (read a b).trans (and_congr_right fun _ => sat a b)⟩

/-- 后继函数的非零闭点恰是原不可分辨元的累积点。闭点与它们的后一不可分辨元互斥。 -/
theorem cl_ind_schedule_club_l {ω Ω C f : M.Domain} (hw : M.IsOmega ω) (wΩ : M.mem ω Ω)
    (reg : M.IsRegularCardinal I Ω) (club : Oc_club_d Ω C) (fn : Fn0_d Ω Ω f)
    (read : ∀ a b, Rd_entry_d a b f → Cl_ind_next_d C a b) :
    ∃ D, Oc_club_d Ω D ∧ (∀ a, M.mem a D ↔ M.mem a Ω ∧ Oc_acc_d C a) ∧
      (∀ a, M.mem a D → M.mem a C) ∧ ∀ a b, M.mem a D → Rd_entry_d a b f → ¬ M.mem b D := by
  have lim := reg.isLimitOrdinal
  have bound {α g} (aΩ : M.mem α Ω) (gf : Fn0_d α Ω g) :
      ∃ β, M.mem β Ω ∧ ∀ i y, Rd_entry_d i y g → M.mem y β := by
    let F := fn0_function_l K gf
    obtain_dep ⟨A,ran⟩ := ZF.exists_range_of_setFunction Z I F.1 F.2.1
    obtain_dep ⟨β,bΩ,bnd⟩ := (reg.range_bounded_of_domain_mem Z I aΩ F ran).exists_bound
    obtain_dep ⟨d,dΩ,bd⟩ := lim.2.2 β bΩ
    exact ⟨d,dΩ,fun i y iy => (bnd y ((ran y).mpr ⟨i,iy⟩)).elim (fun e => e.symm ▸ bd)
      (fun yb => (lim.1.mem dΩ).transitive β bd y yb)⟩
  obtain_dep ⟨D,hD,spec⟩ := cl_function_club_l K (ZF.separates_l Z) hw wΩ lim (fun h r => bound h r) fn
  have acc a : M.mem a D ↔ M.mem a Ω ∧ Oc_acc_d C a := by
    refine (spec a).trans (and_congr_right fun aΩ => ⟨?_,?_⟩)
    · rintro ⟨la,h⟩
      have co x (xa : M.mem x a) : ∃ y, M.mem y a ∧ M.mem x y ∧ M.mem y C := by
        obtain_dep ⟨y,_,xy⟩ := fn.2.1 x (lim.1.transitive a aΩ x xa)
        exact ⟨y,h x y xa xy,(read x y xy).2.1,(read x y xy).1⟩
      obtain_dep ⟨x,xa⟩ := la.2.1
      exact ⟨(co x xa).imp fun y h => ⟨h.1,h.2.2⟩,co⟩
    · intro h
      refine ⟨h.limit_l (lim.1.mem aΩ),fun x y xa xy => ?_⟩
      obtain_dep ⟨c,ca,xc,cC⟩ := h.2 x xa
      have yΩ := (fn.bound_l xy).2
      rcases lim.1.wellOrder.linear.compare y yΩ c (lim.1.transitive a aΩ c ca) with eq | yc | cy
      · exact (Z.1.eq_of_same_members y c eq).symm ▸ ca
      · exact (lim.1.mem aΩ).transitive c ca y yc
      · exact ((read x y xy).2.2 c cy cC xc).elim
  refine ⟨D,hD,acc,fun a ha => club.1.2 a ((acc a).mp ha).1 ((acc a).mp ha).2,?_⟩
  intro a b _ ab hb
  obtain_dep ⟨c,cb,ac,cC⟩ := ((acc b).mp hb).2.2 a (read a b ab).2.1
  exact (read a b ab).2.2 c cb cC ac

end YesMetaZFC.SetTheory.Pmax
