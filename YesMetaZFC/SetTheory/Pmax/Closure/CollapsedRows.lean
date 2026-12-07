import YesMetaZFC.SetTheory.Pmax.Closure.CommonSuccessor

/-! # 后继行是共同传递坍塌中原行常值类的实际成员域 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

include Z in
/-- 同一个共同坍塌限制到初段。若初段由一个原对象指定，则传递像正是该对象的坍塌值。 -/
theorem cl_collapse_row_section_l {C R V e D s A : M.Domain}
    (iso : Wc_iso_d C R V e) (init : Cl_initial_d D C R) (se : Rd_entry_d s A e)
    (below : ∀ x, M.mem x D ↔ M.mem x C ∧ Rd_entry_d x s R) :
    ∃ f, Wc_iso_d D R A f ∧ ∀ x y, Rd_entry_d x y f ↔ M.mem x D ∧ Rd_entry_d x y e := by
  have names y : M.mem y A ↔ ∃ x, M.mem x D ∧ Rd_entry_d x y e := by
    refine ((iso.graph_l.2 s A se).2.2 y).trans ⟨?_,?_⟩
    · rintro ⟨x,xc,xs,xy⟩
      exact ⟨x,(below x).mpr ⟨xc,xs⟩,xy⟩
    · rintro ⟨x,xd,xy⟩
      obtain_dep ⟨xc,xs⟩ := (below x).mp xd
      exact ⟨x,xc,xs,xy⟩
  obtain_dep ⟨f,cut⟩ := res0_exists_l K e D V
  have read x y : Rd_entry_d x y f ↔ M.mem x D ∧ Rd_entry_d x y e :=
    (cl_restrict_entry_l cut).trans (and_congr_right fun _ =>
      ⟨And.right,fun xy => ⟨(iso.function.bound_l xy).2,xy⟩⟩)
  have fn : Fn0_d D A f := by
    refine ⟨?_,?_,fun x _ y _ z _ xy xz =>
      (fn0_function_l K iso.function).1.2 x y z ((read x y).mp xy).2 ((read x z).mp xz).2⟩
    · intro p pf
      obtain_dep ⟨x,xd,y,_,tag⟩ := cut.2.1 p pf
      exact ⟨x,xd,y,(names y).mpr ⟨x,xd,((read x y).mp ⟨p,tag,pf⟩).2⟩,tag⟩
    · intro x xd
      obtain_dep ⟨y,_,xy⟩ := iso.function.2.1 x (init.1 x xd)
      exact ⟨y,(names y).mpr ⟨x,xd,xy⟩,(read x y).mpr ⟨xd,xy⟩⟩
  have tr : M.TransitiveSet A := by
    intro x xa y yx
    obtain_dep ⟨a,ad,ax⟩ := (names x).mp xa
    have xv := (iso.function.bound_l ax).2
    have yv := iso.transitive x xv y yx
    obtain_dep ⟨b,bc,by₀⟩ := iso.onto y yv
    have ba := (iso.member b bc a (init.1 a ad) y yv x xv by₀ ax).mpr yx
    exact (names y).mpr ⟨b,init.2 a ad b bc ba,by₀⟩
  refine ⟨f,⟨tr,fn,fun y hy => ?_,fun x xd u ud y ya xy uy => ?_,?_⟩,read⟩
  · obtain_dep ⟨x,xd,xy⟩ := (names y).mp hy
    exact ⟨x,xd,(read x y).mpr ⟨xd,xy⟩⟩
  · exact iso.injective x (init.1 x xd) u (init.1 u ud) y (iso.transitive A (iso.function.bound_l se).2 y ya)
      ((read x y).mp xy).2 ((read u y).mp uy).2
  · intro x xd y yd a _ b _ xa yb
    have xa := ((read x a).mp xa).2
    have yb := ((read y b).mp yb).2
    exact iso.member x (init.1 x xd) y (init.1 y yd) a (iso.function.bound_l xa).2 b (iso.function.bound_l yb).2 xa yb

variable {CM : M.Models ZFC}
local_alias "Z₀" => ZFC.models_zf_l CM

/-- 每个原始后继行的传递坍塌同属共同目标，并精确对应原载体的常值类。 -/
theorem Cl_raw_row_table_d.collapsed_row_l
    {ω Ω z δ a E F N J X C T P G D k b B V e i Y Y' : M.Domain}
    (hw : M.IsOmega ω) (h : Cl_limit_row_table_d CM ω Ω z δ a E F N J X)
    (raw : Cl_raw_row_table_d CM ω δ N C T P G D k b B) (iso : Wc_iso_d C T V e)
    (iy : Rd_entry_d i Y N) (iy' : Rd_entry_d i Y' D) :
    ∃ g s A f, Rd_entry_d g s P ∧ (∀ n y, Rd_entry_d n y g ↔ M.mem n δ ∧ y = Y) ∧
      Rd_entry_d s A e ∧ Wc_iso_d Y' T A f ∧ ∀ x y, Rd_entry_d x y f ↔ M.mem x Y' ∧ Rd_entry_d x y e := by
  have iw := (raw.function.2 i).mpr ⟨Y',iy'⟩
  obtain_dep ⟨j,sj,jw⟩ := hw.1.2 i iw
  obtain_dep ⟨W,jW⟩ := (h.models.2 j).mp jw
  obtain_dep ⟨W',jw'⟩ := (raw.function.2 j).mp jw
  obtain_dep ⟨g,s,gs,sw,constant,read⟩ := raw.member_row i j Y Y' W' sj.predecessor_mem iy iy' jw'
  have init := (raw.read j W W' jW jw').1
  have sc := init.1 s sw
  obtain_dep ⟨A,_,se⟩ := iso.function.2.1 s sc
  have below x : M.mem x Y' ↔ M.mem x C ∧ Rd_entry_d x s T :=
    (read x).trans ⟨fun ⟨xw,xs⟩ => ⟨init.1 x xw,xs⟩,fun ⟨xc,xs⟩ => ⟨init.2 s sw x xc xs,xs⟩⟩
  obtain_dep ⟨f,fs,fr⟩ := cl_collapse_row_section_l Z₀ iso (raw.read i Y Y' iy iy').1 se below
  exact_pack ⟨g,s,A,f,gs,constant,se,fs,fr⟩

end YesMetaZFC.SetTheory.Pmax
