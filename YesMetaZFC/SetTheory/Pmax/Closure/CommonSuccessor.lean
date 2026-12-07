import YesMetaZFC.SetTheory.Pmax.Closure.SimultaneousWellFounded

/-! # 同一次同时超幂的共同传递坍塌 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal FilterZF
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 代表池的实际元素各属于某个原始后继行。有限组代表可以在同一个行内读取。 -/
theorem Cl_raw_row_table_d.finite_cover_l
    {ω Ω z δ a E F N J X U G P C T D k b B : M.Domain}
    (hw : M.IsOmega ω) (h : Cl_limit_row_table_d CM ω Ω z δ a E F N J X)
    (pool : ∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d δ X f) (map : Rp_map_d I δ X U G P C)
    (raw : Cl_raw_row_table_d CM ω δ N C T P G D k b B)
    (v : List M.Domain) (hv : ∀ x, x ∈ v → M.mem x C) :
    ∃ i Y Y', Rd_entry_d i Y N ∧ Rd_entry_d i Y' D ∧ ∀ x, x ∈ v → M.mem x Y' := by
  have one {x : M.Domain} (xc : M.mem x C) :
      ∃ i Y Y', Rd_entry_d i Y N ∧ Rd_entry_d i Y' D ∧ M.mem x Y' := by
    obtain_dep ⟨f,fx⟩ := (map.range x).mp xc
    have fg := map.projection.input_mem_of_pairMember fx
    obtain_dep ⟨i,iw,Y,iy,fy⟩ := (h.union f).mp ((pool f).mp fg).1
    obtain_dep ⟨V,iv⟩ := (h.ideals.2 i).mp iw
    obtain_dep ⟨_,_,_,work,_⟩ := h.theory i Y V iy iv
    obtain_dep ⟨Y',iy'⟩ := (raw.function.2 i).mp iw
    have fY := ((pool f).mp fg).2.retarget_l (fun _ _ edge => (rd_entry_transitive_l work.transitive fy edge).2)
    exact_pack ⟨i,Y,Y',iy,iy',((raw.read i Y Y' iy iy').2 x).mpr ⟨f,fg,fY,fx⟩⟩
  induction v with
  | nil =>
    obtain_dep ⟨i,_,iw⟩ := hw.1.1
    obtain_dep ⟨Y,iy⟩ := (h.models.2 i).mp iw
    obtain_dep ⟨Y',iy'⟩ := (raw.function.2 i).mp iw
    exact_pack ⟨i,Y,Y',iy,iy',fun _ no => (List.not_mem_nil no).elim⟩
  | cons x v ih =>
    obtain_dep ⟨i,Y,Y',iy,iy',xi⟩ := one (hv x (by simp))
    obtain_dep ⟨j,W,W',jw,jw',cover⟩ := ih (fun y hy => hv y (List.mem_cons.mpr (.inr hy)))
    have iw := (raw.function.2 i).mpr ⟨Y',iy'⟩
    have jω := (raw.function.2 j).mpr ⟨W',jw'⟩
    rcases (hw.isOrdinal K).wellOrder.linear.compare i iw j jω with eq | ij | ji
    · have e := Z.1.eq_of_same_members i j eq
      have yy := raw.function.1.2 i Y' W' iy' (e.symm ▸ jw')
      exact_pack ⟨j,W,W',jw,jw',fun y hy => ((List.mem_cons).mp hy).elim
        (fun e => e.symm ▸ yy ▸ xi) (cover y)⟩
    · obtain_dep ⟨_,_,_,_,_,r⟩ := raw.member_row i j Y Y' W' ij iy iy' jw'
      exact_pack ⟨j,W,W',jw,jw',fun y hy => ((List.mem_cons).mp hy).elim
        (fun e => e.symm ▸ ((r x).mp xi).1) (cover y)⟩
    · obtain_dep ⟨_,_,_,_,_,r⟩ := raw.member_row j i W W' Y' ji jw jw' iy'
      exact_pack ⟨i,Y,Y',iy,iy',fun y hy => ((List.mem_cons).mp hy).elim
        (fun e => e.symm ▸ xi) (fun hv => ((r y).mp (cover y hv)).1)⟩

/-- 各原始后继良基且向下封闭，由此整个共同商良基并外延，坍塌后临界点等于先前的精确序型。 -/
theorem Cl_limit_row_table_d.raw_collapse_l
    {ω Ω z δ a E F N J X U R G c P C T D k b B β r : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω)
    (h : Cl_limit_row_table_d CM ω Ω z δ a E F N J X)
    (u : Sf_ultra_d X δ U) (rel : Rd_fun_d .mem X X X R)
    (pool : ∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d δ X f)
    (model : Rp_model_d I δ X U R c G P C T) (raw : Cl_raw_row_table_d CM ω δ N C T P G D k b B)
    (old : Wc_iso_d B T β r)
    (well : ∀ i Y', Rd_entry_d i Y' D → WellFounded (fun x y : {a // M.mem a Y'} => Rd_entry_d x.val y.val T)) :
    ∃ V e, Wc_iso_d C T V e ∧ Rd_entry_d b β e := by
  have bwell := il_relation_external_wf_l Z wf (old.well_founded_l K)
  have wC := cl_initial_wf_l K (D := C) (T := T) (fun x xc => by
    obtain_dep ⟨i,Y,Y',iy,iy',all⟩ := raw.finite_cover_l CM hw h pool model.map [x] (by simpa using xc)
    exact ⟨Y',all x (by simp),(raw.read i Y Y' iy iy').1,cl_wf_rel_of_well_l (well i Y' iy')⟩)
  have ext : Wc_ext_d C T := by
    intro x xc y yc eq
    obtain_dep ⟨i,Y,Y',iy,iy',all⟩ := raw.finite_cover_l CM hw h pool model.map [x,y] (by simpa using ⟨xc,yc⟩)
    have init := (raw.read i Y Y' iy iy').1
    have kp := (h.successor_hc_l CM wf hw u rel pool model raw bwell iy iy').1
    exact congrArg Subtype.val (kp.1.eq_of_same_members ⟨x,all x (by simp)⟩ ⟨y,all y (by simp)⟩
      (fun t => eq t.val (init.1 t.val t.property)))
  obtain_dep ⟨V,e,iso⟩ := wc_iso_exists_l K (ZF.separates_l Z) wC ext
  obtain_dep ⟨i,_,iw⟩ := hw.1.1
  obtain_dep ⟨Y,iy⟩ := (h.models.2 i).mp iw
  obtain_dep ⟨Y',iy'⟩ := (raw.function.2 i).mp iw
  obtain_dep ⟨_,by',bInit,below⟩ := raw.critical i Y' iy'
  have s := (raw.read i Y Y' iy iy').1
  have bc := s.1 b by'
  have bC : Cl_initial_d B C T := ⟨fun x hx => s.1 x (bInit.1 x hx),
    fun x hx y yc yx => bInit.2 x hx y (s.2 x (bInit.1 x hx) y yc yx) yx⟩
  have rd x : M.mem x B ↔ M.mem x C ∧ Rd_entry_d x b T := (below x).trans
    ⟨fun ⟨xy',xb⟩ => ⟨s.1 x xy',xb⟩,fun ⟨xc,xb⟩ => ⟨s.2 b by' x xc xb,xb⟩⟩
  have read := cl_collapse_section_l Z (R := T) ⟨b,bc⟩ ⟨fun _ h => h,fun _ _ _ h _ => h⟩ iso bC old ⟨b,bc⟩ bc rd
  exact ⟨V,e,iso,read.1⟩

/-- 从许可共同正规超滤子直接得到全部良基后继以及同一份共同坍塌。 -/
theorem Cl_limit_row_table_d.simultaneous_successor_l {ω Ω z δ a E F N J X U : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (hΩ : M.IsHartogsNumber I Ω ω) (ef : M.IsSetFunction I E) (h : Cl_limit_row_table_d CM ω Ω z δ a E F N J X)
    (sub : M.MemberSubset U X) (ultra : Sf_ultra_d X δ U) (norm : Cl_normal_d X δ U)
    (avoid : ∀ j V A, Rd_entry_d j V J → M.mem A V → ¬ M.mem A U) :
    ∃ W R G c P C T k b B β r D V e,
      (∀ θ, M.mem θ W ↔ ∃ j Y, Rd_entry_d j Y N ∧ ∀ x, M.mem x θ ↔ M.mem x Y ∧ M.IsOrdinal x) ∧
      Rd_fun_d .mem X X X R ∧ (∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d δ X f) ∧
      Rp_model_d I δ X U R c G P C T ∧ Cl_raw_row_table_d CM ω δ N C T P G D k b B ∧
      M.IsUnionOf β W ∧ M.IsOrdinal β ∧ Wc_iso_d B T β r ∧ M.CardinalLessOrEqual I β ω ∧
      Wc_iso_d C T V e ∧ Rd_entry_d b β e := by
  obtain_dep ⟨W,R,G,c,P,C,T,k,b,B,β,r,D,heights,rel,pool,model,raw,un,ord,iso,count,_⟩ :=
    h.simultaneous_raw_l CM wf hw zero ef sub ultra norm avoid
  have well := h.raw_well_founded_l CM wf hw zero hΩ ef ultra sub norm avoid rel pool model raw iso ord count
  obtain_dep ⟨V,e,collapse,be⟩ := h.raw_collapse_l CM wf hw ultra rel pool model raw iso well
  exact_pack ⟨W,R,G,c,P,C,T,k,b,B,β,r,D,V,e,heights,rel,pool,model,raw,un,ord,iso,count,collapse,be⟩

end YesMetaZFC.SetTheory.Pmax
