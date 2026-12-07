import YesMetaZFC.SetTheory.Pmax.Condition.AlmostDisjointBase

/-! # 实际规范前缀的几乎不交性 -/
namespace YesMetaZFC.SetTheory.Pmax
open InnerModel
universe u
variable {M : Structure.{u}}

theorem co_ad_prefix_rows_l (K : M.Models KPi) {S s ω κ B α D G : M.Domain}
    (hw : M.IsOmega ω) (base : Co_ad_rows_d ω B) (ord : M.IsOrdinal α) (fn : Fn0_d α D G)
    (single : ∀ F y z, co_ad_step_s.schema.denote (co_ad_step_env_l S s ω κ B) F y →
      co_ad_step_s.schema.denote (co_ad_step_env_l S s ω κ B) F z → y = z)
    (values : ∀ i y, Rd_entry_d i y G ↔ M.mem i α ∧ Rc_value_d co_ad_step_s (co_ad_step_env_l S s ω κ B) i y) :
    Co_ad_rows_d ω G := by
  let kp := (KPi.models_iff_l.mp K).1
  let I := kp_pair_l kp
  have df := (fn0_function_l kp fn).2.1
  have step {i y} (iy : Rd_entry_d i y G) : (M.mem i ω ∧ Rd_entry_d i y B) ∨
      (¬ M.mem i ω ∧ ∃ R F, M.IsRestrictionOf I R G i ∧ M.IsRangeOf I F R ∧ Co_ad_next0_d ω F y) := by
    have iα := (fn.bound_l iy).1
    obtain_dep ⟨R,cut,hr⟩ := rc_ord_prefix_steps_l K co_ad_step_s _ single ord values i iα y iy
    obtain_dep ⟨j,F,_,_,f,r,mode⟩ := (co_ad_step_sat_l kp ..).mp hr
    have eq := (cut.isDomainOf df (ord.transitive i iα)).eq kp.1 (fn0_function_l kp f).2.1
    subst j
    exact mode.imp id fun ⟨ni,h⟩ => ⟨ni,R,F,cut,r,(co_ad_next_sat_l ω F y).mp h.1⟩
  have intersect {i j y z} (iy : Rd_entry_d i y G) (jz : Rd_entry_d j z G) (ij : M.mem i j) :
      ∃ b, M.mem b ω ∧ ∀ m, M.mem m y → M.mem m z → M.mem m b := by
    rcases step jz with ⟨jw,jb⟩ | ⟨_,R,F,cut,ran,next⟩
    · have iw := (hw.isOrdinal kp).transitive j jw i ij
      rcases step iy with ⟨_,ib⟩ | ⟨no,_⟩
      · exact base.2 i j y z ib jb (fun e => KP.mem_irrefl_d kp j (e ▸ ij))
      · exact (no iw).elim
    · obtain_dep ⟨b,bw,bound⟩ := next.2.2 y ((ran y).mpr ⟨i,(cut.2 i y).mpr ⟨ij,iy⟩⟩)
      exact ⟨b,bw,fun m my mz => bound m mz my⟩
  refine ⟨?_,?_⟩
  · intro i y iy
    rcases step iy with ⟨_,ib⟩ | ⟨_,_,_,_,_,h⟩
    · exact base.1 i y ib
    · exact ⟨h.1,h.2.1⟩
  · intro i j y z iy jz ne
    rcases ord.wellOrder.linear.compare i (fn.bound_l iy).1 j (fn.bound_l jz).1 with eq | ij | ji
    · exact (ne (kp.1.eq_of_same_members i j eq)).elim
    · exact intersect iy jz ij
    · obtain_dep ⟨b,bw,h⟩ := intersect jz iy ji
      exact ⟨b,bw,fun m my mz => h m mz my⟩

/-- 用自然数无界性把按指标的几乎不交性变为实际单射，并认证实际值域。 -/
theorem co_ad_rows_range_l (K : M.Models KP) {ω G F : M.Domain} (hw : M.IsOmega ω)
    (rows : Co_ad_rows_d ω G) (fn : M.IsSetFunction (kp_pair_l K) G) (ran : M.IsRangeOf (kp_pair_l K) F G) :
    (∀ i j y, Rd_entry_d i y G → Rd_entry_d j y G → i = j) ∧ Co_ad_family0_d ω F := by
  refine ⟨?_,?_⟩
  · intro i j y iy jy
    apply Classical.byContradiction
    intro ne
    obtain_dep ⟨b,bw,h⟩ := rows.2 i j y y iy jy ne
    obtain_dep ⟨m,my,bm⟩ := (rows.1 i y iy).2 b bw
    have mb := h m my my
    exact KP.mem_irrefl_d K b (((hw.isOrdinal K).mem bw).transitive m mb b bm)
  · refine ⟨fun y yF => ?_,fun y yF z zF ne => ?_⟩
    · obtain ⟨i,iy⟩ := (ran y).mp yF
      exact rows.1 i y iy
    · obtain ⟨i,iy⟩ := (ran y).mp yF
      obtain ⟨j,jz⟩ := (ran z).mp zF
      classical
      by_cases ij : i = j
      · subst j
        exact (ne (fn.2 i y z iy jz)).elim
      · exact rows.2 i j y z iy jz ij

end YesMetaZFC.SetTheory.Pmax
