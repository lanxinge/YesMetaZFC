import YesMetaZFC.SetTheory.Filter.Projection

/-! # 满坐标映射下的相对超滤 -/
namespace YesMetaZFC.SetTheory.FilterZF
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

theorem Pull_d.value_l {D E t A B s x : M.Domain} (h : Pull_d E t A B)
    (ft : Fn0_d E D t) (sx : Rd_entry_d s x t) : M.mem s B ↔ M.mem x A := by
  refine (h s).trans ⟨?_,fun hx => ⟨(ft.bound_l sx).1,x,hx,sx⟩⟩
  rintro ⟨se,y,ya,sy⟩
  exact ft.2.2 s se y (ft.bound_l sy).2 x (ft.bound_l sx).2 sy sx ▸ ya

/-- 两个实际容许域在满坐标图上互为精确逆像时，原超滤传到较小坐标域。 -/
theorem rel_ultra_pull_onto_l (hE : Extensional M) {D E P Q U V t : M.Domain}
    (ft : Fn0_d E D t) (onto : ∀ x, M.mem x D → ∃ s, Rd_entry_d s x t)
    (bounds : ∀ A, M.mem A P → M.MemberSubset A D)
    (images : ∀ B, M.mem B Q → ∃ A, M.mem A P ∧ Pull_d E t A B)
    (pulls : ∀ A, M.mem A P → ∃ B, M.mem B Q ∧ Pull_d E t A B)
    (sub : M.MemberSubset U P)
    (law : ∀ A B, M.mem A P → Pull_d E t A B → (M.mem A U ↔ M.mem B V))
    (h : Rel_ultra_d E Q V) : Rel_ultra_d D P U := by
  have subset {A B C F} (AP : M.mem A P) (p : Pull_d E t A B) (q : Pull_d E t C F) :
      M.MemberSubset A C ↔ M.MemberSubset B F := by
    constructor
    · intro inc s sb
      obtain_dep ⟨_,x,xa,sx⟩ := (p s).mp sb
      exact (q.value_l ft sx).mpr (inc x xa)
    · intro inc x xa
      obtain ⟨s,sx⟩ := onto x (bounds A AP x xa)
      exact (q.value_l ft sx).mp (inc s ((p.value_l ft sx).mpr xa))
  obtain_dep ⟨A,AP,top⟩ := images E h.field.top
  have eq := hE.eq_of_same_members A D (fun x => ⟨bounds A AP x,fun xd => by
    obtain ⟨s,sx⟩ := onto x xd
    exact (top.value_l ft sx).mp (ft.bound_l sx).1⟩)
  subst A
  have fromU {B} (BV : M.mem B V) : ∃ A, M.mem A U ∧ Pull_d E t A B := by
    obtain_dep ⟨A,AP,ab⟩ := images B (h.admissible B BV)
    exact ⟨A,(law A B AP ab).mpr BV,ab⟩
  have toV {A} (AU : M.mem A U) : ∃ B, M.mem B V ∧ Pull_d E t A B := by
    obtain_dep ⟨B,_,ab⟩ := pulls A (sub A AU)
    exact ⟨B,(law A B (sub A AU) ab).mp AU,ab⟩
  have field : Field_d D P := by
    refine ⟨bounds,AP,?_,?_⟩
    · intro A AP
      obtain_dep ⟨B,BQ,ab⟩ := pulls A AP
      obtain_dep ⟨C,CQ,diff⟩ := h.field.diff B BQ
      obtain_dep ⟨F,FP,fc⟩ := images C CQ
      refine ⟨F,FP,fun x => ?_⟩
      by_cases xd : M.mem x D
      · obtain ⟨s,sx⟩ := onto x xd
        exact (fc.value_l ft sx).symm.trans ((diff s).trans
          (and_congr (iff_of_true (ft.bound_l sx).1 xd) (not_congr (ab.value_l ft sx))))
      · exact iff_of_false (fun xf => xd (bounds F FP x xf)) (fun h => xd h.1)
    · intro A C AP CP
      obtain_dep ⟨B,BQ,ab⟩ := pulls A AP
      obtain_dep ⟨F,FQ,cf⟩ := pulls C CP
      obtain_dep ⟨W,WQ,inter⟩ := h.field.inter B F BQ FQ
      obtain_dep ⟨S,SP,sw⟩ := images W WQ
      refine ⟨S,SP,fun x => ?_⟩
      by_cases xd : M.mem x D
      · obtain ⟨s,sx⟩ := onto x xd
        exact (sw.value_l ft sx).symm.trans ((inter s).trans
          (and_congr (ab.value_l ft sx) (cf.value_l ft sx)))
      · exact iff_of_false (fun xs => xd (bounds S SP x xs)) (fun h => xd (bounds A AP x h.1))
  refine_pack ⟨field,⟨fun A AU => bounds A (sub A AU),(law D E AP top).mpr h.base.top,?_⟩,sub,?_,
    ?_,?_⟩
  · intro A C AU CU
    obtain_dep ⟨B,BV,ab⟩ := toV AU
    obtain_dep ⟨F,FV,cf⟩ := toV CU
    obtain_dep ⟨W,WV,wb,wf⟩ := h.base.meet B F BV FV
    obtain_dep ⟨S,SU,sw⟩ := fromU WV
    exact ⟨S,SU,(subset (sub S SU) sw ab).mpr wb,(subset (sub S SU) sw cf).mpr wf⟩
  · intro A C AU CP inc
    obtain_dep ⟨B,BV,ab⟩ := toV AU
    obtain_dep ⟨F,FQ,cf⟩ := pulls C CP
    exact (law C F CP cf).mpr (h.upward B F BV FQ ((subset (sub A AU) ab cf).mp inc))
  · intro A AU
    obtain_dep ⟨B,BV,ab⟩ := toV AU
    obtain ⟨s,sb⟩ := h.proper B BV
    obtain_dep ⟨_,x,xa,_⟩ := (ab s).mp sb
    exact ⟨x,xa⟩
  · intro A C AP CP diff
    obtain_dep ⟨B,BQ,ab⟩ := pulls A AP
    obtain_dep ⟨F,FQ,cf⟩ := pulls C CP
    have d s : M.mem s F ↔ M.mem s E ∧ ¬ M.mem s B := by
      by_cases se : M.mem s E
      · obtain_dep ⟨x,xd,sx⟩ := ft.2.1 s se
        exact (cf.value_l ft sx).trans ((diff x).trans
          (and_congr (iff_of_true xd se) (not_congr (ab.value_l ft sx).symm)))
      · exact iff_of_false (fun sf => se ((cf s).mp sf).1) (fun h => se h.1)
    exact (h.decides B F BQ FQ d).imp (law A B AP ab).mpr (law C F CP cf).mpr

end YesMetaZFC.SetTheory.FilterZF
