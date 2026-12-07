import YesMetaZFC.SetTheory.Pmax.Condition.HistoryCriticalTail

/-! # 传递历史的原行、合成与后继临界点 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

/-- 逐行坍塌后的实际表，滤子表恰在原后继索引上有值。 -/
structure Co_trans_history_d (ω z c κ J α T Q G H : M.Domain) : Prop where
  diagram : It_diagram_d I ω α T Q G
  linear : ∀ i j, M.mem j α → M.mem i j → Rd_entry_d i j T
  first : Rd_entry_d z c Q
  rows : ∀ i, M.mem i α → ∃ c X R, Rd_entry_d i c Q ∧ M.TransitiveSet X ∧ Smem_d I c X R
  steps : Il_input_successors_d Z ω α Q G z κ J H
  limits : Il_input_limits_d Z α Q G
  filter_index : ∀ i U, Rd_entry_d i U H → M.mem i α ∧ ∃ p, M.SuccessorOf i p

variable {ω z c κ J α T Q G H : M.Domain} (a : Co_trans_history_d Z ω z c κ J α T Q G H)
include a

theorem Co_trans_history_d.model_l {i b : M.Domain} (ib : Rd_entry_d i b Q) :
    ∃ X R, M.TransitiveSet X ∧ Smem_d I b X R := by
  obtain_dep ⟨d,X,R,id,tr,m⟩ := a.rows i ((a.diagram.model_domain i).mpr ⟨b,ib⟩)
  exact ⟨X,R,tr,a.diagram.model_function.2 i d b id ib ▸ m⟩

theorem Co_trans_history_d.leg_l {i j : M.Domain} (hj : M.mem j α) (ij : i = j ∨ M.mem i j) :
    ∃ f, It_map_d G i j f := by
  rcases ij with rfl | r
  · exact a.diagram.map_l Z (a.diagram.order.refl i hj)
  · exact a.diagram.map_l Z (a.linear i j hj r)

theorem Co_trans_history_d.root_leg_l (zero : ∀ x, ¬ M.mem x z) {i : M.Domain} (hi : M.mem i α) :
    ∃ f, It_map_d G z i f :=
  il_root_map_l Z a.diagram a.linear zero ((a.diagram.model_domain z).mpr ⟨c,a.first⟩) hi

theorem Co_trans_history_d.compose_l {i j l f g r b X R d Y S e V O : M.Domain}
    (fi : It_map_d G i j f) (gj : It_map_d G j l g) (ri : It_map_d G i l r)
    (ib : Rd_entry_d i b Q) (jd : Rd_entry_d j d Q) (le : Rd_entry_d l e Q)
    (x : Smdl_d I b X R) (y : Smdl_d I d Y S) (v : Smdl_d I e V O) :
    It_comp_d f g r := by
  have fm := a.diagram.elementary i j f b X R d Y S fi ib jd x y
  have gm := a.diagram.elementary j l g d Y S e V O gj jd le y v
  have rm := a.diagram.elementary i l r b X R e V O ri ib le x v
  refine ⟨rm.1.1.1.1,fun s t => ⟨?_,?_⟩⟩
  · intro st
    obtain_dep ⟨u,hu,su⟩ := fm.1.1.2.2 s (rm.1.1.input_mem_of_pairMember st)
    obtain_dep ⟨w,_,uw⟩ := gm.1.1.2.2 u hu
    have sw := a.diagram.comp i j l f g r fi gj ri s u w su uw
    exact ⟨u,su,rm.1.1.1.2 s w t sw st ▸ uw⟩
  · rintro ⟨u,su,ut⟩
    exact a.diagram.comp i j l f g r fi gj ri s u t su ut

/-- 后继抬高当前临界点。其后的实际尾箭头固定旧临界点，
    因而它严格属于任意后续根临界像。 -/
theorem Co_trans_history_d.tail_critical_l
    {X R P i j l b B S d D U e E V η I₀ P₀ r f t g : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (root : Co_row_d Z ω c X R κ J P)
    (row : Co_row_d Z ω b B S η I₀ P₀) (ri : It_map_d G z i r) (kr : Rd_entry_d κ η r)
    (jd : Rd_entry_d j d Q) (le : Rd_entry_d l e Q)
    (next : Smem_d I d D U) (trD : M.TransitiveSet D) (last : Smem_d I e E V)
    (jl : j = l ∨ M.mem j l) (lf : M.mem l α)
    (fi : It_map_d G i j f) (tj : It_map_d G j l t) (gl : It_map_d G z l g)
    (step : ∃ W, Il_succ_d I ω b B S η I₀ W d D U f) :
    Rd_entry_d η η t ∧ ∀ K, Rd_entry_d κ K g → M.mem η K := by
  have jα := jl.elim (fun e => e.symm ▸ lf) (fun jh => a.diagram.order.ordinal.transitive l lf j jh)
  obtain_dep ⟨_,succ⟩ := step
  have fm := (succ.arrow_l Z).2
  have tm := a.diagram.elementary j l t d D U e E V tj jd le next.1 last.1
  obtain_dep ⟨η',h,kk⟩ := fm.1.1.2.2 η row.kappa_mem
  have move := (il_succ_critical_read_l Z hw row.model next row.transitive trD row.kappa_mem row.ideal_mem
    row.kp row.theory row.uniform wf row.limit row.bounded row.normal succ).2.2.1 η' kk
  obtain_dep ⟨u,zu⟩ := a.root_leg_l Z zero jα
  have ku := a.diagram.comp z i j r f u ri fi zu κ η η' kr kk
  have fix := co_history_tail_fixed_l Z wf hw zero a.diagram a.linear a.steps a.limits
    (fun _ _ i => a.model_l Z i) root a.first jd next trD zu ku l lf jl t tj η move
  refine ⟨fix,fun K kK => ?_⟩
  obtain_dep ⟨K',_,uu⟩ := tm.1.1.2.2 η' h
  have eK := (a.diagram.elementary z l g c X R e E V gl a.first le root.model.1 last.1).1.1.1.2
    κ K' K (a.diagram.comp z j l u t g zu tj gl κ η' K' ku uu) kK
  exact (Smap_d.member_l I Z hw next last tm fix (eK ▸ uu)).mp move

/-- 两个不同阶段的实际根临界像严格增长。直接选较早阶段的下一个索引，再用尾部固定性。 -/
theorem Co_trans_history_d.critical_lt_l {X R P i l f g η K : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (root : Co_row_d Z ω c X R κ J P) (lf : M.mem l α) (il : M.mem i l)
    (zf : It_map_d G z i f) (zg : It_map_d G z l g)
    (fη : Rd_entry_d κ η f) (gK : Rd_entry_d κ K g) : M.mem η K := by
  have ol := a.diagram.order.ordinal.mem lf
  have iα := a.diagram.order.ordinal.transitive l lf i il
  obtain_dep ⟨j,oj,sj⟩ := KP.ordinal_successor_l k (ol.mem il)
  have jl : j = l ∨ M.mem j l := by
    rcases oj.trichotomy Z.1 ol (KP.difference_exists_d k) (KP.intersection_exists_d k j l) with eq | jl | lj
    · exact .inl (Z.1.eq_of_same_members j l eq)
    · exact .inr jl
    · rcases (sj l).mp lj with li | eq
      · exact (KP.mem_irrefl_d k l (ol.transitive i il l li)).elim
      · exact (KP.mem_irrefl_d k i (Z.1.eq_of_same_members l i eq ▸ il)).elim
  have jα := jl.elim (fun eq => eq.symm ▸ lf) (fun jr => a.diagram.order.ordinal.transitive l lf j jr)
  obtain_dep ⟨b,B,S,ib,trB,m⟩ := a.rows i iα
  obtain_dep ⟨d,D,U,jd,trD,next⟩ := a.rows j jα
  obtain_dep ⟨e,E,V,le,_,last⟩ := a.rows l lf
  have fm := a.diagram.elementary z i f c X R b B S zf a.first ib root.model.1 m.1
  obtain_dep ⟨η',I₀,_,kk,ji,_,row⟩ := root.image_l Z hw trB m fm
  have eq := fm.1.1.1.2 κ η' η kk fη
  subst η'
  obtain_dep ⟨r,ir⟩ := a.leg_l Z jα (.inr sj.predecessor_mem)
  obtain_dep ⟨t,jt⟩ := a.leg_l Z lf jl
  obtain_dep ⟨H,_,steps⟩ := a.steps.2 j i jα sj
  have succ := steps f η I₀ b B S d D U r zf fη ji ib m.1 jd next.1 ir
  exact (a.tail_critical_l Z wf hw zero root row zf fη jd le next trD last jl lf ir jt zg ⟨H,succ⟩).2 K gK

end YesMetaZFC.SetTheory.Pmax
