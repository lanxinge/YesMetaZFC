import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMeasuredMap

/-! # 有限测度程序的双向对应

两张表都以本层的真实全函数为行。向任一方向重建，均按该侧的生成规则归纳。
同一行允许有多个不同的构造，证明不选择唯一的程序编码。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal
universe u
variable {M : Structure.{u}} {ω θ D X V P Y W Q j n H C E U i m r F G T A B R : M.Domain}

section
variable (e : Extensional M)

private set_predicate Ra_push_d / ra_push_m (j n H C Q m F) in M using e :=
  ⟪(m ∈ n ∨ Formula.satisfies_extensionalEq_iff_eq(m,n)) →
    ∃ G, rd_entry0_sat_l(m,G,Q) ∧ Ra_sync_d(j,n,H,C,m,F,G)⟫

private set_predicate Ra_pull_d / ra_pull_m (j n H C P m G) in M using e :=
  ⟪(m ∈ n ∨ Formula.satisfies_extensionalEq_iff_eq(m,n)) →
    ∃ F, rd_entry0_sat_l(m,F,P) ∧ Ra_sync_d(j,n,H,C,m,F,G)⟫

end

namespace Ra_measured_map_d
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {s : Ra_measured_m k ω θ D X V P} {t : Ra_measured_m k ω θ D Y W Q}
  (h : Ra_measured_map_d k s t j n H C E)
include h

theoremₛ earlier_l (low : M.mem i n ∨ i = n) (ri : M.mem r i) : M.mem r n :=
  low.elim (fun x => (t.omega.members_areOrdinals k n h.degree).transitive i x r ri) (fun e => e ▸ ri)

theoremₛ push_l (mf : Rd_entry_d m F P) (le : M.mem m n ∨ m = n) :
    ∃ G, Rd_entry_d m G Q ∧ Ra_sync_d j n H C m F G := by
  let pred := Ra_push_d j n H C Q
  suffices pred m F from this le
  apply s.ops.induction_l pred ?_ ?_ mf
  · obtainₛ R,_rel,read := ⟪i,f ∈ V | rd_entry0_sat_l(i,f,P) ∧ Ra_push_d(j,n,H,C,Q,i,f)⟫ using I
    refine ⟨R,fun i f => (read i f).trans ⟨fun v => v.2.2,fun v => ?_⟩⟩
    obtain ⟨iw,fv,_⟩ := s.ops.bound_l v.1
    exact ⟨(ja_step_spec_l K s.step).2.1 _ ((s.base_l Z).trans _ s.index _ iw),fv,v⟩
  intro R read i f row rule low
  have iw := (s.ops.bound_l row).1
  rcases rule with rfl | id | left | right | ⟨A,_,a,op⟩ | ⟨r,ri,old⟩
  · exact ⟨t.H,t.eval_l Z iw,h.eval_l Z iw⟩
  · obtain_dep ⟨g,ig,gid⟩ := t.identity_l Z iw
    exact ⟨g,ig,fun _ _ => Ra_link_d.id_l Z id ⟨t.bound_l Z ig,gid⟩⟩
  · obtain_dep ⟨g,ig,cg⟩ := t.coord_l Z iw true
    exact ⟨g,ig,h.coord_l Z left cg⟩
  · obtain_dep ⟨g,ig,cg⟩ := t.coord_l Z iw false
    exact ⟨g,ig,h.coord_l Z right cg⟩
  · obtain ⟨ia,move⟩ := (read i A).mp a
    obtain_dep ⟨A',ia',v⟩ := move low
    rcases op with q | ret | ⟨B,_,b,op⟩
    · obtain_dep ⟨g,ig,q'⟩ := t.quant_l Z ia'
      exact ⟨g,ig,h.quant_l Z ia ia' ig v q q'⟩
    · obtain_dep ⟨g,ig,ret'⟩ := t.return_l Z ia'
      exact ⟨g,ig,h.return_l Z ia ia' ig v ret ret'⟩
    obtain ⟨ib,move'⟩ := (read i B).mp b
    obtain_dep ⟨B',ib',w⟩ := move' low
    have fa := s.bound_l Z ia
    have fb := s.bound_l Z ib
    rcases op with zip | comp
    · obtain_dep ⟨g,ig,zip'⟩ := t.zip_l Z ia' ib'
      exact ⟨g,ig,h.zip_l Z ia ib row ia' ib' ig v w (fun _ _ _ _ => zip.value_l k fa fb) zip'⟩
    · obtain_dep ⟨g,ig,comp'⟩ := t.comp_l Z ia' ib'
      exact ⟨g,ig,h.comp_l Z ia ib row ia' ib' ig v w
        (fun _ _ _ xy yz => (comp.entry_l fa fb).mpr ⟨_,xy,yz⟩) comp'⟩
  · have rn := h.earlier_l Z low ri
    rcases old with lift | ⟨A,_,a,min⟩
    · obtain_dep ⟨g,rg,same⟩ := ((read r f).mp lift).2 (.inl rn)
      exact ⟨g,t.ops.lift_l rg iw ri,(same.full_l rn h.image).sync_l⟩
    · obtain ⟨ra,move⟩ := (read r A).mp a
      obtain_dep ⟨A',ra',same⟩ := move (.inl rn)
      obtain_dep ⟨g,ig,min'⟩ := t.minimum_l Z ra' iw ri
      exact ⟨g,ig,h.min_l Z rn ra ra' same ig min min'⟩

theoremₛ pull_l (mf : Rd_entry_d m F Q) (le : M.mem m n ∨ m = n) :
    ∃ G, Rd_entry_d m G P ∧ Ra_sync_d j n H C m G F := by
  let pred := Ra_pull_d j n H C P
  suffices pred m F from this le
  apply t.ops.induction_l pred ?_ ?_ mf
  · obtainₛ R,_rel,read := ⟪i,f ∈ W | rd_entry0_sat_l(i,f,Q) ∧ Ra_pull_d(j,n,H,C,P,i,f)⟫ using I
    refine ⟨R,fun i f => (read i f).trans ⟨fun v => v.2.2,fun v => ?_⟩⟩
    obtain ⟨iw,fv,_⟩ := t.ops.bound_l v.1
    exact ⟨(ja_step_spec_l K t.step).2.1 _ ((t.base_l Z).trans _ t.index _ iw),fv,v⟩
  intro R read i f row rule low
  have iw := (t.ops.bound_l row).1
  rcases rule with rfl | id | left | right | ⟨A,_,a,op⟩ | ⟨r,ri,old⟩
  · exact ⟨s.H,s.eval_l Z iw,h.eval_l Z iw⟩
  · obtain_dep ⟨g,ig,gid⟩ := s.identity_l Z iw
    exact ⟨g,ig,fun _ _ => Ra_link_d.id_l Z ⟨s.bound_l Z ig,gid⟩ id⟩
  · obtain_dep ⟨g,ig,cg⟩ := s.coord_l Z iw true
    exact ⟨g,ig,h.coord_l Z cg left⟩
  · obtain_dep ⟨g,ig,cg⟩ := s.coord_l Z iw false
    exact ⟨g,ig,h.coord_l Z cg right⟩
  · obtain ⟨ia,move⟩ := (read i A).mp a
    obtain_dep ⟨A',ia',v⟩ := move low
    rcases op with q | ret | ⟨B,_,b,op⟩
    · obtain_dep ⟨g,ig,q'⟩ := s.quant_l Z ia'
      exact ⟨g,ig,h.quant_l Z ia' ia row v q' q⟩
    · obtain_dep ⟨g,ig,ret'⟩ := s.return_l Z ia'
      exact ⟨g,ig,h.return_l Z ia' ia row v ret' ret⟩
    obtain ⟨ib,move'⟩ := (read i B).mp b
    obtain_dep ⟨B',ib',w⟩ := move' low
    have fa := t.bound_l Z ia
    have fb := t.bound_l Z ib
    rcases op with zip | comp
    · obtain_dep ⟨g,ig,zip'⟩ := s.zip_l Z ia' ib'
      exact ⟨g,ig,h.zip_l Z ia' ib' ig ia ib row v w zip' (fun _ _ _ _ => zip.value_l k fa fb)⟩
    · obtain_dep ⟨g,ig,comp'⟩ := s.comp_l Z ia' ib'
      exact ⟨g,ig,h.comp_l Z ia' ib' ig ia ib row v w comp'
        (fun _ _ _ xy yz => (comp.entry_l fa fb).mpr ⟨_,xy,yz⟩)⟩
  · have rn := h.earlier_l Z low ri
    rcases old with lift | ⟨A,_,a,min⟩
    · obtain_dep ⟨g,rg,same⟩ := ((read r f).mp lift).2 (.inl rn)
      exact ⟨g,s.ops.lift_l rg iw ri,(same.full_l rn h.image).sync_l⟩
    · obtain ⟨ra,move⟩ := (read r A).mp a
      obtain_dep ⟨A',ra',same⟩ := move (.inl rn)
      obtain_dep ⟨g,ig,min'⟩ := s.minimum_l Z ra' iw ri
      exact ⟨g,ig,h.min_l Z rn ra' ra same row min' min⟩

end Ra_measured_map_d
end YesMetaZFC.SetTheory.InnerModel
