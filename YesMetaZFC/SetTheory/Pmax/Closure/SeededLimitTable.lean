import YesMetaZFC.SetTheory.Pmax.Closure.CommonFirstFilter
import YesMetaZFC.SetTheory.Pmax.Closure.CommonNextTable
import YesMetaZFC.SetTheory.Pmax.Closure.InitialRowCode

/-! # 指定正集进入下一张实际行表的普通档案 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Ideal Descriptive
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 同一次共同超幂交付下一张可数行表，并把指定正集写入对应原条件的第一个尾段滤子。 -/
theorem Cl_limit_row_table_d.seeded_next_l {ω Ω z δ a E F N J X i Y L A : M.Domain}
    (h : Cl_limit_row_table_d CM ω Ω z δ a E F N J X)
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (hΩ : M.IsHartogsNumber I Ω ω) (ef : M.IsSetFunction I E)
    (iy : Rd_entry_d i Y N) (iL : Rd_entry_d i L J) (ay : M.mem A Y) (pos : Id_pos_d δ L A) :
    ∃ β b F' N' J' V, M.mem β Ω ∧ Cl_limit_row_table_d CM ω Ω z β b E F' N' J' V ∧
      (∀ i r, Rd_entry_d i r F' → M.mem r V) ∧
      ∀ p, Rd_entry_d i p E → ∀ v w : Fin 19 → M.Domain,
        Cl_limit_record_d ω z δ a p v → Cl_limit_record_d ω z β b p w →
        ∃ s H, M.SuccessorOf s δ ∧ M.mem s β ∧ Rd_entry_d s H (w 5) ∧ M.mem A H ∧
          It_map_d (w 4) z δ (v 14) ∧ Rd_entry_d (w 7) δ (v 14) := by
  obtain_dep ⟨_,U,_,aU,sub,u,norm,avoid⟩ := h.seed_l CM hw iy iL ay pos
  obtain_dep ⟨_,R,G,c,P,C,T,k,b,B,β,_,D,V,e,_,rel,pool,model,raw,_,ob,_,small,iso,be⟩ :=
    h.simultaneous_successor_l CM wf hw zero hΩ ef sub u norm avoid
  obtain_dep ⟨j,a',F',N',J',_,next,inj,read,_,_,_,aa,_,_,_,_,archives,_⟩ :=
    h.next_table_l CM wf hw zero ef u sub norm avoid rel pool model raw iso be small
  have iw := (h.models.2 i).mpr ⟨Y,iy⟩
  obtain_dep ⟨l,si,lw⟩ := hw.1.2 i iw
  obtain_dep ⟨W,lW⟩ := (h.models.2 l).mp lw
  obtain ⟨V₀,lV⟩ := (h.ideals.2 l).mp lw
  obtain_dep ⟨Y',iY⟩ := (raw.function.2 i).mp iw
  obtain_dep ⟨j₀,p,Q,v,w,_,_,s,H,ip,old,_,_,inj₀,read₀,img,wβ,rec,hist,keep,_,_,_,_,succ,sH,filter⟩ :=
    h.successor_first_filter_l CM wf hw zero ef u sub norm avoid rel pool model raw iso be
      si.predecessor_mem iy iL lW lV iY
  have ej := inj₀.1.1.1.eq_of_pairMember_iff Z.1 inj.1.1.1 (fun x y => (read₀ x y).trans (read x y).symm)
  have va : v 17 = a := old.2.2.2.1
  have wa := inj.1.1.2 a (w 17) a' (ej ▸ va ▸ img 17) aa
  have len : M.SuccessorOf (w 1) β := wβ ▸ rec.1.2.1
  have sb : M.mem s β := by
    obtain ⟨A₀,iA⟩ := (next.models.2 i).mp iw
    obtain ⟨J₀,iJ⟩ := (next.ideals.2 i).mp iw
    obtain_dep ⟨_,_,_,row,_⟩ := next.theory i A₀ J₀ iA iJ
    rcases (len s).mp (hist.filter_index s H sH).1 with sb | same
    · exact sb
    · have eq := Z.1.eq_of_same_members s β same
      subst s
      exact (it_successor_not_limit_l Z.1 (row.limit.1.mem succ.predecessor_mem) succ row.limit).elim
  have aH := (filter A).mpr ⟨ay,pos.1,aU⟩
  refine_pack ⟨β,a',F',N',J',V,(hΩ.2 β ob).mpr small,next,?_,?_⟩
  · intro t r tr
    obtain_dep ⟨u,ur,_⟩ := archives t r tr
    exact inj.1.output_mem_of_pairMember ur
  · intro q iq v' w' prior target
    have eq := ef.2 i q p iq ip
    subst q
    obtain_dep ⟨_,root⟩ := Q.row_l Z wf hw
    obtain_dep ⟨orig,_,_,_,_,zg,kg,_,_,_⟩ := cl_limit_record_read_l Z hw Q root old
    have zδ := orig.diagram.order.forward _ _ (orig.diagram.map_bound_l Z zg)
    have move := ((keep δ (.inl rfl)).arrows z zδ (v 14)).mp zg
    obtain_dep ⟨_,_,_,eg,hh,_⟩ := cl_limit_record_eq_l Z wf hw zero Q root (wa ▸ rec) target
    obtain_dep ⟨_,_,_,_,_,_,_,_,ej,_⟩ := cl_limit_record_eq_l Z wf hw zero Q root old prior
    exact_pack ⟨s,H,succ,sb,hh ▸ sH,aH,ej ▸ eg ▸ move,ej ▸ (cl_limit_record_root_height_l Z Q target).symm ▸ kg⟩

/-- 指定正集的共同后继行表可直接交给原实数编码，第一滤子的读数来自这张表。 -/
theorem Cl_limit_row_table_d.seeded_real_l {ω Ω z δ a E F N J X i Y L A : M.Domain}
    (h : Cl_limit_row_table_d CM ω Ω z δ a E F N J X)
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (hΩ : M.IsHartogsNumber I Ω ω) (ef : M.IsSetFunction I E) (ed : M.IsDomainOf I ω E)
    (iy : Rd_entry_d i Y N) (iL : Rd_entry_d i L J) (ay : M.mem A Y) (pos : Id_pos_d δ L A) :
    ∃ β b F' N' J' V g d f₀ f₁ r D T k, M.mem β Ω ∧ Cl_limit_row_table_d CM ω Ω z β b E F' N' J' V ∧
      M.IsSetInjectionFromTo I g V ω ∧ Rt_tuple_d (fun j : Fin 10 => [ω,z,β,b,E,F',N',J',V,g].get j) d ∧
      Kc_index_d I ω f₀ f₁ ∧ Bc_binary_d ω r ∧ Kc_iso_d ω z f₀ f₁ r D T k d ∧
      ∀ p, Rd_entry_d i p E → ∀ v w : Fin 19 → M.Domain,
        Cl_limit_record_d ω z δ a p v → Cl_limit_record_d ω z β b p w →
        ∃ s H, M.SuccessorOf s δ ∧ M.mem s β ∧ Rd_entry_d s H (w 5) ∧ M.mem A H ∧
          It_map_d (w 4) z δ (v 14) ∧ Rd_entry_d (w 7) δ (v 14) := by
  obtain_dep ⟨β,b,F',N',J',V,small,next,archives,seed⟩ := h.seeded_next_l CM wf hw zero hΩ ef iy iL ay pos
  obtain_dep ⟨g,d,f₀,f₁,r,D,T,k,inj,tag,index,bin,iso⟩ := next.real_code_l CM wf hw zero hΩ small ef ed archives
  exact_pack ⟨β,b,F',N',J',V,g,d,f₀,f₁,r,D,T,k,small,next,inj,tag,index,bin,iso,seed⟩

end YesMetaZFC.SetTheory.Pmax
