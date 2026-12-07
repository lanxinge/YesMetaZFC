import YesMetaZFC.SetTheory.Pmax.Closure.StageFrameStep
import YesMetaZFC.SetTheory.Pmax.Closure.StageRoot
import YesMetaZFC.SetTheory.Pmax.Closure.StageSuccessorAppend

/-! # 零阶段前段列及采用真实正集的后继追加 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 原下降链的行表实际产生零阶段前段列。 -/
theorem Cl_limit_row_table_d.root_frames_l {ω Ω z δ a E F N J X : M.Domain}
    (h : Cl_limit_row_table_d CM ω Ω z δ a E F N J X)
    (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z) (δΩ : M.mem δ Ω) :
    ∃ α T Q G H As L D r, M.SuccessorOf α z ∧ Cl_stage_frame_chain_d CM ω Ω z α E α D ∧
      Rt_tuple_d (fun i : Fin 7 => [α,T,Q,G,H,As,L].get i) r ∧ Rd_entry_d z r D ∧
      Rd_entry_d z δ H ∧ Rd_entry_d z a As ∧
      ∀ i q, Rd_entry_d i q Q → ∃ c Y R, Rd_entry_d i Y N ∧ Rd_entry_d z c q ∧ Smem_d I c Y R := by
  obtain_dep ⟨α,T,Q,G,H,As,L,_,hα,run,zδ,za,_,charts⟩ := h.root_run_l CM hw zero δΩ
  obtain_dep ⟨o,_,ow⟩ := hw.1.1
  obtain_dep ⟨q,oq⟩ := (run.models.2 o).mp ow
  obtain_dep ⟨g,og⟩ := (run.arrows.2 o).mp ow
  have ord := (run.diagram o q g oq og).order.ordinal
  let v : Fin 7 → M.Domain := fun k => [α,T,Q,G,H,As,L].get k
  obtain_dep ⟨r,tag⟩ := rt_tuple_exists_l K v
  obtain_dep ⟨R,hr⟩ := KP.exists_singleton K r
  obtain_dep ⟨D,fn,read⟩ := ZF.exists_constantFunction Z I (source := α) ((hr r).mpr rfl)
  have zr := (read z r).mpr ⟨hα.predecessor_mem,rfl⟩
  refine_pack ⟨α,T,Q,G,H,As,L,D,r,hα,⟨ord,⟨fn.1,fn.2.1⟩,?_,?_,?_⟩,tag,zr,zδ,za,charts⟩
  · intro i s is
    exact ⟨v,((read i s).mp is).2.symm ▸ tag,fun _ h => h,run⟩
  · intro i j p s ij ip js
    have hj : j = z := ((hα j).mp ((read j s).mp js).1).elim (fun h => (zero j h).elim) (Z.1.eq_of_same_members j z)
    exact (zero i (hj ▸ ij)).elim
  · intro t ht
    exact_pack ⟨z,r,v,zr,tag,ht⟩

/-- 从原严格下降链直接进入第一份实际前段列。 -/
theorem cl_descending_root_frames_l {ω Ω z E : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (hΩ : M.IsHartogsNumber I Ω ω) (ef : M.IsSetFunction I E) (ed : M.IsDomainOf I ω E)
    (step : ∀ {i j p q}, M.SuccessorOf j i → Rd_entry_d i p E → Rd_entry_d j q E →
      ∃ (P : Co_pmax_condition_d Z ω Ω z p) (Q : Co_pmax_condition_d Z ω Ω z q), Co_pmax_lt_d Z P Q) :
    ∃ δ a F N J X α T Q G H As L D r, Cl_limit_row_table_d CM ω Ω z δ a E F N J X ∧
      M.SuccessorOf α z ∧ Cl_stage_frame_chain_d CM ω Ω z α E α D ∧
      Rt_tuple_d (fun i : Fin 7 => [α,T,Q,G,H,As,L].get i) r ∧ Rd_entry_d z r D ∧
      Rd_entry_d z δ H ∧ Rd_entry_d z a As ∧
      ∀ i q, Rd_entry_d i q Q → ∃ c Y R, Rd_entry_d i Y N ∧ Rd_entry_d z c q ∧ Smem_d I c Y R := by
  obtain_dep ⟨δ,a,F,N,J,X,_,δΩ,h,_,_,_⟩ := cl_descending_limit_table_l CM wf hw zero hΩ ef ed step
  obtain_dep ⟨α,T,Q,G,H,As,L,D,r,hα,chain,tag,zr,zδ,za,charts⟩ := h.root_frames_l CM hw zero δΩ
  exact_pack ⟨δ,a,F,N,J,X,α,T,Q,G,H,As,L,D,r,h,hα,chain,tag,zr,zδ,za,charts⟩

/-- 使用前段列中实际存储的末码，把采用指定正集的后继步写回同一列。 -/
theorem Cl_stage_frame_chain_d.successor_step_l
    {ω Ω z α E D k r T Q G H As L δ a F N J X i Y U A : M.Domain}
    (h : Cl_stage_frame_chain_d CM ω Ω z α E α D) (hk : M.SuccessorOf α k)
    (kr : Rd_entry_d k r D) (tag : Rt_tuple_d (fun i : Fin 7 => [α,T,Q,G,H,As,L].get i) r)
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (hΩ : M.IsHartogsNumber I Ω ω) (ef : M.IsSetFunction I E)
    (old : Cl_limit_row_table_d CM ω Ω z δ a E F N J X) (kδ : Rd_entry_d k δ H) (ka : Rd_entry_d k a As)
    (atLast : ∀ i q, Rd_entry_d i q Q → ∃ c Y R, Rd_entry_d i Y N ∧ Rd_entry_d k c q ∧ Smem_d I c Y R)
    (iy : Rd_entry_d i Y N) (iu : Rd_entry_d i U J) (ay : M.mem A Y) (pos : Ideal.Id_pos_d δ U A) :
    ∃ η V Q' G' H' As' L' D' p β b F' N' J' X' j W,
      M.SuccessorOf η α ∧ Cl_stage_frame_chain_d CM ω Ω z η E η D' ∧
      Rt_tuple_d (fun i : Fin 7 => [η,V,Q',G',H',As',L'].get i) p ∧
      (∀ i s, Rd_entry_d i s D' ↔ Rd_entry_d i s D ∨ i = α ∧ s = p) ∧
      Cl_limit_row_table_d CM ω Ω z β b E F' N' J' X' ∧ Rd_entry_d α β H' ∧ Rd_entry_d α b As' ∧
      It_map_d L' k α j ∧ M.IsSetInjectionFromTo I j X X' ∧ M.mem δ β ∧ M.mem A W ∧
      (∀ l V B, Rd_entry_d l V J → M.mem B V → ¬ M.mem B W) ∧
      ∀ B y, M.MemberSubset B δ → Rd_entry_d B y j → (M.mem δ y ↔ M.mem B W) := by
  let v : Fin 7 → M.Domain := fun i => [α,T,Q,G,H,As,L].get i
  obtain_dep ⟨w,hw₀,_,run⟩ := h.rows k r kr
  have e : w = v := rt_tuple_inj_l hw₀ tag
  subst w
  have base : Cl_stage_run_d CM ω Ω z α T Q G H As L E := run
  obtain_dep ⟨η,V,Q',G',H',As',L',β,b,F',N',J',X',j,W,hη,next,pre,row,aβ,ab,kj,inj,dβ,aW,avoid,seed⟩ :=
    base.successor_append_l CM wf hw zero hΩ ef hk old kδ ka atLast iy iu ay pos
  obtain_dep ⟨ζ,D',p,hζ,chain,code,read⟩ := h.append_frame_l CM (fun t ht => (hη t).mpr (.inl ht)) next (by
    intro l s ls u us
    obtain_dep ⟨a,ta,bound,history⟩ := h.rows l s ls
    have eq := rt_tuple_inj_l us ta
    subst a
    rcases (hk l).mp ((h.frames.2 l).mpr ⟨s,ls⟩) with lk | lk
    · obtain_dep ⟨_,pfx⟩ := h.grows l k s r lk ls kr u v us tag
      exact pfx.trans_l CM pre bound history.models.2 base.toCl_stage_columns_d
    · have same := Z.1.eq_of_same_members l k lk
      have rs := h.frames.1.2 l s r ls (same.symm ▸ kr)
      have eq := rt_tuple_inj_l (rs ▸ us) tag
      exact eq.symm ▸ pre)
  have eq := Z.1.eq_of_same_members ζ η (fun t => (hζ t).trans (hη t).symm)
  exact_pack ⟨η,V,Q',G',H',As',L',D',p,β,b,F',N',J',X',j,W,hη,eq ▸ chain,code,read,row,aβ,ab,kj,inj,dβ,aW,avoid,seed⟩

end YesMetaZFC.SetTheory.Pmax
