import YesMetaZFC.SetTheory.Pmax.Closure.StageFrameUnion

/-! # 把新的同时阶段写入同一张实际前段列 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 两次逐项保留合为一次前段保留，逐列读取同一个实际中间码。 -/
theorem Cl_stage_prefix_d.trans_l
    {ω Ω z α T Q G H A L β U P R K₀ B J V W S K₁ C F E : M.Domain}
    (f : Cl_stage_prefix_d α T Q G H A L U P R K₀ B J)
    (g : Cl_stage_prefix_d β U P R K₀ B J V W S K₁ C F)
    (into : M.MemberSubset α β) (qd : M.IsDomainOf I ω Q)
    (mid : Cl_stage_columns_d CM ω Ω z β U P R K₀ B J E) :
    Cl_stage_prefix_d α T Q G H A L V W S K₁ C F :=
  f.trans_kp_l K g into qd mid.models.2 mid.arrows.2

/-- 将真实新阶段码追加为前段列的末项，保留全部旧码。 -/
theorem Cl_stage_frame_chain_d.append_frame_l
    {ω Ω z α E ξ D β T Q G H As L : M.Domain}
    (h : Cl_stage_frame_chain_d CM ω Ω z α E ξ D) (into : M.MemberSubset α β)
    (new : Cl_stage_run_d CM ω Ω z β T Q G H As L E)
    (extends_old : ∀ i r, Rd_entry_d i r D → ∀ v : Fin 7 → M.Domain, Rt_tuple_d v r →
      Cl_stage_prefix_d (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) T Q G H As L) :
    ∃ ζ D' r, M.SuccessorOf ζ ξ ∧ Cl_stage_frame_chain_d CM ω Ω z β E ζ D' ∧
      Rt_tuple_d (fun i : Fin 7 => [β,T,Q,G,H,As,L].get i) r ∧
      ∀ i s, Rd_entry_d i s D' ↔ Rd_entry_d i s D ∨ i = ξ ∧ s = r := by
  let v : Fin 7 → M.Domain := fun i => [β,T,Q,G,H,As,L].get i
  obtain_dep ⟨r,tag⟩ := rt_tuple_exists_l K v
  obtain ⟨ζ,hζ⟩ := KP.exists_successor K ξ
  have ord := KP.successor_isOrdinal K h.index hζ
  obtain_dep ⟨D',fn,read⟩ := Structure.IsSequenceOfLength.exists_append (value := r) K I
    ⟨h.index,h.frames.1,h.frames.2⟩ ord hζ
  refine_pack ⟨ζ,D',r,hζ,⟨ord,⟨fn.2.1,fn.2.2⟩,?_,?_,?_⟩,tag,read⟩
  · intro i s is
    rcases (read i s).mp is with is | ⟨_,eq⟩
    · obtain_dep ⟨w,tag',bw,run⟩ := h.rows i s is
      exact ⟨w,tag',fun t ht => into t (bw t ht),run⟩
    · exact ⟨v,eq.symm ▸ tag,fun _ ht => ht,new⟩
  · intro i j p q ij ip jq a b pa qb
    rcases (read j q).mp jq with jq | ⟨hj,hq⟩
    · have hi := h.index.transitive j ((h.frames.2 j).mpr ⟨q,jq⟩) i ij
      have ip := ((read i p).mp ip).elim id (fun e => (KP.mem_irrefl_d K ξ (e.1 ▸ hi)).elim)
      exact h.grows i j p q ij ip jq a b pa qb
    · subst j q
      have ip := ((read i p).mp ip).elim id (fun e => (KP.mem_irrefl_d K ξ (e.1 ▸ ij)).elim)
      obtain_dep ⟨w,hw,sub,_⟩ := h.rows i p ip
      have ea := rt_tuple_inj_l pa hw
      have eb := rt_tuple_inj_l qb tag
      exact ⟨fun t ht => eb.symm ▸ into t (sub t (ea ▸ ht)),eb.symm ▸ extends_old i p ip a pa⟩
  · intro t ht
    exact_pack ⟨ξ,r,v,(read ξ r).mpr (.inr ⟨rfl,rfl⟩),tag,ht⟩

/-- 在可数极限先并起所有旧前段，再把传递极限和新入腿追加为同一前段列的末项。 -/
theorem Cl_stage_frame_chain_d.limit_step_l {ω Ω z α E D : M.Domain}
    (h : Cl_stage_frame_chain_d CM ω Ω z α E α D)
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (hΩ : M.IsHartogsNumber I Ω ω) (lim : M.IsLimitOrdinal α) (αΩ : M.mem α Ω)
    (ef : M.IsSetFunction I E) :
    ∃ η U Q G H As L D' r β b F N J X, M.SuccessorOf η α ∧
      Cl_stage_frame_chain_d CM ω Ω z η E η D' ∧ Cl_stage_run_d CM ω Ω z η U Q G H As L E ∧
      Cl_limit_row_table_d CM ω Ω z β b E F N J X ∧ Rd_entry_d α β H ∧ Rd_entry_d α b As ∧
      Rt_tuple_d (fun i : Fin 7 => [η,U,Q,G,H,As,L].get i) r ∧
      ∀ i s, Rd_entry_d i s D' ↔ Rd_entry_d i s D ∨ i = α ∧ s = r := by
  obtain_dep ⟨T,Qs,Gs,H,As,L,base,pre⟩ := h.union_l CM hw lim.1
  obtain_dep ⟨η,U,Q,G,H',As',L',β,b,F,N,J,X,_,hη,next,tail,new,κ,a,_,_,_,_⟩ :=
    base.limit_append_l CM wf hw zero hΩ lim αΩ ef
  obtain_dep ⟨ζ,D',r,hζ,chain,tag,read⟩ := h.append_frame_l CM (fun t ht => (hη t).mpr (.inl ht)) next (by
    intro i p ip v tag
    obtain_dep ⟨w,tw,into,run⟩ := h.rows i p ip
    have eq := rt_tuple_inj_l tag tw
    subst w
    exact (pre i p ip v tag).trans_l CM tail into run.models.2 base.toCl_stage_columns_d)
  have eq := Z.1.eq_of_same_members ζ η (fun t => (hζ t).trans (hη t).symm)
  exact_pack ⟨η,U,Q,G,H',As',L',D',r,β,b,F,N,J,X,hη,eq ▸ chain,next,new,κ,a,tag,read⟩

end YesMetaZFC.SetTheory.Pmax
