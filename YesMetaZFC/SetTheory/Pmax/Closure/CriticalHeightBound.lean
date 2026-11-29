import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryHeightStage
import YesMetaZFC.SetTheory.Pmax.Closure.CriticalAlignment

/-! # 早期行的实际高度界与临界点固定 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

section Prefix
variable (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- 同时切下原行表、原箭头表和真实滤子表。所有保留后继及极限的检验仍由原见证给出。 -/
theorem co_history_height_prefix_l {ω z c κ J α T Q G H β : M.Domain}
    (h : Co_trans_history_d Z ω z c κ J α T Q G H)
    (oβ : M.IsOrdinal β) (sub : M.MemberSubset β α) (zβ : M.mem z β) :
    ∃ T' Q' G' H', Co_trans_history_d Z ω z c κ J β T' Q' G' H' ∧
      ∀ i a, Rd_entry_d i a Q' ↔ M.mem i β ∧ Rd_entry_d i a Q := by
  obtain ⟨T',ord,inc,read⟩ := il_order_prefix_l Z h.diagram.order oβ sub
  obtain ⟨Q',G',diag,_,_,rows,arrows⟩ := il_diagram_prefix_l Z h.diagram sub ord inc read
  obtain ⟨H',hf,hread⟩ := ZF.exists_restriction Z I H β
  have step : Il_input_successors_d Z ω β Q' G' z κ J H' := by
    refine ⟨⟨hf,fun i u v iu iv => h.steps.1.2 i u v ((hread i u).mp iu).2 ((hread i v).mp iv).2⟩,?_⟩
    intro i k iβ s
    obtain ⟨u,iu,check⟩ := h.steps.2 i k (sub i iβ) s
    refine ⟨u,(hread i u).mpr ⟨iβ,iu⟩,?_⟩
    intro p a b d X R e Y S j zp ka jb kd src ie dst kj
    exact check p a b d X R e Y S j ((arrows z k p).mp zp).2 ka jb ((rows k d).mp kd).2 src
      ((rows i e).mp ie).2 dst ((arrows k i j).mp kj).2
  have limits : Il_input_limits_d Z β Q' G' := by
    intro i a X R iβ lim ia dst y yX
    obtain ⟨k,ki,f,x,kf,xy⟩ := h.limits i a X R (sub i iβ) lim ((rows i a).mp ia).2 dst y yX
    exact ⟨k,ki,f,x,(arrows k i f).mpr ⟨iβ,kf⟩,xy⟩
  refine ⟨T',Q',G',H',⟨diag,fun i j jβ ij => (read i j).mpr ⟨h.linear i j (sub j jβ) ij,jβ⟩,
    (rows z c).mpr ⟨zβ,h.first⟩,?_,step,limits,?_⟩,rows⟩
  · intro i iβ
    obtain ⟨a,X,R,ia,tr,src⟩ := h.rows i (sub i iβ)
    exact ⟨a,X,R,(rows i a).mpr ⟨iβ,ia⟩,tr,src⟩
  · intro i u iu
    exact ⟨((hread i u).mp iu).1,(h.filter_index i u ((hread i u).mp iu).2).2⟩

end Prefix

variable (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "K" => ZF.modelsKP (ZFC.models_zf_l CM)
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))

/-- 对全长原史任一指定行，先使用同一条真实初段，再应用固定长度的共同解析秩。 -/
theorem cl_history_small_height_l {ω Ω z c X R κ J P α T Q G H i β D c₀ R₀ : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (root : Co_row_d Z ω c X R κ J P) (iter : Co_iterable_d Z ω Ω z c κ J)
    (tr : M.TransitiveSet D) (src : Smem_d I c₀ D R₀)
    (native : (smdl_structure_l I (R := R₀) src.1.2.1).Models ZFC) (small : M.CardinalLessOrEqual I D ω)
    (cD : M.mem c D) (βD : M.mem β D)
    (hist : Co_trans_history_d Z ω z c κ J α T Q G H)
    (iα : M.mem i α) (end' : M.SuccessorOf β i)
    (bound : ∀ j, M.mem j β → j = Ω ∨ M.mem j Ω) :
    ∃ δ, M.IsOrdinal δ ∧ M.mem δ D ∧
      ∀ a Y S, Rd_entry_d i a Q → Smem_d I a Y S → M.TransitiveSet Y →
        ∀ θ, M.IsOrdinal θ → M.MemberSubset θ Y → M.mem θ δ := by
  have oi := hist.diagram.order.ordinal.mem iα
  have oβ := KP.successor_isOrdinal K oi end'
  have sub : M.MemberSubset β α := fun j hj => ((end' j).mp hj).elim
    (hist.diagram.order.ordinal.transitive i iα j) (fun eq => (Z.1.eq_of_same_members j i eq).symm ▸ iα)
  have zβ := oβ.empty_mem_of_nonempty K ⟨i,end'.predecessor_mem⟩ zero
  obtain ⟨T',Q',G',H',pre,read⟩ := co_history_height_prefix_l Z hist oβ sub zβ
  obtain ⟨δ,oδ,δD,limit⟩ := il_height_stage_l CM wf hw zero root iter tr src native small cD βD end' bound
  exact ⟨δ,oδ,δD,fun a Y S ia model trY =>
    limit T' Q' G' H' a Y S pre ((read i a).mpr ⟨end'.predecessor_mem,ia⟩) model trY⟩

/-- 指定较高地模型同时界定早期行的全部序数初段。 -/
theorem cl_history_height_model_below_l {ω Ω z c X R κ J P α T Q G H γ i D c₀ R₀ : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (root : Co_row_d Z ω c X R κ J P) (iter : Co_iterable_d Z ω Ω z c κ J)
    (tr : M.TransitiveSet D) (src : Smem_d I c₀ D R₀)
    (native : (smdl_structure_l I (R := R₀) src.1.2.1).Models ZFC) (small : M.CardinalLessOrEqual I D ω)
    (cD : M.mem c D) (height : ∀ δ, M.IsOrdinal δ → (M.mem δ D ↔ M.mem δ γ))
    (hist : Co_trans_history_d Z ω z c κ J α T Q G H)
    (iα : M.mem i α) (lim : M.IsLimitOrdinal γ) (iγ : M.mem i γ)
    (γΩ : ∀ j, M.mem j γ → j = Ω ∨ M.mem j Ω) :
    ∃ δ, M.IsOrdinal δ ∧ M.mem δ γ ∧
      ∀ a Y S, Rd_entry_d i a Q → Smem_d I a Y S → M.TransitiveSet Y →
        ∀ β, M.IsOrdinal β → M.MemberSubset β Y → M.mem β δ := by
  have oi := lim.1.mem iγ
  obtain ⟨β,oβ,s⟩ := KP.ordinal_successor_l K oi
  obtain ⟨j,jγ,ij⟩ := lim.2.2 i iγ
  have bj : M.MemberSubset β j := fun x hx => ((s x).mp hx).elim
    ((lim.1.mem jγ).transitive i ij x) (fun e => (Z.1.eq_of_same_members x i e).symm ▸ ij)
  have bγ : M.mem β γ := (ordinal_subset_cases_l K oβ (lim.1.mem jγ) bj).elim
    (fun eq => eq.symm ▸ jγ) (lim.1.transitive j jγ β)
  obtain ⟨δ,oδ,δD,lt⟩ := cl_history_small_height_l CM wf hw zero root iter tr src native small cD
    ((height β oβ).mpr bγ) hist iα s (fun j jb => γΩ j (lim.1.transitive β bγ j jb))
  exact ⟨δ,oδ,(height δ oδ).mp δD,lt⟩

/-- 可数传递 ZFC 地模型的序数高度为 γ 时，同一原史直到 γ 行的临界像恰为 γ。 -/
theorem cl_history_height_model_fixed_l {ω Ω z c X R κ J P α T Q G H γ D c₀ R₀ : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (root : Co_row_d Z ω c X R κ J P) (iter : Co_iterable_d Z ω Ω z c κ J)
    (tr : M.TransitiveSet D) (src : Smem_d I c₀ D R₀)
    (native : (smdl_structure_l I (R := R₀) src.1.2.1).Models ZFC) (small : M.CardinalLessOrEqual I D ω)
    (cD : M.mem c D) (height : ∀ δ, M.IsOrdinal δ → (M.mem δ D ↔ M.mem δ γ))
    (hist : Co_trans_history_d Z ω z c κ J α T Q G H)
    (γα : M.mem γ α) (lim : M.IsLimitOrdinal γ) (γΩ : M.MemberSubset γ Ω) :
    ∃ f, It_map_d G z γ f ∧ Rd_entry_d κ γ f := by
  apply cl_history_height_fixed_l Z hw zero root hist γα lim
  intro i a Y S iγ ia dst b bY ob
  obtain ⟨δ,_,δγ,lt⟩ := cl_history_height_model_below_l CM wf hw zero root iter tr src native small cD height hist
    (hist.diagram.order.ordinal.transitive γ γα i iγ) lim iγ (fun j hj => .inr (γΩ j hj))
  obtain ⟨Y',S',trY,model⟩ := hist.model_l Z ia
  have yy := (smdl_unique_l I model.1 dst.1).1
  exact lim.1.transitive δ δγ b (lt a Y S ia dst (yy ▸ trY) b ob ((yy ▸ trY).memberSubset bY))

end YesMetaZFC.SetTheory.Pmax
