import YesMetaZFC.SetTheory.Pmax.Parameter.IterationTrace
import YesMetaZFC.SetTheory.Pmax.Parameter.HCSmallStage

/-! # 同一个实际小迭代行的参数迹与完整 HC 初等性 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Descriptive Relative LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "kp" => ZF.modelsKP Z
local notation "I" => kp_pair_l kp

/-- 沿同一实际良基提升坍塌大小模型。源和目标的 A 迹及全部带参数 HC 真值
    使用同一个小模型及同一对迭代箭头。 -/
theorem kc_prepared_iteration_stage_l
    {ω ν α T Q G Q' G' H F z κ J V c N R d D S i b Y E
      A B C L J₀ N₀ W Q₀ F₀ Q₁ F₁ H₁ g l J₁ Tpos Tneg : M.Domain}
    (hw : M.IsOmega ω) (well : WellFounded M.mem) (dc : Dc_d I ω)
    (hν : M.IsHartogsNumber I ν ω) (wν : M.mem ω ν) (ba : Baire_d I ω B)
    (small : It_diagram_d I ω α T Q G)
    (linear : ∀ k j, M.mem j α → M.mem k j → Rd_entry_d k j T) (hz : ∀ x, ¬ M.mem x z)
    (zd : Rd_entry_d z d Q) (srcD : Smem_d I d D S) (trD : M.TransitiveSet D)
    (srcN : Smem_d I c N R) (trN : M.TransitiveSet N) (dN : M.mem D N)
    (lift : Il_lifted_d Z ω z κ J V c D D (fun j : Fin 8 => [α,T,Q,G,Q',G',H,F].get j))
    (ib : Rd_entry_d i b Q') (row : Smdl_d I b Y E)
    (wf : WellFounded (smdl_structure_l I (R := E) row.2.1).mem)
    (theory : (smdl_structure_l I (R := R) srcN.1.2.1).Models Il_source_axiom_d)
    (rankSat : (smdl_structure_l I (R := R) srcN.1.2.1).SatisfiesSentence mh_branch_rank_s)
    (wN : M.mem ω N) (lN : M.mem L N) (jN : M.mem J₀ N) (cD : M.mem C D)
    (prod : M.IsCartesianProduct I L ω ω) (fn : M.IsSetFunctionFromTo I J₀ L ω)
    (table : ∀ a b t, Kq_pair_d L J₀ a b t ↔ M.mem a ω ∧ M.mem b ω ∧ Oc_pair_d I a b t)
    (reals : ∀ x, M.mem x C ↔ M.mem x N ∧ Fn0_d ω ω x)
    (closed : Kh_cover_closed_d N ω D) (shared : ∀ x, Fn0_d ω ω x → (M.mem x N ↔ M.mem x D))
    (projection : ∀ P T F, M.mem P N → M.mem T N → Fseq_space_d I ω P F → Tree_d F T →
      ∃ U, M.mem U D ∧ ∀ x, (M.mem x U ↔ M.mem x D ∧ Tp_projection_d I ω ω P F T x) ∧
        (M.mem x N → Tp_projection_d I ω ω P F T x → ∃ q, M.mem q N ∧ Mh_branch_d ω P T x q))
    (incl : M.MemberSubset N₀ N) (q₁ : M.mem Q₁ N₀) (qq : Rd_entry_d Q₀ Q₁ g)
    (h₁ : M.mem H₁ N₀) (pair : M.IsCartesianProduct I Q₁ ω H₁)
    (inverse : ∀ x y, Rd_entry_d y x l ↔ Rd_entry_d x y g)
    (f₀ : Fseq_space_d I ω Q₀ F₀) (f₁ : Fseq_space_d I ω Q₁ F₁)
    (cut : M.IsRestrictionOf I J₁ g W) (on : M.IsSetFunctionFromTo I J₁ W N₀)
    (posW : M.mem Tpos W) (negW : M.mem Tneg W)
    (base : ∀ x, M.mem x A ↔ Tp_projection_d I ω ω Q₀ F₀ Tpos x)
    (compl : ∀ x, Fn0_d ω ω x →
      (Tp_projection_d I ω ω Q₀ F₀ Tpos x ↔ ¬ Tp_projection_d I ω ω Q₀ F₀ Tneg x))
    (templates : ∀ n (φ : Rt_form_m n), ∃ T U, M.mem T W ∧ M.mem U W ∧
      (∀ x, Fn0_d ω ω x → (Tp_projection_d I ω ω Q₀ F₀ T x ↔ ¬ Tp_projection_d I ω ω Q₀ F₀ U x)) ∧
      Kq_template_d I ω A B Q₀ F₀ T φ)
    (collapse : ∀ T T₀, Rd_entry_d T T₀ J₁ →
      Tree_d F₁ T₀ ∧ ∀ x, Tp_projection_d I ω ω Q₁ F₁ T₀ x ↔ Tp_projection_d I ω ω Q₀ F₀ T x)
    (ranks : ∀ T U T₀ U₀, Rd_entry_d T T₀ J₁ → Rd_entry_d U U₀ J₁ →
      (∀ x, Tp_projection_d I ω ω Q₀ F₀ T x → ¬ Tp_projection_d I ω ω Q₀ F₀ U x) →
      ∃ D₀ β R₀, M.mem D₀ N₀ ∧ M.mem β N₀ ∧ M.mem R₀ N₀ ∧ Ka_rank_d ω Q₁ Q₁ T₀ U₀ D₀ β R₀) :
    ∃ B₀ B₁ N' D' c' R' d' S' j k,
      M.mem B₀ D ∧ M.mem B₁ D' ∧
      (∀ x, M.mem x B₀ ↔ M.mem x A ∧ M.mem x D) ∧ (∀ x, M.mem x B₁ ↔ M.mem x A ∧ M.mem x D') ∧
      M.TransitiveSet N' ∧ M.TransitiveSet D' ∧ M.mem D' N' ∧ Smem_d I c' N' R' ∧ Smem_d I d' D' S' ∧
      Smap_d I ω c c' N N' j ∧ Smap_d I ω d d' D D' k ∧ Rd_entry_d D D' j ∧
      Il_collapsed_leg_d I ω z i Q G d' D' k ∧
      Rd_entry_d B₀ B₁ k ∧ (∀ x, M.mem x D → ∀ y, Rd_entry_d x y k ↔ Rd_entry_d x y j) ∧
      ∀ n (φ : Kh_form_m n) (v : Fin n → M.Domain), (∀ i, Kh_counted_in_d D' ω (v i)) →
        (Kh_truth_d B₁ (Kh_counted_in_d D' ω) φ v ↔ Kh_truth_d A (Hmem_d I ν) φ v) := by
  obtain ⟨Tp,tp,rp⟩ := on.2.2 Tpos posW
  obtain ⟨Tm,tm,rm⟩ := on.2.2 Tneg negW
  obtain ⟨treep,readP⟩ := collapse Tpos Tp rp
  obtain ⟨treem,readN⟩ := collapse Tneg Tm rm
  have disjoint x (hx : Tp_projection_d I ω ω Q₀ F₀ Tpos x) : ¬ Tp_projection_d I ω ω Q₀ F₀ Tneg x :=
    (compl x (fn0_of_function_l kp (hx.elim fun _ p => p.2.2.1))).mp hx
  obtain ⟨D₀,β,R₀,d₀,b₀,r₀,rank⟩ := ranks Tpos Tneg Tp Tm rp rm disjoint
  have cover x (hx : M.IsSetFunctionFromTo I x ω ω) :
      Tp_projection_d I ω ω Q₁ F₁ Tp x ∨ Tp_projection_d I ω ω Q₁ F₁ Tm x := by
    by_cases hn : Tp_projection_d I ω ω Q₀ F₀ Tneg x
    · exact .inr ((readN x).mpr hn)
    · exact .inl ((readP x).mpr ((compl x (fn0_of_function_l kp hx)).mpr hn))
  have qN := incl _ q₁
  have pos := projection Q₁ Tp F₁ qN (incl _ tp) f₁ treep
  obtain ⟨_,_,neg⟩ := projection Q₁ Tm F₁ qN (incl _ tm) f₁ treem
  obtain ⟨B₀,N',D',c',R',d',S',j,k,_,_,_,_,_,_,B₁,bD,trace₀,trN',trD',dN',srcN',srcD',jm,km,dj,
    leg,compare,_,_,_,_,_,_,bk,_,_,read⟩ := ka_iteration_trace_l Z hw small linear hz zd srcD trD srcN trN lift ib row wf
      wN qN qN (incl _ tp) (incl _ tm) f₁ f₁ ⟨D₀,β,R₀,incl _ d₀,incl _ b₀,incl _ r₀,rank⟩ cover shared
      pos (fun x => (neg x).2) (fun x => (base x).trans (readP x).symm)
  have kpN : (smdl_structure_l I (R := R) srcN.1.2.1).Models KP :=
    ⟨theory.1,fun s hs => theory.2 _ (.kp_axiom _ hs)⟩
  have charts := kq_captured_charts_l Z hw trN trN' srcN srcN' jm kpN incl dN wN q₁ qq h₁ pair inverse f₀ f₁
    cut on templates collapse ranks shared projection
  obtain ⟨C',_,cc⟩ := jm.1.1.2.2 C (trN D dN C cD)
  have subA : M.MemberSubset A B := fun x h =>
    (ba.2 x).mpr (((base x).mp h).elim fun _ p => p.2.2.1)
  have trace₁ x := (read x).2.2
  exact ⟨B₀,B₁,N',D',c',R',d',S',j,k,bD,km.1.1.output_mem_of_pairMember bk,trace₀,trace₁,
    trN',trD',dN',srcN',srcD',jm,km,dj,leg,bk,compare,fun n φ v hv =>
      kc_hc_small_stage_l Z hw well dc hν wν ba subA trN trN' trD' srcN srcN' jm theory rankSat
        wN lN jN closed dj cc prod fn table (fun x hx => (reals x).trans (and_iff_right hx))
        (fun x hx => (trace₁ x).trans (and_iff_left hx)) charts φ v hv⟩

end YesMetaZFC.SetTheory.Pmax
