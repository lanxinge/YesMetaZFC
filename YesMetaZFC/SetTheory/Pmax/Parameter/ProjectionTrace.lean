import YesMetaZFC.SetTheory.Pmax.Parameter.PairedTreeTransport
import YesMetaZFC.SetTheory.Pmax.Hull.InternalProjection

section _merged_0_PairedProjection
/-! # 迭代后两侧投影的精确外部识别 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project Internal InnerModel Descriptive LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

/-- 原枝向上运输；同步排斥秩禁止两份像在目标中争夺同一实数。
    地面的互补覆盖使两个方向都成为精确等式。 -/
theorem ka_paired_projection_move_l {ω X c R Y d S j P Q F G T U D α H P' Q' F' G' T' U' : M.Domain}
    (hw : M.IsOmega ω) (trX : M.TransitiveSet X) (trY : M.TransitiveSet Y)
    (src : Smem_d I c X R) (dst : Smem_d I d Y S) (map : Smap_d I ω c d X Y j)
    (ww : Rd_entry_d ω ω j) (pp : Rd_entry_d P P' j) (qq : Rd_entry_d Q Q' j)
    (tt : Rd_entry_d T T' j) (uu : Rd_entry_d U U' j)
    (fp : Fseq_space_d I ω P F) (fq : Fseq_space_d I ω Q G)
    (fp' : Fseq_space_d I ω P' F') (fq' : Fseq_space_d I ω Q' G')
    (dX : M.mem D X) (aX : M.mem α X) (hX : M.mem H X) (rank : Ka_rank_d ω P Q T U D α H)
    (cover : ∀ x, M.IsSetFunctionFromTo I x ω ω → Tp_projection_d I ω ω P F T x ∨ Tp_projection_d I ω ω Q G U x) :
    ∀ x, (Tp_projection_d I ω ω P' F' T' x ↔ Tp_projection_d I ω ω P F T x) ∧
      (Tp_projection_d I ω ω Q' G' U' x ↔ Tp_projection_d I ω ω Q G U x) := by
  obtain_dep ⟨D',_,dd⟩ := map.1.1.2.2 D dX
  obtain_dep ⟨α',_,aa⟩ := map.1.1.2.2 α aX
  obtain_dep ⟨H',_,hh⟩ := map.1.1.2.2 H hX
  have rank' := (ka_rank_move_l Z hw trX trY src dst map ww pp qq tt uu dd aa hh).mp rank
  have wX := map.1.1.input_mem_of_pairMember ww
  intro x
  have pos := Tp_projection_d.smap_l Z hw trX trY src dst map wX pp tt fp fp' (x := x)
  have neg := Tp_projection_d.smap_l Z hw trX trY src dst map wX qq uu fq fq' (x := x)
  have separate := Ka_rank_d.no_overlap_l Z rank' hw fp' fq' (x := x)
  refine ⟨⟨fun h => ?_,pos⟩,⟨fun h => ?_,neg⟩⟩
  · have real := h.elim fun _ h => h.2.2.1
    exact (cover x real).elim id (fun n => (separate h (neg n)).elim)
  · have real := h.elim fun _ h => h.2.2.1
    exact (cover x real).elim (fun p => (separate (pos p) h).elim) id

end YesMetaZFC.SetTheory.Pmax
end _merged_0_PairedProjection

section _merged_1_ProjectionTrace
/-! # 同一固定背景中迭代模型的精确实数迹 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project Internal InnerModel Descriptive LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

private noncomputable def ka_trace_m {n} (ω P Q T U B : Term n) : Formula 1 n :=
  let pos := mh_projection_m ω.weaken P.weaken T.weaken .newest
  let neg := mh_projection_m ω.weaken Q.weaken U.weaken .newest
  .forallE (.conj (.imp (fn0_m ω.weaken ω.weaken .newest) (.disj pos neg))
    (.iff (.mem .newest B.weaken) pos))

private theorem ka_trace_closed_l {n} (ω P Q T U B : Term n)
    (w : ω.freeSupport = []) (p : P.freeSupport = []) (q : Q.freeSupport = [])
    (t : T.freeSupport = []) (u : U.freeSupport = []) (b : B.freeSupport = []) :
    (ka_trace_m ω P Q T U B).FreeClosed := by
  simp -implicitDefEqProofs [ka_trace_m,mh_projection_m,Definitional.Formula.FreeClosed,w,p,q,t,u,b]

private theorem ka_trace_model_l {c X R : M.Domain} (src : Smem_d I c X R) (tr : M.TransitiveSet X)
    {n} (ρ : Env (smdl_structure_l I (R := R) src.1.2.1) n) (ω P Q T U B : Term n) :
    Formula.satisfies ρ (ka_trace_m ω P Q T U B) ↔
    let w := (ω.eval ρ).val
    let pos x := ∃ f, M.mem f X ∧ Mh_branch_d w (P.eval ρ).val (T.eval ρ).val x f
    let neg x := ∃ f, M.mem f X ∧ Mh_branch_d w (Q.eval ρ).val (U.eval ρ).val x f
    ∀ x, M.mem x X → (Fn0_d w w x → pos x ∨ neg x) ∧ (M.mem x (B.eval ρ).val ↔ pos x) := by
  let L := smdl_structure_l I (R := R) src.1.2.1
  let w := (ω.eval ρ).val
  let pos x := ∃ f, M.mem f X ∧ Mh_branch_d w (P.eval ρ).val (T.eval ρ).val x f
  let neg x := ∃ f, M.mem f X ∧ Mh_branch_d w (Q.eval ρ).val (U.eval ρ).val x f
  have real (x : L.Domain) : Formula.satisfies (ρ.push x) (fn0_m ω.weaken ω.weaken .newest) ↔ Fn0_d w w x.val :=
    (smem_delta_image_l I src tr (fn0_delta_l ..) (ρ.push x)).trans (by
      simp only [fn0_sat_l Z.1,@eval_image_env_l L M Subtype.val,Definitional.Term.eval_weaken,Definitional.Term.eval_newest]
      rfl)
  have spec (x : L.Domain) : Formula.satisfies (ρ.push x)
      (.conj (.imp (fn0_m ω.weaken ω.weaken .newest)
        (.disj (mh_projection_m ω.weaken P.weaken T.weaken .newest)
          (mh_projection_m ω.weaken Q.weaken U.weaken .newest)))
        (.iff (.mem .newest B.weaken) (mh_projection_m ω.weaken P.weaken T.weaken .newest))) ↔
      (Fn0_d w w x.val → pos x.val ∨ neg x.val) ∧ (M.mem x.val (B.eval ρ).val ↔ pos x.val) := by
    simp only [Formula.satisfies_conj_iff,Formula.satisfies_imp_iff,Formula.satisfies_disj_iff,
      Formula.satisfies_iff_iff,Formula.satisfies_mem_iff,smem_member_l I src.1 src.2,
      real, mh_projection_model_l Z src tr,Definitional.Term.eval_weaken,Definitional.Term.eval_newest,pos,neg,w]
  rw [ka_trace_m,Formula.satisfies_forall_iff]
  exact ⟨fun h x hx => (spec ⟨x,hx⟩).mp (h ⟨x,hx⟩),fun h x => (spec x).mpr (h x.val x.property)⟩

/-- 从原工作模型的两棵树读出局部覆盖，沿同一实际初等图运输覆盖和原迹的定义。
    目标模型的实数已有一侧内部枝，外部互补等式因而给出精确的原迹像。 -/
private theorem ka_projection_trace_move_l {ω X c R Y d S j P Q F T U B P' Q' F' G' T' U' B' : M.Domain}
    (hw : M.IsOmega ω) (trX : M.TransitiveSet X) (trY : M.TransitiveSet Y)
    (src : Smem_d I c X R) (dst : Smem_d I d Y S) (map : Smap_d I ω c d X Y j)
    (ww : Rd_entry_d ω ω j) (pp : Rd_entry_d P P' j) (qq : Rd_entry_d Q Q' j)
    (tt : Rd_entry_d T T' j) (uu : Rd_entry_d U U' j) (bb : Rd_entry_d B B' j)
    (fp' : Fseq_space_d I ω P' F') (fq' : Fseq_space_d I ω Q' G')
    (sourceCover : ∀ x, M.mem x X → Fn0_d ω ω x →
      (∃ f, M.mem f X ∧ Mh_branch_d ω P T x f) ∨ (∃ f, M.mem f X ∧ Mh_branch_d ω Q U x f))
    (sourceTrace : ∀ x, M.mem x X → (M.mem x B ↔ ∃ f, M.mem f X ∧ Mh_branch_d ω P T x f))
    (same : ∀ x, Tp_projection_d I ω ω P' F' T' x ↔ Tp_projection_d I ω ω P F T x)
    (disjoint : ∀ x, Tp_projection_d I ω ω P' F' T' x → ¬ Tp_projection_d I ω ω Q' G' U' x) :
    ∀ x, (M.mem x B' ↔ M.mem x Y ∧ Tp_projection_d I ω ω P F T x) ∧
      (M.mem x Y → Tp_projection_d I ω ω P' F' T' x → ∃ q, M.mem q Y ∧ Mh_branch_d ω P' T' x q) := by
  let L := smdl_structure_l I (R := R) src.1.2.1
  let N := smdl_structure_l I (R := S) dst.1.2.1
  let f := map.1.1
  let ρ : Env L 6 := ⟨fun i => [⟨ω,f.input_mem_of_pairMember ww⟩,⟨P,f.input_mem_of_pairMember pp⟩,
    ⟨Q,f.input_mem_of_pairMember qq⟩,⟨T,f.input_mem_of_pairMember tt⟩,⟨U,f.input_mem_of_pairMember uu⟩,
    ⟨B,f.input_mem_of_pairMember bb⟩].get i,fun _ => ⟨ω,f.input_mem_of_pairMember ww⟩⟩
  let σ : Env N 6 := ⟨fun i => [⟨ω,f.output_mem_of_pairMember ww⟩,⟨P',f.output_mem_of_pairMember pp⟩,
    ⟨Q',f.output_mem_of_pairMember qq⟩,⟨T',f.output_mem_of_pairMember tt⟩,⟨U',f.output_mem_of_pairMember uu⟩,
    ⟨B',f.output_mem_of_pairMember bb⟩].get i,fun _ => ⟨ω,f.output_mem_of_pairMember ww⟩⟩
  let φ := ka_trace_m (.bound (0 : Fin 6)) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
  have move := smap_source_l I Z hw src.1 dst.1 map φ (ka_trace_closed_l _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl) ρ σ
    (Fin.cases ww (Fin.cases pp (Fin.cases qq (Fin.cases tt (Fin.cases uu (Fin.cases bb (fun i => Fin.elim0 i)))))))
  have sat := (ka_trace_model_l Z dst trY σ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)).mp
    (move.mp ((ka_trace_model_l Z src trX ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)).mpr
      (fun x hx => ⟨sourceCover x hx,sourceTrace x hx⟩)))
  intro x
  have branch (xy : M.mem x Y) (p : Tp_projection_d I ω ω P' F' T' x) : ∃ q, M.mem q Y ∧ Mh_branch_d ω P' T' x q := by
    have real : Fn0_d ω ω x := p.elim fun _ h => fn0_of_function_l kp h.2.2.1
    rcases (sat x xy).1 real with yes | ⟨q,_,no⟩
    · exact yes
    · exact (disjoint x p ⟨q,(mh_branch_iff_l Z hw fq').mp no⟩).elim
  refine ⟨⟨?_,?_⟩,branch⟩
  · intro xb
    have xy := trY B' (f.output_mem_of_pairMember bb) x xb
    obtain_dep ⟨q,_,p⟩ := (sat x xy).2.mp xb
    exact ⟨xy,(same x).mp ⟨q,(mh_branch_iff_l Z hw fp').mp p⟩⟩
  · rintro ⟨xy,p⟩
    exact (sat x xy).2.mpr (branch xy ((same x).mpr p))

/-- 每对正负模板及其源迹沿同一个工作模型初等图运输。先证明全实数投影等式，
    再从源的内部覆盖得到目标的实际迹和每个目标实数的内部分支见证。 -/
theorem ka_parameter_move_l {ω X c R Y d S j P Q F G T U B P' Q' F' G' T' U' B' : M.Domain}
    (hw : M.IsOmega ω) (trX : M.TransitiveSet X) (trY : M.TransitiveSet Y)
    (src : Smem_d I c X R) (dst : Smem_d I d Y S) (map : Smap_d I ω c d X Y j)
    (ww : Rd_entry_d ω ω j) (pp : Rd_entry_d P P' j) (qq : Rd_entry_d Q Q' j)
    (tt : Rd_entry_d T T' j) (uu : Rd_entry_d U U' j) (bb : Rd_entry_d B B' j)
    (fp : Fseq_space_d I ω P F) (fq : Fseq_space_d I ω Q G)
    (fp' : Fseq_space_d I ω P' F') (fq' : Fseq_space_d I ω Q' G')
    (rank : ∃ D α H, M.mem D X ∧ M.mem α X ∧ M.mem H X ∧ Ka_rank_d ω P Q T U D α H)
    (cover : ∀ x, M.IsSetFunctionFromTo I x ω ω → Tp_projection_d I ω ω P F T x ∨ Tp_projection_d I ω ω Q G U x)
    (capturePos : ∀ x, M.mem x X → Tp_projection_d I ω ω P F T x → ∃ f, M.mem f X ∧ Mh_branch_d ω P T x f)
    (captureNeg : ∀ x, M.mem x X → Tp_projection_d I ω ω Q G U x → ∃ f, M.mem f X ∧ Mh_branch_d ω Q U x f)
    (trace : ∀ x, M.mem x X → (M.mem x B ↔ Tp_projection_d I ω ω P F T x)) :
    ∀ x, (Tp_projection_d I ω ω P' F' T' x ↔ Tp_projection_d I ω ω P F T x) ∧
      (Tp_projection_d I ω ω Q' G' U' x ↔ Tp_projection_d I ω ω Q G U x) ∧
      (M.mem x B' ↔ M.mem x Y ∧ Tp_projection_d I ω ω P F T x) ∧
      (M.mem x Y → Tp_projection_d I ω ω P' F' T' x → ∃ q, M.mem q Y ∧ Mh_branch_d ω P' T' x q) := by
  obtain_dep ⟨D,α,H,dX,aX,hX,rank⟩ := rank
  have same := ka_paired_projection_move_l Z hw trX trY src dst map ww pp qq tt uu fp fq fp' fq' dX aX hX rank cover
  have exactTrace := ka_projection_trace_move_l Z hw trX trY src dst map ww pp qq tt uu bb fp' fq'
    (fun x hx real => (cover x (fn0_function_l kp real)).elim (fun p => .inl (capturePos x hx p)) (fun n => .inr (captureNeg x hx n)))
    (fun x hx => (trace x hx).trans ⟨capturePos x hx,fun ⟨f,_,p⟩ => ⟨f,(mh_branch_iff_l Z hw fp).mp p⟩⟩)
    (fun x => (same x).1) (fun x p n => rank.no_overlap_l Z hw fp fq ((same x).1.mp p) ((same x).2.mp n))
  exact fun x => ⟨(same x).1,(same x).2,exactTrace x⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_1_ProjectionTrace
