import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryHeightProgram

/-! # 由普通可迭代性得到实际解析秩 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Descriptive LargeCardinal
universe u
variable {M : Structure.{u}}

variable (Z : M.Models ZF)
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 通过检查的实际档案排除下降后，由同一禁止词空间取得共同秩。 -/
theorem il_height_rank_of_checked_l {ω z one A E S k I₀ J₀ θ h L P B t : M.Domain}
    {X Y : Nat → M.Domain}
    (hw : M.IsOmega ω) (zw : M.mem z ω) (ow : M.mem one ω) (ne : z ≠ one) (dc : Dc_d I ω)
    (words : Fseq_space_d I ω ω L)
    (ew : M.MemberSubset E ω) (ref : Wc_iso_d E S A k) (ωA : M.MemberSubset ω A)
    (iw : M.MemberSubset I₀ ω) (rank : Wc_iso_d I₀ J₀ θ h)
    (prodA : M.IsCartesianProduct I P A ω)
    (grid : Nr_grid_d ω X Y) {d : Nat} (depth : 23 + il_height_query_m.height_l ≤ d)
    (rows : ∀ n, n ≤ d → M.MemberSubset (X n) A)
    (keys : ∀ n, n ≤ d → ∀ t p r, M.mem t ω → M.mem p (X n) → KPair_d M r t p → M.mem r A)
    (fixed : List (Fin 22 × {j : M.Domain // M.mem j E}))
    (b : Il_archive_layout M il_height_query_m) (distinct : (b.tags_m ++ [t]).Nodup)
    (tagω : ∀ s ∈ (b.tags_m ++ [t]), M.mem s ω)
    (spec : ∀ u, M.mem u B ↔ M.mem u L ∧ ∃ r ∈ il_height_rules_m ω A k I₀ J₀ E S z one t X b fixed, r.reject_d u)
    (valid : ∀ w : Fin 22 → M.Domain, Il_height_cols_d kp w →
      (∀ q ∈ fixed, ∀ a, Rd_entry_d q.2.val a k → w q.1 = a) → Wf_rel_d ω (w 20)) :
    ∃ J U δ F, M.IsSetFunctionFromTo I J (X 1) ω ∧ Il_height_address_d (X 1) J A k t ∧
      Ab_rank_d ω L (X 1) J one B U δ F ∧ M.CardinalLessOrEqual I δ ω := by
  have space u : M.mem u L ↔ ∃ n, M.mem n ω ∧ Fn0_d n ω u :=
    (words u).trans (exists_congr fun _ => and_congr_right fun _ =>
      ⟨fn0_of_function_l kp,fn0_function_l kp⟩)
  obtain_dep ⟨J,codeJ,addr,_,read⟩ := il_height_program_l Z hw zw ow ne space ew ref ωA iw rank prodA
    grid depth rows keys fixed b distinct tagω spec
  have no f g (ff : Fn0_d ω ω f) (ok : Af_avoid_d B f) (gg : Fn0_d ω ω g) :
      ¬ (∀ i j a b, M.SuccessorOf j i → Rd_entry_d i b g → Rd_entry_d j a g →
        ∃ k, Ab_address0_d (X 1) J a b k ∧ Rd_entry_d k one f) := by
    obtain_dep ⟨w,hist,agree,bits⟩ := read f ff ok
    have wf := valid w hist agree
    intro desc
    exact wf_no_desc_l Z hw wf gg (fun i j b a ij ib ja =>
      (bits a b (gg.bound_l ja).2 (gg.bound_l ib).2).mpr (desc i j a b ij ib ja))
  obtain_dep ⟨U,δ,F,hF,small⟩ := ab_rank_exists_l Z hw dc words grid.square_l codeJ
    (fun u hu => ((spec u).mp hu).1) no
  exact_pack ⟨J,U,δ,F,codeJ,addr,hF,small⟩

section Source
variable (ZC : M.Models ZFC)
local_alias "Z'" => ZFC.models_zf_l ZC
local_alias "K'" => ZF.modelsKP (ZFC.models_zf_l ZC)
local_alias "I'" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))

/-- 实际末行的任意序数初段进入同一个固定根程序的数字档案。标签图直接描述背景的真实成员关系。 -/
theorem il_height_archived_l {ω L C P α T Q G z c X R κ J H i d Y S β ν μ θ V U₀ V₁ A E S₀ k I₀ J₀ h : M.Domain}
    (hw : M.IsOmega ω) (diag : It_diagram_d I' ω α T Q G)
    (lin : ∀ k i, M.mem i α → M.mem k i → Rd_entry_d k i T)
    (zα : M.mem z α) (empty : ∀ x, ¬ M.mem x z) (root : Rd_entry_d z c Q) (src : Smdl_d I' c X R)
    (κX : M.mem κ X) (JX : M.mem J X) (kx : (smdl_structure_l I' (R := R) src.2.1).Models KP)
    (th : Sc_theory_d I' ω X R) (un : Sc_uniform_d I' ω X R κ)
    (steps : Il_input_successors_d Z' ω α Q G z κ J H) (limits : Il_input_limits_d Z' α Q G)
    (sizeα : M.CardinalLessOrEqual I' α ω) (sizeX : M.CardinalLessOrEqual I' X ω)
    (prod : M.IsCartesianProduct I' P ω ω) (ops : M.IsCartesianProduct I' L ω P) (codes : Scode_d I' ω C)
    (end' : M.SuccessorOf α i) (last : Rd_entry_d i d Q) (dst : Smem_d I' d Y S) (tr : M.TransitiveSet Y)
    (oβ : M.IsOrdinal β) (sub : M.MemberSubset β Y)
    (lim : M.IsLimitOrdinal ν) (rank : V_d I' ν V)
    (wV : M.mem ω V) (lV : M.mem L V) (cV : M.mem C V) (aV : M.mem α V) (rV : M.mem c V)
    (νμ : M.mem ν μ) (lim₀ : M.IsLimitOrdinal μ) (rank₀ : V_d I' μ U₀)
    (μθ : M.mem μ θ) (lim₁ : M.IsLimitOrdinal θ) (rank₁ : V_d I' θ V₁)
    (aw : M.MemberSubset A V₁) (ew : M.MemberSubset E ω) (ref : Wc_iso_d E S₀ A k)
    (ord : Wc_iso_d I₀ J₀ θ h) (pA : M.MemberSubset P A) (ωA : M.mem ω A)
    (fixed : List (Fin 22 × {l : M.Domain // M.mem l E}))
    (fix : ∀ q ∈ fixed, ∃ a, (q.1,a) ∈ il_height_slots_m ω L C α z κ J i c ∧ Rd_entry_d q.2.val a k) :
    ∃ (B D R' F H' O f : M.Domain) (e : Rt_env ω 23),
      Il_archive_data_d ω P I₀ J₀ E S₀ D R' H' il_height_query_m fixed e ∧
      Wc_iso_d D R' B F ∧ Cp0_d E D B H' F k ∧ Rd_entry_d (e 20).val O F ∧
      Fn0_d β ω f ∧ ∀ a b u v, Rd_entry_d a u f → Rd_entry_d b v f → (Rd_entry_d u v O ↔ M.mem a b) := by
  obtain_dep ⟨E',N,p,d',Y',S',π,v,row,cols,vr,same,_,edges⟩ := il_height_cols_rank_l ZC
    hw diag lin zα empty root src κX JX kx th un steps limits sizeα sizeX prod ops codes end' last dst.1
    lim rank wV lV cV aV rV νμ lim₀ rank₀ μθ lim₁ rank₁
  have wo := same (1,ω) (by simp [il_height_slots_m])
  have fixSlots q (hq : q ∈ fixed) : Rd_entry_d q.2.val (v q.1) k := by
    obtain_dep ⟨a,ha,qa⟩ := fix q hq
    exact (same (q.1,a) ha).symm ▸ qa
  obtain_dep ⟨_,_,B,D,R',F,H',e,_,iso,data,cp,slot⟩ :=
    il_height_code_l ZC hw lim₁ rank₁ aw ew ref ord prod pA ωA wo vr cols fixed fixSlots
  obtain_dep ⟨f,ff,spec⟩ := edges.transport_l K' Z' hw tr dst row.new_model row.elem oβ sub
  exact_pack ⟨B,D,R',F,H',v 20,f,e,data,iso,cp,slot,ff,spec⟩

end Source

end YesMetaZFC.SetTheory.Pmax
