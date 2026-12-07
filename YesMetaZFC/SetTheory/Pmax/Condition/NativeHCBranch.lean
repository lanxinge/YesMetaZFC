import YesMetaZFC.SetTheory.Pmax.Hull.BranchCode
import YesMetaZFC.SetTheory.Pmax.Parameter.HCProgramTruth

/-! # 在遗传可数层中核验原类树分支 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

variable (K : M.Models KP) in
set_predicate Co_mb_def_hc_d / co_mb_def_hc_m (ω X R J L B) in M using K, K.1 :=
  ⟪∃ b n F r i j f, Fb_program_d(ω,b,n,L,F) ∧ r ∈ n ∧ i ∈ ω ∧ j ∈ ω ∧ Fn0_d(ω,X,f) ∧
    ∀ x ∈ X, ∀ y ∈ X, rd_entry0_sat_l(x,y,B) ↔ Kh_binary_d(ω,X,R,J,L,n,F,r,i,j,f,x,y)⟫

variable (K : M.Models KP) in
set_predicate Co_branch_hc_d / co_branch_hc_m (ω X R κ J L E) in M using K, K.1 :=
  ⟪∀ T S H, T ⊆ E → S ⊆ E → H ⊆ E →
    Co_mb_def_hc_d(ω,X,R,J,L,T) → Co_mb_def_hc_d(ω,X,R,J,L,S) → Co_mb_def_hc_d(ω,X,R,J,L,H) →
    Mb_rel_levels_d(X,κ,T,S,H) → ∃ B ∈ X, Mb_rel_chain_d(X,T,S,B)⟫

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 两份定义关系使用同一程序和同一参数图，逐对读取原成员图上的二元真值。 -/
theorem co_mb_def_hc_iff_l {ω χ U c Q P : M.Domain} (hw : M.IsOmega ω)
    (reg : M.IsRegularCardinal I χ) (wχ : M.mem ω χ) (layer : H_d I χ U)
    (src : Smem_d I c U Q) (K₀ : (smdl_structure_l I (R := Q) src.1.2.1).Models KP)
    (w X R J L B : (smdl_structure_l I (R := Q) src.1.2.1).Domain)
    (we : w.val = ω) (words : Fseq_space_d I ω X.val J.val)
    (pair : M.IsCartesianProduct I P ω ω) (letters : M.IsCartesianProduct I L.val ω P) :
    Co_mb_def_hc_d K₀ w X R J L B ↔ Mb_def_rel_d Z ω X.val R.val B.val := by
  let N := smdl_structure_l I (R := Q) src.1.2.1
  have tr := ZF.h_transitive_l I Z layer
  have mem (a b : N.Domain) := smem_member_l I src.1 src.2 a b
  have entry (a b : N.Domain) := image_entry_iff_l (Subtype.val : N.Domain → M.Domain)
    (fun _ _ e => Subtype.ext e) (smem_full_l I src tr) (KP.exists_pair K₀) Z.1 a b B
  constructor
  · rintro ⟨b,n,F,r,i,j,f,pr,rn,iw,jw,ff,read⟩
    have pr' : Fb_program_d K ω b.val n.val L.val F.val :=
      we ▸ (kh_program_guard_l CM src tr K₀ w b n L F).mp pr
    have f' : Fn0_d ω X.val f.val := we ▸ (kh_function_iff_l CM src tr K₀ w X f).mp ff
    have iw' : M.mem i.val ω := we ▸ (mem i w).mp iw
    have jw' : M.mem j.val ω := we ▸ (mem j w).mp jw
    have rn' := (mem r n).mp rn
    obtain_dep ⟨E,space⟩ := ZF.exists_functionSpace Z I ω X.val
    have fE := (space f.val).mpr (fn0_function_l K f')
    refine_pack ⟨E,F.val,n.val,r.val,i.val,j.val,f.val,space,(pr'.read_l Z hw).1,rn',iw',jw',fE,fun x hx y hy => ?_⟩
    let x₁ : N.Domain := ⟨x,tr _ X.property _ hx⟩
    let y₁ : N.Domain := ⟨y,tr _ X.property _ hy⟩
    exact (entry x₁ y₁).symm.trans ((read x₁ ((mem x₁ X).mpr hx) y₁ ((mem y₁ X).mpr hy)).trans
      (kh_binary_hc_l CM hw reg wχ layer src K₀ w X R J L n F r i j f x₁ y₁
        we words (pr'.read_l Z hw).1 pr'.2.2.1 rn' space fE iw' jw' hx hy))
  · rintro ⟨E,F,n,r,i,j,f,space,pg,rn,iw,jw,fE,read⟩
    obtain_dep ⟨b,bw,bound⟩ := sbound_exists_l I Z hw pg
    have wU : M.mem ω U := we ▸ w.property
    have room n (nw : M.mem n ω) := tr ω wU n nw
    have ff := (space f).mp fE
    have funF := sfm_letter_function_l K hw pg pair letters
    have fn := fn0_of_function_l K funF
    let b₁ : N.Domain := ⟨b,room b bw⟩
    let n₁ : N.Domain := ⟨n,room n pg.1⟩
    let F₁ : N.Domain := ⟨F,kq_function_hmem_l Z hw reg.isLimitOrdinal wχ layer n₁.property L.property funF⟩
    let r₁ : N.Domain := ⟨r,room r ((hw.isOrdinal K).transitive n pg.1 r rn)⟩
    let i₁ : N.Domain := ⟨i,room i iw⟩
    let j₁ : N.Domain := ⟨j,room j jw⟩
    let f₁ : N.Domain := ⟨f,kq_function_hmem_l Z hw reg.isLimitOrdinal wχ layer wU X.property ff⟩
    refine_pack ⟨b₁,n₁,F₁,r₁,i₁,j₁,f₁,(kh_program_guard_l CM src tr K₀ w b₁ n₁ L F₁).mpr
      (we.symm ▸ fb_program_of_l K pg bw bound fn),(mem r₁ n₁).mpr rn,(mem i₁ w).mpr (we.symm ▸ iw),
      (mem j₁ w).mpr (we.symm ▸ jw),(kh_function_iff_l CM src tr K₀ w X f₁).mpr (we.symm ▸ fn0_of_function_l K ff),
      fun x hx y hy => ?_⟩
    have hx' := (mem x X).mp hx
    have hy' := (mem y X).mp hy
    exact (entry x y).trans ((read x.val hx' y.val hy').trans
      (kh_binary_hc_l CM hw reg wχ layer src K₀ w X R J L n₁ F₁ r₁ i₁ j₁ f₁ x y
        we words pg fn rn space fE iw jw hx' hy').symm)

/-- 关系图限制到实际载体平方后，全部图本身均在遗传层。
    对有限检验使用原极大链谓词，所得分支仍在被检验的模型内。 -/
theorem co_branch_hc_iff_l {ω χ U c Q P : M.Domain} (hw : M.IsOmega ω)
    (reg : M.IsRegularCardinal I χ) (wχ : M.mem ω χ) (layer : H_d I χ U)
    (src : Smem_d I c U Q) (K₀ : (smdl_structure_l I (R := Q) src.1.2.1).Models KP)
    (w X R k J L E : (smdl_structure_l I (R := Q) src.1.2.1).Domain)
    (we : w.val = ω) (words : Fseq_space_d I ω X.val J.val)
    (pair : M.IsCartesianProduct I P ω ω) (letters : M.IsCartesianProduct I L.val ω P)
    (prod : M.IsCartesianProduct I E.val X.val X.val) (kX : M.MemberSubset k.val X.val) :
    Co_branch_hc_d K₀ w X R k J L E ↔ Mb_branch_code_d Z ω X.val R.val k.val := by
  let N := smdl_structure_l I (R := Q) src.1.2.1
  have tr := ZF.h_transitive_l I Z layer
  let e : N.Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have full := smem_full_l I src tr
  have mem (a b : N.Domain) := smem_member_l I src.1 src.2 a b
  have sub (T : N.Domain) : N.MemberSubset T E ↔ M.MemberSubset T.val E.val := (image_subset_iff_l e ei full).symm
  have read T := co_mb_def_hc_iff_l CM hw reg wχ layer src K₀ w X R J L T we words pair letters
  have levels (T S H : N.Domain) :
      Mb_rel_levels_d X k T S H ↔ Mb_rel_levels_d X.val k.val T.val S.val H.val := by
    let ρ : Env N 5 := ⟨fun i => [X,k,T,S,H].get i,fun _ => X⟩
    exact (mb_rel_levels_sat_l K₀.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).symm.trans
      ((smem_delta_image_l I src tr (mb_rel_levels_delta_l ..) ρ).trans
        (mb_rel_levels_sat_l Z.1 (image_env_l e ρ) ..))
  have chain (T S B : N.Domain) :
      Mb_rel_chain_d X T S B ↔ Mb_rel_chain_d X.val T.val S.val B.val := by
    let ρ : Env N 4 := ⟨fun i => [X,T,S,B].get i,fun _ => X⟩
    exact (mb_rel_chain_sat_l K₀.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3)).symm.trans
      ((smem_delta_image_l I src tr (mb_rel_chain_delta_l ..) ρ).trans
        (mb_rel_chain_sat_l Z.1 (image_env_l e ρ) ..))
  refine Iff.trans ?_ (mb_branch_typed_iff_l Z prod kX).symm
  constructor
  · intro h T S H tE sE hE dt ds dh lv
    have room T (hT : M.MemberSubset T E.val) := ZF.h_subsets_l I Z reg.isLimitOrdinal layer E.property T hT
    let T₁ : N.Domain := ⟨T,room T tE⟩
    let S₁ : N.Domain := ⟨S,room S sE⟩
    let H₁ : N.Domain := ⟨H,room H hE⟩
    obtain_dep ⟨B,bX,hB⟩ := h T₁ S₁ H₁ ((sub T₁).mpr tE) ((sub S₁).mpr sE) ((sub H₁).mpr hE)
      ((read T₁).mpr dt) ((read S₁).mpr ds) ((read H₁).mpr dh) ((levels T₁ S₁ H₁).mpr lv)
    exact ⟨B.val,(mem B X).mp bX,(chain T₁ S₁ B).mp hB⟩
  · intro h T S H tE sE hE dt ds dh lv
    obtain_dep ⟨B,bX,hB⟩ := h T.val S.val H.val ((sub T).mp tE) ((sub S).mp sE) ((sub H).mp hE)
      ((read T).mp dt) ((read S).mp ds) ((read H).mp dh) ((levels T S H).mp lv)
    let B₁ : N.Domain := ⟨B,tr _ X.property _ bX⟩
    exact ⟨B₁,(mem B₁ X).mpr bX,(chain T S B₁).mpr hB⟩

end YesMetaZFC.SetTheory.Pmax
