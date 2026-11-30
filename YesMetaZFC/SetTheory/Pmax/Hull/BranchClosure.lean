import YesMetaZFC.SetTheory.Pmax.Hull.BranchSyntax
import YesMetaZFC.SetTheory.Pmax.Hull.MaximalChain
import YesMetaZFC.SetTheory.Pmax.Hull.CofinalClosure
import YesMetaZFC.Model.SetTheory.LevyReflection.Decode
import YesMetaZFC.Model.SetTheory.Embedding.PredicateTrace

/-! # 可定义类树的极大分支及其坍塌运输 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- 定义在原片段的类树在背景中有实际节点集。极大链由高度单射界住并返回原片段。 -/
theorem mb_h_branch_l {ω θ cf K c S : M.Domain} (hw : M.IsOmega ω)
    (hc : M.IsCofinality I cf θ) (wθ : M.mem ω θ) (hK : H_d I θ K) (src : Smem_d I c K S)
    (κ : (smdl_structure_l I (R := S) src.1.2.1).Domain) (kθ : M.mem κ.val θ) (kc : M.mem κ.val cf) :
    Mb_branch_schema_d (smdl_structure_l I (R := S) src.1.2.1) κ := by
  let L := smdl_structure_l I (R := S) src.1.2.1
  let tr := ZF.h_transitive_l I Z hK
  intro n T R H ρ levels
  let η := (image_env_l (M := L) (N := M) Subtype.val ρ).push K
  let i (j : Fin (n+1)) : Term (n+2) := .bound (Fin.cases 0 (fun j => j.succ.succ) j)
  let φ : UnarySchema (n+1) := {
    code := closedₛ[lr_rel_closed_l _ T.code.closed _ _ rfl (fun _ => rfl)] lr_rel_m T.code.erase (.bound 1) i}
  have tRead (x : L.Domain) : φ.denote η x.val ↔ T.denote ρ x := by
    rw [UnarySchema.denote_iff, UnarySchema.denote_iff]
    simp only [schema_read, φ]
    exact lr_rel_decode_l I src.1 src.2 tr T.code.erase T.code.closed (ρ.push x) (η.push x.val) (.bound 1) i rfl
      (Fin.cases rfl (fun _ => rfl))
  obtain ⟨A,sep⟩ := ZF.separation_exists_d Z φ η K
  have sub : M.MemberSubset A K := fun x h => ((sep x).mp h).1
  have node (x : L.Domain) : M.mem x.val A ↔ T.denote ρ x :=
    (sep x.val).trans ((and_iff_right x.property).trans (tRead x))
  let j (k : Fin (n+2)) : Term (n+3) := .bound (Fin.cases 0 (Fin.cases 1 (fun k => k.succ.succ.succ)) k)
  let ψ (P : BinarySchema n) : BinarySchema (n+1) := {
    code := closedₛ[lr_rel_closed_l _ P.code.closed _ _ rfl (fun _ => rfl)] lr_rel_m P.code.erase (.bound 2) j}
  have read (P : BinarySchema n) (x y : L.Domain) : (ψ P).denote η x.val y.val ↔ P.denote ρ x y := by
    rw [BinarySchema.denote_iff, BinarySchema.denote_iff]
    simp only [schema_read, ψ]
    exact lr_rel_decode_l I src.1 src.2 tr P.code.erase P.code.closed ((ρ.push x).push y) ((η.push x.val).push y.val) (.bound 2) j rfl
      (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))
  obtain ⟨R₀,_,rel⟩ := ZF.exists_setRelationOn_of_denote Z I (ψ R) η A
  have edge (x y : L.Domain) (hx : M.mem x.val A) (hy : M.mem y.val A) :
      Rd_entry_d x.val y.val R₀ ↔ R.denote ρ x y :=
    (rel x.val y.val).trans ((and_iff_right hx).trans ((and_iff_right hy).trans (read R x y)))
  have comp (x y : L.Domain) (hx : M.mem x.val A) (hy : M.mem y.val A) :
      Mb_comp_d x.val y.val R₀ ↔ Mb_class_comp_d R ρ x y :=
    or_congr ⟨fun h => Subtype.ext h,congrArg (fun z : L.Domain => z.val)⟩
      (or_congr (edge x y hx hy) (edge y x hy hx))
  obtain ⟨f,ff,levels₀⟩ := ZFC.uniformize_formula_l I CM (ψ H) η (X := A) (Y := κ.val) (by
    intro x xA
    let a : L.Domain := ⟨x,sub x xA⟩
    obtain ⟨i,ik,ih⟩ := levels.1 a ((node a).mp xA)
    exact ⟨i.val,(smem_member_l I src.1 src.2 i κ).mp ik,(read H a i).mpr ih⟩)
  obtain ⟨B,chain⟩ := mb_chain_exists_l CM (A := A) (R := R₀)
  obtain ⟨g,cut⟩ := ZF.exists_restriction Z I f B
  have gf := cut.isSetFunctionFromTo ff chain.1
  have gi : M.IsSetInjectionFromTo I g B κ.val := by
    refine ⟨gf,fun x y i xi yi => ?_⟩
    have xb := gf.input_mem_of_pairMember xi
    have yb := gf.input_mem_of_pairMember yi
    have xa := chain.1 x xb
    have ya := chain.1 y yb
    have ik := gf.output_mem_of_pairMember xi
    let a : L.Domain := ⟨x,sub x xa⟩
    let b : L.Domain := ⟨y,sub y ya⟩
    let h : L.Domain := ⟨i,tr κ.val κ.property i ik⟩
    have hx := (read H a h).mp (levels₀ x i ((cut.2 x i).mp xi).2)
    have hy := (read H b h).mp (levels₀ y i ((cut.2 y i).mp yi).2)
    have cc := (comp a b xa ya).mp (chain.2.1 x xb y yb)
    exact congrArg Subtype.val (levels.2 a b h ((smem_member_l I src.1 src.2 h κ).mpr ik)
      ((node a).mp xa) ((node b).mp ya) hx hy cc)
  have bK := mh_cofinal_hmem_l CM hw hc wθ kθ kc hK (fun x h => sub x (chain.1 x h)) ⟨g,gi⟩
  let B₀ : L.Domain := ⟨B,bK⟩
  have mem x : L.mem x B₀ ↔ M.mem x.val B := smem_member_l I src.1 src.2 x B₀
  refine ⟨B₀,fun x h => (node x).mp (chain.1 x.val ((mem x).mp h)),?_,?_⟩
  · intro x xb y yb
    have hx := (mem x).mp xb
    have hy := (mem y).mp yb
    exact (comp x y (chain.1 _ hx) (chain.1 _ hy)).mp (chain.2.1 _ hx _ hy)
  · intro x tx h
    have xa := (node x).mpr tx
    apply (mem x).mpr (chain.2.2 x.val xa ?_)
    intro y yb
    have ya := chain.1 y yb
    let y₀ : L.Domain := ⟨y,sub y ya⟩
    exact (comp x y₀ xa ya).mpr (h y₀ ((mem y₀).mpr yb))

/-- 每个有限参数模式沿实际逆初等图送进同一个坍塌。 -/
theorem mb_collapse_branch_l {ω θ cf K c R N d S j κ κ' : M.Domain} (hw : M.IsOmega ω)
    (hc : M.IsCofinality I cf θ) (wθ : M.mem ω θ) (kθ : M.mem κ θ) (kc : M.mem κ cf) (hK : H_d I θ K)
    (dst : Smem_d I c K R) (src : Smem_d I d N S) (trN : M.TransitiveSet N)
    (map : Smap_d I ω d c N K j) (kk : Rd_entry_d κ' κ j) :
    Mb_branch_schema_d (smdl_structure_l I (R := S) src.1.2.1) ⟨κ',map.1.1.input_mem_of_pairMember kk⟩ := by
  let K₀ := smdl_structure_l I (R := R) dst.1.2.1
  let N₀ := smdl_structure_l I (R := S) src.1.2.1
  let u : N₀.Domain := ⟨κ',map.1.1.input_mem_of_pairMember kk⟩
  let v : K₀.Domain := ⟨κ,map.1.1.output_mem_of_pairMember kk⟩
  change Mb_branch_schema_d N₀ u
  have extN := smem_ext_l I src.1 src.2 trN Z.1
  have extK := smem_ext_l I dst.1 dst.2 (ZF.h_transitive_l I Z hK) Z.1
  obtain ⟨f,elem,read⟩ := map.project_l I Z hw src.1 dst.1
  have uv : f u = v := Subtype.ext (map.1.1.1.2 κ' (f u).val κ (read u) kk)
  have ground : Mb_branch_schema_d K₀ v := mb_h_branch_l CM hw hc wθ hK dst v kθ kc
  intro n T R H ρ premise
  let e (i : Fin n) : Term (n+1) := .bound i.succ
  let φ := mb_class_branch_m T R H e .newest
  have valid : Formula.satisfies ((image_env_l f ρ).push v) φ :=
    (mb_class_branch_sat_l extK ((image_env_l f ρ).push v) T R H e .newest).mpr
      (ground T R H (image_env_l f ρ))
  have lift := elem φ (mb_class_branch_closed_l T R H e .newest (fun _ => rfl) rfl) (ρ.push u)
  have h := lift.mpr (by simpa only [image_env_push_l,uv] using valid)
  exact (mb_class_branch_sat_l extN (ρ.push u) T R H e .newest).mp h premise

end YesMetaZFC.SetTheory.Pmax
