import YesMetaZFC.SetTheory.Ord.Recursion
import YesMetaZFC.SetTheory.Choice
import YesMetaZFC.SetTheory.InnerModel.Recursion.FunctionGraph
import YesMetaZFC.SetTheory.Pmax.Hull.BranchSyntax
import YesMetaZFC.SetTheory.Pmax.Hull.CofinalClosure
import YesMetaZFC.Model.SetTheory.LevyReflection.Decode
import YesMetaZFC.Model.SetTheory.Embedding.PredicateTrace

section _merged_0_MaximalChain
/-! # 对实际节点集凭其良序枚举构造极大链 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

set_predicate Mb_comp_d / mb_comp_m (a b R) in M :=
  ⟪Formula.satisfies_extensionalEq_iff_eq(a,b) ∨ rd_entry0_sat_l(a,b,R) ∨ rd_entry0_sat_l(b,a,R)⟫

theorem Mb_comp_d.symm_l {a b R : M.Domain} (h : Mb_comp_d a b R) : Mb_comp_d b a R :=
  h.elim (fun e => .inl e.symm) (fun p => .inr p.symm)

private set_predicate Mb_check_d / mb_check_m (e R t g i a) in M :=
  ⟪∀ j ∈ i, ∀ b, rd_entry0_sat_l(j,t,g) → rd_entry0_sat_l(j,b,e) → Mb_comp_d(a,b,R)⟫

private set_predicate Mb_step_d / mb_step_m (e R o t g v) in M :=
  ⟪∃ i a, (∀ j, j ∈ i ↔ ∃ q, rd_entry0_sat_l(j,q,g)) ∧ rd_entry0_sat_l(i,a,e) ∧
    ((Formula.satisfies_extensionalEq_iff_eq(v,t) ∧ Mb_check_d(e,R,t,g,i,a)) ∨
     (Formula.satisfies_extensionalEq_iff_eq(v,o) ∧ ¬ Mb_check_d(e,R,t,g,i,a)))⟫

set_predicate Mb_chain_d / mb_chain_m (A R B) in M :=
  ⟪B ⊆ A ∧ (∀ x ∈ B, ∀ y ∈ B, Mb_comp_d(x,y,R)) ∧
    ∀ x ∈ A, (∀ y ∈ B, Mb_comp_d(x,y,R)) → x ∈ B⟫

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

include CM in
/-- 递归只记每个索引的接收标志。最终链包含所有曾被接收的节点。 -/
theorem mb_chain_exists_l {A R : M.Domain} : ∃ B, Mb_chain_d A R B := by
  classical
  let kp := ZF.modelsKP Z
  obtain_dep ⟨τ,e,oτ,ef,es⟩ := ZFC.ordinal_enum_l CM I A
  obtain_dep ⟨o,empty⟩ := KP.exists_empty kp
  obtain_dep ⟨t,succ⟩ := KP.exists_successor kp o
  have ne : o ≠ t := fun e => empty o (e.symm ▸ succ.predecessor_mem)
  obtain_dep ⟨F,flags⟩ := KP.exists_pair kp o t
  let ρ : Env M 4 := ⟨fun i => [e,R,o,t].get i,fun _ => o⟩
  let φ : BinarySchema 4 := {code := closedₛ mb_step_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest}
  have sat g v : φ.denote ρ g v ↔ Mb_step_d e R o t g v := readₛ mb_step_sat_l Z.1 ..
  have into : M.MapsSequencesInBelowInto I (φ.denote ρ) τ F := by
    intro g v _ h
    obtain_dep ⟨_,_,_,_,hit | miss⟩ := (sat g v).mp h
    · exact (flags v).mpr (.inr hit.1)
    · exact (flags v).mpr (.inl miss.1)
  have functional : M.IsClassFunctionOnSequencesInBelow I (φ.denote ρ) τ F := by
    rintro g ⟨_,i,it,_,fn⟩
    obtain_dep ⟨a,_,ia⟩ := ef.2.2 i it
    have fixed {j b} (d : M.IsDomainOf I j g) (jb : Rd_entry_d j b e) : j = i ∧ b = a := by
      have eq := Z.1.eq_of_same_members j i fun x => (d x).trans (fn.2.1 x).symm
      exact ⟨eq,ef.1.2 i b a (eq ▸ jb) ia⟩
    by_cases ok : Mb_check_d e R t g i a
    · refine ⟨t,(sat g t).mpr ⟨i,a,fn.2.1,ia,.inl ⟨rfl,ok⟩⟩,fun v hv => ?_⟩
      obtain_dep ⟨j,b,d,jb,h⟩ := (sat g v).mp hv
      obtain ⟨rfl,rfl⟩ := fixed d jb
      exact h.elim And.left (fun h => (h.2 ok).elim)
    · refine ⟨o,(sat g o).mpr ⟨i,a,fn.2.1,ia,.inr ⟨rfl,ok⟩⟩,fun v hv => ?_⟩
      obtain_dep ⟨j,b,d,jb,h⟩ := (sat g v).mp hv
      obtain ⟨rfl,rfl⟩ := fixed d jb
      exact h.elim (fun h => (ok h.2).elim) And.left
  obtain_dep ⟨G,run⟩ := ZF.recursiveSequenceIn_exists Z I ρ φ oτ oτ (.inl rfl) functional into
  have fn := run.1.2
  have law {i a} (ia : Rd_entry_d i a e) : Rd_entry_d i t G ↔
      ∀ j, M.mem j i → ∀ b, Rd_entry_d j t G → Rd_entry_d j b e → Mb_comp_d a b R := by
    have it := ef.input_mem_of_pairMember ia
    obtain_dep ⟨v,_,iv⟩ := fn.2.2 i it
    obtain_dep ⟨g,rest,body⟩ := run.2 i it v iv
    obtain_dep ⟨j,b,d,jb,step⟩ := (sat g v).mp body
    have fg := rest.isSetFunctionFromTo fn (oτ.transitive.memberSubset it)
    have ej := Z.1.eq_of_same_members j i fun u => (d u).trans (fg.2.1 u).symm
    subst j
    have eb := ef.1.2 i b a jb ia
    subst b
    have check : Mb_check_d e R t g i a ↔
        ∀ j, M.mem j i → ∀ b, Rd_entry_d j t G → Rd_entry_d j b e → Mb_comp_d a b R :=
      ⟨fun h j ji b jt jb => h j ji b ((rest.2 j t).mpr ⟨ji,jt⟩) jb,
       fun h j ji b jt jb => h j ji b ((rest.2 j t).mp jt).2 jb⟩
    constructor
    · intro yes
      have vt := fn.1.2 i v t iv yes
      exact check.mp (step.elim And.right fun no => (ne (no.1.symm.trans vt)).elim)
    · intro yes
      exact (step.elim And.left (fun h => (h.2 (check.mpr yes)).elim)) ▸ iv
  let η : Env M 2 := ⟨Fin.cases e (fun _ => G),fun _ => t⟩
  let ψ : UnarySchema 3 := {code := closedₛ .existsE (.conj (rd_entry0_m .newest (.bound 1) (.bound 3))
    (rd_entry0_m .newest (.bound 2) (.bound 4)))}
  let η' := η.push t
  have read a : ψ.denote η' a ↔ ∃ i, Rd_entry_d i a e ∧ Rd_entry_d i t G := by
    simp only [ψ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨B,sep⟩ := ZF.separation_exists_d Z ψ η' A
  have row a : M.mem a B ↔ M.mem a A ∧ ∃ i, Rd_entry_d i a e ∧ Rd_entry_d i t G :=
    (sep a).trans (and_congr Iff.rfl (read a))
  refine ⟨B,fun a ha => ((row a).mp ha).1,?_,?_⟩
  · intro a ha b hb
    obtain_dep ⟨_,i,ia,it⟩ := (row a).mp ha
    obtain_dep ⟨_,j,jb,jt⟩ := (row b).mp hb
    have ii := ef.input_mem_of_pairMember ia
    have jj := ef.input_mem_of_pairMember jb
    rcases oτ.wellOrder.linear.compare i ii j jj with eq | ij | ji
    · have e := Z.1.eq_of_same_members i j eq
      exact .inl (ef.1.2 j a b (e ▸ ia) jb)
    · exact ((law jb).mp jt i ij a it ia).symm_l
    · exact (law ia).mp it j ji b jt jb
  · intro a aa h
    obtain_dep ⟨i,_,ia⟩ := es a aa
    have it := (law ia).mpr fun j _ b jt jb => h b ((row b).mpr ⟨ef.output_mem_of_pairMember jb,j,jb,jt⟩)
    exact (row a).mpr ⟨aa,i,ia,it⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_0_MaximalChain

section _merged_1_BranchClosure
/-! # 可定义类树的极大分支及其坍塌运输 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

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
  obtain_dep ⟨A,sep⟩ := ZF.separation_exists_d Z φ η K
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
  obtain_dep ⟨R₀,_,rel⟩ := ZF.exists_setRelationOn_of_denote Z I (ψ R) η A
  have edge (x y : L.Domain) (hx : M.mem x.val A) (hy : M.mem y.val A) :
      Rd_entry_d x.val y.val R₀ ↔ R.denote ρ x y :=
    (rel x.val y.val).trans ((and_iff_right hx).trans ((and_iff_right hy).trans (read R x y)))
  have comp (x y : L.Domain) (hx : M.mem x.val A) (hy : M.mem y.val A) :
      Mb_comp_d x.val y.val R₀ ↔ Mb_class_comp_d R ρ x y :=
    or_congr ⟨fun h => Subtype.ext h,congrArg (fun z : L.Domain => z.val)⟩
      (or_congr (edge x y hx hy) (edge y x hy hx))
  obtain_dep ⟨f,ff,levels₀⟩ := ZFC.uniformize_formula_l I CM (ψ H) η (X := A) (Y := κ.val) (by
    intro x xA
    let a : L.Domain := ⟨x,sub x xA⟩
    obtain_dep ⟨i,ik,ih⟩ := levels.1 a ((node a).mp xA)
    exact ⟨i.val,(smem_member_l I src.1 src.2 i κ).mp ik,(read H a i).mpr ih⟩)
  obtain_dep ⟨B,chain⟩ := mb_chain_exists_l CM (A := A) (R := R₀)
  obtain_dep ⟨g,cut⟩ := ZF.exists_restriction Z I f B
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
  obtain_dep ⟨f,elem,read⟩ := map.project_l I Z hw src.1 dst.1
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
end _merged_1_BranchClosure
