import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTestMonotone
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaQuery
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrdinalSubstitution

/-! # 用有限项执行固定的 Σ₁ 查询

只把输入 u 放在默认赋值位置。公式、见证槽和常值参数列固定为一份层内记录，
所以同一个项可用于所有输入。对单值关系，去掉成功标记即得原函数。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω A α X γ L c R n G H : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lev : Ja_value_d A α X)
  (og : M.IsOrdinal γ) (ord : Ra_order_value_d A γ X L) (hs : Spred_d I c X A R)
  (g : Ra_grade_d k ω A X L n G H)
include hw oa lev og ord hs g

/-- 在任何等级上都能直接调用一级原生见证图。此处的公式码可以随输入而变。 -/
theoremₛ Ra_grade_d.native_l :
    ∃ p, M.mem p X ∧ ∀ ⦃q u a i s m P r⦄, M.mem q X → Rd_quad_d q u a i s →
      Ss1_formula_d I ω a m P r → M.mem i ω →
      ∃ o, Ra_tm_d k X G p q o ∧
        ((∃ z, M.mem z o) ↔ ∃ z, M.mem z X ∧ Ssk_wit_d I ω c X u a i s z) ∧
        (∀ z, M.mem z o → Ssk_wit_d I ω c X u a i s z) ∧
        ∀ z, M.mem z o → ∀ w, M.mem w o → z = w := by
  have t := ja_base_l K oa lev hs.1.2.1
  obtain_dep ⟨e,empty,ew⟩ := hw.1.1
  obtainₛ E,space := ⟪ω ⟶ X⟫ using I
  obtain_dep ⟨F,T,h,_⟩ := ra_grade_exists_l Z hw oa lev og ord hs space e ew
  have flag := h.zero_l empty
  have up := h.extend_l Z t hw g (fun x xe => (empty x xe).elim)
  obtain_dep ⟨id,ix,var⟩ := t.var_l k
  obtain_dep ⟨v,vx,call⟩ := t.call_l k ix
  obtain_dep ⟨p,px,copy⟩ := up v vx
  refine ⟨p,px,?_⟩
  intro q u a i s m P r qx code ha iw
  obtain_dep ⟨o,ox,qo⟩ := flag.1.2.2 q qx
  have answer := flag.decode_l t.trans code qo
  have ⟨ux,ax,ix,sx⟩ := code.mem_l t.trans qx
  let N := smdl_structure_l I (R := R) hs.1.2.1
  let σ : Env N 4 := ⟨fun j => [⟨u,ux⟩,⟨a,ax⟩,⟨i,ix⟩,⟨s,sx⟩].get j,fun _ => ⟨u,ux⟩⟩
  have graph (z : N.Domain) := pr_skw_read_l Z oa lev og ord hs (fun _ _ => Iff.rfl) (σ.push z)
  have sk := ja_skw_l Z hw oa lev hs (fun _ _ => Iff.rfl) σ ha iw
  have sound z (zo : M.mem z o) : Ssk_wit_d I ω c X u a i s z := by
    obtain ⟨zx,good⟩ := (answer z).mp zo
    exact sk.1 _ ((graph ⟨z,zx⟩).mpr good)
  have one z (zo : M.mem z o) w (wo : M.mem w o) : z = w :=
    ((answer z).mp zo).2.unique_l ((answer w).mp wo).2 (ra_order_coherence_l K og ord).2.1
  refine ⟨o,copy q o (call (var qx) ox qo),⟨fun ⟨z,zo⟩ => ⟨z,t.trans o ox z zo,sound z zo⟩,?_⟩,sound,one⟩
  rintro ⟨z,zx,dz⟩
  obtain_dep ⟨r,good,_⟩ := sk.2 ⟨⟨z,zx⟩,dz⟩
  exact ⟨r.val,(answer r.val).mpr ⟨r.property,(graph r).mp good⟩⟩

/-- 每个测试等级都能询问一个固定的 Σ₁ 式。非空性等价于有解，每个返回值确为解。 -/
theoremₛ Ra_grade_d.query_l {D : M.Domain → M.Domain → Prop} {φ : Formula 1 2}
    (pr : Pr_sigma1_d φ) (cl : φ.FreeClosed)
    (spec : ∀ ρ : Env (smdl_structure_l I (R := R) hs.1.2.1) 2,
      Formula.satisfies ρ φ ↔ D (ρ.bound 1).val (ρ.bound 0).val) :
    ∃ p, M.mem p X ∧ ∀ ⦃u y⦄, Ra_tm_d k X G p u y →
      ((∃ z, M.mem z y) ↔ ∃ z, M.mem z X ∧ D u z) ∧ ∀ z, M.mem z y → D u z := by
  have t := ja_base_l K oa lev hs.1.2.1
  obtain_dep ⟨p,px,ask⟩ := g.native_l Z hw oa lev og ord hs
  -- 输入槽 0 在求值时被新值覆盖，槽 1 从默认值读取。
  obtain_dep ⟨a,m,P,r,v,ha,num,compile⟩ := pr_s1_code_l I Z hw pr cl
  obtain_dep ⟨w,wx⟩ := hs.1.2.1
  have ax := ja_sformula_mem_l Z hw oa lev wx ha.1
  have ix := ja_natural_mem_l Z lev wx (num_natural_l Z.1 (num 0))
  have iw := num_mem_l Z.1 hw (num 0)
  obtainₛ s,fn,_ := ⟪(v 1) ↦ w⟫ using I via wx
  have sx := rd_finite_seq_mem_l Z hw t.closed wx (num_mem_l Z.1 hw (num 1)) fn
  obtain_dep ⟨d,dx,ds⟩ := t.closed.pair_l k ix sx
  obtain_dep ⟨b,bx,ab⟩ := t.closed.pair_l k ax dx
  obtain_dep ⟨id,ix',var⟩ := t.var_l k
  obtain_dep ⟨l,lx,con⟩ := t.const_l k bx
  obtain_dep ⟨j,jx,pack⟩ := t.pair_l k ix' lx
  obtain_dep ⟨q,qx,comp⟩ := t.comp_l k jx px
  refine ⟨q,qx,?_⟩
  intro u y val
  have ux := (val.mem_l t.trans).2.1
  obtain_dep ⟨i,ic,tag⟩ := t.closed.pair_l k ux bx
  have code : Rd_quad_d i u a (v 0) s := ⟨d,ds,b,ab,tag⟩
  obtain_dep ⟨o,out,hit,sound,_⟩ := ask ic code ha iw
  have yo := val.unique_l Z t.trans t.closed g.functions_l.1 (comp (pack (var ux) (con ux) tag) out)
  subst o
  let N := smdl_structure_l I (R := R) hs.1.2.1
  let ρ : Env N 1 := ⟨fun _ => ⟨u,ux⟩,fun _ => ⟨u,ux⟩⟩
  have read (z : N.Domain) : Ssk_wit_d I ω c X u a (v 0) s z.val ↔ D u z.val :=
    (compile.default_read_l Z hw hs t.trans ux ha.1 num (num 1) fn ρ
      (fun j : Fin 0 => j.elim0) rfl z).trans (spec _)
  exact ⟨hit.trans (exists_congr fun z => and_congr_right fun zx => read ⟨z,zx⟩),
    fun z zy => (read ⟨z,t.trans _ (val.mem_l t.trans).2.2 z zy⟩).mp (sound z zy)⟩

/-- 通过原始返回值的非空性判定 Σ₁ 性质。 -/
theoremₛ Ra_grade_d.test_l {P : M.Domain → Prop} {φ : Formula 1 2}
    (pr : Pr_sigma1_d φ) (cl : φ.FreeClosed)
    (spec : ∀ ρ : Env (smdl_structure_l I (R := R) hs.1.2.1) 2, Formula.satisfies ρ φ ↔ P (ρ.bound 1).val) :
    ∃ p, M.mem p X ∧ ∀ x, M.mem x X → (Ra_pos_d X H p x ↔ P x) := by
  have t := ja_base_l K oa lev hs.1.2.1
  obtain_dep ⟨p,px,ask⟩ := g.query_l Z hw oa lev og ord hs (D := fun x _ => P x) pr cl spec
  refine ⟨p,px,fun x xx => ?_⟩
  obtain_dep ⟨_,_,val,_⟩ := ra_tm_function_l Z t.trans t.closed g.functions_l.1 p px x xx
  exact (g.unfold_l.2.1.pos_l Z t g.functions_l.1 val).trans
    ((ask val).1.trans ⟨fun ⟨_,_,h⟩ => h,fun h => ⟨x,xx,h⟩⟩)

/-- 任一固定的单值 Σ₁ 关系在有定义处由一个项计算。 -/
theoremₛ Ra_grade_d.partial_l {D : M.Domain → M.Domain → Prop} {φ : Formula 1 2}
    (pr : Pr_sigma1_d φ) (cl : φ.FreeClosed)
    (spec : ∀ ρ : Env (smdl_structure_l I (R := R) hs.1.2.1) 2,
      Formula.satisfies ρ φ ↔ D (ρ.bound 1).val (ρ.bound 0).val)
    (one : ∀ ⦃x y z⦄, M.mem x X → M.mem y X → M.mem z X → D x y → D x z → y = z) :
    ∃ p, M.mem p X ∧ ∀ ⦃x y⦄, M.mem x X → M.mem y X → D x y → Ra_tm_d k X G p x y := by
  have t := ja_base_l K oa lev hs.1.2.1
  obtain_dep ⟨p,px,ask⟩ := g.query_l Z hw oa lev og ord hs pr cl spec
  obtain_dep ⟨q,qx,un⟩ := t.union_l k px
  refine ⟨q,qx,?_⟩
  intro x y xx yx dy
  obtain_dep ⟨o,ox,val,_⟩ := ra_tm_function_l Z t.trans t.closed g.functions_l.1 p px x xx
  have read := ask val
  obtain_dep ⟨w,wo⟩ := read.1.mpr ⟨y,yx,dy⟩
  have only z (zo : M.mem z o) := one xx (t.trans o ox z zo) yx (read.2 z zo) dy
  obtain rfl := only w wo
  exact un val (ra_unwrap_l (fun z => ⟨only z,fun e => e.symm ▸ wo⟩))

end YesMetaZFC.SetTheory.InnerModel
