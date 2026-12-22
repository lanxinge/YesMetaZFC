import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTestRudimentary

/-! # 同一输入上的有限项族与原生查询

用层内项组装公式所需的有限赋值。槽位由编译器选择，按不同位置逐项更新。
这样，任意有限族的逐点 Σ₁ 见证可以由一个同级项给出。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω A α X B L c R n G H b : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lev : Ja_value_d B α X)
  (amen : Ra_closed_d A X) (well : M.IsSetCodedWellOrder I L X) (hs : Spred_d I c X A R)
  (g : Ra_grade_d k ω A X L n G H)
include hw oa lev amen well hs g

theoremₛ Ra_grade_d.arguments_l (bw : M.mem b ω) {d : Nat}
    (v f : Fin d → M.Domain) (vb : ∀ j, M.mem (v j) b) (inj : Function.Injective v)
    (fx : ∀ j, M.mem (f j) X) :
    ∃ p, M.mem p X ∧ ∀ x, M.mem x X → ∀ e : Fin d → M.Domain,
      (∀ j, Ra_tm_d k X G (f j) x (e j)) → ∃ s, Ra_tm_d k X G p x s ∧
        M.IsSetFunctionFromTo I s b X ∧ ∀ j, Rd_entry_d (v j) (e j) s := by
  have t := ja_base_l K oa lev hs.1.2.1
  obtain_dep ⟨u,ux⟩ := t.nonempty
  have bx := ja_nat_subset_l Z hw lev ux b bw
  induction d with
  | zero =>
    obtainₛ s,sn,_ := ⟪b ↦ u⟫ using I via ux
    obtain_dep ⟨p,px,con⟩ := t.const_l k (rd_finite_seq_mem_l Z hw t.closed ux bw sn)
    exact ⟨p,px,fun _ h _ _ => ⟨s,con h,sn,fun i => i.elim0⟩⟩
  | succ d ih =>
    obtain_dep ⟨p,px,prev⟩ := ih (fun j => v j.succ) (fun j => f j.succ)
      (fun _ => vb _) (fun _ _ h => Fin.succ_inj.mp (inj h)) (fun _ => fx _)
    obtain_dep ⟨a,ax,pair⟩ := t.pair_l k (fx 0) px
    obtain_dep ⟨r,rx,tag⟩ := t.prefix_l k (t.trans b bx (v 0) (vb 0)) ax
    obtain_dep ⟨w,wx,update⟩ := g.update_l Z hw oa lev amen well hs
    obtain_dep ⟨q,qx,comp⟩ := t.comp_l k rx wx
    refine ⟨q,qx,fun x xx e vals => ?_⟩
    obtain_dep ⟨s,ps,sn,args⟩ := prev x xx (fun j => e j.succ) (fun j => vals j.succ)
    have ex := ((vals 0).mem_l t.trans).2.2
    obtain_dep ⟨z,es⟩ := I.total (e 0) s
    obtain_dep ⟨l,iz⟩ := I.total (v 0) z
    obtain_dep ⟨h,step,hn⟩ := senv_update_exists_l I Z sn (vb 0) ex
    have out := comp (tag (pair (vals 0) ps es) iz) (update bw (vb 0) ex sn ⟨z,es,iz⟩ step)
    refine ⟨h,out,hn,Fin.cases ((step.2 _ _).mpr (.inl ⟨rfl,rfl⟩)) ?_⟩
    exact fun j => (step.2 _ _).mpr (.inr ⟨fun eq => Fin.succ_ne_zero j (inj eq),args j⟩)

/-- 给出所有形参的计算项后，同时得到见证的存在测试和见证本身。 -/
theoremₛ Ra_grade_d.select_l {d : Nat} (f : Fin d → M.Domain) (fx : ∀ j, M.mem (f j) X)
    {φ : Formula 1 (d+1)} (pr : Pr_sigma1_d φ) (closed : φ.FreeClosed) :
    let N := smdl_structure_l I (R := R) hs.1.2.1
    ∃ p q, M.mem p X ∧ M.mem q X ∧ ∀ x, M.mem x X → ∀ ρ : Env N d,
      (∀ j, Ra_tm_d k X G (f j) x (ρ.bound j).val) →
      (Ra_pos_d X H p x ↔ ∃ y, Formula.satisfies (ρ.push y) φ) ∧
      ((∃ y, Formula.satisfies (ρ.push y) φ) →
        ∃ y, Ra_tm_d k X G q x y.val ∧ Formula.satisfies (ρ.push y) φ) := by
  intro N
  have t := ja_base_l K oa lev hs.1.2.1
  obtain_dep ⟨u,ux⟩ := t.nonempty
  let w : N.Domain := ⟨u,ux⟩
  obtain_dep ⟨a,m,F,r,v,ha,num,compile⟩ := pr_s1_code_l I Z hw pr closed
  obtain_dep ⟨b,nb⟩ := num_exists_l k (d+1)
  have bw := num_mem_l Z.1 hw nb
  have vb (i : Fin (d+1)) := num_lt_l Z.1 (num i) nb i.isLt
  have inj : Function.Injective v := fun i j eq => Fin.ext (num_injective_l k (num i) (eq.symm ▸ num j))
  obtain_dep ⟨l,lx,con⟩ := t.const_l k ux
  obtain_dep ⟨z,zx,assign⟩ := g.arguments_l Z hw oa lev amen well hs bw v (Fin.cases l f) vb inj (Fin.cases lx fx)
  have iw := num_mem_l Z.1 hw (num 0)
  have ix := ja_nat_subset_l Z hw lev ux _ iw
  have ax := ja_sformula_mem_l Z hw oa lev ux ha.1
  obtain_dep ⟨u₁,h₁,pad⟩ := t.prefix_l k ix zx
  obtain_dep ⟨u₂,h₂,code⟩ := t.prefix_l k ax h₁
  obtain_dep ⟨u₃,h₃,pack⟩ := t.prefix_l k ux h₂
  obtain_dep ⟨j,jx,ask⟩ := g.native_l Z hw oa lev amen well hs
  obtain_dep ⟨p,px,comp⟩ := t.comp_l k h₃ jx
  obtain_dep ⟨q,qx,un⟩ := t.union_l k px
  refine ⟨p,q,px,qx,fun x xx ρ vals => ?_⟩
  obtain_dep ⟨s,vs,sn,args⟩ := assign x xx (fun i => ((ρ.push w).bound i).val) (Fin.cases (con xx) vals)
  obtain_dep ⟨g₁,k₁,t₁⟩ := t.closed.pair_l k ix (vs.mem_l t.trans).2.2
  obtain_dep ⟨g₂,k₂,t₂⟩ := t.closed.pair_l k ax k₁
  obtain_dep ⟨g₃,k₃,t₃⟩ := t.closed.pair_l k ux k₂
  obtain_dep ⟨o,out,hit,sound,one⟩ := ask k₃ (show Rd_quad_d g₃ u a (v 0) s from ⟨g₁,t₁,g₂,t₂,t₃⟩) ha iw
  have pv := comp (pack (code (pad vs t₁) t₂) t₃) out
  have ox := (pv.mem_l t.trans).2.2
  obtain_dep ⟨f₀,fill,ff⟩ := senv_fill_exists_l I Z sn ux (ω := ω)
  have read (y : N.Domain) : Ssk_wit_d I ω c X u a (v 0) s y.val ↔ Formula.satisfies (ρ.push y) φ := by
    obtain_dep ⟨h,upd,hf⟩ := senv_update_exists_l I Z ff iw y.property
    refine (ssk_wit_decode_l I Z.1 bw sn fill upd).trans (compile.sat_l I Z ha.1 hs t.trans hf (ρ.push y) ?_)
    refine Fin.cases ((upd.2 _ _).mpr (.inl ⟨rfl,rfl⟩)) ?_
    intro i
    exact (upd.2 _ _).mpr (.inr ⟨fun eq => Fin.succ_ne_zero i (inj eq),
      (fill.2 _ _).mpr ⟨num_mem_l Z.1 hw (num i.succ),.inl ⟨vb _,args i.succ⟩⟩⟩)
  have ex : (∃ y, M.mem y o) ↔ ∃ y, Formula.satisfies (ρ.push y) φ := by
    refine hit.trans ⟨fun ⟨y,yx,h⟩ => ⟨⟨y,yx⟩,(read ⟨y,yx⟩).mp h⟩,?_⟩
    exact fun ⟨y,h⟩ => ⟨y.val,y.property,(read y).mpr h⟩
  refine ⟨(g.unfold_l.2.1.pos_l Z t g.functions_l.1 pv).trans ex,fun yes => ?_⟩
  obtain_dep ⟨y,yo⟩ := ex.mpr yes
  let a' : N.Domain := ⟨y,t.trans _ ox _ yo⟩
  have single : M.IsSingletonOf o y := by
    intro z'
    refine ⟨fun zo => ?_,fun eq => eq.symm ▸ yo⟩
    exact one z' zo y yo
  exact ⟨a',un pv (ra_unwrap_l single),(read a').mp (sound y yo)⟩

end YesMetaZFC.SetTheory.InnerModel
