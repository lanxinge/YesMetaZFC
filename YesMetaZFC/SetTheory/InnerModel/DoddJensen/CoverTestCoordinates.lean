import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverTestTarget

/-! # 扩大支撑，加入任意一个坍塌层参数

先选新参数的一个代表，再把新旧坐标投到同一个坐标。只在投影落回旧
定义域时比较两组取值。这些行包含旧坐标上任一命中表的原像。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {R η L a X N r Ξ : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (t : Dj_collapse_m k R η L a X N r Ξ) (s : Dj_site_m t)
  {f x y p : M.Domain}

variable {t} in
theoremₛ Dj_site_m.inside_l {i} (iv : M.mem i s.v) : M.mem i X :=
  ja_value_trans_l (ZF.models_kpi_l Z) t.family.level _ (t.family.inside _ s.low) _ iv

theoremₛ Dj_collapse_m.value_l (out : Dj_output_d t.F t.B f s.ξ y) : M.mem y t.U :=
  out.elim fun _ b => (t.iso.function.bound_l b.2).2

/-- 两个低支撑及其代表之间的重标方程。 -/
defₛ Dj_collapse_m.projects {l : M.Models KP} (t : Dj_collapse_m l R η L a X N r Ξ) (s u : Dj_site_m t) (p : M.Domain) : Prop :=
  Dj_proj_d u.v r u.ξ s.ξ p ∧ ∀ ⦃f y⦄, M.mem f s.W → Dj_output_d t.F t.B f s.ξ y →
    ∃ g, M.mem g u.W ∧ Dj_output_d t.F t.B g u.ξ y ∧
      ∀ i l, Rd_entry_d i l p → M.mem l s.v → ∀ z, Rd_entry_d i z g → Rd_entry_d l z f

theoremₛ Dj_collapse_m.add_l (yu : M.mem y t.U) :
    ∃ u : Dj_site_m t, ∃ p g, t.projects s u p ∧ M.mem g u.W ∧ Dj_output_d t.F t.B g u.ξ y := by
  obtain_dep ⟨b,bd,by'⟩ := t.iso.onto y yu
  obtain_dep ⟨z,zb⟩ := t.quotient.onto b bd
  obtain_dep ⟨v,ve,lv,sv,zv⟩ := t.family.two_l Z s.low z.low
  obtain_dep ⟨δ,W,w⟩ := t.family.window ve lv
  have od : M.IsOrdinal δ := by transferₛ from lv.1 via w.delta using [w.move] reading KP.ord0_sat_l
  have lt : M.mem s.δ δ := by transferₛ from sv via w.delta using [s.win.move,w.move] reading Formula.satisfies_mem_iff
  have gt : M.mem z.image δ := by transferₛ from zv via w.delta using [z.move,w.move] reading Formula.satisfies_mem_iff
  obtain_dep ⟨ξ,p,q,xd,left,right,cp,cq⟩ := w.project (od.transitive _ lt _ s.coord) (od.transitive _ gt _ z.index)
  obtain_dep ⟨g,gw,gz,_⟩ := t.quotient.reindex_l Z w ve lv xd zv right cq zb
  let u : Dj_site_m t := ⟨v,δ,W,ξ,ve,lv,w,xd⟩
  refine ⟨u,p,g,⟨left,?_⟩,gw,b,gz,by'⟩
  rintro f x fw ⟨d,fd,dx⟩
  let a := s.win.term_l Z (⟨f,s.ξ,fw,s.coord⟩ : Dj_term_m s.W s.δ) s.low
  obtain_dep ⟨l,lw,ld,eq⟩ := t.quotient.reindex_l Z w ve lv xd (x := a) sv left cp fd
  exact ⟨l,lw,⟨d,ld,dx⟩,eq⟩

theoremₛ Dj_collapse_m.delta_l {n} {φ : Formula 1 n} (hd : φ.IsDelta0) (cl : φ.FreeClosed)
    (f : Fin n → M.Domain) (fw : ∀ j, M.mem (f j) s.W) (ρ : Env M n)
    (out : ∀ j, Dj_output_d t.F t.B (f j) s.ξ (ρ.bound j)) :
    Dj_at_seed_d r s.ξ fun i => ∀ e : Fin n → M.Domain, (∀ j, Rd_entry_d i (e j) (f j)) →
      (Formula.satisfies (⟨e,fun _ => i⟩ : Env M n) φ ↔ Formula.satisfies ρ φ) := by
  obtain_dep ⟨b,rows⟩ := dj_fin_rows_l out
  obtain_dep ⟨u,ud⟩ := t.quotient.model.2.1
  let σ : Env (smdl_structure_l I (R := t.E) t.quotient.model.2.1) n :=
    ⟨fun j => ⟨b j,(t.iso.function.bound_l (rows j).2).1⟩,fun _ => ⟨u,ud⟩⟩
  have raw := t.quotient.los_l Z t.family hd cl s.win s.low s.ξ s.coord f fw σ (fun j => (rows j).1)
  have iso := wc_collapse_delta_l Z t.quotient.model t.iso hd cl σ ρ (fun j => (rows j).2)
  exact raw.mono_l fun i h e he => (h e he).trans iso

/-- 在一个共同的坐标上加入一整族旧实参的重标。 -/
theoremₛ Dj_collapse_m.projects.args_l {u : Dj_site_m t} (pr : t.projects s u p)
    {n} {f b : Fin n → M.Domain} (fw : ∀ j, M.mem (f j) s.W)
    (out : ∀ j, Dj_output_d t.F t.B (f j) s.ξ (b j)) :
    ∃ g : Fin n → M.Domain, (∀ j, M.mem (g j) u.W) ∧
      (∀ j, Dj_output_d t.F t.B (g j) u.ξ (b j)) ∧ ∀ i l, Rd_entry_d i l p → M.mem l s.v →
        ∀ j z, Rd_entry_d i z (g j) → Rd_entry_d l z (f j) := by
  obtain_dep ⟨g,row⟩ := dj_fin_rows_l fun j => pr.2 (fw j) (out j)
  exact ⟨g,fun j => (row j).1,fun j => (row j).2.1,fun i l il lv j => (row j).2.2 i l il lv⟩

namespace Dj_collapse_m

theoremₛ ne_l : ∃ x, M.mem x t.U := by
  obtain_dep ⟨i,id⟩ := t.quotient.model.2.1
  obtain_dep ⟨x,xu,_⟩ := t.iso.function.2.1 i id
  exact ⟨x,xu⟩

variable {n : Nat}

theoremₛ tuple_l (b : Fin n → M.Domain) (inside : ∀ j, M.mem (b j) t.U) :
    ∃ s : Dj_site_m t, ∃ f : Fin n → M.Domain, (∀ j, M.mem (f j) s.W) ∧
      ∀ j, Dj_output_d t.F t.B (f j) s.ξ (b j) := by
  induction n with
  | zero =>
    obtain_dep ⟨_,xu⟩ := t.ne_l Z
    obtain_dep ⟨s,_⟩ := t.onto_l Z xu
    exact ⟨s,Fin.elim0,fun i => i.elim0,fun i => i.elim0⟩
  | succ n ih =>
    obtain_dep ⟨s,f,fw,rows⟩ := ih (fun i => b i.succ) (fun i => inside i.succ)
    obtain_dep ⟨u,p,g,proj,gu,gb⟩ := t.add_l Z s (inside 0)
    obtain_dep ⟨l,lu,lb,_⟩ := proj.args_l Z t s fw rows
    exact ⟨u,Fin.cases g l,Fin.cases gu lu,Fin.cases gb lb⟩

end Dj_collapse_m
end YesMetaZFC.SetTheory.InnerModel
