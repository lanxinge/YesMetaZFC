import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveFamily

/-! # 商上的活动谓词

用命中低表的代表定义目标谓词。若同一点有相反判定，两个命中集的
笛卡尔积在源端避开等号表，在目标端却命中等号表。这只需有界初等性。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} {R η L a X N r Ξ A F B V y : M.Domain}

private set_predicate Dj_avoid_d / dj_avoid_m (S T E) in M :=
  ⟪∀ i ∈ S, ∀ j ∈ T, ¬ rd_entry0_sat_l(i,j,E)⟫

private theoremₛ dj_avoid_delta_l {n} (S T E : Term n) : (dj_avoid_m S T E).IsDelta0 :=
  .forallMem _ (.forallMem _ (.neg (rd_entry0_delta_l ..)))

variable (e : Extensional M) in
set_predicate Dj_pred_image_d / dj_pred_image_m (η X Ξ r F B A V) in M using e :=
  ⟪∀ y, y ∈ V ↔ ∃ v ∈ η, ∃ δ, rd_entry0_sat_l(v,δ,r) ∧ ∃ f ∈ Ξ, ∃ ξ ∈ δ,
    Fn0_d(v,X,f) ∧ Dj_output_d(F,B,f,ξ,y) ∧
    ∃ S T, rd_entry0_sat_l(S,T,r) ∧ ξ ∈ T ∧ ∀ i ∈ S, ∀ x, rd_entry0_sat_l(i,x,f) → x ∈ A⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "Rep" => Dj_gap_term_m η X Ξ r
variable (t : Dj_collapse_m k R η L a X N r Ξ)
include t

theoremₛ Dj_collapse_m.pred_image_l (A : M.Domain) :
    ∃ V, Dj_pred_image_d η X Ξ r t.F t.B A V := by
  let U := t.U
  let F := t.F
  let B := t.B
  obtainₛ V,cut := ⟪y ∈ U | ∃ v ∈ η, ∃ δ, rd_entry0_sat_l(v,δ,r) ∧ ∃ f ∈ Ξ, ∃ ξ ∈ δ,
    Fn0_d(v,X,f) ∧ Dj_output_d(F,B,f,ξ,y) ∧
    ∃ S T, rd_entry0_sat_l(S,T,r) ∧ ξ ∈ T ∧ ∀ i ∈ S, ∀ x, rd_entry0_sat_l(i,x,f) → x ∈ A⟫
  refine ⟨V,fun y => (cut y).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨_,_,_,_,_,_,_,_,_,⟨_,_,by'⟩,_⟩
  exact (t.iso.function.bound_l by').2

namespace Dj_pred_image_d
variable (h : Dj_pred_image_d η X Ξ r t.F t.B A V)
include h

theoremₛ sub_l : M.MemberSubset V t.U := by
  intro y yv
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,⟨_,_,by'⟩,_⟩ := (h y).mp yv
  exact (t.iso.function.bound_l by').2

theoremₛ positive_l (x : Rep) (xy : Dj_output_d t.F t.B x.fn x.pt y)
    (hit : Dj_at_seed_d r x.pt fun i => ∀ u, Rd_entry_d i u x.fn → M.mem u A) : M.mem y V :=
  (h y).mpr ⟨x.dom,x.low,x.image,x.move,x.fn,x.member,x.pt,x.index,x.graph,xy,hit⟩

theoremₛ negative_l (x : Rep) (xy : Dj_output_d t.F t.B x.fn x.pt y)
    (miss : Dj_at_seed_d r x.pt fun i => ∀ u, Rd_entry_d i u x.fn → ¬ M.mem u A) : ¬ M.mem y V := by
  intro yv
  obtain_dep ⟨v,ve,δ,vd,f,fa,ξ,xd,fn,⟨c,fc,cy⟩,T,T',tt,xt,yes⟩ := (h y).mp yv
  let z : Rep := ⟨v,δ,f,ξ,ve,vd,xd,fa,fn⟩
  obtain_dep ⟨b,xb,by'⟩ := xy
  have eq := t.iso.injective b (t.iso.function.bound_l by').1 c (t.iso.function.bound_l cy).1
    y (t.iso.function.bound_l by').2 by' cy
  obtain_dep ⟨E,E',ee,hit,read⟩ := (t.quotient.equal (x := x) (y := z) xb fc).mp eq
  obtain_dep ⟨S,S',ss,xs,no⟩ := miss
  have avoid : Dj_avoid_d S T E := by
    intro i is' j jt ij
    obtain_dep ⟨u,w,iu,jw,uw⟩ := read ij
    exact no i is' u iu (uw.symm ▸ yes j jt w jw)
  have away : Dj_avoid_d S' T' E' := by
    transferₛ from avoid via t.family.delta using [ss,tt,ee,dj_avoid_delta_l]
  exact away _ xs _ xt hit

theoremₛ truth_l (s : Dj_site_m t) {f} (fw : M.mem f s.W) (out : Dj_output_d t.F t.B f s.ξ y)
    {S} (sl : M.mem S L)
    (read : ∀ i, M.mem i S ↔ M.mem i s.v ∧ ∀ x, Rd_entry_d i x f → M.mem x A) :
    Dj_at_seed_d r s.ξ (fun i => ∀ x, Rd_entry_d i x f → (M.mem x A ↔ M.mem y V)) := by
  let a := s.win.term_l Z (⟨f,s.ξ,fw,s.coord⟩ : Dj_term_m s.W s.δ) s.low
  rcases s.win.dichotomy_l Z s.coord sl read with hit | miss
  · have yv := h.positive_l Z t a out hit
    exact hit.mono_l fun i hi x ix => iff_of_true (hi x ix) yv
  · have no := miss.mono_l (Q := fun i => ∀ x, Rd_entry_d i x f → ¬ M.mem x A) (by
      intro i n x ix xa
      exact n fun z iz => (fn0_function_l k (s.win.functions _ fw)).1.2 i _ _ ix iz ▸ xa)
    have yv := h.negative_l Z t a out no
    exact no.mono_l fun i hi x ix => iff_of_false (hi x ix) yv

end Dj_pred_image_d
end YesMetaZFC.SetTheory.InnerModel
