import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaDiagram

/-! # 名字域及边的读法

先用两个正查询的差定义名字域。此后每一端只有一个值，
所以第三个正查询精确给出原结构的关系，包括对角线上的谓词位。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}
variable {C E L N d f g h l : M.Domain}
variable {e e' x' y' f' g' u' v' p' q' t' r' : M.Domain}

variable (l : M.Models KP) in
set_predicate Rnm_diagram_d / rnm_diagram_m (U X B p E) in M using l,l.1 :=
  ⟪∀ w, w ∈ E ↔ w ∈ U ∧ Rnm_cell_d(X,B,p,w)⟫

def Rnm_answer_d (E t a b : M.Domain) : Prop :=
  ∃ w, M.mem w E ∧ Rd_triple_d w t a b

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

theoremₛ Rth_base_d.diagram_l (hw : M.IsOmega ω) (hs : Spred_d I c X B R)
    (lim : M.IsLimitOrdinal ν) (lu : Ja_value_d A ν U) (ht : Ra_height_d ν U)
    (kn : M.mem κ ν) (num : Ra_local_size_d κ ν U)
    (ux : M.MemberSubset U X) (old : ∀ W, M.mem W X → M.MemberSubset W κ → M.mem W U)
    (tr : M.TransitiveSet X) (cl : Rd_closed_d X)
    (base : Rth_base_d k ω c X θ D) (full : Rth_full_d X D κ) (px : M.mem p X) :
    ∃ E, Rnm_diagram_d k U X B p E ∧ Ra_closed_d E U := by
  obtainₛ E,diag := ⟪w ∈ U | Rnm_cell_d(X,B,p,w)⟫
  obtain ⟨_,pr,hc,read⟩ := rnm_cell_formula_l Z hs tr
  exact ⟨E,diag,base.trace_l Z hw hs (Φ := fun w p => Rnm_cell_d k X B p w) pr hc read
    lim lu ht kn num ux old tr cl full px (fun w wu => (diag w).trans (and_iff_right wu))⟩

variable {l : M.Models KP} (cu : Rd_closed_d U) (ux : M.MemberSubset U X)
    (diag : Rnm_diagram_d l U X B p E)
include cu ux diag

theoremₛ Rnm_diagram_d.answer_l (tu : M.mem t U) (au : M.mem a U) (bu : M.mem b U) :
    Rnm_answer_d E t a b ↔ ∃ y, M.mem y X ∧ ∃ z, M.mem z X ∧ Rnm_test_d B t y z ∧
      Rnm_value_d l X B p a y ∧ Rnm_value_d l X B p b z := by
  constructor
  · rintro ⟨w,we,code⟩
    obtain_dep ⟨_,_,_,_,_,_,_,tag,yes⟩ := (diag w).mp we
    obtain ⟨rfl,rfl,rfl⟩ := code.unique_l tag
    exact yes
  · intro h
    obtain_dep ⟨w,tag⟩ := pc_triple_exists_l l t a b
    have wu := cu .triple t a b tu au bu w (rd_triple_value_l l.1 tag)
    exact ⟨w,(diag w).mpr ⟨wu,t,ux _ tu,a,ux _ au,b,ux _ bu,tag,h⟩,tag⟩

theoremₛ Rnm_diagram_d.domain_l (tu : M.mem t U) (zero : Num_d 0 t) (su : M.mem s U)
    (one : Num_d 1 s) (au : M.mem a U) :
    (Rnm_answer_d E t a a ∧ ¬ Rnm_answer_d E s a a) ↔ ∃ y, M.mem y X ∧ Rnm_name_d l X B p a y := by
  rw [diag.answer_l cu ux tu au au,diag.answer_l cu ux su au au]
  constructor
  · rintro ⟨⟨y,yx,_,_,_,val,_⟩,no⟩
    refine ⟨y,yx,val,fun z zx h => Classical.byContradiction fun ne => ?_⟩
    exact no ⟨z,zx,y,yx,.inr (.inl ⟨one,ne⟩),h,val⟩
  · rintro ⟨y,yx,h⟩
    refine ⟨⟨y,yx,y,yx,.inl zero,h.1,h.1⟩,?_⟩
    rintro ⟨z,zx,v,vx,test,hz,hv⟩
    rcases test with n | ⟨_,ne⟩ | ⟨n,_⟩
    · cases num_injective_l l n one
    · exact ne ((h.2 z zx hz).trans (h.2 v vx hv).symm)
    · cases num_injective_l l n one

theoremₛ Rnm_diagram_d.edge_l (tu : M.mem t U) (two : Num_d 2 t)
    (au : M.mem a U) (bu : M.mem b U) (yx : M.mem y X) (zx : M.mem z X)
    (hy : Rnm_name_d l X B p a y) (hz : Rnm_name_d l X B p b z) :
    Rnm_answer_d E t a b ↔ M.mem y z ∨ y = z ∧ M.mem y B := by
  rw [diag.answer_l cu ux tu au bu]
  refine ⟨?_,fun yes => ⟨y,yx,z,zx,.inr (.inr ⟨two,yes⟩),hy.1,hz.1⟩⟩
  rintro ⟨u,uX,v,vX,test,hu,hv⟩
  rcases test with n | ⟨n,_⟩ | ⟨_,yes⟩
  · cases num_injective_l l n two
  · cases num_injective_l l n two
  · exact hy.2 _ uX hu ▸ hz.2 _ vX hv ▸ yes

end YesMetaZFC.SetTheory.InnerModel
