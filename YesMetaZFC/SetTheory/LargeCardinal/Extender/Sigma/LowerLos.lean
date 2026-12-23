import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.LowerInduction

/-! # 高次商的低级真值与常值图初等性
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d P i x y a b A n z t H D F u : M.Domain}
variable {v w β m u' E B J L Q T U G ρ σ ν θ K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j (.step θ m D σ))
include Z act
variable (ht : Ra_height_d β Y) (lev : Rth_level_d k ω c X θ n A ρ)
    (dst : Rth_level_d k ω b Y β n E ν)
include ht lev dst

/-- 投射以下带界的整表关系与不带界的整表保持同时可用。 -/
theoremₛ Eu_action_d.row_l (nm : M.MemberSubset n m) :
    Eu_image_d ω X Y d L F J j ρ ν ∧ Eu_preserve_d ω d L F J A ρ E := by
  have uq := act.quot
  haveₛ⟨_,_,oa,lx,_⟩ := uq.order
  haveₛ⟨x,xx⟩ := uq.source.model.1.2.1
  have ot := (uq.source.ready.1.nonempty_limit_l Z oa lx xx).1
  have keep := act.preserve_l Z ht lev nm dst
  exact ⟨act.projection_image_l Z ht lev nm dst keep,keep.restrict_l (lev.unfold_l.2.1.sub_l ot)⟩

variable {l : Nat} {φ : Formula 1 (l+3)} (s1 : Pr_sigma1_d φ) (cl : φ.FreeClosed)
include s1 cl

/-- 在所有严格低级，完整 Łoś 定理允许任意目标参数。 -/
theoremₛ Eu_action_d.lower_los_l (lt : M.mem n m) {ps v : Fin l → M.Domain}
    (vals : ∀ i, Rd_entry_d (ps i) (v i) J) :
    Rg_block_d act.quot.target E ν φ v ↔ Eu_true_d ω d L F ps (Rg_block_d act.quot.source.model A ρ φ) := by
  have om := act.quot.source.omega.members_areOrdinals k _ act.quot.source.ready.2.layer.theory.unfold_l.1
  haveₛ⟨img,keep⟩ := act.row_l Z ht lev dst (om.transitive _ lt)
  exact act.quot.block_los_l Z lev dst img keep s1 cl (.inl lt) vals

/-- 一直到作用次数本身，常值图都双向保持整个存在块。
取回方向允许使用任意目标见证，推前方向使用源见证的常值名字。 -/
theoremₛ Eu_action_d.elementary_l (nm : M.MemberSubset n m) {v w : Fin l → M.Domain}
    (val : ∀ i, Rd_entry_d (v i) (w i) j) :
    Rg_block_d act.quot.source.model A ρ φ v ↔ Rg_block_d act.quot.target E ν φ w := by
  have uq := act.quot
  haveₛ⟨img,keep⟩ := act.row_l Z ht lev dst nm
  haveₛ⟨ps,names⟩ := ew_tuple_l fun i => act.diagonal (val i)
  have vals i := (names i).1
  constructor
  · rintro ⟨t,tx,x,xx,i,ix,good⟩
    have fn := act.elementary.inject.1
    haveₛ⟨a,ay,ia⟩ := fn.2.2 _ ix
    haveₛ⟨y,yy,xy⟩ := fn.2.2 _ xx
    haveₛ⟨T,ty,tt⟩ := fn.2.2 _ tx
    let u : Fin (l+3) → M.Domain := Fin.cases i (Fin.cases x (Fin.cases t v))
    let z : Fin (l+3) → M.Domain := Fin.cases a (Fin.cases y (Fin.cases T w))
    have map : ∀ i, Rd_entry_d (u i) (z i) j := Fin.cases ia (Fin.cases xy (Fin.cases tt val))
    haveₛ⟨qs,row⟩ := ew_tuple_l fun i => act.diagonal (map i)
    refine ⟨T,ty,y,yy,a,ay,(uq.case_iff_l Z lev nm dst img keep s1 cl
      (ps := qs) (v := z) (fun i => (row i).1)).mpr ?_⟩
    refine uq.measures.all_l Z uq.source.omega fun e fe u' read => ?_
    have node i := (uq.raw.node _).mp (uq.collapse.function.bound_l (row i).1).1
    have eq : u = u' := funext fun i => (node i).unique_l k fe ((row i).2 e fe) (read i)
    exact eq ▸ (show Rg_case_d uq.source.model A ρ φ u from good)
  intro yes
  have down := uq.lower_block_l Z lev nm dst img keep s1 cl vals yes
  haveₛ⟨e,fe,hit⟩ := Ew_big_d.point_l Z uq.measures down
  exact hit v (fun i => (names i).2 e fe)

end YesMetaZFC.SetTheory.LargeCardinal
