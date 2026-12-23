import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.SecondDomain
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSecondBlock

/-! # 正次数商上的第二级反射
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d P i x y a b r n z t h H F q : M.Domain}
variable {p B J L Q T U W G ξ ζ σ ν K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {kind : Ru_kind M}
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j kind)
include Z act
variable (pr : Ra_pr1_d k ω c X σ) (cut : Eu_cut_d ω X Y d L F J j σ ν kind)
include pr cut
local_alias "M₁" => smdl_structure_l I (R := R) act.quot.source.model.1.2.1
local_alias "M₂" => smdl_structure_l I (R := S) act.quot.target.1.2.1
variable {n : Nat} {φ : Formula 1 (n+3)} (s1 : Pr_sigma1_d φ) (cl : φ.FreeClosed)
include s1 cl

/-- 任意商参数上的第二级真例给出一整块正条件。
在该条件的每个取值点上，理论三元组和矩阵同时成立。 -/
theoremₛ Eu_action_d.block_down_l {ps : Fin n → M.Domain} {η : Env M₂ n}
    (val : ∀ i, Rd_entry_d (ps i) (η.bound i).val J)
    (yes : Rth_block_d k act.quot.target ω ν η φ) :
    Ew_big_d ω d L F (fun e => ∀ ρ : Env M₁ n,
      Ew_env_d d L ps e (pr_env_l I (hs := act.quot.source.model) ρ) →
        Rth_block_d k act.quot.source.model ω σ ρ φ) := by
  have uq := act.quot
  haveₛ⟨a,y,T,av,tab,ok⟩ := yes
  haveₛ⟨p,_,pa⟩ := uq.collapse.onto _ a.property
  haveₛ⟨q,_,qy⟩ := uq.collapse.onto _ y.property
  haveₛ⟨r,W,rw,mat,tables⟩ := act.cut_table_l Z pr cut av pa qy
  have rt : Rd_entry_d r T.val J := mat.unique_l k tab ▸ rw
  let qs : Fin (n+3) → M.Domain := Fin.cases p (Fin.cases q (Fin.cases r ps))
  let ξ := ((η.push T).push y).push a
  have vals : ∀ i, Rd_entry_d (qs i) (ξ.bound i).val J :=
    Fin.cases pa (Fin.cases qy (Fin.cases rt val))
  have both := tables.and_l Z uq.measures uq.source.omega (uq.agree_l Z vals s1 cl)
  refine both.mono_l fun e fe h ρ env => ?_
  have node {p z} (pz : Rd_entry_d p z J) := (uq.raw.node p).mp (uq.collapse.function.bound_l pz).1
  haveₛ⟨i,ix,pi,_⟩ := (node pa).value_l k fe
  haveₛ⟨x,xx,qx,_⟩ := (node qy).value_l k fe
  haveₛ⟨t,tx,rt',_⟩ := (node rt).value_l k fe
  haveₛ⟨low,hit⟩ := h.1 i x t pi qx rt'
  let ζ := ((ρ.push ⟨t,tx⟩).push ⟨x,xx⟩).push ⟨i,ix⟩
  exact ⟨⟨i,ix⟩,⟨x,xx⟩,⟨t,tx⟩,low,hit,(h.2 ζ (Fin.cases pi (Fin.cases qx (Fin.cases rt' env)))).mp ok⟩

/-- 常值参数下两个方向都成立。正向只需送出原见证，反向在正条件上取一点。 -/
theoremₛ Eu_action_d.block_l (ρ : Env M₁ n) (η : Env M₂ n)
    (val : ∀ i, Rd_entry_d (ρ.bound i).val (η.bound i).val j) :
    Rth_block_d k act.quot.source.model ω σ ρ φ ↔ Rth_block_d k act.quot.target ω ν η φ := by
  have fn := act.elementary.inject.1
  constructor
  · rintro ⟨i,x,t,is',tab,ok⟩
    haveₛ⟨a,ay,ia⟩ := fn.2.2 _ i.property
    haveₛ⟨y,yy,xy⟩ := fn.2.2 _ x.property
    haveₛ⟨T,ty,tt⟩ := fn.2.2 _ t.property
    refine ⟨⟨a,ay⟩,⟨y,yy⟩,⟨T,ty⟩,act.cut_image_l Z pr cut is' ia,(act.table_iff_l Z ia xy tt).mp tab,?_⟩
    exact (act.elementary.source φ cl s1 _ _ (Fin.cases ia (Fin.cases xy (Fin.cases tt val)))).mp ok
  intro yes
  haveₛ⟨ps,names⟩ := ew_tuple_l fun i => act.diagonal (val i)
  have down := act.block_down_l Z pr cut s1 cl (ps := ps) (fun i => (names i).1) yes
  haveₛ⟨e,fe,h⟩ := down.point_l Z act.quot.measures
  exact h ρ (fun i => (names i).2 e fe)

end YesMetaZFC.SetTheory.LargeCardinal
