import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.Supremum
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.Block

/-! # 常值图在作用次数以上一级的初等性
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d P i x y a b r A n z t h H F : M.Domain}
variable {q p u v w β E B J L Q T U W G N ξ ρ τ j₁ ν θ : M.Domain}
variable {K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {kind : Ru_kind M}
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j kind)
include Z act

/-- 已在源中的完整表，即使其查询界不低于投射，也随常值图正确取像。 -/
theoremₛ Eu_action_d.table_image_l (keep : Eu_preserve_d ω d L F J A θ E)
    (it : M.mem i θ) (ia : Rd_entry_d i a j) (xy : Rd_entry_d x y j)
    (tT : Rd_entry_d t T j) (hit : Rth_at_d A i x t) : Rth_at_d E a y T := by
  have uq := act.quot
  haveₛ⟨p,pa,cp⟩ := act.diagonal ia
  haveₛ⟨q,qy,cq⟩ := act.diagonal xy
  haveₛ⟨r,rt,cr⟩ := act.diagonal tT
  have node {h z} (hz : Rd_entry_d h z J) := (uq.raw.node h).mp (uq.collapse.function.bound_l hz).1
  refine keep _ _ _ _ _ _ pa qy rt (eu_hit_l.mpr (uq.measures.all_l Z uq.source.omega ?_))
  intro e fe u v w pu qv rw
  obtain rfl := (node pa).unique_l k fe pu (cp e fe)
  obtain rfl := (node qy).unique_l k fe qv (cq e fe)
  obtain rfl := (node rt).unique_l k fe rw (cr e fe)
  exact ⟨it,hit⟩

variable (top : Ru_top_d k ω c X θ d n A ρ kind) (dst : Rth_level_d k ω b Y β n E τ)
    (keep : Eu_preserve_d ω d L F J A θ E) (img : Ra_image_union_d j ρ ν)
include top dst keep img
variable {l : Nat} {φ : Formula 1 (l+3)} (s1 : Pr_sigma1_d φ) (cl : φ.FreeClosed)
include s1 cl

/-- 比作用次数多一级时，目标的真见证仍可取回源的一整个正条件。
反向并不在本引理的结论中。 -/
theoremₛ Eu_action_d.sup_down_l {ps v : Fin l → M.Domain}
    (vals : ∀ i, Rd_entry_d (ps i) (v i) J) (yes : Rg_block_d act.quot.target E ν φ v) :
    Eu_true_d ω d L F ps (Rg_block_d act.quot.source.model A ρ φ) := by
  have uq := act.quot
  obtain ⟨T,ty,x,xy,a,ay,ok,av,hit⟩ := yes
  haveₛ⟨p,np,pa⟩ := uq.collapse.onto _ ay
  haveₛ⟨q,nq,qx⟩ := uq.collapse.onto _ xy
  haveₛ⟨r,W,nr,rw,tab,low⟩ := act.sup_table_l Z top keep img av pa qx
  have rt : Rd_entry_d r T J := (show W = T from dst.single_l tab hit) ▸ rw
  have point := (uq.sat_l Z s1 cl (ps := Fin.cases p (Fin.cases q (Fin.cases r ps)))
    (v := Fin.cases a (Fin.cases x (Fin.cases T v))) (Fin.cases pa (Fin.cases qx (Fin.cases rt vals)))).mp ok
  have both := (eu_hit_l.mp low).and_l Z uq.measures uq.source.omega point
  refine both.mono_l fun e fe h u eval => ?_
  haveₛ⟨i,ix,pi,_⟩ := ((uq.raw.node _).mp np).value_l k fe
  haveₛ⟨y,yx,qy,_⟩ := ((uq.raw.node _).mp nq).value_l k fe
  haveₛ⟨t,tx,rt',_⟩ := nr.value_l k fe
  exact ⟨t,tx,y,yx,i,ix,h.2 (Fin.cases i (Fin.cases y (Fin.cases t u)))
    (Fin.cases pi (Fin.cases qy (Fin.cases rt' eval))),h.1 i y t pi qy rt'⟩

/-- 常值实参的存在块多保持一级，目标侧使用末行投射以下逐点像的上确界。 -/
theoremₛ Eu_action_d.sup_block_l {v w : Fin l → M.Domain} (val : ∀ i, Rd_entry_d (v i) (w i) j) :
    Rg_block_d act.quot.source.model A ρ φ v ↔ Rg_block_d act.quot.target E ν φ w := by
  have uq := act.quot
  have fn := act.elementary.inject.1
  constructor
  · rintro ⟨t,tx,x,xx,i,ix,⟨ξ,match',yes⟩,ir,hit⟩
    haveₛ⟨a,ay,ia⟩ := fn.2.2 _ ix
    haveₛ⟨y,yy,xy⟩ := fn.2.2 _ xx
    haveₛ⟨T,ty,tT⟩ := fn.2.2 _ tx
    haveₛ⟨_,_,oa,lx,_⟩ := uq.order
    have ot := (top.height.nonempty_limit_l Z oa lx ix).1
    have it := top.layer.theory.unfold_l.2.1.sub_l ot _ ir
    haveₛ⟨_,_,other,step⟩ := act.sup_l Z top
    have av := (img _).mpr ((other _).mp (step _ _ ir ia))
    refine ⟨T,ty,y,yy,a,ay,?_,av,act.table_image_l Z keep it ia xy tT hit⟩
    let N := smdl_structure_l I (R := S) uq.target.1.2.1
    let u : Fin (l+3) → M.Domain := Fin.cases a (Fin.cases y (Fin.cases T w))
    have images : ∀ j', Rd_entry_d (ξ.bound j').val (u j') j := by
      intro j'
      rw [match']
      exact (show ∀ j₁, Rd_entry_d (Fin.cases i (Fin.cases x (Fin.cases t v)) j₁) (u j₁) j from
        Fin.cases ia (Fin.cases xy (Fin.cases tT val))) j'
    let η : Env N (l+3) := ⟨fun j => ⟨u j,fn.output_mem_of_pairMember (images j)⟩,fun _ => ⟨a,ay⟩⟩
    exact ⟨η,fun _ => rfl,(act.elementary.source φ cl s1 ξ η images).mp yes⟩
  intro yes
  haveₛ⟨ps,names⟩ := ew_tuple_l fun i => act.diagonal (val i)
  have point := act.sup_down_l Z top dst keep img s1 cl (ps := ps) (fun i => (names i).1) yes
  haveₛ⟨e,fe,ok⟩ := Ew_big_d.point_l Z uq.measures point
  exact ok v (fun i => (names i).2 e fe)

end YesMetaZFC.SetTheory.LargeCardinal
