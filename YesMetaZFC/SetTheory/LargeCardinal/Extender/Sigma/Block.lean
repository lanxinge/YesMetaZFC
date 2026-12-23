import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.TableTransfer
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.HigherWitness

/-! # 低级理论上存在块的 Łoś 等价
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d P i x y a b r A n t h H D F : M.Domain}
variable {q p v w β m E B J L Q T U G N ρ σ ν θ K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
section
variable {kind : Ru_kind M} (uq : Eu_quot_d k ω c X B R d H P L F G Q Y J b U S kind)
include Z uq

theoremₛ Eu_quot_d.sat_l {l : Nat} {ps v : Fin l → M.Domain} {φ : Formula 1 l}
    (s1 : Pr_sigma1_d φ) (cl : φ.FreeClosed) (vals : ∀ i, Rd_entry_d (ps i) (v i) J) :
    Rs_sat_d uq.target φ v ↔ Eu_true_d ω d L F ps (Rs_sat_d uq.source.model φ) := by
  haveₛ⟨y,yy⟩ := uq.target.1.2.1
  let N := smdl_structure_l I (R := S) uq.target.1.2.1
  let η : Env N l := ⟨fun i => ⟨v i,(uq.collapse.function.bound_l (vals i)).2⟩,fun _ => ⟨y,yy⟩⟩
  exact (rs_sat_iff_l uq.target cl η).trans (uq.los_l Z (η := η) vals s1 cl)

end

variable (uq : Eu_quot_d k ω c X B R d H P L F G Q Y J b U S (.step θ m D σ))
include Z uq
variable (lev : Rth_level_d k ω c X θ n A ρ) (nm : M.MemberSubset n m)
    (dst : Rth_level_d k ω b Y β n E ν)
    (img : Eu_image_d ω X Y d L F J j ρ ν) (keep : Eu_preserve_d ω d L F J A ρ E)
    {l : Nat} {φ : Formula 1 (l+3)} (s1 : Pr_sigma1_d φ) (cl : φ.FreeClosed)
include lev nm dst img keep s1 cl

/-- 固定一份见证后只剩下低级整表判定和一级真值两项。
任意名字的三个首坐标都能在同一个正条件上检验。 -/
theoremₛ Eu_quot_d.case_iff_l {ps v : Fin (l+3) → M.Domain}
    (vals : ∀ i, Rd_entry_d (ps i) (v i) J) :
    Rg_case_d uq.target E ν φ v ↔ Eu_true_d ω d L F ps (Rg_case_d uq.source.model A ρ φ) := by
  have mat := uq.sat_l Z s1 cl vals
  have hit := (uq.hit_iff_l Z lev nm dst img keep (vals 0) (vals 1) (vals 2)).trans eu_hit_l
  constructor
  · rintro ⟨ok,yes⟩
    have both := Ew_big_d.and_l Z uq.measures uq.source.omega (mat.mp ok) (hit.mp yes)
    exact both.mono_l fun _ _ h w eval => ⟨h.1 w eval,h.2 _ _ _ (eval 0) (eval 1) (eval 2)⟩
  intro yes
  refine ⟨mat.mpr (Ew_big_d.mono_l yes fun _ _ h w eval => (h w eval).1),hit.mpr ?_⟩
  have node i := (uq.raw.node _).mp (uq.collapse.function.bound_l (vals i)).1
  refine Ew_big_d.mono_l yes fun e fe h i x t pi qx rt => ?_
  haveₛ⟨w,all⟩ := ew_tuple_l fun i => (node i).value_l k fe
  have ok := (h w fun i => (all i).2.1).2
  rw [(all 0).2.2 _ pi,(all 1).2.2 _ qx,(all 2).2.2 _ rt] at ok
  exact ok

/-- 目标中的见证可任取三个代表，因此反射在作用次数本身也成立。 -/
theoremₛ Eu_quot_d.lower_block_l {ps v : Fin l → M.Domain}
    (vals : ∀ i, Rd_entry_d (ps i) (v i) J)
    (yes : Rg_block_d uq.target E ν φ v) :
    Eu_true_d ω d L F ps (Rg_block_d uq.source.model A ρ φ) := by
  have read {p q r a x T} (pa : Rd_entry_d p a J) (qx : Rd_entry_d q x J) (rt : Rd_entry_d r T J) :=
    uq.case_iff_l Z lev nm dst img keep s1 cl
      (ps := Fin.cases p (Fin.cases q (Fin.cases r ps)))
      (v := Fin.cases a (Fin.cases x (Fin.cases T v))) (Fin.cases pa (Fin.cases qx (Fin.cases rt vals)))
  obtain ⟨T,ty,x,xy,a,ay,good⟩ := yes
  haveₛ⟨p,np,pa⟩ := uq.collapse.onto _ ay
  haveₛ⟨q,nq,qx⟩ := uq.collapse.onto _ xy
  haveₛ⟨r,nr,rt⟩ := uq.collapse.onto _ ty
  refine Ew_big_d.mono_l ((read pa qx rt).mp good) fun e fe h w eval => ?_
  haveₛ⟨i,ix,pi,_⟩ := ((uq.raw.node _).mp np).value_l k fe
  haveₛ⟨y,yx,qy,_⟩ := ((uq.raw.node _).mp nq).value_l k fe
  haveₛ⟨t,tx,rt',_⟩ := ((uq.raw.node _).mp nr).value_l k fe
  exact ⟨t,tx,y,yx,i,ix,h (Fin.cases i (Fin.cases y (Fin.cases t w)))
    (Fin.cases pi (Fin.cases qy (Fin.cases rt' eval)))⟩

omit nm in
/-- 所有可选值的存在块满足完整 Łoś 等价。
目标的真例可任取名字，反向在原关系的逐级投影上各选择一次。 -/
theoremₛ Eu_quot_d.block_los_l (access : Eu_access_d k ω θ m D σ uq.source.model n)
    {ps v : Fin l → M.Domain}
    (vals : ∀ i, Rd_entry_d (ps i) (v i) J) :
    Rg_block_d uq.target E ν φ v ↔ Eu_true_d ω d L F ps (Rg_block_d uq.source.model A ρ φ) := by
  have sub := uq.access_l Z access
  refine ⟨uq.lower_block_l Z lev sub dst img keep s1 cl vals,fun yes => ?_⟩
  haveₛ⟨p,q,r,a,x,T,pa,qx,rt,hit⟩ := uq.triple_l Z lev access vals s1 cl yes
  have inside {p a} (pa : Rd_entry_d p a J) := (uq.collapse.function.bound_l pa).2
  exact ⟨T,inside rt,x,inside qx,a,inside pa,(uq.case_iff_l Z lev sub dst img keep s1 cl
    (ps := Fin.cases p (Fin.cases q (Fin.cases r ps)))
    (v := Fin.cases a (Fin.cases x (Fin.cases T v))) (Fin.cases pa (Fin.cases qx (Fin.cases rt vals)))).mpr hit⟩

end YesMetaZFC.SetTheory.LargeCardinal
