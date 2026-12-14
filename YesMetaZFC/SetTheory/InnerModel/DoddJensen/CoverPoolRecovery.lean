import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPoolAbsolute

/-! # 原像 Hτᴷ 的整体回收

把相对层取到 δ，仅用作分离域。内模型里的截取条件只提到 η 和同一短鼠段 S。
两次回收分别保留传递包与它的编号。因而每个尚未在 S 中的 η-短鼠都能
在自己的相对构造类中收回 E 本身，不仅能逐点覆盖。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω μ δ κ τ η B j A Q U S P E F T x : M.Domain}
  {Φ : List Lr_formula}

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω)
private theoremₛ dj_pool_sep_l
    {L : Structure.{u}} (W : L.Models ZF) (o a s V : L.Domain) :
    ∃ X, ∀ x, L.mem x X ↔ L.mem x V ∧ Dj_pool_part_d (ZF.modelsKP W) o a s x := by
  obtainₛ X, sep := ⟪x ∈ V | Dj_pool_part_d(o,a,s,x)⟫ via W
  exact ⟨X,sep⟩

private theoremₛ dj_pool_image_l
    {N : Structure.{u}} {e : N.Domain → M.Domain} (im : Im_d e) (W : N.Models ZF)
    {o a s V : N.Domain} (ho : N.IsOmega o) (hw' : M.IsOmega (e o)) (oe : M.IsOrdinal (e a))
    (front : Dj_front_d k (e o) (e a) (e s))
    (test' : ∀ x, M.mem x E ↔ Dj_pool_part_d k (e o) (e a) (e s) x)
    (bound : M.MemberSubset E (e V)) :
    ∃ X, e X = E := by
  obtain_dep ⟨X, sep⟩ := dj_pool_sep_l W o a s V
  have test (u : N.Domain) : N.mem u X ↔ N.mem u V ∧ M.mem (e u) E :=
    (sep u).trans (and_congr_right fun _ =>
      (im.pool_part_l W C (S := s) (a := a) (x := u) ho hw' oe front).trans
        (test' (e u)).symm)
  have eq : e X = E := by
    refine Z.1.eq_of_same_members _ _ fun y => ?_
    constructor
    · intro hy
      obtain_dep ⟨u,hx,rfl⟩ := (im.full X y).mp hy
      exact ((test u).mp hx).2
    · intro hy
      obtain_dep ⟨u,hv,rfl⟩ := (im.full V y).mp (bound y hy)
      exact im.mem_l.mpr ((test u).mpr ⟨hv,hy⟩)
  exact ⟨X,eq⟩

include hw in
private theoremₛ dj_pool_collect_l (od : M.IsOrdinal δ) (oe : M.IsOrdinal η)
    (front : Dj_front_d k ω η S)
    (test' : ∀ x, M.mem x E ↔ Dj_pool_part_d k ω η S x)
    (above : ∀ ⦃y⦄, M.mem y E → ∃ R i Y, Tc_d S R ∧ M.mem i δ ∧ Relative.Ja_value_d R i Y ∧ M.mem y Y) :
    Dj_mouse_construct_d S E := by
  obtain_dep ⟨R,tc⟩ := ZF.tc_exists_l I Z S
  let N := Relative.la_model_l R K
  let W := Relative.la_model_zf_l R Z tc.1
  have im := Relative.la_inner_l Z tc.1
  let o : N.Domain := ⟨ω,Relative.la_ordinal_l R K tc.1 (hw.isOrdinal k)⟩
  have ho : N.IsOmega o := Relative.la_omega_l R Z tc.1 hw
  let a : N.Domain := ⟨η,Relative.la_ordinal_l R K tc.1 oe⟩
  let s : N.Domain := ⟨S,Relative.la_transitive_l R K tc.1 (Relative.la_seed_l R K) tc.2.1⟩
  obtain_dep ⟨U,layer⟩ := Relative.ja_value_exists_l R K δ
  let V : N.Domain := ⟨U, Relative.la_layer_l R K (a := δ) (Y := U) ⟨od,layer⟩⟩
  have bound : M.MemberSubset E V.val := by
    intro y ye
    obtain_dep ⟨R',i,Y,tp,id',ly,yY⟩ := above ye
    obtain rfl := tc_unique_l Z.1 tc tp
    exact Relative.ja_mono_l R K (od.transitive i id') ly layer y yY
  obtain_dep ⟨X,eq⟩ := dj_pool_image_l C (N := N) (e := Subtype.val) im W
    (a := a) (s := s) (V := V) ho hw oe front test' bound
  exact ⟨R,tc,eq ▸ X.property⟩

variable (inf : M.IsInfiniteCardinal I ω μ) (hd : M.IsHartogsNumber I δ μ)
  (bad : Dj_failure_d k ω μ τ T)
  (g : Dj_reduction_d Z hw hd.1 bad.ordinal μ κ η B j A Q U S P E F Φ)
include hw inf hd bad g

variable (read : ∀ f ∈ dj_pool_tests, f ∈ Φ)
include read

theoremₛ Dj_reduction_d.seed_part_l : Dj_mouse_construct_d S E := by
  refine dj_pool_collect_l C hw hd.1 g.height g.span.front (g.pool_part_l C hw inf hd bad read) ?_
  intro y ye
  obtain_dep ⟨R,i,Y,tp,id',ly,yY,_⟩ := g.seed_l C hw inf hd bad
    (read _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))) ye
  exact ⟨R,i,Y,tp,id',ly,yY⟩

theoremₛ Dj_reduction_d.missing_part_l {s}
    (short : Dj_short_d k ω η s) (miss : ¬ M.mem s S) :
    Dj_mouse_construct_d s E :=
  (g.span.front.missing_seed_l C hw g.height short miss).mono_l Z (g.seed_part_l C hw inf hd bad read)

end YesMetaZFC.SetTheory.InnerModel
