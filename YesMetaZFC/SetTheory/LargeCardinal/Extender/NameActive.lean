import YesMetaZFC.SetTheory.LargeCardinal.Extender.NameRaw
import YesMetaZFC.SetTheory.LargeCardinal.Extender.NameLegality

/-! # 在低片段内判定原活动询问

原支撑和原测试对象都以名字为实参。先在被解释的原被动结构中核对格式，
再选一个低集合 u，比对每个有限 d 元组的成员真值，最后查一次低片段。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {A W R e S χ β X Y j L F E B d' : M.Domain}
variable (hs : Spred_d I e W R S)
local_alias "N" => smdl_structure_l I (R := S) hs.1.2.1
variable (ρ : Env N 4)
local_alias "ω" => (ρ.bound 0).val
local_alias "V" => (ρ.bound 1).val
local_alias "d" => (ρ.bound 2).val
local_alias "C" => (ρ.bound 3).val

variable {a x n q c T Q : M.Domain} (dst : Spred_d I c X Q T)
local_alias "U" => smdl_structure_l I (R := T) dst.1.2.1
variable {P r i₀ i₁ : N.Domain} {D : UnarySchema 6} {G : BinarySchema 6}
local_alias "σ" => (ρ.push P).push r
local_alias "η" => (σ.push i₁).push i₀

include Z in
private theoremₛ eg_query_formula_l (P r i₀ i₁ : N.Domain)
    (D : UnarySchema 6) (G : BinarySchema 6) (ask : BinarySchema 4) (seq : UnarySchema 8)
    (valid : BinarySchema 8) :
    ∃ ψ : BinarySchema 8, ∀ p t, ψ.denote η p t ↔ valid.denote η p t ∧
      ∃ u : N.Domain, M.mem u.val V ∧ ask.denote ρ p u ∧ ∀ z : N.Domain, D.denote σ z →
        seq.denote η z → ((G.denote σ z t ∧ ¬ G.denote σ t z) ↔ ask.denote ρ z u) := by
  let e : Fin 4 → Term 11 := fun i => .bound i.succ.succ.succ.succ.succ.succ.succ
  let a : Fin 6 → Term 12 := fun i => .bound i.succ.succ.succ.succ.succ.succ
  let b : Fin 8 → Term 12 := fun i => .bound i.succ.succ.succ.succ
  let f : Fin 4 → Term 12 := fun i => .bound i.succ.succ.succ.succ.succ.succ.succ.succ
  have ce i : (e i).freeSupport = [] := rfl
  have ca i : (a i).freeSupport = [] := rfl
  have cb i : (b i).freeSupport = [] := rfl
  have cf i : (f i).freeSupport = [] := rfl
  let check : Formula 1 12 := .imp (pred_m D a .newest) (.imp (pred_m seq b .newest)
    (.iff (.conj (binary_pred_m G a .newest (.bound 2)) (.neg (binary_pred_m G a (.bound 2) .newest)))
      (binary_pred_m ask f .newest (.bound 1))))
  have cc : check.FreeClosed := by
    simp -implicitDefEqProofs [check,Definitional.Formula.FreeClosed,ca,cb,cf]
  let body : Formula 1 11 := .conj (pr_mem_m .newest (.bound 8))
    (.conj (binary_pred_m ask e (.bound 2) .newest) (.forallE check))
  have bc : body.FreeClosed := ⟨pr_mem_closed_l _ _ rfl rfl,binary_pred_closed_l _ _ _ _ ce rfl rfl,cc⟩
  let ψ : BinarySchema 8 := {
    code := closedₛ[And.intro valid.code.closed bc] .conj valid.code.erase (.existsE body) }
  refine ⟨ψ,fun p t => ?_⟩
  simp only [ψ,schema_read,Formula.satisfies_conj_iff,Formula.satisfies_exists_iff,
    body,pr_mem_sat_l I k hs,binary_pred_sat_l,Formula.satisfies_forall_iff,
    check,Formula.satisfies_imp_iff,Formula.satisfies_iff_iff,Formula.satisfies_neg_iff,pred_sat_l]
  exact and_congr (BinarySchema.denote_iff valid _ _ _).symm Iff.rfl

variable (hw : M.IsOmega ω) (tw : M.TransitiveSet W)
    (ob : M.IsOrdinal β) (lv : InnerModel.Ja_value_d A β V) (agree : Ra_agree_d d V X)
    (cv : M.mem C V) (src : Eg_source_d ω d X) (emb : Ra_delta_map_d k X Y j)
    (crit : Wd_crit_d I X j d d') (lim : M.IsLimitOrdinal L) (ht : Ra_height_d L X)
    (ld : M.MemberSubset L d') (trace : Eg_trace_d ω d L X j F)
    (cl : M.MemberSubset χ L) (piece : Eg_piece_d ω χ F V R)
    (read : Iq_read_d (N := U) D G σ (fun p x => Eg_denote_d ω V j d χ C p.val x.val))
    (iw : Eg_denote_d ω V j d χ C i₀.val ω) (id' : Eg_denote_d ω V j d χ C i₁.val d)
include hw tw ob lv agree cv src emb crit lim ht ld trace cl piece read iw id'

/-- 支撑和测试对象都按原结构中的值读取。格式不合时，判定一律失败。 -/
theoremₛ eg_active_formula_l :
    ∃ ψ : BinarySchema 8, ∀ (p t : N.Domain) (a x : U.Domain),
      Eg_denote_d ω V j d χ C p.val a.val → Eg_denote_d ω V j d χ C t.val x.val →
        (ψ.denote η p t ↔ Eg_valid_d ω d L a.val x.val ∧ Eg_hit_d F a.val x.val) := by
  have wc := hw.subset_limitOrdinal k (crit.limit_l Z emb)
  have wx := ((ht ω).mp (KP.ordinal_mem_transitive_of_subset_l k (hw.isOrdinal k) crit.ordinal
    wc lim.1.transitive ((ht d).mpr ⟨crit.source,crit.ordinal⟩))).1
  obtain_dep ⟨ask,ask'⟩ := eg_request_formula_l Z hs ρ hw tw ob lv agree.index cv agree.sub emb trace cl piece
  let rel := fun (p : N.Domain) x => Eg_denote_d ω V j d χ C p.val x
  obtain_dep ⟨seq,seq'⟩ := eg_tuple_formula_l Z (name := rel) dst read src.transitive wx crit.source iw id'
  obtain_dep ⟨val,val'⟩ := eg_valid_formula_l Z (name := rel) dst read src.transitive wx crit.source iw id' hw lim ht
  obtain_dep ⟨ψ,test⟩ := eg_query_formula_l Z hs ρ P r i₀ i₁ D G ask seq val
  refine ⟨ψ,fun p t a x pa tx => ?_⟩
  apply (test p t).trans
  have valid := val' p t a.val x.val a.property x.property pa tx
  rw [valid]
  apply and_congr_right
  rintro ⟨m,mw,inj,ar⟩
  apply Iff.trans _ (trace.recognize_l Z emb hw crit src ob lv agree ld mw inj x.property ar).symm
  have hit (u z : N.Domain) (uv : M.mem u.val V) (s : U.Domain) (zs : rel z s.val) :
      ask.denote ρ z u ↔ Eg_test_d j s.val u.val := by
    obtain_dep ⟨y,_,uy⟩ := emb.inject.1.2.2 u.val (agree.sub _ uv)
    exact (ask' z u s.val y zs uv uy).trans (Eg_test_d.image_l Z emb uy).symm
  have member (z : N.Domain) (s : U.Domain) (zs : rel z s.val) :
      (G.denote σ z t ∧ ¬ G.denote σ t z) ↔ M.mem s.val x.val :=
    (and_congr (read.edge (u := s) (v := x) zs tx)
      (not_congr (read.edge (u := x) (v := s) tx zs))).trans (spred_mem_l I k dst s.property x.property)
  constructor
  · rintro ⟨u,uv,up,all⟩
    refine ⟨u.val,uv,(hit u p uv a pa).mp up,?_⟩
    intro s sx tuple
    let b : U.Domain := ⟨s,sx⟩
    obtain_dep ⟨z,zs⟩ := read.onto b
    have holds := all z ((read.domain z).mpr ⟨b,zs⟩) ((seq' z s sx zs).mpr tuple)
    exact (member z b zs).symm.trans (holds.trans (hit u z uv b zs))
  · rintro ⟨u,uv,up,all⟩
    let v : N.Domain := ⟨u,tw _ (ρ.bound 1).property _ uv⟩
    refine ⟨v,uv,(hit v p uv a pa).mpr up,?_⟩
    intro z dz hs'
    obtain_dep ⟨s,zs⟩ := (read.domain z).mp dz
    have holds := all s.val s.property ((seq' z s.val s.property zs).mp hs')
    exact (member z s zs).trans (holds.trans (hit v z uv s zs).symm)

end YesMetaZFC.SetTheory.LargeCardinal
