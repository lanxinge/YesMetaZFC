import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateAppend
open scoped YesMetaZFC.Tactic.Slim

/-! # 接行后继内部读回原结构

行号不在旧载体中，旧谓词和新加入的行互不重叠。
在后继中按旧载体与行号分离两种标号，即可恢复原来的结构码。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω A a X b Y θ κ V Q h L i x y : M.Domain}
variable {α β γ c D E U W C f g : M.Domain}
variable {B P p q r j u v w z ξ η : M.Domain}
variable {H R G t T : M.Domain}

variable {δ : M.Domain}

private set_predicate Ra_readback_d / ra_readback_m (X P δ p) in M using (Extensional M) :=
  ⟪∃ x ∈ X, (ra_tag_sat_l[0] (X,p,x) ∧ x ∈ P) ∨
    (ra_tag_sat_l[1] (X,p,x) ∧ rd_entry0_sat_l(δ,x,P))⟫

private theoremₛ ra_readback_delta_l {n} (X P δ p : Term n) :
    (ra_readback_m X P δ p).IsDelta0 :=
  .existsMem _ (.disj (.conj (.existsMem _ (.conj (num0_delta_l ..) (kpair0_delta_l ..))) (.mem ..))
    (.conj (.existsMem _ (.conj (num0_delta_l ..) (kpair0_delta_l ..))) (rd_entry0_delta_l ..)))

variable (tr : M.TransitiveSet X) (out : ¬ M.mem δ X) (app : Ra_append_d X H δ P)
include tr out app

theoremₛ Ra_append_d.old_l (xx : M.mem x X) :
    M.mem x P ↔ ∃ p, M.mem p H ∧ Ra_tag_d 0 X p x := by
  apply (app x).trans
  refine ⟨?_,fun h => .inl ⟨xx,h⟩⟩
  rintro (⟨_,h⟩ | ⟨_,_,pair,_⟩)
  · exact h
  · exact (out (pair.mem_l M tr xx).1).elim

theoremₛ Ra_append_d.row_l (l : M.Models KP) (xx) :
    Rd_entry_d δ x P ↔ ∃ p, M.mem p H ∧ Ra_tag_d 1 X p x := by
  constructor
  · rintro ⟨u,tag,up⟩
    rcases (app u).mp up with ⟨ux,_⟩ | ⟨y,_,tg,h⟩
    · exact (out (tag.mem_l M tr ux).1).elim
    · chaseₛ
  · intro h
    haveₛ⟨p,pair⟩ := (kp_pair_l l).total δ x
    exact ⟨p,pair,(app p).mpr (.inr ⟨x,xx,pair,h⟩)⟩

variable (tags : ∀ p, M.mem p H → ∃ x, M.mem x X ∧ (Ra_tag_d 0 X p x ∨ Ra_tag_d 1 X p x))
include tags

private theoremₛ Ra_append_d.read_l (l) : M.mem p H ↔ Ra_readback_d X P δ p := by
  constructor
  · intro ph
    haveₛ⟨x,xx,tag⟩ := tags p ph
    exact ⟨x,xx,tag.imp (fun h => ⟨h,(app.old_l tr out xx).mpr ⟨p,ph,h⟩⟩)
      (fun h => ⟨h,(app.row_l tr out l xx).mpr ⟨p,ph,h⟩⟩)⟩
  · rintro ⟨x,xx,⟨tg,xp⟩ | ⟨tg,xp⟩⟩
    · haveₛ⟨q,qh,t⟩ := (app.old_l tr out xx).mp xp
      haveₛ⟨i,_,ni,ix⟩ := t
      haveₛ⟨j,_,nj,jx⟩ := tg
      obtain rfl := num_unique_l l.1 ni nj
      exact (kp_pair_l l).unique ix jx ▸ qh
    · haveₛ⟨q,qh,t⟩ := (app.row_l tr out l xx).mp xp
      haveₛ⟨i,_,ni,ix⟩ := t
      haveₛ⟨j,_,nj,jx⟩ := tg
      obtain rfl := num_unique_l l.1 ni nj
      exact (kp_pair_l l).unique ix jx ▸ qh

/-- 给定实际的追加结果，可以唯一读回原来的两列。 -/
theoremₛ Ra_append_d.unique_l (l : M.Models KP) (other : Ra_append_d X B δ P)
    (marked : ∀ p, M.mem p B → ∃ x, M.mem x X ∧ (Ra_tag_d 0 X p x ∨ Ra_tag_d 1 X p x)) :
    H = B := by
  exact l.1.eq_of_same_members H B fun p =>
    (app.read_l tr out tags l).trans (other.read_l tr out marked l).symm

omit tr in
include Z in
theoremₛ Ra_append_d.mem_l (oa : M.IsOrdinal a) (lx : Ja_value_d P a X) (ht : Ra_height_d δ X)
    (hx : M.MemberSubset H X) (next : Ja_step_d P X Y) : M.mem H Y := by
  haveₛ⟨b,ob,step⟩ := KP.ordinal_successor_l k oa
  haveₛ⟨V,lv⟩ := ja_value_exists_l K P b
  obtain rfl := ja_step_unique_l K next (ja_successor_l K oa step lx lv)
  have ⟨cl,_,xy⟩ := ja_step_spec_l K next
  haveₛ⟨i,iy,part⟩ := ja_ordinal_part_l Z ob lv xy
  have dy : M.mem δ Y := Z.1.eq_of_same_members i δ (fun t => (part t).trans (ht t).symm) ▸ iy
  haveₛ⟨B,by',single⟩ := cl.1.exists_l k .pair dy dy dy
  haveₛ⟨D,dy',prod⟩ := cl.1.exists_l k .prod by' xy xy
  haveₛ⟨T,ty,both⟩ := cl.1.union_l k xy dy'
  have sub : M.MemberSubset P T := by
    intro p hp
    apply (both p).mpr
    rcases (app p).mp hp with ⟨px,_⟩ | ⟨x,xx,pair,_⟩
    · exact .inl px
    · exact .inr ((prod p).mpr ⟨δ,x,(single δ).mpr (.inl rfl),xx,pair⟩)
  have py := cl.2 T ty P ⟨fun p h => ⟨sub p h,h⟩,fun _ _ h => h⟩
  let φ : Delta0UnarySchema 3 := {
    code := closedₛ set! (p X P δ) ⟪⌜ra_readback_m⌝ₚ(X, P, δ, p)⟫
    delta0 := deltaₛ ra_readback_delta_l .. }
  let ρ : Env M 3 := ⟨fun i => [X,P,δ].get i,fun _ => X⟩
  have sat t : φ.toUnarySchema.denote ρ t ↔ Ra_readback_d X P δ t := readₛ ra_readback_sat_l Z.1 ..
  haveₛ⟨W,wy,sep⟩ := ja_separation_l Z ob lv xy φ ρ (by rowₛ)
  have eq : W = H := Z.1.eq_of_same_members W H fun t => (sep t).trans
    ((and_congr_right fun _ => (sat t).trans (app.read_l (ja_value_trans_l K lx) out tags k).symm).trans
      ⟨And.right,fun h => ⟨hx t h,h⟩⟩)
  exact eq ▸ wy

omit tr in
theoremₛ Ra_append_d.def_iff_l (hw : M.IsOmega ω) (oa lx ht)
    (hs : Spred_d I c X H R) (next)
    (dy : M.mem D Y) (dx : M.MemberSubset D X) (wd : M.MemberSubset W D) :
    M.mem W Y ↔ Ra_def_subset_d I ω c X D W := by
  refine ⟨fun wy => app.def_l Z hw oa lx ht hs next wy wd dx,?_⟩
  have hy := app.mem_l Z out tags oa lx ht hs.2.1 next
  haveₛ⟨b,ob,ab⟩ := KP.ordinal_successor_l k oa
  haveₛ⟨V,lv⟩ := ja_value_exists_l K P b
  obtain rfl := ja_step_unique_l K next (ja_successor_l K oa ab lx lv)
  have xy := (ja_step_spec_l K next).2.2
  haveₛ ry := ja_rel_mem_l via []
  exact fun def' => def'.mem_l Z hw ob lv xy ry dy dx hs.1

end YesMetaZFC.SetTheory.InnerModel
