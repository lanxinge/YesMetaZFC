import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSequenceQueryEntry
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTheoryRestriction

/-! # 只用原表分离条目之间的二元关系
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R j i x y a r A V z H D p u v w α β η m : M.Domain}
variable {E B L Q s T ρ K C : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 条目的合法性已保证它在任意含 a 的传递闭层内。 -/
theoremₛ Rth_scope_d.inside_l (hw : M.IsOmega ω)
    (cl : Rd_closed_d X) (ax : M.MemberSubset a X) (scope : Rth_scope_d ω a x) : M.mem x X := by
  haveₛ⟨i,ia,_,_,r,_,ir,j,jw,_,_,s,_,js,m,mw,fn⟩ := scope
  have sx := rd_finite_seq_mem_l Z hw cl (ax _ ia) mw (fn0_function_l k (fn.mono_target_l ax))
  exact cl .triple i j s (ax _ ia) (cl.naturals_l Z hw (ax _ ia) _ jw) sx x
    (rd_triple_value_l Z.1 ⟨r,js,ir⟩)

theoremₛ Rth_scope_d.mem_l (hw : M.IsOmega ω) (tr : M.TransitiveSet X)
    (cl : Rd_closed_d X) (ax : M.mem a X) (scope : Rth_scope_d ω a x) : M.mem x X :=
  scope.inside_l Z hw cl (tr _ ax)

/-- 关于两个条目同问一条固定问题。把重写轨迹限制到 V，
最后只在原表 T 中查一个条目。在 V² 上分离，实参条目无需属于真表。 -/
theoremₛ Rth_positive_d.pair_query_bound_l (hw : M.IsOmega ω)
    (oa : M.IsOrdinal α) (lx : Ja_value_d A α X) (hs : Spred_d I c X B R)
    (ob : M.IsOrdinal β) (lv : Ja_value_d H β V) (vx : M.mem V X)
    (ord : M.IsOrdinal a) (ax : M.mem a X) (av : M.MemberSubset a V) (wa : M.MemberSubset ω a)
    (wx : M.mem ω X) (low : M.MemberSubset ρ X) (px : M.mem p X) (tx : M.mem T X)
    (tab : Rth_positive_d k ω c X D ρ a p T) (z : M.Domain) (zx : M.mem z X) :
    ∃ L, M.mem L X ∧ ∀ x y u v, Rth_scope_d ω a x → Rth_scope_d ω a y → M.mem u X → M.mem v X →
      Rz_frame_d y p u → Rz_frame_d x u v →
      (Rd_entry_d x y L ↔ Rz_bit_d k ω c X D ρ a v z) := by
  have tr := ja_value_trans_l K lx
  have cl := (ja_value_closed_l K oa lx).1
  have cv := (ja_value_closed_l K ob lv).1
  haveₛ⟨C,cx,push⟩ := rz_change_bound_l Z (D := D) (ρ := ρ) hw oa lx hs ob lv vx ord av false
  haveₛ⟨E,ex,append⟩ := rz_change_bound_l Z (D := D) (ρ := ρ) hw oa lx hs ob lv vx ord av true
  haveₛ⟨Q,qx,prod⟩ := cl.exists_l k .prod vx vx vx
  let φ : Delta0UnarySchema 7 := {
    code := closedₛ set! (w T V ω C E a z) ⟪∃ x ∈ V, ∃ y ∈ V, ⌜kpair0_m⌝ₚ(w,x,y) ∧
      ∃ r ∈ V, ⌜rz_frame_move_m⌝ₚ(V,ω,C,E,a,x,z,r) ∧
      ∃ s ∈ V, ⌜rz_frame_move_m⌝ₚ(V,ω,C,E,a,y,r,s) ∧ s ∈ T⟫
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
      (.existsMem _ (.conj (rz_frame_move_delta_l ..)
        (.existsMem _ (.conj (rz_frame_move_delta_l ..) (.mem ..))))))) }
  let η := envₛ[T,V,ω,C,E,a,z]
  have sat w : φ.toUnarySchema.denote η w ↔
      ∃ x, M.mem x V ∧ ∃ y, M.mem y V ∧ KPair_d M w x y ∧
      ∃ r, M.mem r V ∧ Rz_frame_move_d k V ω C E a x z r ∧
      ∃ s, M.mem s V ∧ Rz_frame_move_d k V ω C E a y r s ∧ M.mem s T := by
    simp only [schema_read,φ,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      Formula.satisfies_mem_iff,rz_frame_move_sat_l k,kpair0_sat_l Z.1]
    rfl
  haveₛ⟨L,le,read⟩ := ja_separation_l Z oa lx qx φ η (by rowₛ)
  refine ⟨L,le,fun x y u v xok yok ux' vy first last => ?_⟩
  have xv := xok.inside_l Z hw cv av
  have yv := yok.inside_l Z hw cv av
  have left := last.move_bound_l Z push append hw tr cl cv vx av wa ux' vy xok (z := z)
  have right r := first.move_bound_l Z push append hw tr cl cv vx av wa px ux' yok (z := r)
  constructor
  · rintro ⟨w,tag,wl⟩
    haveₛ⟨_,_,_,_,key,r,rv,move,s,sv,step,st⟩ := (sat _).mp ((read w).mp wl).2
    obtain ⟨rfl,rfl⟩ := I.injective tag key
    exact left.mpr ⟨r,rv,move,(right _).mpr ⟨s,sv,step,(tab.bit_l Z cl low px).mp st⟩⟩
  intro hit
  haveₛ⟨r,rv,move,ok⟩ := left.mp hit
  haveₛ⟨s,sv,step,yes⟩ := (right r).mp ok
  haveₛ⟨w,key⟩ := I.total x y
  exact ⟨w,key,(read _).mpr ⟨(prod _).mpr ⟨x,y,xv,yv,key⟩,(sat w).mpr
    ⟨x,xv,y,yv,key,r,rv,move,s,sv,step,(tab.bit_l Z cl low px).mpr yes⟩⟩⟩

theoremₛ Rth_positive_d.pair_query_l (hw : M.IsOmega ω)
    (oa : M.IsOrdinal α) (lx : Ja_value_d A α X) (hs : Spred_d I c X B R)
    (ob : M.IsOrdinal β) (lv : Ja_value_d H β V) (vx : M.mem V X)
    (ord : M.IsOrdinal a) (av : M.mem a V) (wa : M.MemberSubset ω a)
    (wx : M.mem ω X) (low : M.MemberSubset ρ X) (px : M.mem p X) (tx : M.mem T X)
    (tab : Rth_positive_d k ω c X D ρ a p T) (z : M.Domain) (zx : M.mem z X) :
    ∃ L, M.mem L X ∧ ∀ x y u v, Rth_scope_d ω a x → Rth_scope_d ω a y → M.mem u X → M.mem v X →
      Rz_frame_d y p u → Rz_frame_d x u v →
      (Rd_entry_d x y L ↔ Rz_bit_d k ω c X D ρ a v z) :=
  tab.pair_query_bound_l Z hw oa lx hs ob lv vx ord (ja_value_trans_l K lx _ vx _ av)
    (ja_value_trans_l K lv _ av) wa wx low px tx z zx

end YesMetaZFC.SetTheory.InnerModel
