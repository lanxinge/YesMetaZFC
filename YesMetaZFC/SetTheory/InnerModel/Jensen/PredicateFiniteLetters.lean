import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFixedSyntax

/-! # 固定有限列时连同其有序对的成员一起固定

取列集的元素、两次并和两个字母表所含的点。这一范围传递，
不要求整族列或整个字母表被嵌入固定。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω μ A t y x r s i j p X Y V : M.Domain}

set_predicate Ra_letters_d / ra_letters_m (ω μ A x) in M :=
  ⟪x ∈ ω ∨ x ∈ μ ∨ x ∈ A ∨ (∃ t ∈ A, x ∈ t) ∨ ∃ t ∈ A, ∃ p ∈ t, x ∈ p⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (tm : M.TransitiveSet μ)
    (words : ∀ t, M.mem t A → ∃ n, M.mem n ω ∧ Fn0_d n μ t)
include Z hw words

private theoremₛ ra_letter_l (ta : M.mem t A) (pt : M.mem p t) :
    ∃ i y, M.mem i ω ∧ M.mem y μ ∧ KPair_d M p i y := by
  haveₛ⟨n,nw,fn⟩ := words _ ta
  haveₛ⟨i,hn,y,ym,key⟩ := fn.1 p pt
  exact ⟨i,y,hw.transitive k _ nw _ hn,ym,key⟩

include tm in
theoremₛ Ra_letters_d.down_l (hx : Ra_letters_d ω μ A x) (yx : M.mem y x) :
    Ra_letters_d ω μ A y := by
  rcases hx with xw | xm | xa | ⟨t,ta,xt⟩ | ⟨t,ta,p,pt,xp⟩
  · exact .inl (hw.transitive k _ xw _ yx)
  · exact .inr (.inl (tm _ xm _ yx))
  · exact .inr (.inr (.inr (.inl ⟨x,xa,yx⟩)))
  · exact .inr (.inr (.inr (.inr ⟨t,ta,x,xt,yx⟩)))
  haveₛ⟨i,u,iw,um,key⟩ := ra_letter_l Z hw words ta pt
  rcases (kpair_union_l M key y).mp ⟨x,xp,yx⟩ with rfl | rfl
  · exact .inl iw
  · exact .inr (.inl um)

variable (tx : M.TransitiveSet X) (cl : Rd_closed_d X) (map : Ra_delta_map_d k X Y j)
include tx cl map

omit words hw in
theoremₛ Ra_delta_map_d.fixed_pair_member_l (ii : Rd_entry_d i i j) (yy : Rd_entry_d y y j)
    (key : KPair_d M p i y) (xp : M.mem x p) : Rd_entry_d x x j := by
  have pp := map.fixed_pair_l Z cl ii yy key
  have xx := tx _ (map.inject.1.input_mem_of_pairMember pp) _ xp
  haveₛ⟨z,_,xz⟩ := map.inject.1.2.2 _ xx
  have zp : M.mem z p := by
    transferₛ from xp via map.delta using [xz,pp] reading Formula.satisfies_mem_iff
  have fixed {u v} (vp : M.mem v p) (uv : M.mem u v) : Rd_entry_d u u j := by
    rcases (kpair_union_l M key u).mp ⟨v,vp,uv⟩ with rfl | rfl
    · exact ii
    · exact yy
  suffices eq : z = x from eq ▸ xz
  apply Z.1.eq_of_same_members
  intro u
  have read (uu : Rd_entry_d u u j) : M.mem u x ↔ M.mem u z := by
    transferₛ via map.delta using [uu,xz] reading Formula.satisfies_mem_iff
  exact ⟨fun uz => (read (fixed zp uz)).mpr uz,fun ux => (read (fixed xp ux)).mp ux⟩

theoremₛ Ra_letters_d.fixed_l (wx : M.mem ω X) (fix : ∀ y, M.mem y μ → Rd_entry_d y y j)
    (hx : Ra_letters_d ω μ A x) : Rd_entry_d x x j := by
  have nat i (iw : M.mem i ω) := map.natural_l Z hw tx iw (tx _ wx _ iw)
  rcases hx with xw | xm | xa | ⟨t,ta,xt⟩ | ⟨t,ta,p,pt,xp⟩
  · exact nat _ xw
  · exact fix _ xm
  · haveₛ⟨_,nw,fn⟩ := words _ xa
    exact map.fixed_tuple_l Z hw tx cl wx fix nw fn
  · haveₛ⟨i,y,iw,ym,key⟩ := ra_letter_l Z hw words ta xt
    exact map.fixed_pair_l Z cl (nat _ iw) (fix _ ym) key
  · haveₛ⟨i,y,iw,ym,key⟩ := ra_letter_l Z hw words ta pt
    exact map.fixed_pair_member_l Z tx cl (nat _ iw) (fix _ ym) key xp

end YesMetaZFC.SetTheory.InnerModel
