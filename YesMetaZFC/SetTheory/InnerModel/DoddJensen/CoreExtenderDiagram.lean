import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreExtenderCoherence
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreUltrapowerEquality

/-! # 长扩张的常值图及其类初等性

任一传递载体自身的像，由取值于该载体的全部项组成。
这给出共尾性，并使鼠模型比较同样适用于多坐标扩张。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ θ δ X Y j A G T F : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "e" => (Subtype.val : D.Domain → M.Domain)
include hw
namespace Dj_support_d
variable (s : Dj_support_d k ω κ X θ Y j δ)
include s

variable {B R m n : M.Domain} (p : Dj_long_piece_d k ω κ j δ A T m)
  (q : Dj_long_piece_d k ω κ j δ B R n)
include p q

theoremₛ compatible_l (sub : M.MemberSubset A B) :
    ∀ x y, Rd_entry_d x y m → Rd_entry_d x y n := by
  obtain_dep ⟨ca,ta,ka,G,F,sp,raw,main⟩ := p
  obtain_dep ⟨cb,tb,kb,H,L,hp,large,nm⟩ := q
  have lift := s.coherent_l C hw ca ka sub sp hp (s.real_l C hw cb tb kb hp large)
    ta (s.real_l C hw ca ta ka sp raw)
  intro x y xy
  obtain_dep ⟨xa,f,fg,con,ξ,xd,a,tag,ay⟩ := (main.2 x y).mp xy
  exact (nm.2 x y).mpr ⟨sub x xa,f,(hp f).mpr (((sp f).mp fg).imp_left (fun h => h.mono_target_l sub)),
    con,ξ,xd,a,tag,lift a y ay⟩

theoremₛ value_l (ab : M.mem A B) : Rd_entry_d A T n := by
  obtain_dep ⟨ca,ta,ka,G,F,sp,raw,main⟩ := p
  obtain_dep ⟨cb,tb,kb,H,L,hp,large,nm⟩ := q
  have sub := tb A ab
  have low := s.real_l C hw ca ta ka sp raw
  have high := s.real_l C hw cb tb kb hp large
  have lift := s.coherent_l C hw ca ka sub sp hp high ta low
  have into g (gg : M.mem g G) := (hp g).mpr (((sp g).mp gg).imp_left (fun h => h.mono_target_l sub))
  have copy {f ξ x} (fx : Dj_realize_d F f ξ x) : Dj_realize_d L f ξ x := by
    obtain_dep ⟨a,t,ax⟩ := fx
    exact ⟨a,t,lift a x ax⟩
  obtain_dep ⟨v,vr,av⟩ := nm.1.2.1 A ab
  obtain_dep ⟨_,f,fh,con,ξ,xd,fv⟩ := (nm.2 A v).mp av
  let t : Dj_term_m H δ := ⟨f,ξ,fh,xd⟩
  have eq : v = T := by
    apply Z.1.eq_of_same_members
    intro x
    constructor
    · intro xv
      obtain_dep ⟨u,ux⟩ := high.onto_l Z (high.trans_l Z v vr x xv)
      obtain_dep ⟨g,gg,gx⟩ := s.clip_l C hw ca ka sub sp hp high ux (y := t) fv xv (by
        intro i a l b _ lb ab'
        exact (fn0_function_l k (high.functions _ fh)).1.2 l b A lb
          (con l ((high.functions _ fh).bound_l lb).1) ▸ ab')
      let w : Dj_term_m H δ := ⟨g,u.pt,into g gg,u.index⟩
      obtain_dep ⟨y,yt,gy⟩ := low.value_l Z ⟨g,u.pt,gg,u.index⟩
      exact (high.eq_l Z (x := w) (y := w) (copy gy) gx).mpr (high.refl_l Z w) ▸ yt
    · intro xt
      obtain_dep ⟨u,ux⟩ := low.onto_l Z xt
      let w : Dj_term_m H δ := ⟨u.fn,u.pt,into _ u.member,u.index⟩
      apply (high.member_l Z (x := w) (y := t) (copy ux) fv).mpr
      obtain_dep ⟨η,p,q,yd,zp,zq⟩ := high.joint u.index xd
      apply (high.test_l Z (high.sub η yd) zp zq (high.member _ _ w.member t.member)).mpr
      refine (high.principal_l Z (high.sub η yd)).mono_l (fun _ _ i l hi hl => ?_)
      obtain_dep ⟨z,za,iz⟩ := (low.functions _ u.member).2.1 i (zp.1.bound_l hi).2
      exact ⟨z,A,iz,con l (zq.1.bound_l hl).2,za⟩
  exact eq ▸ av

end Dj_support_d

/-- 扩张的良基性由实际关系的外部良基性表述。 -/
def Dj_long_wf_d (p : M.Models KP) (ω κ j δ : M.Domain) : Prop :=
  ∀ ⦃A G D R⦄, Dj_core_d p ω A → M.TransitiveSet A → M.mem κ A → Dj_reps_d p ω κ A G →
    M.IsCartesianProduct (kp_pair_l p) D G δ →
    (∀ x y, Rd_entry_d x y R ↔ M.mem x D ∧ M.mem y D ∧ Dj_ext_edge_d κ j x y) → Wf_rel_d D R

namespace Dj_support_d
variable (s : Dj_support_d k ω κ X θ Y j δ)
include s
variable (wf : Dj_long_wf_d k ω κ j δ)
include wf

theoremₛ collapse_l (ca : Dj_core_d k ω A) (ta : M.TransitiveSet A) (ka : M.mem κ A) :
    ∃ T m, Dj_long_piece_d k ω κ j δ A T m := by
  obtain_dep ⟨G,pool,_⟩ := dj_core_stock_l C hw (s.index_l C) ca
  obtainₛ B, prod := ⟪G ×ₖ δ⟫
  obtainₛ R, _rel, read := ⟪x,y ∈ B | Dj_ext_edge_d(κ,j,x,y)⟫ using I
  obtain_dep ⟨T,F,col⟩ := wc_map_exists_l Z (wf ca ta ka pool.read prod read)
  obtain_dep ⟨m,p⟩ := s.piece_l C hw ca ta ka pool.read (T := T) (F := F) ⟨B,R,prod,read,col⟩
  exact ⟨T,m,p⟩

theoremₛ diagram_l : Dj_diagram_d k ω (Dj_long_piece_d k ω κ j δ) := by
  refine ⟨fun _ _ _ p => p.1,fun _ _ _ => s.bounded_l C hw,?_,
    fun _ _ _ _ _ _ => s.compatible_l C hw,fun _ _ _ _ _ _ => s.value_l C hw,?_⟩
  · intro x cx
    let a : D.Domain := ⟨x,cx⟩
    let v : D.Domain := ⟨κ,s.index_l C⟩
    obtainₛ B, pair := ⟪{a,v}⟫ via l
    obtain_dep ⟨A,tc⟩ := ZF.tc_exists_l J W B
    have im := dj_core_inner_l Z ω
    have tr := image_transitive_l e im.full tc.1
    have xa := tr B.val tc.2.1 x ((pair a).mpr (.inl rfl))
    have ka := tr B.val tc.2.1 κ ((pair v).mpr (.inr rfl))
    obtain_dep ⟨T,m,p⟩ := s.collapse_l C hw wf A.property tr ka
    exact ⟨A.val,T,m,p,xa⟩
  · let φ : BinarySchema 4 := ⟨closedₛ .existsE (.existsE (.existsE (.conj
      (dj_long_piece_m (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 2) (.bound 1) .newest)
      (rd_entry0_m (.bound 4) (.bound 3) .newest))))⟩
    let ρ : Env M 4 := ⟨fun i => [ω,κ,j,δ].get i,fun _ => ω⟩
    refine ⟨4,φ,ρ,fun x y => ?_⟩
    simp only [φ,schema_read,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      dj_long_piece_sat_l k,rd_entry0_sat_l Z.1]
    rfl

end Dj_support_d

end YesMetaZFC.SetTheory.InnerModel
