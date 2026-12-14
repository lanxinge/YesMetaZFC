import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreExtenderPiece
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverDescentCone

/-! # 坐标不变时扩大传递载体

在大坍塌中落入旧值的成员，也有一个处处落回旧载体的代表。
对旧值作成员归纳，得到坍塌图的逐点一致。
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

variable {B H R L : M.Domain} (ca : Dj_core_d k ω A) (ka : M.mem κ A)
  (sub : M.MemberSubset A B) (low : Dj_reps_d k ω κ A G) (high : Dj_reps_d k ω κ B H)
  (r : Dj_real_d k κ X θ δ Y j B H R L)
include ca ka sub low high r

theoremₛ clip_l {x y : Dj_term_m H δ} {u v} (xu : x.value L u) (yv : y.value L v)
    (uv : M.mem u v)
    (inside : ∀ i a l b, Rd_entry_d i a x.fn → Rd_entry_d l b y.fn → M.mem a b → M.mem a A) :
    ∃ f, M.mem f G ∧ Dj_realize_d L f x.pt u := by
  obtain ⟨fn,cf⟩ := (high x.fn).mp x.member
  obtain_dep ⟨f,c,ft,copy⟩ := dj_clip_l Z hw (s.index_l C) ca ka cf fn
  have fh := (high f).mpr ⟨ft.mono_target_l sub,c⟩
  let z : Dj_term_m H δ := ⟨f,x.pt,fh,x.index⟩
  obtain_dep ⟨w,_,zw⟩ := r.value_l Z z
  have eq : x.test z κ j Eq := by
    obtain_dep ⟨ξ,p,q,xd,xp,yq⟩ := r.joint x.index y.index
    apply (r.test_l Z (r.sub _ xd) xp xp (r.equal _ _ x.member fh)).mpr
    refine (r.pull_two_l Z (r.sub _ xd) xp yq ((r.member_l Z xu yv).mp uv)).mono_l ?_
    rintro i ⟨a,b,ia,_,m,n,am,bn,mn⟩ a' b' ia' ib'
    have e := (fn0_function_l k xp.1).1.2 i a a' ia ia'
    have d := (fn0_function_l k xp.1).1.2 i a b' ia ib'
    exact ⟨m,m,e ▸ am,d ▸ copy a m (inside a m b n am bn mn) am,rfl⟩
  exact ⟨f,(low f).mpr ⟨ft,c⟩,((r.eq_l Z xu zw).mpr eq).symm ▸ zw⟩

theoremₛ coherent_l (ta : M.TransitiveSet A) (p : Dj_real_d k κ X θ δ Y j A G T F) :
    ∀ a x, Rd_entry_d a x F → Rd_entry_d a x L := by
  let ρ : Env M 2 := ⟨Fin.cases F (fun _ => L),fun _ => F⟩
  let φ : UnarySchema 2 := ⟨closedₛ .forallE (.imp (rd_entry0_m .newest (.bound 1) (.bound 2))
    (rd_entry0_m .newest (.bound 1) (.bound 3)))⟩
  have read x : φ.denote ρ x ↔ ∀ a, Rd_entry_d a x F → Rd_entry_d a x L := by
    simp only [φ,schema_eval,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,rd_entry0_sat_l Z.1]
    rfl
  have up f (fg : M.mem f G) := (high f).mpr (((low f).mp fg).imp_left (fun fn => fn.mono_target_l sub))
  obtain_dep ⟨D,_,prod,_,col⟩ := p.raw
  suffices all : ∀ x, φ.denote ρ x from fun a x => (read x).mp (all x) a
  apply ZF.mem_ind_l M Z I φ ρ
  intro x ih
  apply (read x).mpr
  intro a ax
  obtain_dep ⟨f,fg,ξ,xd,tag⟩ := (prod a).mp (col.function.bound_l ax).1
  let t : Dj_term_m G δ := ⟨f,ξ,fg,xd⟩
  let t' : Dj_term_m H δ := ⟨f,ξ,up f fg,xd⟩
  have tx : t.value F x := ⟨a,tag,ax⟩
  obtain_dep ⟨w,_,tw⟩ := r.value_l Z t'
  have lift {h b z} (hz : Dj_realize_d F h b z) (zx : M.mem z x) : Dj_realize_d L h b z := by
    obtain_dep ⟨d,tag',dz⟩ := hz
    exact ⟨d,tag',(read z).mp (ih z zx) d dz⟩
  have eq : x = w := by
    apply Z.1.eq_of_same_members
    intro z
    constructor
    · intro zx
      obtain_dep ⟨y,yz⟩ := p.onto_l Z (p.trans_l Z x (p.bound_l Z tx) z zx)
      let y' : Dj_term_m H δ := ⟨y.fn,y.pt,up _ y.member,y.index⟩
      exact (r.member_l Z (x := y') (lift yz zx) tw).mpr ((p.member_l Z yz tx).mp zx)
    · intro zw
      obtain_dep ⟨y,yz⟩ := r.onto_l Z (r.trans_l Z w (r.bound_l Z tw) z zw)
      obtain_dep ⟨g,gg,gz⟩ := s.clip_l C hw ca ka sub low high r yz tw zw
        (fun _ a _ b _ ib ab => ta b ((p.functions f fg).bound_l ib).2 a ab)
      let v : Dj_term_m G δ := ⟨g,y.pt,gg,y.index⟩
      let v' : Dj_term_m H δ := ⟨g,y.pt,up g gg,y.index⟩
      obtain_dep ⟨u,_,vu⟩ := p.value_l Z v
      have ux := (p.member_l Z vu tx).mpr ((r.member_l Z (x := v') gz tw).mp zw)
      have uz := (r.eq_l Z (x := v') (y := v') (lift vu ux) gz).mpr (r.refl_l Z v')
      exact uz ▸ ux
  obtain_dep ⟨b,bt,bw⟩ := tw
  exact (I.unique bt tag) ▸ eq.symm ▸ bw

end Dj_support_d

end YesMetaZFC.SetTheory.InnerModel
