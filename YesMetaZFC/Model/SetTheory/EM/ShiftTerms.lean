import YesMetaZFC.Model.SetTheory.EM.ShiftLayer
import YesMetaZFC.SetTheory.InnerModel.Recursion.Composition

/-! # 用临界点列上的有限元函数给出支撑
-/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel Ideal
universe u
variable {M : Structure.{u}} {ω κ X K P B f g i j F n r s t x y p q S : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

/-- r 列举支撑的指标，K ∘ r 给出代入同一代表函数 F 的实参。 -/
set_predicate Fs_term_d / fs_term_m (ω κ X K B x p) in M using Z, Z.1, I :=
  ⟪∃ n ∈ ω, ∃ r s P, ∃ F ∈ B, Fn0_d(n,κ,r) ∧ Formula.satisfies_isRange_iff(p,r) ∧
    Cp0_d(n,κ,κ,r,K,s) ∧ Formula.satisfies_isFunctionSpace_iff(P,n,κ) ∧ Fn0_d(P,X,F) ∧ rd_entry0_sat_l(s,x,F)⟫

theoremₛ Fs_term_d.bounds_l (hw : M.IsOmega ω) (h : Fs_term_d Z ω κ X K B x p) :
    M.mem x X ∧ Finite_d I ω p ∧ M.MemberSubset p κ := by
  obtain_dep ⟨n,nw,r,_,_,_,_,fr,ran,_,_,fn,sx⟩ := h
  have fp := fr.retarget_l (C := p) (fun i v iv => (ran v).mpr ⟨i,iv⟩)
  have fin : Finite_d I ω n := ⟨n,nw,ZF.exists_inclusionInjection Z I (fun _ a => a)⟩
  refine ⟨(fn.bound_l sx).2, ZF.finite_image_l I Z hw fin (fn0_function_l k fp) ?_, ?_⟩
  · intro v vp
    obtain_dep ⟨i,iv⟩ := (ran v).mp vp
    exact ⟨i,(fr.bound_l iv).1,iv⟩
  · intro v vp
    obtain_dep ⟨i,iv⟩ := (ran v).mp vp
    exact (fr.bound_l iv).2

theoremₛ fs_support_graph_l (hw) (κ X K B : M.Domain) :
    ∃ S, ∀ x p, Rd_entry_d x p S ↔ Fs_term_d Z ω κ X K B x p := by
  obtainₛ P, pp := ⟪𝒫(κ)⟫
  obtainₛ A, sa := ⟪X ∪ P⟫
  obtainₛ S, _rs, read := ⟪x,p ∈ A | Fs_term_d(ω,κ,X,K,B,x,p)⟫ using I
  refine ⟨S,fun x p => (read x p).trans ⟨fun h => h.2.2,fun h => ?_⟩⟩
  have b := h.bounds_l Z hw
  exact ⟨(sa x).mpr (.inl b.1),(sa p).mpr (.inr ((pp p).mpr b.2.2)),h⟩

include Z in
theoremₛ fs_range_l (fr : Fn0_d n κ r) (ran : M.IsRangeOf I p r) (ff : Fn0_d κ κ f)
    (fs : Cp0_d n κ κ r f s) (out : M.IsRangeOf I q s) : Ev_image_d I f p q := by
  intro v
  refine (out v).trans ⟨?_,?_⟩
  · rintro ⟨a,av⟩
    obtain_dep ⟨x, ax, xv⟩ := (fs.entry_l fr ff).mp av
    exact ⟨x,(ran x).mpr ⟨a,ax⟩,xv⟩
  · rintro ⟨x,xp,xv⟩
    obtain_dep ⟨a,ax⟩ := (ran x).mp xp
    exact ⟨a,(fs.entry_l fr ff).mpr ⟨x,ax,xv⟩⟩

/-- 避开空档的有限列逐项反拉，长度保持为原模型中的 n。 -/
theoremₛ fs_pull_tuple_l (ok : M.IsOrdinal κ) (sh : Ot_shift_d I κ i j f)
    (fs : Fn0_d n κ s) (ran : M.IsRangeOf I q s) (av : Oc_avoid_d i j q) :
    ∃ r, Fn0_d n κ r ∧ Cp0_d n κ κ r f s := by
  have fn := sh.map_l I
  obtainₛ r, fr, read := ⟪a ∈ n ↦ x ∈ κ | ∃ y ∈ κ,
    rd_entry0_sat_l(a,y,s) ∧ rd_entry0_sat_l(x,y,f)⟫ using I
  case total =>
    intro a an
    obtain_dep ⟨y,yk,ay⟩ := fs.2.1 a an
    have hit : ∃ x, Rd_entry_d x y f := by
      rcases av y ((ran y).mpr ⟨a,ay⟩) with yi | ny
      · exact ⟨y,sh.fix_l I yi⟩
      rcases (ok.compare_eq_l Z.1 yk sh.2.1).imp_right (fun h => h.resolve_left ny) with eq | jy
      · exact ⟨i,eq.symm ▸ sh.move_l I⟩
      · exact sh.onto_l I yk jy
    obtain_dep ⟨x,xy⟩ := hit
    exact ⟨x,y,yk,ay,xy⟩
  case unique =>
    rintro a _ x z ⟨y,_,ay,xy⟩ ⟨u,_,au,zu⟩
    exact (sh.inject_l I Z ok).2 x z u ((fn0_function_l k fs).1.2 _ _ _ ay au ▸ xy) zu
  case bound => exact fun _ _ _ ⟨_,_,_,xy⟩ => fn.input_mem_of_pairMember xy
  refine ⟨r,fn0_of_function_l k fr,fs,fun a an => ?_⟩
  obtain_dep ⟨x,xk,ax⟩ := fr.2.2 a an
  obtain_dep ⟨_, y, yk, ay, xy⟩ := (read a x).mp ax
  exact ⟨x,xk,y,yk,ax,xy,ay⟩

theoremₛ fs_term_action_l (ok) (sh) (map : Fn0_d X X g) (fk : Fn0_d κ κ K)
    (code : ∀ x p, Rd_entry_d x p S ↔ Fs_term_d Z ω κ X K B x p)
    (eval : ∀ {n r t s u P F x y}, M.mem n ω → M.mem F B → Fn0_d P X F → Fn0_d n κ r → Cp0_d n κ κ r f t →
      Cp0_d n κ κ r K s → Cp0_d n κ κ t K u →
      Rd_entry_d s x F → Rd_entry_d u y F → Rd_entry_d x y g) :
    Fs_action_d k κ X S i j f g := by
  have ff := fn0_of_function_l k (sh.map_l I)
  refine ⟨sh,map,?_,?_,?_⟩
  · intro x p y xp xy
    obtain_dep ⟨n,nw,r,s,P,F,fb,fr,ran,cs,sp,fn,sx⟩ := (code x p).mp xp
    obtain_dep ⟨t,ct⟩ := cp0_exists_l k fr ff
    obtain_dep ⟨u,cu⟩ := cp0_exists_l k ct.1 fk
    obtain_dep ⟨w,_,uw⟩ := fn.2.1 u ((sp u).mpr (fn0_function_l k cu.1))
    have eq := (fn0_function_l k map).1.2 _ _ _ (eval nw fb fn fr ct cs cu sx uw) xy
    obtainₛ q, out := ⟪ranₛ(t)⟫ via (fn0_function_l k ct.1)
    exact ⟨q,(code y q).mpr ⟨n,nw,t,u,P,F,fb,ct.1,out,cu,sp,fn,eq ▸ uw⟩, fs_range_l Z fr ran ff ct out⟩
  · intro y q yq av
    obtain_dep ⟨n,nw,t,u,P,F,fb,ft,out,cu,sp,fn,uy⟩ := (code y q).mp yq
    obtain_dep ⟨r,fr,ct⟩ := fs_pull_tuple_l Z ok sh ft out av
    obtain_dep ⟨s,cs⟩ := cp0_exists_l k fr fk
    obtain_dep ⟨x,_,sx⟩ := fn.2.1 s ((sp s).mpr (fn0_function_l k cs.1))
    obtainₛ p, ran := ⟪ranₛ(r)⟫ via (fn0_function_l k fr)
    exact ⟨x,p,(code x p).mpr ⟨n,nw,r,s,P,F,fb,fr,ran,cs,sp,fn,sx⟩,eval nw fb fn fr ct cs cu sx uy,
      fs_range_l Z fr ran ff ct out⟩
  · intro x p xp fixed
    obtain_dep ⟨n,nw,r,s,P,F,fb,fr,ran,cs,_,fn,sx⟩ := (code x p).mp xp
    refine eval nw fb fn fr (t := r) ?_ cs cs sx sx
    refine ⟨fr, fun i hi => ?_⟩
    obtain_dep ⟨z,zk,iz⟩ := fr.2.1 i hi
    exact ⟨z,zk,z,zk,iz,fixed z ((ran z).mpr ⟨i,iz⟩),iz⟩

end YesMetaZFC.SetTheory.Internal
