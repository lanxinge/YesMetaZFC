import YesMetaZFC.SetTheory.Collapse.OrdinalParameter
import YesMetaZFC.SetTheory.Ideal.ClubIntersection
import YesMetaZFC.SetTheory.Card.SmallBound

/-! # 含有一条 club 的 Mostowski 坍塌

若 H 含有 θ 和一条 θ 上的 club 的每个点，坍塌固定 θ，且在给定 club
的某条子 club 上逐点不动。不要求 H 传递或初等。
-/

namespace YesMetaZFC.SetTheory.Mc_iso_d
open Definitional.Project InnerModel Ideal
universe u
variable {M : Structure.{u}} {ω θ ξ β N H F D : M.Domain}
variable (Z : M.Models ZF) (h : Mc_iso_d H N F) (tr : M.TransitiveSet N)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
include h tr Z

theoremₛ fixed_l (sub : M.MemberSubset ξ H) (tx : M.TransitiveSet ξ) :
    ∀ x, M.mem x ξ → Rd_entry_d x x F := by
  intro x hx
  obtain_dep ⟨y,_,xy⟩ := h.function.2.1 x (sub x hx)
  exact (mc_fixed_transitive_l K tx sub hx (h.toMc_map_d.canonical_l K tr xy)).symm ▸ xy

/-- 若 H 与 β 的交本身是初段，β 的坍塌值就是这段。 -/
theoremₛ segment_l (tx : M.TransitiveSet ξ) (bh : M.mem β H)
    (cut : ∀ y, M.mem y ξ ↔ M.mem y β ∧ M.mem y H) : Rd_entry_d β ξ F := by
  obtain_dep ⟨v,vn,bv⟩ := h.function.2.1 β bh
  have fixed := h.fixed_l Z tr (fun y hy => ((cut y).mp hy).2) tx
  have eq : v = ξ := by
    apply Z.1.eq_of_same_members
    intro y
    constructor
    · intro yv
      obtain_dep ⟨x,xy⟩ := h.onto y (tr v vn y yv)
      have hx := (cut x).mpr ⟨(h.member _ _ _ _ xy bv).mpr yv,(h.function.bound_l xy).1⟩
      exact (fn0_function_l k h.function).1.2 _ _ _ (fixed x hx) xy ▸ hx
    · exact fun hy => (h.member _ _ _ _ (fixed y hy) bv).mp ((cut y).mp hy).1
  exact eq ▸ bv

theoremₛ club_l (hw : M.IsOmega ω) (wt : M.mem ω θ) (reg : M.IsRegularCardinal I θ)
    (th : M.mem θ H) (club : Oc_club_d θ D) (dh : M.MemberSubset D H) :
    Rd_entry_d θ θ F ∧ ∃ E, Oc_club_d θ E ∧ M.MemberSubset E D ∧ ∀ i, M.mem i E → Rd_entry_d i i F := by
  have ot := reg.isCardinal.1
  obtain_dep ⟨b,_,tb⟩ := h.function.2.1 θ th
  obtain ⟨ob,sub⟩ := mc_value_ordinal_bound_l K ot (h.toMc_map_d.canonical_l K tr tb)
  have tt : Rd_entry_d θ θ F := by
    rcases KP.ordinal_trichotomy_l k ob ot with eq | bt | gt
    · exact eq ▸ tb
    · obtainₛ g,r := ⟪F ↾ D⟫ using I
      have fn := r.isSetFunctionFromTo (fn0_function_l k h.function) dh
      have inj : M.IsSetInjectionFromTo I g D b := by
        refine ⟨⟨fn.1,fn.2.1,?_⟩,fun x y z xz yz =>
          h.injective x y z ((r.2 x z).mp xz).2 ((r.2 y z).mp yz).2⟩
        intro x xd
        obtain_dep ⟨y,_,xy⟩ := fn.2.2 x xd
        exact ⟨y,(h.member _ _ _ _ ((r.2 x y).mp xy).2 tb).mp (club.1.1 x xd),xy⟩
      obtain_dep ⟨t,ht,bd⟩ := (ZF.small_subset_bounded_l I Z reg club.1.1 bt ⟨g,inj⟩).exists_bound
      obtain_dep ⟨x,xd,tx⟩ := club.2 t ht
      rcases bd x xd with e | xt
      · exact (KP.mem_irrefl_d k t (e ▸ tx)).elim
      · exact (KP.mem_irrefl_d k t ((ot.mem ht).transitive x xt t tx)).elim
    · exact (KP.mem_irrefl_d k θ (sub θ gt)).elim
  obtainₛ j,bj,inv := ⟪invₛ(F)⟫ via h.bijection_l k
  obtainₛ f,res := ⟪j ↾ θ⟫ using I
  have fn := res.isSetFunctionFromTo bj.1.1 (tr θ (h.function.bound_l tt).2)
  have seq := (fn0_of_function_l k fn).retarget_l (C := θ) fun x y xy =>
    (h.member _ _ _ _ ((inv x y).mp ((res.2 x y).mp xy).2) tt).mpr ((res.2 x y).mp xy).1
  obtain_dep ⟨B,cb,closed⟩ := oc_fn_club_l I Z hw wt reg seq
  obtain_dep ⟨E,ce,both⟩ := oc_inter_club_l I Z hw wt reg club cb
  refine ⟨tt,E,ce,fun i ie => ((both i).mp ie).1,?_⟩
  intro i ie
  obtain ⟨id',ib⟩ := (both i).mp ie
  obtain ⟨it,lim,cl⟩ := (closed i).mp ib
  obtain_dep ⟨z,_,iz⟩ := h.function.2.1 i (dh i id')
  obtain ⟨oz,zi⟩ := mc_value_ordinal_bound_l K lim.1 (h.toMc_map_d.canonical_l K tr iz)
  rcases KP.ordinal_trichotomy_l k oz lim.1 with eq | lt | gt
  · exact eq ▸ iz
  · exact (KP.mem_irrefl_d k i (cl z i lt ((res.2 z i).mpr
      ⟨ot.transitive i it z lt,(inv z i).mpr iz⟩))).elim
  · exact (KP.mem_irrefl_d k i (zi i gt)).elim

end YesMetaZFC.SetTheory.Mc_iso_d
