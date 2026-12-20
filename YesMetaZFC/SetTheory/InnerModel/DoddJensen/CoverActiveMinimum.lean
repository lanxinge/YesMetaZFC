import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveComposition

/-! # 从第 m 级真值到第 m+1 级最小选值

判定一个给定的回答只需较低级的逐点真值。在首个检测等级上，
输入和回答都取常值代表，因而仍然能证明选值的交换律。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Dj_active_lift_m
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω η B j θ V W Y P m n F G F' G' U Y' P' : M.Domain}
  (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
variable (h : Dj_active_lift_m k ω η B j θ V W Y P)
  (u : Ra_measured_m k ω θ U h.target.U Y' P') (eq : u.V = h.predicate)
local_alias "Match" => Dj_match_d η W h.Ξ j h.target.F h.target.B h.target.g h.n
variable (mn : M.mem m h.n) (mf : Rd_entry_d m F P) (mf' : Rd_entry_d m F' P')
  (same : Match m F F')
include h u eq mn mf mf' same

theoremₛ positive_l : Dj_positive_d h.target F F' := by
  intro s p x
  have law := h.truth_l Z mn eq u.model
  obtain_dep ⟨q,tag,pack⟩ := p.pack_l Z law x
  obtain_dep ⟨y,qy,run⟩ := (same.2 mn).apply_l Z (h.call_l Z mn mf) q
  have source :=  h.target.base_l Z
  have target := u.base_l Z
  have hit := s.win.inter_l Z (s.win.principal_l Z s.coord) (s.win.inter_l Z pack (y.nonempty_l Z))
  refine hit.mono_l ?_
  rintro i ⟨iv,pair,nonempty⟩ a b ia ib
  obtain_dep ⟨c,_,ic⟩ := q.row_l iv
  obtain_dep ⟨v,_,iv'⟩ := y.row_l iv
  have read := Ra_pos_d.read_l source.trans (fn0_function_l k (h.toRa_measured_m.bound_l Z mf))
    (pair c a b ic ia ib) (run i iv c v ic iv')
  exact read.trans ((nonempty v iv').trans
    (Ra_pos_d.read_l target.trans (fn0_function_l k (u.bound_l Z mf')) tag qy).symm)

theoremₛ minimum_l (src : Ra_mgraph_d W h.L F G) (dst : Ra_mgraph_d h.target.U u.L F' G') :
    Match n G G' := by
  have pos : Dj_positive_d h.target F F' := h.positive_l Z u eq mn mf mf' same
  have cmp : Dj_compare_d h.target h.L u.L :=
    (h.truth_l Z mn eq u.model).compare_l Z h.rank h.order u.old u.layer u.rank u.order
  suffices tr : Dj_tracks_d η W h.Ξ j h.target.F h.target.B G G' from
    ⟨tr.constant_l Z h.target (fn0_function_l k src.1) (fn0_function_l k dst.1),fun _ => tr⟩
  apply dj_tracks_l Z h.target
  intro s p y hit
  have ans := pos.choose_l Z cmp (h.toRa_measured_m.well_l Z) (u.well_l Z) (p := p) (x := y)
    (hit.mono_l fun _ row a b ia ib => src.2 a b (row a b ia ib))
  obtain_dep ⟨z,_,pz⟩ := dst.1.2.1 p.val p.inside_l
  exact Z.1.eq_of_same_members z y.val (fun x => (dst.2 _ _ pz x).trans (ans x).symm) ▸ pz

end YesMetaZFC.SetTheory.InnerModel.Dj_active_lift_m
