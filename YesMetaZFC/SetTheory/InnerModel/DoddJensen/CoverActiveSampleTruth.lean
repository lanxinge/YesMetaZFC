import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveSample

/-! # 测度程序在任意代表上的保持

输入 x 的代表在低域上变化。取一个对所有输入同时有效的固定序数 z，
把 z 当作额外常值代表。子程序只需逐点执行一次，最后在同一行上
核对四元有界判定式。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal
universe u
variable {M : Structure.{u}} {ω θ L V W F G η B j Y P U Y' P' F' G' m : M.Domain} {ret : Bool}

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z

theoremₛ Dj_val_m.observe_l {R a N Ξ} {t : Dj_collapse_m k R η B a W N j Ξ} {s : Dj_site_m t}
    (z x w y : Dj_val_m s) (ret : Bool) :
    Dj_at_seed_d j s.ξ fun i => ∀ l a b c, z.at_d i l → x.at_d i a → w.at_d i b → y.at_d i c →
      Dj_observe_d ret l a b c → Dj_observe_d ret z.val x.val w.val y.val := by
  let φ := dj_observe_m ret (.newest : Term 4) (.bound 1) (.bound 2) (.bound 3)
  let f : Fin 4 → M.Domain := Fin.cases z.fn (Fin.cases x.fn (Fin.cases w.fn (fun _ => y.fn)))
  let e (l a b c : M.Domain) : Fin 4 → M.Domain := Fin.cases l (Fin.cases a (Fin.cases b (fun _ => c)))
  let ρ : Env M 4 := ⟨e z.val x.val w.val y.val,fun _ => z.val⟩
  have hc : φ.FreeClosed := by cases ret <;> simp -implicitDefEqProofs [φ,dj_observe_m,Definitional.Formula.FreeClosed]
  have test := t.delta_l Z s (dj_observe_delta_l ..) hc f
    (Fin.cases z.member (Fin.cases x.member (Fin.cases w.member (fun _ => y.member)))) ρ
    (Fin.cases z.out (Fin.cases x.out (Fin.cases w.out (fun _ => y.out))))
  refine test.mono_l ?_
  intro i hit l a b c il ia ib ic src
  have eq := hit (e l a b c) (Fin.cases il (Fin.cases ia (Fin.cases ib (fun _ => ic))))
  simp only [dj_observe_sat_l Z.1] at eq
  exact eq.mp src

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
variable {h : Dj_active_lift_m k ω η B j θ V W Y P} (r : Dj_regular_lift_d L h)
  (u : Ra_measured_m k ω θ U h.target.U Y' P') (eq : u.V = h.predicate)
  (src : Dj_sampled_d ret V W F G) (dst : Dj_sampled_d ret U h.target.U F' G')
  (pos : M.MemberSubset V L) (pos' : M.MemberSubset U L)
include r u eq src dst pos pos'

theoremₛ Dj_regular_lift_d.sample_tracks_l (mf : Rd_entry_d m F P) (mn : M.mem m h.n)
    (tr : Dj_tracks_d η W h.Ξ j h.target.F h.target.B F F') (gn : Fn0_d h.target.U h.target.U G') :
    Dj_tracks_d η W h.Ξ j h.target.F h.target.B G G' := by
  have law := h.truth_l Z mn eq u.model
  apply dj_tracks_l Z h.target
  intro s x y hit
  have vt := r.regular.isCardinal.1.transitive η r.low _ s.low
  obtain_dep ⟨H,ch,all⟩ := src.simultaneous_l C h.omega r.uncountable r.regular r.club pos
    vt (s.win.functions _ x.member)
  obtain_dep ⟨D,du,read⟩ := dst x.val x.inside_l
  obtain_dep ⟨z,zh,zd,zz⟩ := r.sample_point_l C ch (pos' _ du)
  obtain_dep ⟨l,lw,lz,con⟩ := h.target.constant_l Z s zz
  let d : Dj_val_m s := ⟨l,z,lw,lz⟩
  obtain_dep ⟨q,tag,pack⟩ := x.pack_l Z law d
  obtain_dep ⟨w,qw,run⟩ := tr.apply_l Z (h.call_l Z mn mf) q
  have check := s.win.inter_l Z pack (d.observe_l Z x w y ret)
  obtain_dep ⟨i,⟨iv,call⟩,pair,val⟩ := s.win.realize_l Z
    (s.win.inter_l Z (s.win.principal_l Z s.coord) hit) check
  obtain_dep ⟨a,_,ia⟩ := x.row_l iv
  obtain_dep ⟨b,_,ib⟩ := w.row_l iv
  obtain_dep ⟨c,_,ic⟩ := y.row_l iv
  obtain_dep ⟨p,pw,ip⟩ := q.row_l iv
  have old := all i a ia z zh b c ⟨p,pw,pair _ _ _ ip ia (con i iv),run i iv p b ip ib⟩ (call _ _ ia ic)
  have obs := val z a b c (con i iv) ia ib ic old
  obtain_dep ⟨v,_,xv⟩ := gn.2.1 x.val x.inside_l
  have final := read z zd w.val v ⟨q.val,q.inside_l,tag,qw⟩ xv
  exact final.unique_l Z.1 obs ▸ xv

end YesMetaZFC.SetTheory.InnerModel
