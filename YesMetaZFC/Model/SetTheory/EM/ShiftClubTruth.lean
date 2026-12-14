import YesMetaZFC.Model.SetTheory.EM.ShiftLayer
import YesMetaZFC.SetTheory.InnerModel.Jensen.RelationMicro
import YesMetaZFC.SetTheory.Ideal.Nonstationary

/-! # 可编码集在临界点列上的成员真值
-/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel Ideal
universe u
variable {M : Structure.{u}} {ω κ X H S C D i j a b f g p q x y u v R T : M.Domain} (A : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l A
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (wk : M.mem ω κ) (reg : M.IsRegularCardinal I κ)
  (s : Fs_layer_d k ω κ X H S)
local_alias "Good" => Rj_rel_d X (Fs_good_d k κ H)
local_alias "alg" => s.algebra_l A hw wk reg

namespace Fs_layer_d
variable (h : Rj_chart_m X (Fs_good_d k κ H) D)
include hw wk reg s h

theoremₛ entry_l : Good (fun i a => M.mem i (h.π a)) := by
  refine ((h.old.flip_l alg).comp_l alg h.member).congr_l ?_
  intro i ix a _
  exact ⟨fun ⟨_,_,eq,hit⟩ => eq ▸ hit, fun hit => by
    obtain_dep ⟨t,tx,ti⟩ := h.onto i (h.sub i ix)
    exact ⟨t,tx,ti,ti.symm ▸ hit⟩⟩

/-- 一旦越过参数支撑，两点之间的移位不改变成员关系。 -/
theoremₛ homogeneous_l (xx : M.mem x D) :
    ∃ B, Oc_club_d κ B ∧ ∀ i j, M.mem i B → M.mem j B → (M.mem i x ↔ M.mem j x) := by
  obtain_dep ⟨a, ax, rfl⟩ := h.onto x xx
  obtain_dep ⟨R, ⟨C,c,hold⟩, read⟩ := s.entry_l A hw wk reg h
  obtain_dep ⟨E, e, move⟩ := s.seeds
  obtain_dep ⟨T, t, fix⟩ := s.toFs_system_d.fixed_l Z hw reg.isLimitOrdinal ax
  obtain_dep ⟨L, ll, both⟩ := oc_inter_club_l I Z hw wk reg c.1 e
  obtain_dep ⟨B, bb, all⟩ := oc_inter_club_l I Z hw wk reg ll t.1
  have step {i j} (ib : M.mem i B) (jb : M.mem j B) (ij : M.mem i j) : M.mem i (h.π a) ↔ M.mem j (h.π a) := by
    obtain ⟨il,it⟩ := (all i).mp ib
    obtain ⟨ic,ie⟩ := (both i).mp il
    obtain ⟨jc,je⟩ := (both j).mp ((all j).mp jb).1
    obtain_dep ⟨f,g,sh,fg,_⟩ := s.toFs_system_d.move_l Z reg ij (bb.1.1 j jb)
    have carry := hold i ic j jc f g sh fg i a j a (move sh fg ie je (sh.move_l I)) (fix it sh fg)
    have inside v vb := s.trans κ s.index v (bb.1.1 v vb)
    exact (read i (inside i ib) a ax).symm.trans (carry.trans (read j (inside j jb) a ax))
  refine ⟨B,bb,fun i j ib jb => ?_⟩
  rcases reg.isCardinal.1.compare_eq_l Z.1 (bb.1.1 i ib) (bb.1.1 j jb) with rfl | lt | gt
  · rfl
  · exact step ib jb lt
  · exact (step jb ib gt).symm

theoremₛ stationary_l {F} (club : Oc_club_filter_d κ F) (xx) (stat : Oc_stationary_d κ x) : M.mem x F := by
  obtain_dep ⟨B, bb, same⟩ := s.homogeneous_l A hw wk reg h xx
  obtain_dep ⟨i, ix, ib⟩ := stat.2 B bb
  exact (club x).mpr ⟨stat.1, B, bb, fun j jb => (same i j ib jb).mp ix⟩

/-- 可编码的两个标签经移位相互对应时，其截面在共同的尾部同时取真。 -/
theoremₛ trace_l {F} (club) : Good (fun a _ => M.mem (h.π a) F) := by
  obtain_dep ⟨r, rx, rk⟩ := h.onto κ (h.sub κ s.index)
  have sub : Good (fun a _ => M.MemberSubset (h.π a) κ) :=
    ((h.incl_l alg).post_l alg (alg.const_l Z rx)).congr_l fun _ _ _ _ => by rw [rk]
  obtain_dep ⟨R,hr,member⟩ := s.entry_l A hw wk reg h
  obtain_dep ⟨T,ht,small⟩ := sub
  obtain_dep ⟨C,c,left,right⟩ := Fs_system_d.align_l A hw wk reg hr ht
  obtainₛ B, _rb, read := ⟪a,b ∈ X | ∃ v ∈ F, rd_entry0_sat_l(a,v,⌜h.e⌝ₛ)⟫ using I
  have spec a b : Rd_entry_d a b B ↔ M.mem a X ∧ M.mem b X ∧ M.mem (h.π a) F := by
    refine (read a b).trans (and_congr_right fun ax => and_congr_right fun _ => ?_)
    exact ⟨fun ⟨_,vf,av⟩ => (h.eq_l Z av).symm ▸ vf, fun af => ⟨_,af,h.val _ ax⟩⟩
  apply s.toFs_system_d.form_l Z c spec
  intro i j f g a b u v ic jc sh fg au bv
  have m := s.action sh fg
  obtain ⟨ax,ux⟩ := m.map.bound_l au
  obtain ⟨bx,vx⟩ := m.map.bound_l bv
  have low : M.MemberSubset (h.π a) κ ↔ M.MemberSubset (h.π u) κ :=
    (small a ax b bx).symm.trans ((right i ic j jc f g sh fg a b u v au bv).trans (small u ux v vx))
  obtain_dep ⟨L, cl, fixed⟩ := oc_fixed_club_l A hw wk reg
  obtain_dep ⟨E, ce, seeds⟩ := s.seeds
  obtain_dep ⟨W, cw, meet⟩ := oc_inter_club_l I Z hw wk reg cl ce
  have agree t (tw : M.mem t W) (jt : M.mem j t) : M.mem t (h.π a) ↔ M.mem t (h.π u) := by
    have tk := cw.1.1 t tw
    have tx := s.trans κ s.index t tk
    have tt := fixed t ((meet t).mp tw).1 sh jt t tk (KP.mem_irrefl_d k t)
    have tg := seeds sh fg ((meet t).mp tw).2 ((meet t).mp tw).2 tt
    exact (member t tx a ax).symm.trans
      ((left i ic j jc f g sh fg t a t u tg au).trans (member t tx u ux))
  have tail {x y} (low : M.MemberSubset x κ → M.MemberSubset y κ)
      (eq : ∀ t, M.mem t W → M.mem j t → M.mem t x → M.mem t y) (xf : M.mem x F) : M.mem y F := by
    obtain_dep ⟨xk, P, cp, px⟩ := (club x).mp xf
    obtain_dep ⟨Q,cq,both⟩ := oc_inter_club_l I Z hw wk reg cw cp
    obtain_dep ⟨J,cc,after⟩ := oc_tail_club_l k reg.isLimitOrdinal sh.2.1
    obtain_dep ⟨N,cn,on'⟩ := oc_inter_club_l I Z hw wk reg cq cc
    refine (club y).mpr ⟨low xk,N,cn,fun t tn => ?_⟩
    obtain ⟨tq,tj⟩ := (on' t).mp tn
    obtain ⟨tw,tp⟩ := (both t).mp tq
    exact eq t tw ((after t).mp tj).2 (px t tp)
  exact ⟨tail low.mp (fun t tw jt => (agree t tw jt).mp),tail low.mpr (fun t tw jt => (agree t tw jt).mpr)⟩

end Fs_layer_d

end YesMetaZFC.SetTheory.Internal
