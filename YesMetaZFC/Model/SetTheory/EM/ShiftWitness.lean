import YesMetaZFC.Model.SetTheory.EM.ShiftSupports

/-! # 在共同不动点处将存在见证送回移位的值域
-/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel Ideal
universe u
variable {M : Structure.{u}} {ω κ X H S C D i j a b f g p q x y u v R T : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

namespace Fs_system_d
variable (sys : Fs_system_d k ω κ X H S)
  {t f' g' z : M.Domain} (hw : M.IsOmega ω) (ok : M.IsOrdinal κ)
  (ik : M.mem i κ) (acc : Oc_acc_d C i) (fix : Oc_fixed_d k κ t)
  (s : Fs_action_d k κ X S i j f g) (r : Fs_action_d k κ X S j t f' g')
include sys hw ok ik acc fix s r

/-- 两次前移后，支撑的低部仍有界于 i，高部已越过 t 以前的全部移位。 -/
theoremₛ bound_l (xy : Rd_entry_d x y g) (yz : Rd_entry_d y z g') :
    ∃ d, M.mem d i ∧ ∀ ⦃a b F G⦄, M.mem d a → M.mem b t →
      Fs_action_d k κ X S a b F G → Rd_entry_d z z G := by
  obtain_dep ⟨p, xp⟩ := sys.total x (s.map.bound_l xy).1
  obtain_dep ⟨q, yq, pq⟩ := s.push xp xy
  obtain_dep ⟨w, zw, qw⟩ := r.push yq yz
  obtain_dep ⟨e, ei, _⟩ := acc.1
  obtain_dep ⟨d, _, _, di, early⟩ := oc_after_finite_l I Z hw ok (sys.finite xp).2.1 ik acc ei
  refine ⟨d,di,?_⟩
  intro a b F G da bt act
  apply act.fixed zw
  intro m mw
  by_cases mt : M.mem m t
  · obtain_dep ⟨l, lq, lm⟩ := (qw m).mp mw
    obtain_dep ⟨h, hp, hl⟩ := (pq l).mp lq
    have lj := (r.shift.order_l I lm (r.shift.move_l I)).mpr mt
    have hi := (s.shift.order_l I hl (s.shift.move_l I)).mpr lj
    have ld : M.mem l d := (s.shift.map_l I).1.2 h h l (s.shift.fix_l I hi) hl ▸ early h hp hi
    have md : M.mem m d := (r.shift.map_l I).1.2 l l m (r.shift.fix_l I lj) lm ▸ ld
    exact act.shift.fix_l I ((ok.mem (ok.transitive b act.shift.2.1 a act.shift.1)).transitive d da m md)
  · exact fix act.shift bt m ((sys.finite zw).2.2 m mw) mt

end Fs_system_d

variable (A : M.Models ZFC)
local_alias "z" => ZFC.models_zf_l A
local_alias "l" => ZF.modelsKP z
local_alias "J" => kp_pair_l l
variable (hw : M.IsOmega ω) (wk : M.mem ω κ) (reg : M.IsRegularCardinal J κ)
  (sys : Fs_system_d l ω κ X H S) (c : Oc_shift_d J κ C) (der : Oc_derivative_d κ C D)
  (d : Oc_shift_d J κ D)
include hw wk reg sys c der d

theoremₛ Fs_system_d.reflect_l (left : Fs_stable_d l κ H C R) (right : Fs_stable_d l κ H C T)
    (id' : M.mem i D) (jd : M.mem j D) (s : Ot_shift_d J κ i j f) (fg : Rd_entry_d f g H)
    (xu : Rd_entry_d x u g) (yv : Rd_entry_d y v g)
    (ex : ∃ w, M.mem w X ∧ Rd_entry_d u w R ∧ Rd_entry_d w v T) :
    ∃ w, M.mem w X ∧ Rd_entry_d x w R ∧ Rd_entry_d w y T := by
  have ok := reg.isCardinal.1
  obtain_dep ⟨L, cl, fixed⟩ := oc_fixed_club_l A hw wk reg
  obtain_dep ⟨E, ce, both⟩ := oc_inter_club_l J z hw wk reg d.1 cl
  obtain_dep ⟨t, te, jt⟩ := ce.2 j s.2.1
  obtain ⟨td,tl⟩ := (both t).mp te
  have tk := ce.1.1 t te
  have it := (ok.mem tk).transitive j jt i s.1
  have sub : M.MemberSubset D C := fun m md => c.1.1.2 m (d.1.1.1 m md) ((der m).mp md).2
  obtain_dep ⟨f',g',shift,edge,act⟩ := sys.move_l z reg jt tk
  have gc := sys.action s fg
  obtain_dep ⟨U, _, uU⟩ := act.map.2.1 u (gc.map.bound_l xu).2
  obtain_dep ⟨V, _, vV⟩ := act.map.2.1 v (gc.map.bound_l yv).2
  obtain_dep ⟨m, mi, fixU⟩ := sys.bound_l z hw ok (d.1.1.1 i id') ((der i).mp id').2 (fixed t tl) gc act xu uU
  obtain_dep ⟨n, ni, fixV⟩ := sys.bound_l z hw ok (d.1.1.1 i id') ((der i).mp id').2 (fixed t tl) gc act yv vV
  obtain_dep ⟨e, ei, bound⟩ : ∃ e, M.mem e i ∧ ∀ a, M.mem e a → M.mem a κ → M.mem m a ∧ M.mem n a := by
    rcases (ok.mem (d.1.1.1 i id')).compare_eq_l z.1 mi ni with eq | lt | gt
    · exact ⟨m,mi,fun _ h _ => ⟨h,eq ▸ h⟩⟩
    · exact ⟨n,ni,fun a na ak => ⟨(ok.mem ak).transitive n na m lt,na⟩⟩
    · exact ⟨m,mi,fun a ma ak => ⟨ma,(ok.mem ak).transitive m ma n gt⟩⟩
  obtainₛ B, read := ⟪w ∈ X | rd_entry0_sat_l(U,w,R) ∧ rd_entry0_sat_l(w,V,T)⟫ via₀ l
  obtain_dep ⟨w, wx, uw, wv⟩ := ex
  obtain_dep ⟨W, w', wW⟩ := act.map.2.1 w wx
  have wb := (read W).mpr ⟨w',(left _ (sub _ jd) _ (sub _ td) f' g' shift edge _ _ _ _ uU wW).mp uw,
    (right _ (sub _ jd) _ (sub _ td) f' g' shift edge _ _ _ _ wW vV).mp wv⟩
  obtain_dep ⟨q,p,qb,qp,av⟩ := sys.avoid_l z hw reg c der id' it td
    (fun a ab => ((read a).mp ab).1) ⟨W,wb⟩ ei (by
      intro a b h r ac bc ea bt sh hr u' v' uv bv
      obtain ⟨ma,na⟩ := bound a ea (c.1.1.1 a ac)
      have m := sys.action sh hr
      have hU := fixU ma bt m
      have hV := fixV na bt m
      exact (read u').mpr ⟨(m.map.bound_l uv).1,
        (left a ac b bc h r sh hr _ _ _ _ hU uv).mpr ((read v').mp bv).2.1,
        (right a ac b bc h r sh hr _ _ _ _ uv hV).mpr ((read v').mp bv).2.2⟩)
  have split r (rp : M.mem r p) := av r rp
  obtain_dep ⟨w',p',wp,wq,rel⟩ := act.pull qp (fun r rp =>
    (split r rp).imp_left ((ok.mem s.2.1).transitive i s.1 r))
  have avoid : Oc_avoid_d i j p' := by
    intro r rp
    obtain_dep ⟨h,_,rh⟩ := (shift.map_l J).2.2 r ((sys.finite wp).2.2 r rp)
    rcases split h ((rel h).mpr ⟨r,rp,rh⟩) with hi | ht
    · have rj := (shift.order_l J rh (shift.move_l J)).mpr ((ok.mem tk).transitive i it h hi)
      exact .inl ((shift.map_l J).1.2 r h r rh (shift.fix_l J rj) ▸ hi)
    · exact .inr (fun rj => ht ((shift.order_l J rh (shift.move_l J)).mp rj))
  obtain_dep ⟨w₀,_,ww,ww',_⟩ := gc.pull wp avoid
  obtain ⟨_,uq,qv⟩ := (read q).mp qb
  exact ⟨w₀,(sys.finite ww).1,
    (left _ (sub _ id') _ (sub _ jd) f g s fg _ _ _ _ xu ww').mpr
      ((left _ (sub _ jd) _ (sub _ td) f' g' shift edge _ _ _ _ uU wq).mpr uq),
    (right _ (sub _ id') _ (sub _ jd) f g s fg _ _ _ _ ww' yv).mpr
      ((right _ (sub _ jd) _ (sub _ td) f' g' shift edge _ _ _ _ wq vV).mpr qv)⟩

end YesMetaZFC.SetTheory.Internal
