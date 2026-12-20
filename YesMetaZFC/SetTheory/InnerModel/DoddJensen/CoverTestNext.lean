import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverTestWinner

/-! # 高阶商中逐级保持选值

旧求值返回成功标记，最小搜索使用上一层的成功点，其他输入统一失败。
三种情况逐行核验。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω R η L a X Y N r b β P G S H T F D : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {h : Dj_test_m k ω R η L a X Y N r} {t : Dj_target_m h} {s : Dj_site_m t.toDj_collapse_m}
local_alias "V" => Dj_val_m s

namespace Dj_val_m
variable (x : V)

theoremₛ tag_l {n : Nat} {y} (tag : Ra_tag_d n t.U x.val y) :
    ∃ p : V, p.val = y ∧ x.two_d p (Ra_tag_d n X) := by
  obtain_dep ⟨z,_,num,pair⟩ := tag
  obtain_dep ⟨d,p,dz,py⟩ := x.unpack_l Z (t.los_l Z) pair
  subst z y
  refine ⟨p,rfl,(s.win.inter_l Z (s.win.principal_l Z s.coord)
    (s.win.inter_l Z (d.num_l Z n) (x.pair_l Z d p))).mono_l ?_⟩
  rintro i ⟨iv,number,code⟩ u v iu iv'
  obtain_dep ⟨w,wx,iw⟩ := d.row_l iv
  exact ⟨w,wx,(number w iw).mpr num,(code u w v iu iw iv').mpr pair⟩

theoremₛ untagged_l {n : Nat} (none : ¬ ∃ p, Ra_tag_d n t.U x.val p) :
    x.on_d (fun a => ¬ ∃ p, Ra_tag_d n X a p) := by
  by_cases pair : ∃ a b, KPair_d M x.val a b
  · obtain_dep ⟨a,b,ab⟩ := pair
    obtain_dep ⟨z,p,za,pb⟩ := x.unpack_l Z (t.los_l Z) ab
    subst a b
    refine (s.win.inter_l Z (s.win.principal_l Z s.coord)
      (s.win.inter_l Z (z.num_l Z n) (x.pair_l Z z p))).mono_l ?_
    rintro i ⟨iv,number,code⟩ q iq ⟨c,d,_,num,tg⟩
    obtain_dep ⟨u,_,iu⟩ := z.row_l iv
    obtain_dep ⟨v,_,iw⟩ := p.row_l iv
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M tg ((code q u v iq iu iw).mpr ab)
    exact none ⟨_,_,z.inside_l,(number _ iu).mp num,ab⟩
  · have test := x.is_pair_l Z
    refine Dj_at_seed_d.mono_l test ?_
    rintro _ eq a ia ⟨p,z,_,_,tag⟩
    exact pair ((eq a ia).mp ⟨z,p,tag⟩)

variable {Ξ : M.Domain} {u : Dj_collapse_m k R η L a X N r Ξ} {v : Dj_site_m u} in
theoremₛ singleton_l (x y : Dj_val_m v) :
    x.two_d y (fun a b => M.IsSingletonOf a b ↔ M.IsSingletonOf x.val y.val) := by
  apply x.delta₂_l Z y (P := M.IsSingletonOf) (φ := pair0_m (.bound 0) (.bound 1) (.bound 1))
    (pair0_delta_l ..) (by simp -implicitDefEqProofs)
  intro ρ
  refine (pair0_sat_l Z.1 ρ (.bound 0) (.bound 1) (.bound 1)).trans ?_
  exact forall_congr' fun _ => iff_congr Iff.rfl ⟨fun h => h.elim id id,Or.inl⟩

end Dj_val_m

namespace Dj_tracks_d
variable (tr : Dj_tracks_d η X h.Ξ r t.F t.B G S) (pr : Ra_program_d k X h.S G)
  (fn : M.IsSetFunctionFromTo I G X X) (sn : M.IsSetFunctionFromTo I S t.U t.U)
  (src : Ra_tm_graph_d k X G H) (dst : Ra_tm_graph_d k t.U S T)
include tr pr fn sn src dst

private theoremₛ answer_l (ev : Ra_program_d k X h.S H) {p y : V}
    (hit : p.two_d y (fun a b => Ra_answer_d X b (fun x => Rd_entry_d a x H))) :
    Ra_answer_d t.U y.val (fun x => Rd_entry_d p.val x T) := by
  have eval := tr.evaluator_l Z (t.los_l Z) (t.call_l Z pr fn) fn sn src dst
  obtain_dep ⟨z,pz,run⟩ := eval.apply_l Z (t.call_l Z ev src.1) p
  obtain_dep ⟨i,⟨iv,ans⟩,one⟩ := s.win.realize_l Z (s.win.inter_l Z (s.win.principal_l Z s.coord) hit)
    (y.singleton_l Z z)
  obtain_dep ⟨a,_,ia⟩ := p.row_l iv
  obtain_dep ⟨b,_,ib⟩ := y.row_l iv
  obtain_dep ⟨c,cx,ic⟩ := z.row_l iv
  have single := (ans a b ia ib).success_l (fun _ _ _ _ => src.1.1.2 a _ _) cx (run i iv a c ia ic)
  have val := (one b c ib ic).mp single
  exact fun v => (val v).trans ⟨fun e => e.symm ▸ And.intro z.inside_l pz,
    fun h => dst.1.1.2 _ _ _ h.2 pz⟩

theoremₛ next_l (ob : M.IsOrdinal b) (ly : Ja_value_d R b t.U)
    (oβ : M.IsOrdinal β) (ord : Ra_order_value_d R β t.U P) (ev : Ra_program_d k X h.S H)
    (left : Ra_jump_d k X h.O H F) (right : Ra_jump_d k t.U P T D) :
    Dj_tracks_d η X h.Ξ r t.F t.B F D := by
  apply dj_tracks_l Z t.toDj_collapse_m
  intro s x y hit
  obtain_dep ⟨v,_,xv⟩ := right.1.2.2 x.val x.inside_l
  suffices y.val = v from this.symm ▸ xv
  by_cases old : ∃ p, Ra_tag_d 0 t.U x.val p
  · obtain_dep ⟨q,tag⟩ := old
    obtain_dep ⟨p,pq,tg⟩ := x.tag_l Z tag
    subst q
    have ans : p.two_d y (fun a b => Ra_answer_d X b (fun z => Rd_entry_d a z H)) := by
      refine (s.win.inter_l Z (s.win.principal_l Z s.coord) (s.win.inter_l Z tg hit)).mono_l ?_
      rintro i ⟨iv,code,call⟩ a b ia ib
      obtain_dep ⟨u,_,iu⟩ := x.row_l iv
      exact left.eval_l (p.mem_l ia) (code _ _ iu ia) (call _ _ iu ib)
    have out := tr.answer_l Z pr fn sn src dst ev ans
    exact Z.1.eq_of_same_members _ _ fun z => (out z).trans (right.eval_l p.inside_l tag xv z).symm
  by_cases search : ∃ p, Ra_tag_d 1 t.U x.val p
  · obtain_dep ⟨q,tag⟩ := search
    obtain_dep ⟨p,pq,tg⟩ := x.tag_l Z tag
    subst q
    have ans : p.two_d y (fun a b => Ra_answer_d X b (Ra_win_d X h.O H a)) := by
      refine (s.win.inter_l Z (s.win.principal_l Z s.coord) (s.win.inter_l Z tg hit)).mono_l ?_
      rintro i ⟨iv,code,call⟩ a b ia ib
      obtain_dep ⟨u,_,iu⟩ := x.row_l iv
      exact left.choose_l (p.mem_l ia) (code _ _ iu ia) (call _ _ iu ib)
    have pos : Dj_positive_d t.toDj_collapse_m H T := tr.pos_l Z (t.los_l Z) (t.call_l Z pr fn) fn sn src dst
    have cmp : Dj_compare_d t.toDj_collapse_m h.O P := (t.los_l Z).compare_l Z h.index h.order ob ly oβ ord
    have out := pos.choose_l Z cmp (ra_order_coherence_l K h.index h.order).2.1
      (ra_order_coherence_l K oβ ord).2.1 ans
    exact Z.1.eq_of_same_members _ _ fun z => (out z).trans (right.choose_l p.inside_l tag xv z).symm
  have no := s.win.inter_l Z (x.untagged_l Z old) (x.untagged_l Z search)
  obtain_dep ⟨i,⟨iv,call⟩,⟨none₀,none₁⟩,eq⟩ := s.win.realize_l Z
    (s.win.inter_l Z (s.win.principal_l Z s.coord) hit) (s.win.inter_l Z no (y.num_l Z 0))
  obtain_dep ⟨u,_,iu⟩ := x.row_l iv
  obtain_dep ⟨w,_,iw⟩ := y.row_l iv
  have fail : Num_d 0 w := by
    intro z zw
    rcases ((left.2 u w (call _ _ iu iw) z).mp zw).2 with ⟨p,_,tg,_⟩ | ⟨p,_,tg,_⟩
    · exact none₀ u iu ⟨p,tg⟩
    · exact none₁ u iu ⟨p,tg⟩
  apply num_unique_l Z.1 ((eq w iw).mp fail)
  intro z zv
  rcases ((right.2 _ v xv z).mp zv).2 with ⟨p,_,tg,_⟩ | ⟨p,_,tg,_⟩
  · exact old ⟨p,tg⟩
  · exact search ⟨p,tg⟩

end Dj_tracks_d
end YesMetaZFC.SetTheory.InnerModel
