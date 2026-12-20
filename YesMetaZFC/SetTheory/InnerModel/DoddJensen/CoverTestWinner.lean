import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverTestBase

/-! # 规范最小成功者沿逐点求值搬运

若目标另有更早的成功者，就在共同坐标上同时读回较早关系与测试成功。
处理失败时只需把某一个成功者放到更大的支撑上。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Dj_positive_d
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {R η L a X N r Ξ O P H T : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {t : Dj_collapse_m k R η L a X N r Ξ} {s : Dj_site_m t}
local_alias "V" => Dj_val_m s
variable (ok : Dj_positive_d t H T) (cmp : Dj_compare_d t O P)
  (wo : M.IsSetCodedWellOrder I O X) (wt : M.IsSetCodedWellOrder I P t.U)
include ok

include cmp in
theoremₛ win_l {p x : V} (hit : p.two_d x (Ra_win_d X O H)) : Ra_win_d t.U P T p.val x.val := by
  constructor
  · obtain_dep ⟨i,⟨iv,win⟩,yes⟩ := s.win.realize_l Z (s.win.inter_l Z (s.win.principal_l Z s.coord) hit)
      (ok p x)
    obtain_dep ⟨q,_,iq⟩ := p.row_l iv
    obtain_dep ⟨y,_,iy⟩ := x.row_l iv
    exact (yes q y iq iy).mp (win q y iq iy).1
  intro z zu zx good
  obtain_dep ⟨u,f,g,w,fp,gx,wz,keep⟩ := p.extend_l Z x hit zu
  have test := ok f w
  have order := cmp w g
  obtain_dep ⟨i,⟨iv,win⟩,yes,lt⟩ := u.win.realize_l Z (u.win.inter_l Z (u.win.principal_l Z u.coord) keep)
    (u.win.inter_l Z test order)
  obtain_dep ⟨q,_,iq⟩ := f.row_l iv
  obtain_dep ⟨y,_,iy⟩ := g.row_l iv
  obtain_dep ⟨v,vx,iv'⟩ := w.row_l iv
  have edge := lt v y iv' iy
  have pos := yes q v iq iv'
  rw [wz,gx] at edge
  rw [fp,wz] at pos
  exact (win _ _ iq iy).2 v vx (edge.mpr zx) (pos.mpr good)

include wo in
/-- 任何目标成功点都迫使代表的回答非空。 -/
private theoremₛ some_l {p x : V} (hit : p.two_d x (fun q y => Ra_answer_d X y (Ra_win_d X O H q)))
    {z} (zu : M.mem z t.U) (pos : Ra_pos_d t.U T p.val z) : ∃ w, M.mem w x.val := by
  obtain_dep ⟨u,f,g,w,fp,gx,wz,keep⟩ := p.extend_l Z x hit zu
  obtain_dep ⟨i,⟨iv,ans⟩,test,ne⟩ := u.win.realize_l Z (u.win.inter_l Z (u.win.principal_l Z u.coord) keep)
    (u.win.inter_l Z (ok f w) (g.nonempty_l Z))
  obtain_dep ⟨q,_,iq⟩ := f.row_l iv
  obtain_dep ⟨y,_,iy⟩ := g.row_l iv
  obtain_dep ⟨v,vx,iv'⟩ := w.row_l iv
  have yes := test q v iq iv'
  rw [fp,wz] at yes
  obtain_dep ⟨z',zx,win⟩ := (ra_win_iff_l Z wo).mpr ⟨v,vx,yes.mpr pos⟩
  rw [← gx]
  exact (ne y iy).mp ⟨z',(ans q y iq iy z').mpr ⟨zx,win⟩⟩

include cmp wo wt

theoremₛ choose_l {p x : V} (hit : p.two_d x (fun q y => Ra_answer_d X y (Ra_win_d X O H q))) :
    Ra_answer_d t.U x.val (Ra_win_d t.U P T p.val) := by
  have sound z (zx : M.mem z x.val) : Ra_win_d t.U P T p.val z := by
    have zu := t.iso.transitive _ x.inside_l _ zx
    obtain_dep ⟨u,f,g,w,fp,gx,wz,keep⟩ := p.extend_l Z x hit zu
    have rows : f.two_d w (Ra_win_d X O H) := by
      refine (u.win.inter_l Z (u.win.principal_l Z u.coord) (u.win.inter_l Z keep (w.member_l Z g))).mono_l ?_
      rintro i ⟨iv,ans,edge⟩ q v iq iv'
      obtain_dep ⟨y,_,iy⟩ := g.row_l iv
      have mem := edge v y iv' iy
      rw [wz,gx] at mem
      exact ((ans q y iq iy v).mp (mem.mpr zx)).2
    have win := ok.win_l Z cmp rows
    rwa [fp,wz] at win
  intro z
  refine ⟨fun zx => ⟨t.iso.transitive _ x.inside_l _ zx,sound z zx⟩,?_⟩
  rintro ⟨zu,win⟩
  obtain_dep ⟨w,wx⟩ := ok.some_l Z wo hit zu win.1
  exact (sound w wx).unique_l k wt (t.iso.transitive _ x.inside_l _ wx) zu win ▸ wx

/-- 常值参数的最小成功者仍是常值像。 -/
theoremₛ minimum_l {p q y} (pq : Rd_entry_d p q t.g) (yu : M.mem y t.U)
    (win : Ra_win_d t.U P T q y) : ∃ x, Rd_entry_d x y t.g := by
  obtain_dep ⟨s,f,fw,fy⟩ := t.onto_l Z yu
  obtain_dep ⟨a,aw,aq,con⟩ := t.constant_l Z s pq
  let u : Dj_val_m s := ⟨a,q,aw,aq⟩
  let v : Dj_val_m s := ⟨f,y,fw,fy⟩
  obtain_dep ⟨i,iv,hit⟩ := s.win.realize_l Z (s.win.principal_l Z s.coord) (ok u v)
  obtain_dep ⟨z,zx,iz⟩ := v.row_l iv
  have good := (hit p z (con i iv) iz).mpr win.1
  obtain_dep ⟨x,xx,best⟩ := (ra_win_iff_l Z wo).mpr ⟨z,zx,good⟩
  obtain_dep ⟨w,wu,xw⟩ := t.map.inject.1.2.2 x xx
  obtain_dep ⟨l,lw,lv,cx⟩ := t.constant_l Z s xw
  let d : Dj_val_m s := ⟨l,w,lw,lv⟩
  have always : u.two_d d (Ra_win_d X O H) := by
    refine (s.win.principal_l Z s.coord).mono_l ?_
    intro j jv a b ja jb
    have pa := u.unique_l (con j jv) ja
    have xb := d.unique_l (cx j jv) jb
    exact pa ▸ xb ▸ best
  have bw := ok.win_l Z cmp always
  have eq : w = y := bw.unique_l k wt wu yu win
  exact ⟨x,eq ▸ xw⟩

end YesMetaZFC.SetTheory.InnerModel.Dj_positive_d
