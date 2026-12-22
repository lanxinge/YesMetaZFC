import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTheoryRecognition

/-! # 正次数理论的成功见证

将上一份真理论记录 v=⟨b,q,T⟩ 直接用作见证。只须再向第零行查一次
⟨a,⟨p,v⟩,z⟩。对给定的一批有界候选见证，这两种关系各截取一次即可。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}
variable {C E L N d f g h l : M.Domain}

private set_predicate Rth_support_d / rth_support_m (X a p D H w) in M :=
  ⟪∃ z ∈ X, ∃ v ∈ X, kpair0_sat_l(w,z,v) ∧ v ∈ D ∧
    ∃ u ∈ X, kpair0_sat_l(u,p,v) ∧ ∃ y ∈ H, rd_triple0_sat_l(y,a,u,z)⟫

private theoremₛ rth_support_delta_l {n} (X a p D H w : Term n) :
    (rth_support_m X a p D H w).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (.conj (.mem ..)
    (.existsMem _ (.conj (kpair0_delta_l ..) (.existsMem _ (rd_triple0_delta_l ..)))))))

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z in
private theoremₛ rth_support_cut_l (ty : M.TransitiveSet Y) (cl : Rd_closed_d Y)
    (sub : M.MemberSubset Y X) (ay : M.mem a Y) (py : M.mem p Y) (wy : M.mem w Y)
    (cd : Ra_cut_d D Y E) (ch : Ra_cut_d H Y G) :
    Rth_support_d X a p D H w ↔ Rth_support_d Y a p E G w := by
  constructor
  · rintro ⟨z,_,v,_,zv,vd,u,_,pv,y,yh,tag⟩
    obtain ⟨zy,vy⟩ := zv.mem_l M ty wy
    have uy := cl .opair p v p py vy py u (rd_opair_value_l Z.1 pv)
    have yy := cl .triple a u z ay uy zy y (rd_triple_value_l Z.1 tag)
    exact ⟨z,zy,v,vy,zv,(ra_cut_iff_l.mp cd _).mpr ⟨vy,vd⟩,u,uy,pv,y,
      (ra_cut_iff_l.mp ch _).mpr ⟨yy,yh⟩,tag⟩
  · rintro ⟨z,zy,v,vy,zv,ve,u,uy,pv,y,yg,tag⟩
    exact ⟨z,sub _ zy,v,sub _ vy,zv,((ra_cut_iff_l.mp cd _).mp ve).2,u,sub _ uy,pv,y,
      ((ra_cut_iff_l.mp ch _).mp yg).2,tag⟩

variable {e : M.Domain}
variable (lim : M.IsLimitOrdinal θ) (lx : Ja_value_d A θ X)
  (ax : M.mem a X) (px : M.mem p X) (cd : Ra_closed_d D X) (ch : Ra_closed_d H X)
include Z lim lx ax px cd ch

private theoremₛ rth_support_closed_l
    (read : ∀ w, M.mem w W ↔ M.mem w X ∧ Rth_support_d X a p D H w) : Ra_closed_d W X := by
  refine ⟨cd.1,?_⟩
  intro U ux Q cut
  have tr := ja_value_trans_l K lx
  obtain_dep ⟨v,vx,ap⟩ := cd.1.pair_l k ax px
  obtain_dep ⟨s,sx,vu⟩ := cd.1.pair_l k vx ux
  obtain_dep ⟨b,bt,Y,ly,sy⟩ := (ja_limit_l K lim lx s).mp sx
  have yx := ja_value_mem_l K bt ly lx
  have ty := ja_value_trans_l K ly
  have cy := (ja_value_closed_l K (lim.1.mem bt) ly).1
  obtain ⟨vy,uy⟩ := vu.mem_l M ty sy
  obtain ⟨ay,py⟩ := ap.mem_l M ty vy
  obtain_dep ⟨E,de⟩ := ra_cut_exists_l k D Y
  obtain_dep ⟨G,hg⟩ := ra_cut_exists_l k H Y
  have ex := cd.2 _ yx E de
  have gx := ch.2 _ yx G hg
  let φ : Delta0UnarySchema 5 := {
    code := closedₛ rth_support_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest
    delta0 := deltaₛ rth_support_delta_l .. }
  let ρ : Env M 5 := ⟨fun i => [Y,a,p,E,G].get i,fun _ => X⟩
  have sat w : φ.toUnarySchema.denote ρ w ↔ Rth_support_d Y a p E G w := readₛ rth_support_sat_l Z.1 ..
  obtain_dep ⟨R,rx,sep⟩ := ja_separation_l Z lim.1 lx ux φ ρ
    (Fin.cases yx (Fin.cases ax (Fin.cases px (Fin.cases ex (Fin.cases gx (fun j => j.elim0))))))
  have eq : Q = R := by
    refine Z.1.eq_of_same_members Q R fun w => (ra_cut_iff_l.mp cut w).trans
      (Iff.trans ?_ (sep w).symm)
    refine and_congr_right fun wu => (read w).trans ((and_iff_right (tr U ux w wu)).trans ?_)
    exact (rth_support_cut_l Z ty cy (tr _ yx) ay py (ty U uy w wu) de hg).trans (sat w).symm
  exact eq.symm ▸ rx

theoremₛ Rth_positive_d.witness_l (hw : M.IsOmega ω) (ht : Ra_height_d θ X)
    (base : Rth_plot_d k ω c X θ e H) (zero : Num_d 0 e)
    (prev : Rth_level_d k ω c X θ m D θ) (tab : Rth_positive_d k ω c X D θ a p t) :
    ∃ W, Ra_closed_d W X ∧ ∀ z, M.mem z X →
      (M.mem z t ↔ ∃ v, M.mem v X ∧ Rd_entry_d z v W) := by
  obtainₛ W,read := ⟪w ∈ X | Rth_support_d(X,a,p,D,H,w)⟫
  refine ⟨W,rth_support_closed_l Z lim lx ax px cd ch read,?_⟩
  intro z zx
  have hit {y u} (yx : M.mem y X) (tag : Rd_triple_d y a u z) :
      M.mem y H ↔ Ra_mc_row_d k ω c X a u z := by
    obtain_dep ⟨Q,code⟩ := ra_mc_exists_l Z (c := c) (C := X) (ρ := a) (p := u) hw
    exact (base.read_l Z hw lim.1 (.inl ⟨zero,code⟩) yx tag).trans (code z)
  rw [tab z]
  constructor
  · rintro ⟨b,bt,q,qx,T,tx,line,u,⟨r,qt,v,br,pv⟩,yes⟩
    have tag : Rd_triple_d v b q T := ⟨r,qt,br⟩
    have bx := ((ht b).mp bt).1
    have vx := cd.1 .triple b q T bx qx tx v (rd_triple_value_l Z.1 tag)
    have vd := (prev.record_l Z (w := v)).mpr ⟨b,q,T,tag,line⟩
    have ux := cd.1 .opair p v p px vx px u (rd_opair_value_l Z.1 pv)
    obtain_dep ⟨y,code⟩ := pc_triple_exists_l k a u z
    have yx := cd.1 .triple a u z ax ux zx y (rd_triple_value_l Z.1 code)
    obtain_dep ⟨w,wx,zv⟩ := cd.1.pair_l k zx vx
    exact ⟨v,vx,w,zv,(read w).mpr ⟨wx,z,zx,v,vx,zv,vd,u,ux,pv,y,(hit yx code).mpr yes,code⟩⟩
  · rintro ⟨v,vx,w,zv,ww⟩
    obtain_dep ⟨_,_,_,_,_,pair,vd,u,ux,pv,y,yh,code⟩ := (read w).mp ww
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M zv pair
    obtain_dep ⟨b,q,T,⟨r,qt,br⟩,line⟩ := (prev.record_l Z).mp vd
    obtain ⟨bt,qx,tx,_⟩ := (prev.entry_l Z hw lim.1).mp line
    exact ⟨b,bt,q,qx,T,tx,line,u,⟨r,qt,v,br,pv⟩,(hit ((base _).mp yh).1 code).mp yh⟩

end YesMetaZFC.SetTheory.InnerModel
