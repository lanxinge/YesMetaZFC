import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicatePureClub

/-! # 内部 Σ₁ 问题是可截取关系的投影

把传递小载体、谓词迹、结构关系和真值记录装进四元组。核验一批给定的包时，
所有小载体都在一个传递集内，只须向解释谓词取一次截面。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}
variable {C E L N d f g h l : M.Domain}

variable (l : M.Models KP) in
private set_predicate Rth_package_d / rth_package_m (X B u a i s w) in M using l,l.1 :=
  ⟪∃ z ∈ X, ∃ v ∈ X, kpair0_sat_l(w,z,v) ∧
    ∃ U ∈ X, ∃ D ∈ X, ∃ S ∈ X, ∃ W ∈ X, Se_quad_d(v,U,D,S,W) ∧ Ra_cut_d(B,U,D) ∧
      Ra_swc_d(z,U,D,S,W,u,a,i,s)⟫

private theoremₛ rth_package_delta_l {n} (X B u a i s w : Term n) :
    (rth_package_m X B u a i s w).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (.existsMem _ (.existsMem _
    (.existsMem _ (.existsMem _ (.conj (se_quad_delta_l ..)
      (.conj (ra_cut_delta_l ..) (ra_swc_delta_l ..)))))))))

private theoremₛ rth_package_window_l {l : M.Models KP} (ty : M.TransitiveSet Y)
    (sub : M.MemberSubset Y X) (wy : M.mem w Y) (cut : Ra_cut_d B Y P) :
    Rth_package_d l X B u a i s w ↔ Rth_package_d l Y P u a i s w := by
  have same {U D} (uy : M.mem U Y) : Ra_cut_d B U D ↔ Ra_cut_d P U D := by
    simp only [ra_cut_iff_l]
    exact forall_congr' fun x => iff_congr Iff.rfl (and_congr_right fun xu =>
      ((ra_cut_iff_l.mp cut x).trans (and_iff_right (ty U uy x xu))).symm)
  constructor
  · rintro ⟨z,_,v,_,zv,U,_,D,_,S,_,W,_,code,h,cert⟩
    obtain ⟨zy,vy⟩ := zv.mem_l M ty wy
    obtain ⟨uy,dy,sy,wy'⟩ := (se_quad_l.mp code).mem_l ty vy
    exact ⟨z,zy,v,vy,zv,U,uy,D,dy,S,sy,W,wy',code,(same uy).mp h,cert⟩
  · rintro ⟨z,zy,v,vy,zv,U,uy,D,dy,S,sy,W,wy',code,h,cert⟩
    exact ⟨z,sub _ zy,v,sub _ vy,zv,U,sub _ uy,D,sub _ dy,S,sub _ sy,W,sub _ wy',code,(same uy).mpr h,cert⟩

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) (cl : Ra_closed_d B X)
include hw oa lx hs cl

theoremₛ ja_s1_projection_l (ha : Ss1_formula_d I ω a m F r) (ux : M.mem u X)
    (iw : M.mem i ω) (sx : M.mem s X) :
    ∃ H, Ra_closed_d H X ∧ ∀ z, M.mem z X →
      (Ssk_wit_d I ω c X u a i s z ↔ ∃ v, M.mem v X ∧ Rd_entry_d z v H) := by
  have tr := ja_value_trans_l K lx
  have ax := ja_sformula_mem_l Z hw oa lx ux ha.1
  have ix := ja_nat_subset_l Z hw lx ux i iw
  obtainₛ H,read := ⟪w ∈ X | Rth_package_d(X,B,u,a,i,s,w)⟫
  refine ⟨H,⟨cl.1,?_⟩,?_⟩
  · intro D dx Q cut
    obtain_dep ⟨Y,yx,ty,dy⟩ := ja_transitive_enclosure_l Z lx dx
    obtain_dep ⟨P,cap⟩ := ra_cut_exists_l k B Y
    have px := cl.2 _ yx _ cap
    let φ : Delta0UnarySchema 6 := {
      code := closedₛ rth_package_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) .newest
      delta0 := deltaₛ rth_package_delta_l .. }
    let η : Env M 6 := ⟨fun j => [Y,P,u,a,i,s].get j,fun _ => X⟩
    have sat w : φ.toUnarySchema.denote η w ↔ Rth_package_d k Y P u a i s w := readₛ rth_package_sat_l k ..
    obtain_dep ⟨T,tx,sep⟩ := ja_separation_l Z oa lx dx φ η
      (Fin.cases yx (Fin.cases px (Fin.cases ux (Fin.cases ax (Fin.cases ix (Fin.cases sx (fun j => j.elim0)))))))
    have eq : Q = T := by
      refine Z.1.eq_of_same_members Q T fun w => (ra_cut_iff_l.mp cut w).trans (Iff.trans ?_ (sep w).symm)
      exact and_congr_right fun wd => (read w).trans ((and_iff_right (tr _ dx _ wd)).trans
        ((rth_package_window_l ty (tr _ yx) (ty _ dy w wd) cap).trans (sat w).symm))
    exact eq.symm ▸ tx
  · intro z zx
    rw [ja_s1_witness_cert_l Z hw oa lx hs cl ha ax ux iw zx]
    constructor
    · rintro ⟨U,D,S,W,cut,cert⟩
      obtain_dep ⟨v,tag⟩ := rd_quad_exists_l k U.val D.val S.val W.val
      have vx := tag.closed_l k cl.1 U.property D.property S.property W.property
      obtain_dep ⟨w,wx,zv⟩ := cl.1.pair_l k zx vx
      exact ⟨v,vx,w,zv,(read w).mpr ⟨wx,z,zx,v,vx,zv,_,U.property,_,D.property,_,S.property,_,W.property,
        se_quad_l.mpr tag,cut,cert⟩⟩
    · rintro ⟨v,_,w,zv,wh⟩
      obtain_dep ⟨_,_,_,_,_,pair,U,uy,D,dy,S,sy,W,wy,_,cut,cert⟩ := (read w).mp wh
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M zv pair
      exact ⟨⟨U,uy⟩,⟨D,dy⟩,⟨S,sy⟩,⟨W,wy⟩,cut,cert⟩

theoremₛ Ra_mc_d.witness_l (ax : M.mem a X) (px : M.mem p X)
    (tab : Ra_mc_d k ω c X a p t) :
    ∃ H, Ra_closed_d H X ∧ ∀ z, M.mem z X →
      (M.mem z t ↔ ∃ v, M.mem v X ∧ Rd_entry_d z v H) := by
  have tr := ja_value_trans_l K lx
  let N := smdl_structure_l I (R := R) hs.1.2.1
  let η : Env N 2 := ⟨fun j => [⟨a,ax⟩,⟨p,px⟩].get j,fun _ => ⟨p,px⟩⟩
  obtain_dep ⟨φ,pr,hc,uniform⟩ := ra_mc_formula_l Z hw
  have read := uniform oa lx hs cl
  obtain_dep ⟨u,n,F,r,i,b,s,ha,iw,bw,fn,query⟩ :=
    pr_s1_query_l Z hw hs tr (fun _ h => h) px pr hc η (fun i => (η.bound i).property)
  have sx := rd_finite_seq_mem_l Z hw cl.1 px bw fn
  obtain_dep ⟨H,closed,check⟩ := ja_s1_projection_l Z hw oa lx hs cl ha px iw sx
  refine ⟨H,closed,fun z zx => ?_⟩
  let x : N.Domain := ⟨z,zx⟩
  exact (tab z).trans ((read (η.push x)).symm.trans ((query x).symm.trans (check z zx)))

omit oa lx cl in
/-- 在旧高度若仍无短 club，缺失必在首级，且有一个具体的谓词截面不在旧层中。 -/
theoremₛ Rth_drop_d.club_or_cut_l (lim : M.IsLimitOrdinal θ) (level : Ja_value_d A θ X)
    (ht : Ra_height_d θ X) (kt : M.mem κ θ) (num : Ra_local_size_d κ θ X)
    (drop : Rth_drop_d k ω c X θ κ n D ρ) :
    (∃ C, Ra_approach_d k κ θ X C) ∨
    (Num_d 0 n ∧ ∃ Y, M.mem Y X ∧ ∃ P, Ra_cut_d B Y P ∧ ¬ M.mem P X) := by
  obtain_dep ⟨rt,p,px,t,tab,out⟩ := drop.missing_l Z hw lim.1 kt
  have cases := tab
  rcases cases with ⟨zero,base⟩ | ⟨m,mn,_⟩
  · by_cases amen : Ra_closed_d B X
    · obtain_dep ⟨H,closed,read⟩ := base.witness_l Z hw lim.1 level hs amen ((ht _).mp rt).1 px
      exact .inl (tab.club_l Z hw lim level ht kt num rt out closed read)
    · refine .inr ⟨zero,Classical.byContradiction ?_⟩
      intro no
      exact amen ⟨(ja_value_closed_l K lim.1 level).1,fun Y yx P cut =>
        Classical.byContradiction fun miss => no ⟨Y,yx,P,cut,miss⟩⟩
  · exact .inl (drop.positive_club_l Z hw lim level ht kt num hs mn)

end YesMetaZFC.SetTheory.InnerModel
