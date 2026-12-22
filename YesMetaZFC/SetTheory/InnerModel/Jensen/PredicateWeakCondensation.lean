import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateWitnessHull
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGenerationBox

/-! # 传递容器见证下的相对 Jensen 弱凝聚

闭集只需保留非空元素的一个成员和各点的生成证书。逆坍塌先保持原语言的
有界公式。将谓词限制到证书所在的传递容器，就能在坍塌中恢复所有生成数据。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω A H X B D F j x y a b : M.Domain}

structure Ra_weak_d (A H : M.Domain) : Prop where
  closed : Ra_closed_d A H
  hit : ∀ x, M.mem x H → (∃ z, M.mem z x) → ∃ z, M.mem z H ∧ M.mem z x
  box : ∀ x, M.mem x H → ∃ w, M.mem w H ∧ Ra_box_d A x w

theoremₛ Ra_weak_d.witnessed_l (h : Ra_weak_d A H) : Rd_witnessed_d H := by
  refine ⟨h.closed.1,h.hit,?_⟩
  intro x xh
  obtain_dep ⟨w,wh,tr,_,_,_,_,_,_,_,_,_,_,T,tw,_,_,_,gen⟩ := h.box x xh
  obtain_dep ⟨_,_,U,ut,_,xu⟩ := gen.2.2.2.2
  exact ⟨w,wh,tr,tr U (tr T tw U ut) x xu⟩

section
variable (k : M.Models KP)
local_alias "I" => kp_pair_l k
variable (h : Ra_weak_d A H) (tr : M.TransitiveSet B)
  (bij : M.IsSetBijectionFromTo I j B H) (g : Ra_delta_map_d k B H j)
  (trace : ∀ u, M.mem u D ↔ ∃ v, Rd_entry_d u v j ∧ M.mem v A)
include tr bij g trace

/-- 从目标中的一次实际切取恢复源谓词的切取。 -/
private theoremₛ ra_weak_cut_l (xy : Rd_entry_d x y j) (ab : Rd_entry_d a b j)
    (cut : Ra_cut_d A y b) : Ra_cut_d D x a := by
  have sub : M.MemberSubset a x := by
    have s : M.MemberSubset b y := fun _ h => (cut.1 _ h).1
    exact (show M.MemberSubset a x ↔ M.MemberSubset b y by
      transferₛ via g.delta using [ab,xy] reading Formula.satisfies_subset_iff).mpr s
  apply ra_cut_iff_l.mpr
  intro u
  by_cases ux : M.mem u x
  · obtain_dep ⟨v,_,uv⟩ := bij.1.1.2.2 u (tr x (bij.1.1.input_mem_of_pairMember xy) u ux)
    have vy : M.mem v y := by transferₛ from ux via g.delta using [uv,xy] reading Formula.satisfies_mem_iff
    have ua : M.mem u a ↔ M.mem v b := by
      transferₛ via g.delta using [uv,ab] reading Formula.satisfies_mem_iff
    refine ua.trans ((ra_cut_iff_l.mp cut v).trans (and_congr (iff_of_true vy ux) ?_))
    exact ⟨fun va => (trace u).mpr ⟨v,uv,va⟩,fun ud => by
      obtain_dep ⟨z,uz,za⟩ := (trace u).mp ud
      exact bij.1.1.1.2 u z v uz uv ▸ za⟩
  · exact iff_of_false (fun ua => ux (sub u ua)) (fun h => ux h.1)

include h

theoremₛ Ra_weak_d.reflect_l : Ra_closed_d D B ∧
    ∀ x, M.mem x B → ∃ w, M.mem w B ∧ Ra_box_d D x w := by
  have back {x y} (xy : Rd_entry_d x y j) :
      ∃ a b, Rd_entry_d a b j ∧ Ra_cut_d A y b ∧ Ra_cut_d D x a := by
    obtain_dep ⟨b,c⟩ := ra_cut_exists_l k A y
    obtain_dep ⟨a,_,ab⟩ := bij.2 b (h.closed.2 y (bij.1.1.output_mem_of_pairMember xy) b c)
    exact ⟨a,b,ab,c,ra_weak_cut_l k tr bij g trace xy ab c⟩
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro r x y z xb yb zb w val
    obtain_dep ⟨x',hx,xx⟩ := bij.1.1.2.2 x xb
    obtain_dep ⟨y',hy,yy⟩ := bij.1.1.2.2 y yb
    obtain_dep ⟨z',hz,zz⟩ := bij.1.1.2.2 z zb
    obtain_dep ⟨v,vh,op⟩ := h.closed.1.exists_l k r hx hy hz
    obtain_dep ⟨u,ub,uv⟩ := bij.2 v vh
    have same : Rd_fun_d r x y z u ↔ Rd_fun_d r x' y' z' v := by
      transferₛ via g.delta using [xx,yy,zz,uv,k,rd_graph_delta_l,rd_graph_closed_l] reading rd_graph_sat_l
    exact rd_fun_unique_l k.1 (same.mpr op) val ▸ ub
  · intro x xb w cut
    obtain_dep ⟨y,_,xy⟩ := bij.1.1.2.2 x xb
    obtain_dep ⟨a,_,ab,_,s⟩ := back xy
    exact ra_cut_unique_l k.1 s cut ▸ bij.1.1.input_mem_of_pairMember ab
  · intro x xb
    obtain_dep ⟨y,yh,xy⟩ := bij.1.1.2.2 x xb
    obtain_dep ⟨v,vh,box⟩ := h.box y yh
    obtain_dep ⟨w,wb,wv⟩ := bij.2 v vh
    obtain_dep ⟨a,b,ab,ca,cd⟩ := back wv
    have tw := (show M.TransitiveSet w ↔ M.TransitiveSet v by
      transferₛ via g.delta using [wv] reading Formula.satisfies_isTransitive_iff).mpr box.1
    have same : Ra_box_d a x w ↔ Ra_box_d b y v := by
      transferₛ via g.delta using [ab,xy,wv,k,ra_box_delta_l] reading ra_box_sat_l
    exact ⟨w,wb,(ra_box_local_l tw cd).mpr (same.mpr ((ra_box_local_l box.1 ca).mp box))⟩

end
/-- 带谓词的坍塌保持有限基、切取和传递界，并有真实的 Jensen 层号。 -/
theoremₛ Ra_weak_d.collapse_l (Z : M.Models ZF) (hw : M.IsOmega ω)
    (h : Ra_weak_d A H) (ne : ∃ x, M.mem x H) (sub : M.MemberSubset H X) :
    let k := ZF.modelsKP Z
    ∃ B D F j, Ra_level_d D B ∧ M.MemberSubset D B ∧ Mc_iso_d H B F ∧ Ra_fin_map_d k B D X A j ∧
      M.IsSetBijectionFromTo (kp_pair_l k) j B H ∧
      (∀ b y, Rd_entry_d b y j ↔ Rd_entry_d y b F) ∧
      ∀ b, M.mem b D ↔ ∃ y, Rd_entry_d b y j ∧ M.mem y A := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  have wit := h.witnessed_l
  obtain_dep ⟨B,F,tr,iso,_⟩ := mc_collapse_l (ZF.models_kpi_l Z) (wit.ext_l k)
  obtainₛ j,bij,inv := ⟪invₛ(F)⟫ via iso.bijection_l k
  have delta := wit.delta_l k ne tr iso bij inv
  obtainₛ D,d := ⟪x ∈ B | ∃ y, rd_entry0_sat_l(x,y,j) ∧ y ∈ A⟫
  have trace x : M.mem x D ↔ ∃ y, Rd_entry_d x y j ∧ M.mem y A :=
    (d x).trans ⟨And.right,fun s => ⟨s.elim fun _ h => bij.1.1.input_mem_of_pairMember h.1,s⟩⟩
  obtain ⟨cl,box⟩ := h.reflect_l k tr bij delta trace
  have level : Ra_level_d D B := by
    apply ra_covered_level_l Z tr cl
    intro b hb
    obtain_dep ⟨w,wb,good⟩ := box b hb
    exact ra_box_sound_l Z hw tr wb good
  refine ⟨B,D,F,j,level,fun x hx => ((d x).mp hx).1,iso,
    ⟨⟨bij.1.1.mono_target_l I sub,bij.1.2⟩,?_,?_,?_,?_⟩,bij,inv,trace⟩
  · intro _ _ _ _ xu yv
    exact (iso.member _ _ _ _ ((inv _ _).mp xu) ((inv _ _).mp yv)).symm
  · intro _ _ xu tx
    transferₛ from tx via delta.delta using [xu] reading Formula.satisfies_isTransitive_iff
  · intro x a y b xy ab cut
    obtain_dep ⟨v,c⟩ := ra_cut_exists_l k A y
    obtain_dep ⟨u,_,uv⟩ := bij.2 v (h.closed.2 y (bij.1.1.output_mem_of_pairMember xy) v c)
    obtain rfl := ra_cut_unique_l Z.1 (ra_weak_cut_l k tr bij delta trace xy uv c) cut
    exact bij.1.1.1.2 u v b uv ab ▸ c
  · intro r _ _ _ _ _ _ _ _ xx yy zz ww val
    transferₛ from val via delta.delta using [xx,yy,zz,ww,k,rd_graph_delta_l,rd_graph_closed_l] reading rd_graph_sat_l

end YesMetaZFC.SetTheory.InnerModel
