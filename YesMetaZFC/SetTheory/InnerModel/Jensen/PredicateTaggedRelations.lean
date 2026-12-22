import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateNameLanguage
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHighHull

/-! # 将多份可截取关系放入同一个谓词

每份关系以自然数标号，只保存载体中的条目。加入一份带不同标号的关系
不改变旧查询。有限次合并仍能在每个旧集合上取迹。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}
variable {C E L N d f g h l : M.Domain}
variable {e e' x' y' f' g' u' v' p' q' t' r' : M.Domain}
variable {Y O W' L' b' a' : M.Domain}

variable (e : Extensional M) (n : Nat) in
set_predicate Rnm_mark_d / rnm_mark_m (X A w) in M using e,n :=
  ⟪∃ v ∈ X, ra_tag_sat_l(X,w,v) ∧ v ∈ A⟫

def Rnm_tagged_d (n : Nat) (X A H : M.Domain) : Prop :=
  ∀ v, M.mem v X → ∀ w, M.mem w X → Ra_tag_d n X w v → (M.mem w H ↔ M.mem v A)

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k


include Z in
theoremₛ Ra_closed_d.tag_l (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (cl : Ra_closed_d B X) (n : Nat) :
    ∃ H, Ra_closed_d H X ∧ M.MemberSubset H X ∧ Rnm_tagged_d n X B H ∧
      ∀ w, M.mem w H → ∃ v, Ra_tag_d n X w v := by
  obtainₛ H,read := ⟪w ∈ X | rnm_mark_sat_l[n] (X,B,w)⟫
  have sub : M.MemberSubset H X := fun w h => ((read w).mp h).1
  refine ⟨H,⟨cl.1,?_⟩,sub,?_,?_⟩
  · intro D dx Q cut
    have tr := ja_value_trans_l K lx
    obtain_dep ⟨Y,yx,ty,dy⟩ := ja_transitive_enclosure_l Z lx dx
    obtain_dep ⟨P,cap⟩ := ra_cut_exists_l k B Y
    let φ : Delta0UnarySchema 2 := {
      code := closedₛ rnm_mark_m n (.bound 1) (.bound 2) .newest
      delta0 := deltaₛ .existsMem _ (.conj (.existsMem _ (.conj (num0_delta_l ..) (kpair0_delta_l ..))) (.mem ..)) }
    let η : Env M 2 := ⟨Fin.cases Y (fun _ => P),fun _ => X⟩
    have sat w : φ.denote η w ↔ Rnm_mark_d n Y P w := readₛ rnm_mark_sat_l Z.1 n ..
    obtain_dep ⟨T,tx,sep⟩ := ja_separation_l Z oa lx dx φ η (Fin.cases yx (fun _ => cl.2 _ yx _ cap))
    have eq : Q = T := by
      refine Z.1.eq_of_same_members Q T fun w => (ra_cut_iff_l.mp cut w).trans (Iff.trans ?_ (sep w).symm)
      refine and_congr_right fun wd => (read w).trans ((and_iff_right (tr D dx w wd)).trans (Iff.trans ?_ (sat w).symm))
      constructor
      · rintro ⟨v,_,⟨t,_,num,tag⟩,vb⟩
        obtain ⟨tt,vy⟩ := tag.mem_l M ty (ty D dy w wd)
        exact ⟨v,vy,⟨t,tt,num,tag⟩,(ra_cut_iff_l.mp cap v).mpr ⟨vy,vb⟩⟩
      · rintro ⟨v,vy,⟨t,tt,num,tag⟩,vp⟩
        exact ⟨v,tr _ yx _ vy,⟨t,tr _ yx _ tt,num,tag⟩,((ra_cut_iff_l.mp cap v).mp vp).2⟩
    exact eq.symm ▸ tx
  · intro v vx w wx tag
    exact (read w).trans ⟨fun ⟨_,_,_,code,h⟩ => (code.unique_l k tag).2 ▸ h,
      fun h => ⟨wx,v,vx,tag,h⟩⟩
  · intro w wh
    obtain_dep ⟨_,v,_,tag,_⟩ := (read w).mp wh
    exact ⟨v,tag⟩

theoremₛ Ra_closed_d.join_l (l : M.Models KP) (a : Ra_closed_d A X) (b : Ra_closed_d B X)
    (join : ∀ x, M.mem x H ↔ M.mem x A ∨ M.mem x B) : Ra_closed_d H X := by
  refine ⟨a.1,?_⟩
  intro D dx Q cut
  obtain_dep ⟨S,left⟩ := ra_cut_exists_l l A D
  obtain_dep ⟨T,right⟩ := ra_cut_exists_l l B D
  obtain_dep ⟨P,px,u⟩ := a.1.union_l l (a.2 _ dx _ left) (b.2 _ dx _ right)
  have eq : P = Q := by
    refine l.1.eq_of_same_members P Q fun z => (u z).trans (Iff.trans ?_ (ra_cut_iff_l.mp cut z).symm)
    rw [ra_cut_iff_l.mp left,ra_cut_iff_l.mp right,join]
    exact and_or_left.symm
  exact eq ▸ px

include Z in
theoremₛ ra_three_predicates_l (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (ca : Ra_closed_d B X) (cb : Ra_closed_d C X) (cc : Ra_closed_d D X) :
    ∃ P, M.MemberSubset P X ∧ Ra_closed_d P X ∧ Rnm_tagged_d 0 X B P ∧
      Rnm_tagged_d 1 X C P ∧ Rnm_tagged_d 2 X D P := by
  obtain_dep ⟨E,ce,es,e,h⟩ := ca.tag_l Z oa lx 0
  obtain_dep ⟨F,cf,fs,f,g⟩ := cb.tag_l Z oa lx 1
  obtain_dep ⟨G,cg,gs,t,u⟩ := cc.tag_l Z oa lx 2
  obtainₛ W,both := ⟪E ∪ F⟫
  obtainₛ P,all := ⟪W ∪ G⟫
  have law x := (all x).trans (or_congr_left (both x))
  have ne {n m : Nat} {x y H} (tag : Ra_tag_d n X x y) (read : ∀ w, M.mem w H → ∃ v, Ra_tag_d m X w v)
      (diff : n ≠ m) : ¬ M.mem x H := fun hx => (read x hx).elim fun _ h => diff (tag.unique_l k h).1
  have sub : M.MemberSubset P X :=
    fun x hx => ((law x).mp hx).elim (fun h => h.elim (es x) (fs x)) (gs x)
  refine ⟨P,sub,(ce.join_l k cf both).join_l k cg all,?_,?_,?_⟩
  · intro y yx x xx tag
    exact (law x).trans ((or_iff_left (ne tag u (by decide))).trans
      ((or_iff_left (ne tag g (by decide))).trans (e _ yx _ xx tag)))
  · intro y yx x xx tag
    exact (law x).trans ((or_iff_left (ne tag u (by decide))).trans
      ((or_iff_right (ne tag h (by decide))).trans (f _ yx _ xx tag)))
  · intro y yx x xx tag
    exact (law x).trans ((or_iff_right (not_or.mpr ⟨ne tag h (by decide),ne tag g (by decide)⟩)).trans
      (t _ yx _ xx tag))

end YesMetaZFC.SetTheory.InnerModel
