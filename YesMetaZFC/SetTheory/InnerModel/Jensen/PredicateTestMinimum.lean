import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTestDefinition
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGapDefinability

/-! # 首次检出新集合的内部测试等级

级数 n 从零开始，代表纸面的第 n+1 级。先在 Jη 内给有界关系编号，
故只对低序数上的一元截面作最小化。最小性适用于所有项码和全部较低级。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω i A η L α X Y γ O c R n G H m S T v D W : M.Domain}

variable (e : Extensional M) in
set_predicate Ra_detect_d / ra_detect_m (η L X H) in M using e :=
  ⟪∃ v ∈ η, ∃ W, W ∉ L ∧ Ra_test_d(X,H,v,W)⟫

variable (k : M.Models KP) in
set_predicate Ra_degree_d / ra_degree_m (ω A X O η L n G H) in M using k,k.1 :=
  ⟪Ra_grade_d(ω,A,X,O,n,G,H) ∧ Ra_detect_d(η,L,X,H) ∧
    ∀ m ∈ n, ∀ S T, Ra_grade_d(ω,A,X,O,m,S,T) → ¬ Ra_detect_d(η,L,X,T)⟫

theoremₛ Ra_degree_d.low_l {k : M.Models KP} (d : Ra_degree_d k ω A X O η L n G H)
    (mn : M.mem m n) (h : Ra_grade_d k ω A X O m S T) (ve : M.mem v η)
    (test : Ra_test_d X T v W) : M.mem W L :=
  Classical.byContradiction fun no => d.2.2 m mn S T h ⟨v,ve,W,no,test⟩

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω)

include hw in
theoremₛ Ra_degree_d.unique_l (t : Ra_base_d X)
    (d : Ra_degree_d k ω A X O η L n G H) (e : Ra_degree_d k ω A X O η L m S T) :
    n = m ∧ G = S ∧ H = T := by
  rcases (hw.isOrdinal k).compare_eq_l Z.1 d.1.unfold_l.1 e.1.unfold_l.1 with rfl | lt | gt
  · exact ⟨rfl,d.1.unique_l Z hw t.trans t.closed e.1⟩
  · exact (e.2.2 _ lt _ _ d.1 d.2.1).elim
  · exact (d.2.2 _ gt _ _ e.1 e.2.1).elim

include hw in
/-- 在同一载体上，只要某个可定义的一元截面是新的，就可取首个测试等级。 -/
theoremₛ ra_degree_exists_l {B} (oa : M.IsOrdinal α) (lev : Ja_value_d B α X)
    (closed : Ra_closed_d A X) (well : M.IsSetCodedWellOrder I O X) (hs : Spred_d I c X A R)
    (ve : M.mem v η) (vx : M.MemberSubset v X) (out : ¬ M.mem W L)
    (defW : Ra_def_subset_d I ω c X v W) :
    ∃ n G H, Ra_degree_d k ω A X O η L n G H := by
  obtain_dep ⟨n,G,H,h,test⟩ := defW.test_l Z hw oa lev closed well hs vx
  obtainₛ B,read := ⟪j ∈ ω | ∃ f g, Ra_grade_d(ω,A,X,O,j,f,g) ∧ Ra_detect_d(η,L,X,g)⟫
  have nb := (read n).mpr ⟨h.unfold_l.1,G,H,h,v,ve,W,out,test⟩
  obtain_dep ⟨m,mb,min⟩ := KP.mem_minimal_exists_d k ⟨n,nb⟩
  obtain_dep ⟨_,S,T,grade,new⟩ := (read m).mp mb
  exact ⟨m,S,T,grade,new,fun i im f g a hit => min i ((read i).mpr ⟨a.unfold_l.1,f,g,a,hit⟩) im⟩

include hw in
/-- 原层上的任一测试截面都能在宏后继中形成。 -/
theoremₛ Ra_test_d.step_l (oa : M.IsOrdinal α) (lev : Ja_value_d A α X) (st : Ja_step_d A X Y)
    (og : M.IsOrdinal γ) (ord : Ra_order_value_d A γ X O) (hs : Spred_d I c X A R)
    (grade : Ra_grade_d k ω A X O n G H) (dy : M.mem D Y) (dx : M.MemberSubset D X)
    (test : Ra_test_d X H D W) : M.mem W Y := by
  have cut := ra_cut_iff_l.mpr (fun z => (and_iff_right_of_imp (hs.2.1 z)).symm)
  exact (test.def_l Z hw oa lev og ord hs dx grade).step_l Z hw oa lev st hs cut dy dx

include hw in
/-- 最小等级的见证可以重新选择。以下 W 是由该等级截出的集合。 -/
theoremₛ Ra_degree_d.witness_l (gap : Ra_first_gap_d A η L α X Y)
    (og : M.IsOrdinal γ) (ord : Ra_order_value_d A γ X O) (hs : Spred_d I c X A R)
    (d : Ra_degree_d k ω A X O η L n G H) :
    ∃ v W, M.mem v η ∧ M.mem W Y ∧ ¬ M.mem W X ∧ ¬ M.mem W L ∧ Ra_test_d X H v W := by
  obtain_dep ⟨v,ve,W,out,test⟩ := d.2.1
  have vx := ja_value_ordinals_l K gap.ordinal gap.level v (gap.above v ve)
  have wy := test.step_l Z hw gap.ordinal gap.level gap.step og ord hs d.1
    ((ja_step_spec_l K gap.step).2.1 v vx) (ja_value_trans_l K gap.level v vx)
  exact ⟨v,W,ve,wy,fun wx => out (gap.old ve wx (.inl test.sub_l)),out,test⟩

end YesMetaZFC.SetTheory.InnerModel
