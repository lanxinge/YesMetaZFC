import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTestGrade

/-! # 每个内部测试等级都有唯一的统一求值图

存在证明在归纳中同步产生操作图和求值图的定义程序。唯一性只需给定规范序，
不依赖选择哪份历史或哪一份程序。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω A α X γ L c R E n F G H S T : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

private theoremₛ ra_graph_eq_l (f : M.IsSetFunctionFromTo I F X X) (g : M.IsSetFunctionFromTo I G X X)
    (eq : ∀ q x y, Rd_entry_d q x F → Rd_entry_d q y G → x = y) : F = G := by
  apply f.1.1.eq_of_pairMember_iff Z.1 g.1.1
  intro q x
  constructor
  · intro qx
    obtain_dep ⟨y,_,qy⟩ := g.2.2 q (f.input_mem_of_pairMember qx)
    exact (eq q x y qx qy).symm ▸ qy
  · intro qx
    obtain_dep ⟨y,_,qy⟩ := f.2.2 q (g.input_mem_of_pairMember qx)
    exact eq q y x qy qx ▸ qy

theoremₛ Ra_sw_flag_d.unique_l (a : Ra_sw_flag_d k A X L F) (b : Ra_sw_flag_d k A X L G) : F = G :=
  ra_graph_eq_l Z a.1 b.1 fun q x y qx qy =>
    Z.1.eq_of_same_members x y fun z => (a.2 q x qx z).trans (b.2 q y qy z).symm

theoremₛ Ra_jump_d.unique_l (a : Ra_jump_d k X L H F) (b : Ra_jump_d k X L H G) : F = G :=
  ra_graph_eq_l Z a.1 b.1 fun q x y qx qy =>
    Z.1.eq_of_same_members x y fun z => (a.2 q x qx z).trans (b.2 q y qy z).symm

theoremₛ Ra_tm_graph_d.unique_l (tr : M.TransitiveSet X) (cl : Rd_closed_d X)
    (fn : M.IsSetFunctionFromTo I G X X) (a : Ra_tm_graph_d k X G F) (b : Ra_tm_graph_d k X G H) : F = H := by
  apply ra_graph_eq_l Z a.1 b.1
  intro q x y qx qy
  obtain_dep ⟨_,_,_,eq⟩ := ra_tm_at_total_l Z tr cl fn q (a.1.input_mem_of_pairMember qx)
  exact (eq x (a.2 q x qx)).symm.trans (eq y (b.2 q y qy))

theoremₛ Ra_grade_d.unique_l (hw : M.IsOmega ω) (tr : M.TransitiveSet X) (cl : Rd_closed_d X)
    (a : Ra_grade_d k ω A X L n G H) (b : Ra_grade_d k ω A X L n S T) : G = S ∧ H = T := by
  have finish {n G H S T} (a : Ra_grade_d k ω A X L n G H) (b : Ra_grade_d k ω A X L n S T)
      (eq : G = S) : G = S ∧ H = T := by
    subst S
    exact ⟨rfl,a.unfold_l.2.1.unique_l Z tr cl a.functions_l.1 b.unfold_l.2.1⟩
  apply hw.induction (fun i => ∀ f g s t,
    Ra_grade_d k ω A X L i f g → Ra_grade_d k ω A X L i s t → f = s ∧ g = t)
    ?_ ?_ ?_ n a.unfold_l.1 G H S T a b
  · obtainₛ D,read := ⟪i ∈ ω | ∀ f g s t, Ra_grade_d(ω,A,X,L,i,f,g) → Ra_grade_d(ω,A,X,L,i,s,t) →
      f = s ∧ g = t⟫
    exact ⟨D,read⟩
  · intro e empty _ _ _ _ u v
    exact finish u v ((u.zero_l empty).unique_l Z (v.zero_l empty))
  · intro i _ ih j ij _ _ _ _ u v
    obtain_dep ⟨r,s,prev,p⟩ := u.prev_l hw ij
    obtain_dep ⟨r',s',prev',p'⟩ := v.prev_l hw ij
    obtain ⟨rfl,rfl⟩ := ih r s r' s' prev prev'
    exact finish u v (p.unique_l Z p')

variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lev : Ja_value_d A α X)
  (og : M.IsOrdinal γ) (ord : Ra_order_value_d A γ X L) (hs : Spred_d I c X A R)
  (space : M.IsFunctionSpace I E ω X)
include hw oa lev og ord hs space

/-- 归纳量是模型的自然数。每一行各有自己的定义程序。 -/
theoremₛ ra_grade_exists_l :
    ∀ n, M.mem n ω → ∃ G H, Ra_grade_d k ω A X L n G H ∧
      Idf_rel_d I ω X R E G ∧ Idf_rel_d I ω X R E H := by
  have tr := ja_value_trans_l K lev
  have cl := (ja_value_closed_l K oa lev).1
  apply hw.induction (fun i => ∃ G H, Ra_grade_d k ω A X L i G H ∧
    Idf_rel_d I ω X R E G ∧ Idf_rel_d I ω X R E H)
  · obtainₛ D,read := ⟪i ∈ ω | ∃ g h, Ra_grade_d(ω,A,X,L,i,g,h) ∧
      Idf_rel_d(ω,X,R,E,g) ∧ Idf_rel_d(ω,X,R,E,h)⟫ using I
    exact ⟨D,read⟩
  · intro e empty
    obtain_dep ⟨G,flag,dg⟩ := ra_sw_flag_l Z oa lev og ord hs hw space
    obtain_dep ⟨H,eval,dh⟩ := ra_tm_graph_l Z hw tr cl hs space flag.1 dg
    exact ⟨G,H,ra_grade_zero_l Z (hw.empty_mem_l Z.1 empty) empty flag eval,dg,dh⟩
  · rintro i iw ⟨S,T,g,_,dt⟩ j ij
    obtain_dep ⟨j',ij',jw⟩ := hw.1.2 i iw
    obtain rfl := ij'.eq Z.1 ij
    obtain_dep ⟨G,jump,dg⟩ := ra_jump_l Z hw oa lev og ord hs space g.functions_l.2 dt
    obtain_dep ⟨H,eval,dh⟩ := ra_tm_graph_l Z hw tr cl hs space jump.1 dg
    exact ⟨G,H,g.next_l Z ij jw jump eval,dg,dh⟩

theoremₛ Ra_grade_d.defines_l (g : Ra_grade_d k ω A X L n G H) :
    Idf_rel_d I ω X R E G ∧ Idf_rel_d I ω X R E H := by
  obtain_dep ⟨S,T,h,ds,dt⟩ := ra_grade_exists_l Z hw oa lev og ord hs space n g.unfold_l.1
  obtain ⟨rfl,rfl⟩ := g.unique_l Z hw (ja_value_trans_l K lev) (ja_value_closed_l K oa lev).1 h
  exact ⟨ds,dt⟩

end YesMetaZFC.SetTheory.InnerModel
