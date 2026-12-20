import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTestProjection

/-! # 内部公式的有限测试等级

公式的所有节点共用一个内部有限的赋值长度 b。原子节点用原公式表中相应的
根行，或非取两个等级的较大者，存在量词只把子式的等级提高一次。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω A α X γ L c R n G H m S T p F r b E i j w V : M.Domain}

variable (k : M.Models KP) in
set_predicate Ra_computed_d / ra_computed_m (ω A X L R E F m r) in M using k,k.1,(kp_pair_l k) :=
  ⟪∃ n G H, Ra_grade_d(ω,A,X,L,n,G,H) ∧ ∃ p ∈ X,
    ∀ s ∈ E, Ra_pos_d(X,H,p,s) ↔ Ssat_d(X,R,E,F,m,r,s)⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω)

include hw in
theoremₛ Ra_grade_d.common_l (t : Ra_base_d X) (a : Ra_grade_d k ω A X L n G H)
    (d : Ra_grade_d k ω A X L m S T) :
    ∃ i P Q, Ra_grade_d k ω A X L i P Q ∧ Ra_extend_tm_d k X G P ∧ Ra_extend_tm_d k X S P := by
  have ow := hw.isOrdinal k
  have nw := a.unfold_l.1
  have mw := d.unfold_l.1
  rcases ow.compare_eq_l Z.1 nw mw with rfl | nm | mn
  · exact ⟨n,G,H,a,Ra_extend_tm_d.refl_l k X _,d.extend_l Z t hw a (fun _ h => h)⟩
  · exact ⟨m,S,T,d,a.extend_l Z t hw d ((ow.mem mw).transitive n nm),Ra_extend_tm_d.refl_l k X _⟩
  · exact ⟨n,G,H,a,Ra_extend_tm_d.refl_l k X _,d.extend_l Z t hw a ((ow.mem nw).transitive m mn)⟩

variable (oa : M.IsOrdinal α) (lev : Ja_value_d A α X) (og : M.IsOrdinal γ)
  (ord : Ra_order_value_d A γ X L) (hs : Spred_d I c X A R)
  (bw : M.mem b ω) (space : M.IsFunctionSpace I E b X)
include hw oa lev og ord hs bw space

/-- 对每个合法赋值先执行更新，再在增加一级后的表上查找成功的替换值。 -/
theoremₛ Ra_grade_d.exists_l (g : Ra_grade_d k ω A X L n G H)
    (jump : Ra_jump_d k X L H S) (s : Ra_tm_graph_d k X S T) (ib : M.mem i b) (px : M.mem p X) :
    ∃ q, M.mem q X ∧ ∀ f, M.mem f E → (Ra_pos_d X T q f ↔
      ∃ z h, M.mem z X ∧ Senv_update_d I f i z h ∧ Ra_pos_d X H p h) := by
  have t := ja_base_l K oa lev hs.1.2.1
  obtain_dep ⟨u,ux⟩ := t.nonempty
  have ix := ja_nat_subset_l Z hw lev ux i ((hw.isOrdinal k).transitive b bw i ib)
  obtain_dep ⟨d,dx,upd⟩ := g.update_l Z hw oa lev og ord hs
  obtain_dep ⟨v,vx,var⟩ := t.var_l k
  obtain_dep ⟨a,ax,tag⟩ := t.prefix_l k ix vx
  obtain_dep ⟨l,lx,comp⟩ := t.comp_l k ax dx
  obtain_dep ⟨r,rx,test⟩ := g.unfold_l.2.1.precomp_l Z t g.functions_l.1 lx px
  obtain_dep ⟨q,qx,proj⟩ := jump.project_l Z t (ra_order_coherence_l K og ord).2.1
    g.functions_l.1 g.unfold_l.2.1 s rx
  refine ⟨q,qx,fun f fe => (proj f (rd_finite_seq_mem_l Z hw t.closed ux bw ((space f).mp fe))).trans ?_⟩
  have fn := (space f).mp fe
  have fx := rd_finite_seq_mem_l Z hw t.closed ux bw fn
  have read z w h (zx : M.mem z X) (pair : KPair_d M w z f) (update : Senv_update_d I f i z h) :
      Ra_pos_d X H r w ↔ Ra_pos_d X H p h := by
    have wx := t.closed .opair z f z zx fx zx w (rd_opair_value_l Z.1 pair)
    obtain_dep ⟨a,iw⟩ := I.total i w
    exact test (comp (tag (var wx) iw) (upd bw ib zx fn ⟨w,pair,iw⟩ update))
  constructor
  · rintro ⟨z,zx,w,pair,hit⟩
    obtain_dep ⟨h,update,_⟩ := senv_update_exists_l I Z fn ib zx
    exact ⟨z,h,zx,update,(read z w h zx pair update).mp hit⟩
  · rintro ⟨z,h,zx,update,hit⟩
    obtain_dep ⟨w,pair⟩ := I.total z f
    exact ⟨z,zx,w,pair,(read z w h zx pair update).mpr hit⟩

variable (form : Sfm_d I ω m F) (bound : Sbound_d I F b) (eval : Seval_d I X R E F m V)
include form eval

private theoremₛ ra_computed_nor_l (row : Rd_entry_d r w F) (op : Sop_d I 2 w i j)
    (a : Ra_computed_d k ω A X L R E F m i) (d : Ra_computed_d k ω A X L R E F m j) :
    Ra_computed_d k ω A X L R E F m r := by
  have t := ja_base_l K oa lev hs.1.2.1
  obtain_dep ⟨_,_,_,g,p,px,hp⟩ := a
  obtain_dep ⟨_,_,_,s,q,qx,hq⟩ := d
  obtain_dep ⟨n,G,H,h,l,u⟩ := g.common_l Z hw t s
  obtain_dep ⟨p',px',pp⟩ := l p px
  obtain_dep ⟨q',qx',qq⟩ := u q qx
  obtain_dep ⟨v,vx,nor⟩ := h.nor_l Z hw oa lev og ord hs px' qx'
  refine ⟨n,G,H,h,v,vx,fun f fe => ?_⟩
  have fx := rd_finite_seq_mem_l Z hw t.closed px bw ((space f).mp fe)
  have left := pp.pos_l Z t g.functions_l.1 g.unfold_l.2.1 h.functions_l.1 h.unfold_l.2.1 px fx
  have right := qq.pos_l Z t s.functions_l.1 s.unfold_l.2.1 h.functions_l.1 h.unfold_l.2.1 qx fx
  rw [nor f fx,← left,← right,hp f fe,hq f fe,ssat_nor_l I Z form eval row op fe]

include bound in
private theoremₛ ra_computed_exists_l (row : Rd_entry_d r w F) (op : Sop_d I 3 w i j)
    (a : Ra_computed_d k ω A X L R E F m j) : Ra_computed_d k ω A X L R E F m r := by
  obtain_dep ⟨n,G,H,g,p,px,hp⟩ := a
  obtain_dep ⟨l,nl,lw⟩ := hw.1.2 n g.unfold_l.1
  obtainₛ D,full := ⟪ω ⟶ X⟫ using I
  obtain_dep ⟨S,T,s,_⟩ := ra_grade_exists_l Z hw oa lev og ord hs full l lw
  obtain_dep ⟨G',H',prev,jump⟩ := s.prev_l hw nl
  have t := ja_base_l K oa lev hs.1.2.1
  obtain ⟨rfl,rfl⟩ := g.unique_l Z hw t.trans t.closed prev
  have ib := (bound.operands_l I row op).1
  obtain_dep ⟨q,qx,hq⟩ := g.exists_l Z hw oa lev og ord hs bw space jump s.unfold_l.2.1 ib px
  refine ⟨l,S,T,s,q,qx,fun f fe => ?_⟩
  rw [hq f fe,ssat_exists_l I Z form eval row op fe]
  exact exists_congr fun z => exists_congr fun u => and_congr_right fun zx =>
    and_congr_right fun upd => hp u ((space u).mpr (upd.function_l I ((space f).mp fe) ib zx))

omit eval in
include bound in
private theoremₛ ra_computed_atom_l (rm : M.mem r m)
    (atom : (∃ i j, Sb_at_d I 0 F r i j) ∨ ∃ i j, Sb_at_d I 1 F r i j) :
    Ra_computed_d k ω A X L R E F m r := by
  obtain_dep ⟨a,tag⟩ := I.total F r
  obtainₛ B,single := ⟪{r,r}⟫
  have elem {x} (xb : M.mem x B) : x = r := ((single x).mp xb).elim id id
  have roots : Sb_roots_d I F m B := by
    refine ⟨fun _ h => (elem h).symm ▸ rm,?_⟩
    intro x xb
    obtain rfl := elem xb
    exact atom.imp_right Or.inl
  have form' : Sb_formula_d I ω a m F r :=
    ⟨⟨tag,form,rm⟩,B,roots,(single r).mpr (.inl rfl)⟩
  obtain_dep ⟨e,_,ew⟩ := hw.1.1
  obtainₛ D,full := ⟪ω ⟶ X⟫ using I
  obtain_dep ⟨G,H,h,_⟩ := ra_grade_exists_l Z hw oa lev og ord hs full e ew
  exact ⟨e,G,H,h,h.s1_l Z hw oa lev og ord hs (form'.sigma1_l I) bw bound space⟩

omit eval in
include bound in
/-- 任一内部根行在有限赋值空间上都有一个统一的测试项。所选等级属于背景模型的 ω。 -/
theoremₛ ra_computed_l (rm : M.mem r m) : Ra_computed_d k ω A X L R E F m r := by
  obtain_dep ⟨V,ev⟩ := seval_exists_l I Z X R E F form.2.1.1
  apply (form.2.1.1.mem rm).inductionWithin (Ra_computed_d k ω A X L R E F m)
  · obtainₛ B,bad := ⟪i ∈ r | ¬ Ra_computed_d(ω,A,X,L,R,E,F,m,i)⟫ using I
    exact ⟨B,bad⟩
  intro s _ sr ih
  have sm : M.mem s m := sr.elim (fun eq => eq.symm ▸ rm) (form.2.1.1.transitive r rm s)
  obtain_dep ⟨u,row⟩ := (form.2.1.2.2 s).mp sm
  rcases form.2.2 s u row with ⟨i,j,op,_,_⟩ | ⟨i,j,op,_,_⟩ | ⟨i,j,op,hi,hj⟩ | ⟨i,j,op,_,hj⟩
  · exact ra_computed_atom_l Z hw oa lev og ord hs bw space form bound sm (.inl ⟨i,j,u,row,op⟩)
  · exact ra_computed_atom_l Z hw oa lev og ord hs bw space form bound sm (.inr ⟨i,j,u,row,op⟩)
  · exact ra_computed_nor_l Z hw oa lev og ord hs bw space form ev row op (ih i hi) (ih j hj)
  · exact ra_computed_exists_l Z hw oa lev og ord hs bw space form bound ev row op (ih j hj)

end YesMetaZFC.SetTheory.InnerModel
