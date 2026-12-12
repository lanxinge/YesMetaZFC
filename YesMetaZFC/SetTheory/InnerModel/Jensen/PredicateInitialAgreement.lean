import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHeight
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaRange
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSuccessor

/-! # 相对 Jensen 初段上的嵌入一致性

共同目标中的两个有界初等图若在较早一层的全部序数上相同，就在整层上相同。
宏索引确定起层的像，内部有限归纳将一致性沿谓词截面及 rudimentary 运算推进。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

variable (e : Extensional M) in
private set_predicate Ja_agree_at_d / ja_agree_at_m (f g x) in M using e :=
  ⟪∀ y, rd_entry0_sat_l(x,y,f) → rd_entry0_sat_l(x,y,g)⟫

variable (k : M.Models KP) in
private set_predicate Ja_agree_stage_d / ja_agree_stage_m (A B f g a) in M using k,k.1 :=
  ⟪∀ U W, Ja_value_d(A,a,U) → ja_step_sat_l(A,U,W) →
    Ja_value_d(B,a,U) ∧ ja_step_sat_l(B,U,W) ∧ ∀ x ∈ W, Ja_agree_at_d(f,g,x)⟫

/-- 一致性由微起层及其成员扩展到下一微层及其成员。 -/
private theorem ja_agree_micro_l (k : M.Models KP)
    {X A c R Y B d S C P e T f g U V : M.Domain}
    (sx : Spred_d (kp_pair_l k) c X A R) (sy : Spred_d (kp_pair_l k) d Y B S)
    (sc : Spred_d (kp_pair_l k) e C P T)
    (hf : Spred_s0map_d (kp_pair_l k) c R e T f sx.1 sc.1)
    (hg : Spred_s0map_d (kp_pair_l k) d S e T g sy.1 sc.1)
    (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y) (tc : M.TransitiveSet C)
    (cx : Ra_closed_d A X) (cy : Ra_closed_d B Y)
    (uX : M.mem U X) (tr : M.TransitiveSet U)
    (atU : Ja_agree_at_d f g U) (inside : ∀ x, M.mem x U → Ja_agree_at_d f g x)
    (step : Ra_micro_d A U V) : Ja_agree_at_d f g V ∧ ∀ x, M.mem x V → Ja_agree_at_d f g x := by
  let I := kp_pair_l k
  obtain_dep ⟨D,E,succ,hE,ext⟩ := step
  have dX := rd_succ_closed_l k cx.1 uX succ
  have td := ra_succ_trans_l k.1 tr succ
  have agree {a} (ad : M.mem a D) : Ja_agree_at_d f g a := by
    rcases (succ a).mp ad with au | eq
    · exact inside a au
    · exact (k.1.eq_of_same_members a U eq).symm ▸ atU
  have source {a} (ad : M.mem a D) : ∃ b, Rd_entry_d a b f ∧ Rd_entry_d a b g := by
    obtain_dep ⟨b,_,ab⟩ := hf.inject.1.2.2 a (tx D dX a ad)
    exact ⟨b,ab,agree ad b ab⟩
  have mark {a} (ad : M.mem a D) : M.mem a A ↔ M.mem a B := by
    obtain_dep ⟨b,ab,ab'⟩ := source ad
    exact (hf.pred_l k sx sc ab).trans (hg.pred_l k sy sc ab').symm
  have step' : Ra_micro_d B U V := ⟨D,E,succ,hE,
    (ra_extend_congr_l k (fun x hx t ht => mark (td x hx t ht))).mp ext⟩
  obtain_dep ⟨u,_,uu⟩ := hf.inject.1.2.2 U uX
  have ug := atU u uu
  have vY := ra_micro_closed_l k cy (hg.inject.1.input_mem_of_pairMember ug) tr step'
  constructor
  · intro v vv
    obtain_dep ⟨w,_,vw⟩ := hg.inject.1.2.2 V vY
    have rv := hf.micro_l I k sx sc tx tc cx tr uu vv ⟨D,E,succ,hE,ext⟩
    have rw := hg.micro_l I k sy sc ty tc cy tr ug vw step'
    exact ra_micro_unique_l k rw rv ▸ vw
  · intro x xv y xy
    rcases ((ra_step_iff_l k hE).mp ext x).mp xv with old | rud | cut
    · exact agree old y xy
    · obtain_dep ⟨r,a,b,z,ad,bd,zd,hr⟩ := rud
      obtain_dep ⟨a',aa,ag⟩ := source ad
      obtain_dep ⟨b',bb,bg⟩ := source bd
      obtain_dep ⟨z',zz,zg⟩ := source zd
      obtain_dep ⟨w,_,xw⟩ := hg.inject.1.2.2 x (ty V vY x xv)
      have hy := (hf.rud_l I k sx sc tx tc r aa bb zz xy).mp hr
      have hw := (hg.rud_l I k sy sc ty tc r ag bg zg xw).mp hr
      exact rd_fun_unique_l k.1 hw hy ▸ xw
    · obtain_dep ⟨a,ad,ha⟩ := cut
      obtain_dep ⟨b,ab,ag⟩ := source ad
      obtain_dep ⟨w,_,xw⟩ := hg.inject.1.2.2 x (ty V vY x xv)
      have ha' : Ra_cut_d B a x := ra_cut_iff_l.mpr (fun t =>
        ((ra_cut_iff_l.mp ha) t).trans (and_congr_right (fun ht => mark (td a ad t ht))))
      have hy := (hf.cut_l I k sx sc tx tc ab xy).mp ha
      have hw := (hg.cut_l I k sy sc ty tc ag xw).mp ha'
      exact ra_cut_unique_l k.1 hw hy ▸ xw

/-- 在公共目标中对较低层的序数一致的有界初等图，在该层的全部集合上也一致。 -/
theorem Spred_s0map_d.agrees_on_initial_l (Z : M.Models ZF)
    {ω X A a c R Y B b d S C P e T f g : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal a) (ob : M.IsOrdinal b)
    (hX : Ja_value_d A a X) (hY : Ja_value_d B b Y)
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R)
    (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) d Y B S)
    (sc : Spred_d (kp_pair_l (ZF.modelsKP Z)) e C P T)
    (hf : Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) c R e T f sx.1 sc.1)
    (hg : Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) d S e T g sy.1 sc.1)
    (tc : M.TransitiveSet C)
    (ord : ∀ x y, M.IsOrdinal x → Rd_entry_d x y f → Rd_entry_d x y g) :
    Ja_value_d B a X ∧ (∀ x y, Rd_entry_d x y f → Rd_entry_d x y g) ∧
      ∀ x, M.mem x X → (M.mem x A ↔ M.mem x B) := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let I := kp_pair_l k
  have tx := ja_value_trans_l K hX
  have ty := ja_value_trans_l K hY
  have cx := ja_value_closed_l K oa hX
  have cy := ja_value_closed_l K ob hY
  have ab : M.MemberSubset a b := ja_index_le_of_ordinals_l Z hw oa ob hX hY (fun x hx ox =>
    (hf.inject.1.2.2 x hx).elim fun y hy => hg.inject.1.input_mem_of_pairMember (ord x y ox hy.2))
  have mark x (hx : M.mem x X) (h : Ja_agree_at_d f g x) : M.mem x A ↔ M.mem x B := by
    obtain_dep ⟨y,_,xy⟩ := hf.inject.1.2.2 x hx
    exact (hf.pred_l k sx sc xy).trans (hg.pred_l k sy sc (h y xy)).symm
  -- 有限台阶上的一致性由源层已有的内部 ω 归纳证明。
  have grow {U W} (ut : M.TransitiveSet U) (step : Ja_step_d A U W) (wX : M.MemberSubset W X)
      (agree : Ja_agree_at_d f g U) (elem : ∀ u, M.mem u U → Ja_agree_at_d f g u) :
      ∀ x, M.mem x W → Ja_agree_at_d f g x := by
    obtain_dep ⟨_,F,fn,zero,succ,inside,_,cover⟩ := ja_step_finite_l Z hw ut step
    let θ : Env M 3 := ⟨fun i => [F,f,g].get i,fun _ => F⟩
    let ψ : UnarySchema 3 := {code := closedₛ .forallE (.imp (rd_entry0_m (.bound 1) .newest (.bound 2))
      (.conj (ja_agree_at_m (.bound 3) (.bound 4) .newest)
        (Formula.forallMem .newest (ja_agree_at_m (.bound 4) (.bound 5) .newest))))}
    have read i : ψ.denote θ i ↔ ∀ U, Rd_entry_d i U F →
        Ja_agree_at_d f g U ∧ ∀ x, M.mem x U → Ja_agree_at_d f g x := by
      simp only [ψ,schema_read,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,
        Formula.satisfies_conj_iff,Formula.satisfies_forallMem_iff,rd_entry0_sat_l k.1,ja_agree_at_sat_l k.1]
      rfl
    have all := hw.induction _ (ZF.separation_exists_d Z ψ θ ω) (by
      intro e he
      apply (read e).mpr
      intro V ev
      exact fn.1.2 e U V (zero e he) ev ▸ ⟨agree,elem⟩) (by
      intro i iw ih j hij
      apply (read j).mpr
      intro V jv
      obtain_dep ⟨U,_,iu⟩ := fn.2.2 i iw
      have ⟨insideW,trans⟩ := inside i U iu
      have ⟨atU,elemU⟩ := (read i).mp ih U iu
      exact ja_agree_micro_l k sx sy sc hf hg tx ty tc cx cy (wX U insideW) trans atU elemU (succ i j U V hij iu jv))
    intro x hx
    obtain_dep ⟨i,U,iu,hu⟩ := (cover x).mp hx
    exact ((read i).mp (all i (fn.input_mem_of_pairMember iu)) U iu).2 x hu
  -- 两张图把已经识别的宏起层送到同一索引的实际历史值。
  let θ : Env M 5 := ⟨fun i => [a,A,B,f,g].get i,fun _ => a⟩
  let φ : UnarySchema 5 := {
    code := closedₛ .imp (.mem .newest (.bound 1)) (ja_agree_stage_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest)}
  have read i : φ.denote θ i ↔ (M.mem i a → Ja_agree_stage_d A B f g i) := by
    simp only [φ,schema_read,Formula.satisfies_imp_iff,Formula.satisfies_mem_iff,ja_agree_stage_sat_l k]
    rfl
  have all := (KPi.models_iff_l.mp K).2 φ θ (by
    intro i ih
    apply (read i).mpr
    intro ia U W hU hW
    have oi := oa.mem ia
    have prior j (ji : M.mem j i) := (read j).mp (ih j ji) (oa.transitive i ia j ji)
    have hU' := ja_value_of_prior_l K hU (fun j hj V Z hV hZ =>
      let h := prior j hj V Z hV hZ
      ⟨h.1,h.2.1⟩)
    have elem x (hx : M.mem x U) : Ja_agree_at_d f g x := by
      obtain_dep ⟨j,ji,V,hV,Z,hZ,hx'⟩ := (ja_value_equation_l K hU x).mp hx
      exact (prior j ji V Z hV hZ).2.2 x hx'
    have uY := ja_value_mem_l K (ab i ia) hU' hY
    obtain_dep ⟨j,_,ij⟩ := hf.inject.1.2.2 i (ja_value_ordinals_l K oa hX i ia)
    have agree : Ja_agree_at_d f g U := by
      intro v uv
      obtain_dep ⟨w,_,uw⟩ := hg.inject.1.2.2 U uY
      have fv := (hf.level_l I Z sx sc tx tc cx ij uv oi hU).2
      have fw := (hg.level_l I Z sy sc ty tc cy (ord i j oi ij) uw oi hU').2
      exact ja_value_unique_l K fw fv ▸ uw
    have ut := ja_value_trans_l K hU
    have wt := ja_step_trans_l K ut hW
    have wX x (hx : M.mem x W) := (ja_value_equation_l K hX x).mpr ⟨i,ia,U,hU,W,hW,hx⟩
    have next := grow ut hW wX agree elem
    exact ⟨hU',ja_step_congr_l K hW (fun x hx t ht => mark t (wX t (wt x hx t ht)) (next t (wt x hx t ht))),next⟩)
  have final i (hi : M.mem i a) := (read i).mp (all i) hi
  have h := ja_value_of_prior_l K hX (fun i hi U W hU hW =>
    let h := final i hi U W hU hW
    ⟨h.1,h.2.1⟩)
  have agree x (hx : M.mem x X) : Ja_agree_at_d f g x := by
    obtain_dep ⟨i,hi,U,hU,W,hW,hx'⟩ := (ja_value_equation_l K hX x).mp hx
    exact (final i hi U W hU hW).2.2 x hx'
  exact ⟨h,fun x y xy => agree x (hf.inject.1.input_mem_of_pairMember xy) y xy,fun x hx => mark x hx (agree x hx)⟩

end YesMetaZFC.SetTheory.InnerModel
