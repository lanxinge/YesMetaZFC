import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSupportTransfer
import YesMetaZFC.SetTheory.Collapse.RelationSequence

/-! # 第一主码沿有界嵌入的名字商

在源归约中分离名字域和等价关系。源嵌入先在名字上取像，再下降到类集合；
由正反查询的回读可验证它在商上是单射，并保持隶属和谓词。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

structure Ra_nq_pull_d (k : M.Models KP) (ω B₀ Q₀ ρ₀ N₀ E₀ q₀ X₀ S₀ j₀ g₀ N q X S j : M.Domain)
    (v : Pr_name_atom → Fin 7 → M.Domain) : Prop where
  names : ∀ P, M.mem P N₀ ↔ M.mem P B₀ ∧ Finite_d (kp_pair_l k) ω P ∧ M.MemberSubset P ρ₀ ∧
    Ra_nr_d k true B₀ Q₀ P P (v .eq)
  equality : ∀ P O, Rd_entry_d P O E₀ ↔ M.mem P N₀ ∧ M.mem O N₀ ∧ Ra_nr_d k true B₀ Q₀ P O (v .eq)
  equivalence : Qt_equiv_d N₀ E₀
  classes : Qt_map_d N₀ E₀ q₀ X₀
  nameMap : M.IsSetInjectionFromTo (kp_pair_l k) j₀ N₀ N
  image : ∀ P P', Rd_entry_d P P' j₀ ↔ M.mem P N₀ ∧ Rd_entry_d P P' j
  classMap : M.IsSetInjectionFromTo (kp_pair_l k) g₀ X₀ X
  relation : M.IsSetRelationOn (kp_pair_l k) S₀ X₀
  edges : ∀ U V, Rd_entry_d U V S₀ ↔ M.mem U X₀ ∧ M.mem V X₀ ∧ ∃ P, M.mem P N₀ ∧ ∃ O,
    M.mem O N₀ ∧ Rd_entry_d P U q₀ ∧ Rd_entry_d O V q₀ ∧
    (Ra_nr_d k true B₀ Q₀ P O (v .mem) ∨ U = V ∧ Ra_nr_d k true B₀ Q₀ P P (v .mark))
  commute : ∀ {P U V}, Rd_entry_d P U q₀ →
    (Rd_entry_d U V g₀ ↔ ∃ P', Rd_entry_d P P' j₀ ∧ Rd_entry_d P' V q)
  atoms : ∀ {U V U' V'}, Rd_entry_d U U' g₀ → Rd_entry_d V V' g₀ → (Rd_entry_d U V S₀ ↔ Rd_entry_d U' V' S)

/-- 较小归约的实际名字商嵌入目标名字商。 -/
theorem Ra_nq_d.pullback_quotient_l (Z : M.Models ZF)
    {ω A₀ β B₀ Q₀ ρ₀ c₀ R₀ B Q ρ c₁ R₁ j N E q X c S g H A : M.Domain}
    {v : Pr_name_atom → Fin 7 → M.Domain} (hw : M.IsOmega ω)
    (h : Ra_nq_d (ZF.modelsKP Z) ω B Q ρ N E q X c S g H A v)
    (ob : M.IsOrdinal β) (h₀ : Ja_value_d A₀ β B₀) (ht₀ : Ra_height_d ρ₀ B₀) (lim₀ : M.IsLimitOrdinal ρ₀)
    (ht : Ra_height_d ρ B) (tr : M.TransitiveSet B)
    (s₀ : Spred_d (kp_pair_l (ZF.modelsKP Z)) c₀ B₀ Q₀ R₀) (s₁ : Spred_d (kp_pair_l (ZF.modelsKP Z)) c₁ B Q R₁)
    (f : Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) c₀ R₀ c₁ R₁ j s₀.1 s₁.1) :
    ∃ N₀ E₀ q₀ X₀ S₀ j₀ g₀, Ra_nq_pull_d (ZF.modelsKP Z) ω B₀ Q₀ ρ₀ N₀ E₀ q₀ X₀ S₀ j₀ g₀ N q X S j v := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let K₀ := ZF.models_kpi_l Z
  have tr₀ := ja_value_trans_l K₀ h₀
  have cl₀ := (ja_value_closed_l K₀ ob h₀).1
  have nat x (hx : M.mem x ω) := ((ht₀ x).mp (ra_limit_omega_l Z hw lim₀ x hx)).1
  obtain_dep ⟨N₀,names⟩ := ra_nq_domain_l Z ω ρ₀ B₀ Q₀ (v .eq)
  obtain_dep ⟨E₀,equality⟩ := ra_nq_equal_l Z B₀ Q₀ N₀ (v .eq)
  obtain_dep ⟨j₀,restrict⟩ := ZF.exists_restriction Z I j N₀
  have image P P' : Rd_entry_d P P' j₀ ↔ M.mem P N₀ ∧ Rd_entry_d P P' j := restrict.2 P P'
  have name_image {P P'} (pp : Rd_entry_d P P' j₀) : M.mem P' N := by
    obtain_dep ⟨pn,entry⟩ := (image P P').mp pp
    obtain_dep ⟨_,fin,small,test⟩ := (names P).mp pn
    obtain_dep ⟨fin',small'⟩ := f.low_image_l Z hw s₀ s₁ tr₀ tr cl₀ nat lim₀.1 ht entry fin small
    have diag := h.pullback_query_l Z hw ob h₀ ht₀ lim₀ ht tr s₀ s₁ f entry entry fin fin small small .eq true
    exact (h.names P').mpr ⟨f.inject.1.output_mem_of_pairMember entry,fin',small',diag.mp test⟩
  have rfn : M.IsSetFunctionFromTo I j₀ N₀ N := by
    have total P (pn : M.mem P N₀) := f.inject.1.2.2 P (((names P).mp pn).1)
    refine ⟨⟨restrict.1, fun P x y px py => f.inject.1.1.2 P x y ((image P x).mp px).2 ((image P y).mp py).2⟩,
      fun P => ⟨fun pn => (total P pn).imp fun y hy => (image P y).mpr ⟨pn,hy.2⟩,fun ⟨y,py⟩ => ((image P y).mp py).1⟩,?_⟩
    intro P pn
    obtain_dep ⟨y,_,py⟩ := total P pn
    have qy := (image P y).mpr ⟨pn,py⟩
    exact ⟨y,name_image qy,qy⟩
  have rinj : M.IsSetInjectionFromTo I j₀ N₀ N := ⟨rfn,fun P O x px ox => f.inject.2 P O x ((image P x).mp px).2 ((image O x).mp ox).2⟩
  have read {P O P' O'} (pp : Rd_entry_d P P' j₀) (oo : Rd_entry_d O O' j₀) (o : Pr_name_atom) :
      Ra_nr_d k true B₀ Q₀ P O (v o) ↔ Ra_nr_d k true B Q P' O' (v o) := by
    obtain_dep ⟨pn,p⟩ := (image P P').mp pp
    obtain_dep ⟨on,t⟩ := (image O O').mp oo
    obtain_dep ⟨_,pf,pr,_⟩ := (names P).mp pn
    obtain_dep ⟨_,ofin,orr,_⟩ := (names O).mp on
    balance [h.pullback_query_l]
  have eq {P O P' O'} (pp : Rd_entry_d P P' j₀) (oo : Rd_entry_d O O' j₀) : Rd_entry_d P O E₀ ↔ Rd_entry_d P' O' E :=
    ((equality P O).trans ((and_iff_right (rfn.input_mem_of_pairMember pp)).trans (and_iff_right (rfn.input_mem_of_pairMember oo)))).trans
      ((read pp oo .eq).trans (((h.equality P' O').trans ((and_iff_right (name_image pp)).trans (and_iff_right (name_image oo)))).symm))
  have eqv : Qt_equiv_d N₀ E₀ := by
    constructor
    · intro P pn
      obtain_dep ⟨P',p'n,pp⟩ := rfn.2.2 P pn
      exact (eq pp pp).mpr (h.equivalence.refl P' p'n)
    · intro P O po
      obtain_dep ⟨pn,on,_⟩ := (equality P O).mp po
      obtain_dep ⟨P',_,pp⟩ := rfn.2.2 P pn
      obtain_dep ⟨O',_,oo⟩ := rfn.2.2 O on
      exact (eq oo pp).mpr (h.equivalence.symm P' O' ((eq pp oo).mp po))
    · intro P O T po ot
      obtain_dep ⟨pn,on,_⟩ := (equality P O).mp po
      have tn := ((equality O T).mp ot).2.1
      obtain_dep ⟨P',_,pp⟩ := rfn.2.2 P pn
      obtain_dep ⟨O',_,oo⟩ := rfn.2.2 O on
      obtain_dep ⟨T',_,tt⟩ := rfn.2.2 T tn
      exact (eq pp tt).mpr (h.equivalence.trans P' O' T' ((eq pp oo).mp po) ((eq oo tt).mp ot))
  obtain_dep ⟨q₀,X₀,classes⟩ := qt_map_exists_l Z N₀ E₀
  obtain_dep ⟨l,fl,proj⟩ := ZF.exists_compositionFunction Z I rfn (fn0_function_l k h.classes.function)
  have agree {P O Y V} (py : Rd_entry_d P Y l) (ov : Rd_entry_d O V l) : Y = V ↔ Rd_entry_d P O E₀ := by
    obtain_dep ⟨_,P',pp,py'⟩ := (proj P Y).mp py
    obtain_dep ⟨_,O',oo,ov'⟩ := (proj O V).mp ov
    exact (h.classes.kernel_l Z.1 h.equivalence py' ov').trans (eq pp oo).symm
  obtain_dep ⟨g₀,fg,commute,_⟩ := qt_descend_l Z classes.function (fun U hu => (classes.range U).mp hu) (fn0_of_function_l k fl)
    (fun P O U x y pu ou px oy => (agree px oy).mpr ((classes.kernel_l Z.1 eqv pu ou).mp rfl))
  let gf := fn0_function_l k fg
  have rep {U V P} (pu : Rd_entry_d P U q₀) (uv : Rd_entry_d U V g₀) : ∃ P', Rd_entry_d P P' j₀ ∧ Rd_entry_d P' V q := by
    obtain_dep ⟨W,_,pw⟩ := fl.2.2 P (classes.function.bound_l pu).1
    have eq := gf.1.2 U W V (commute P U W pu pw) uv
    exact ((proj P V).mp (eq ▸ pw)).2
  have inj {U V W} (uw : Rd_entry_d U W g₀) (vw : Rd_entry_d V W g₀) : U = V := by
    obtain_dep ⟨P,pu⟩ := (classes.range U).mp (fg.bound_l uw).1
    obtain_dep ⟨O,ov⟩ := (classes.range V).mp (fg.bound_l vw).1
    obtain_dep ⟨P',pp,pw⟩ := rep pu uw
    obtain_dep ⟨O',oo,ow⟩ := rep ov vw
    exact (classes.kernel_l Z.1 eqv pu ov).mpr ((eq pp oo).mpr ((h.classes.kernel_l Z.1 h.equivalence pw ow).mp rfl))
  obtain_dep ⟨S₀,rel,edges⟩ := ra_nq_edges_l Z N₀ q₀ B₀ Q₀ X₀ (v .mem) (v .mark)
  refine ⟨N₀,E₀,q₀,X₀,S₀,j₀,g₀,names,equality,eqv,classes,rinj,image,⟨gf,fun _ _ _ => inj⟩,rel,edges,?_,?_⟩
  · intro P U V pu
    exact ⟨rep pu,fun pV => commute P U V pu ((proj P V).mpr ⟨(classes.function.bound_l pu).1,pV⟩)⟩
  intro U V U' V' uu vv
  have eqClass : U = V ↔ U' = V' := ⟨fun e => gf.1.2 V U' V' (e ▸ uu) vv,fun e => inj (e ▸ uu) vv⟩
  have edge_at {P O} (pu : Rd_entry_d P U q₀) (ov : Rd_entry_d O V q₀) :
      Rd_entry_d U' V' S ↔ Ra_nr_d k true B₀ Q₀ P O (v .mem) ∨ U = V ∧ Ra_nr_d k true B₀ Q₀ P P (v .mark) := by
    obtain_dep ⟨P',pp,pu'⟩ := rep pu uu
    obtain_dep ⟨O',oo,ov'⟩ := rep ov vv
    obtain_dep ⟨x,_,ux⟩ := h.values.1.1.2.2 U' (fg.bound_l uu).2
    obtain_dep ⟨y,_,vy⟩ := h.values.1.1.2.2 V' (fg.bound_l vv).2
    have valEq : U' = V' ↔ x = y := ⟨fun e => h.values.1.1.1.2 V' x y (e ▸ ux) vy,
      fun e => h.values.1.2 U' V' y (e ▸ ux) vy⟩
    exact (h.atoms ux vy).trans (or_congr (((read pp oo .mem).trans (h.query pu' ov' ux vy .mem true)).symm)
      (and_congr (eqClass.trans valEq).symm (((read pp pp .mark).trans (h.query pu' pu' ux ux .mark true)).symm)))
  refine (edges U V).trans ⟨?_,?_⟩
  · rintro ⟨_,_,P,_,O,_,pu,ov,h⟩
    exact (edge_at pu ov).mpr h
  · intro edge
    obtain_dep ⟨P,pu⟩ := (classes.range U).mp (fg.bound_l uu).1
    obtain_dep ⟨O,ov⟩ := (classes.range V).mp (fg.bound_l vv).1
    exact ⟨(fg.bound_l uu).1,(fg.bound_l vv).1,P,(classes.function.bound_l pu).1,O,(classes.function.bound_l ov).1,pu,ov,
      (edge_at pu ov).mp edge⟩

/-- 源商的非对角边是内部良基关系，由到原壳的实际单射证明。 -/
theorem Ra_nq_pull_d.wf_l (Z : M.Models ZF)
    {ω B₀ Q₀ ρ₀ N₀ E₀ q₀ X₀ S₀ j₀ g₀ B Q ρ N E q X c S j g H A : M.Domain}
    {v : Pr_name_atom → Fin 7 → M.Domain}
    (h : Ra_nq_d (ZF.modelsKP Z) ω B Q ρ N E q X c S g H A v)
    (pull : Ra_nq_pull_d (ZF.modelsKP Z) ω B₀ Q₀ ρ₀ N₀ E₀ q₀ X₀ S₀ j₀ g₀ N q X S j v) :
    ∃ L, Wf_rel_d X₀ L ∧ ∀ U V, Rd_entry_d U V L ↔ Rd_entry_d U V S₀ ∧ U ≠ V := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let φ : BinarySchema 1 := {code := closedₛ (.conj (rd_entry0_m (.bound 1) .newest (.bound 2))
    (.neg (Formula.extensionalEq (.bound 1) .newest)))}
  let ρ₀ : Env M 1 := ⟨fun _ => S₀,fun _ => S₀⟩
  have sat U V : φ.denote ρ₀ U V ↔ Rd_entry_d U V S₀ ∧ U ≠ V := by
    simp only [φ,schema_read,Formula.satisfies_conj_iff,Formula.satisfies_neg_iff,rd_entry0_sat_l Z.1,
      Formula.satisfies_extensionalEq_iff_eq Z.1]
    rfl
  obtain_dep ⟨L,_,spec⟩ := ZF.exists_setRelationOn_of_denote Z I φ ρ₀ X₀
  have read U V : Rd_entry_d U V L ↔ Rd_entry_d U V S₀ ∧ U ≠ V := by
    refine ((spec U V).trans (and_congr_right fun _ => and_congr_right fun _ => sat U V)).trans ⟨fun h => h.2.2,?_⟩
    intro uv
    have mem := pull.relation.2 U V uv.1
    exact ⟨mem.1,mem.2,uv⟩
  obtain_dep ⟨R,wf,mem⟩ := wf_membership_l Z H
  obtain_dep ⟨p,fn,image⟩ := ZF.exists_compositionFunction Z I pull.classMap.1 h.values.1.1
  refine ⟨L,wf_of_map_l Z wf (fn0_of_function_l k fn) ?_,read⟩
  intro U V x y uv ux vy
  obtain_dep ⟨_,U',uu,ux'⟩ := (image U x).mp ux
  obtain_dep ⟨_,V',vv,vy'⟩ := (image V y).mp vy
  obtain_dep ⟨edge,ne⟩ := (read U V).mp uv
  have notEq : x ≠ y := fun e => ne (pull.classMap.2 U V V' ((h.values.1.2 U' V' y (e ▸ ux') vy') ▸ uu) vv)
  have step := (h.atoms ux' vy').mp ((pull.atoms uu vv).mp edge)
  exact (mem x y).mpr ⟨fn.output_mem_of_pairMember ux,fn.output_mem_of_pairMember vy,step.elim id (fun e => (notEq e.1).elim)⟩

end YesMetaZFC.SetTheory.InnerModel
