import YesMetaZFC.Model.SetTheory.Images.RelationCodeImage
import YesMetaZFC.SetTheory.Collapse.RelationBounded

/-! # 带根的可数传递集合实码

用规范二值实数保存载体和严格隶属边，以零标记所读取的点。
解码要求实际传递塌缩，并沿满成员嵌入精确往返。
-/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

section
variable (I : kpair_convention_l.Interpretation M)

private set_predicate rc_rel_shape_d / rc_rel_m (ω b D R) in M using I, (Extensional M)
    satisfies rc_rel_shape_sat_l :=
  ⟪∃ U, Formula.satisfies_isRelation_iff(U) ∧
    (∀ i j, Formula.satisfies_orderedPairMem_iff(i,j,U) → i ∈ ω ∧ j ∈ ω) ∧
    (∀ i j, rd_entry0_sat_l(i,j,U) ↔ i ∈ ω ∧ j ∈ ω ∧
      ∃ k ∈ ω, ∃ v ∈ ω, oc_pair_sat_l(i,j,k) ∧ KP.succ0_sat_l(v,k) ∧ rd_entry0_sat_l(k,v,b)) ∧
    (∀ i, i ∈ D ↔ rd_entry0_sat_l(i,i,U)) ∧ Formula.satisfies_isRelation_iff(R) ∧
    ∀ i j, rd_entry0_sat_l(i,j,R) ↔ i ∈ D ∧ j ∈ D ∧
      ¬ Formula.satisfies_extensionalEq_iff_eq(i,j) ∧ rd_entry0_sat_l(i,j,U)⟫

private theorem rc_rel_sat_l (hE : Extensional M) {n} (ρ : Env M n) (ω b D R : Term n) :
    Formula.satisfies ρ (rc_rel_m ω b D R) ↔
      Wo_read_d I (ω.eval ρ) (b.eval ρ) (D.eval ρ) (R.eval ρ) := by
  rw [rc_rel_shape_sat_l (M := M) I hE]
  exact ⟨fun ⟨U,rel,bound,edges,diag,rr,read⟩ => ⟨U,⟨rel,bound⟩,edges,diag,rr,read⟩,
    fun ⟨U,rel,edges,diag,rr,read⟩ => ⟨U,rel.1,rel.2,edges,diag,rr,read⟩⟩

set_predicate_rule rc_binary := bc_binary_sat_l
set_predicate_rule rc_iso := wc_iso_sat_l

/-- 二值实数在自然数零处读取唯一一个实际集合。 -/
set_predicate Rc_read_d / rc_read_m (ω b x) in M using I, (Extensional M) :=
  ⟪rc_binary(ω,b) ∧ ∃ o D R T f, o ∈ ω ∧ Formula.satisfies_isEmpty_iff(o) ∧
    rc_rel_sat_l(ω,b,D,R) ∧ rc_iso(D,R,T,f) ∧ rd_entry0_sat_l(o,x,f)⟫

end

section
variable (Z : M.Models ZF) (ZN : N.Models ZF)
  (e : M.Domain → N.Domain) (ei : Function.Injective e)
  (ef : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "J" => kp_pair_l (ZF.modelsKP ZN)
include Z ZN ei ef

omit ZN ei ef in
theorem Rc_read_d.unique_l {ω b x y : M.Domain} (h : Rc_read_d I ω b x)
    (g : Rc_read_d I ω b y) : x = y := by
  obtain_dep ⟨_,o,D,R,T,f,_,empty,read,iso,ox⟩ := h
  obtain_dep ⟨_,o',D',R',T',f',_,empty',read',iso',oy⟩ := g
  obtain ⟨rfl,rfl⟩ := read.unique_l Z read'
  have oe : o' = o := Z.1.eq_of_same_members _ _ (fun z => iff_of_false (empty' z) (empty z))
  subst o'
  have ff := iso.graph_unique_l Z iso'
  subst f'
  exact (fn0_function_l (ZF.modelsKP Z) iso.function).1.2 _ _ _ ox oy

omit ZN ei ef in
theorem rc_read_binary_l {ω b x : M.Domain} (h : Rc_read_d I ω b x) : Fn0_d ω ω b := h.1.1

/-- 已实际存在的解码沿满成员像逐点保持。 -/
theorem Rc_read_d.image_l {ω b x : M.Domain} (hw : M.IsOrdinal ω) (h : Rc_read_d I ω b x) :
    Rc_read_d J (e ω) (e b) (e x) := by
  obtain_dep ⟨binary,o,D,R,T,f,ow,empty,read,iso,ox⟩ := h
  let ρ : Env M 4 := ⟨fun i => [D,R,T,f].get i,fun _ => D⟩
  have move : Wc_iso_d (e D) (e R) (e T) (e f) :=
    (wc_iso_sat_l ZN.1 (image_env_l e ρ) (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mp
      ((delta0_image_l e ei ef (wc_iso_delta_l ..) ρ).mp
        ((wc_iso_sat_l Z.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mpr iso))
  refine_pack ⟨(bc_binary_image_l e ei ef Z.1 ZN.1).mp binary,e o,e D,e R,e T,e f,
    (image_member_l e ei ef).mpr ow,fun y hy => ?_,
    read.image_l Z ZN e ei ef hw,move,?_⟩
  · obtain_dep ⟨a,ha,_⟩ := (ef o y).mp hy
    exact empty a ha
  · exact (image_entry_iff_l e ei ef (KP.exists_pair (ZF.modelsKP Z)) ZN.1 _ _ _).mp ox

/-- 原实码在源中时，目标的实际解码也已在源中。
    先识别同一个编号关系，再回拉良基性并重建整个塌缩图。 -/
theorem rc_read_pull_l {ω b : M.Domain} (hw : M.IsOmega ω) {x : N.Domain}
    (h : Rc_read_d J (e ω) (e b) x) :
    ∃ y, Rc_read_d I ω b y ∧ e y = x := by
  obtain_dep ⟨binary,o',D',R',T',f',ow',empty',read',iso',ox'⟩ := h
  obtain_dep ⟨D,R,read⟩ := wo_decode_l Z hw b
  have moved := read.image_l Z ZN e ei ef (hw.isOrdinal (ZF.modelsKP Z))
  obtain ⟨rfl,rfl⟩ := moved.unique_l ZN read'
  have wf := image_wf_reflect_l e ef (iso'.well_founded_l (ZF.modelsKP ZN))
  let ρ : Env M 2 := ⟨Fin.cases D (fun _ => R),fun _ => D⟩
  have ext : Wc_ext_d D R :=
    (wc_ext_sat_l Z.1 ρ (.bound 0) (.bound 1)).mp
      ((delta0_image_l e ei ef (wc_ext_delta_l ..) ρ).mpr
        ((wc_ext_sat_l ZN.1 (image_env_l e ρ) (.bound 0) (.bound 1)).mpr (iso'.extensional_l ZN.1)))
  obtain_dep ⟨T,f,iso⟩ := wc_iso_exists_l (ZF.modelsKP Z) (ZF.separates_l Z) wf ext
  obtain ⟨o,ow,rfl⟩ := (ef ω o').mp ow'
  have empty y (hy : M.mem y o) : False := empty' (e y) ((image_member_l e ei ef).mpr hy)
  have oD := (image_member_l e ei ef).mp (iso'.function.bound_l ox').1
  obtain_dep ⟨y,_,oy⟩ := iso.function.2.1 o oD
  have h : Rc_read_d I ω b y :=
    ⟨(bc_binary_image_l e ei ef Z.1 ZN.1).mpr binary,o,D,R,T,f,ow,empty,read,iso,oy⟩
  have h' : Rc_read_d J (e ω) (e b) x :=
    ⟨binary,e o,e D,e R,T',f',(image_member_l e ei ef).mpr ow,empty',moved,iso',ox'⟩
  exact ⟨y,h,(h.image_l Z ZN e ei ef (hw.isOrdinal (ZF.modelsKP Z))).unique_l ZN h'⟩

end

section
variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 将指定根编到零。其余编号取原单射的后继，因此零与其余编号分离。 -/
private theorem rc_number_l {ω T x o : M.Domain} (hw : M.IsOmega ω) (ow : M.mem o ω)
    (empty : ∀ y, ¬ M.mem y o) (xT : M.mem x T) (small : M.CardinalLessOrEqual I T ω) :
    ∃ f, M.IsSetInjectionFromTo I f T ω ∧ Rd_entry_d x o f := by
  classical
  obtain_dep ⟨g,inj⟩ := small
  let ρ : Env M 3 := ⟨fun i => [x,o,g].get i,fun _ => o⟩
  let φ : BinarySchema 3 := {
    code := closedₛ .disj
      (.conj (Formula.extensionalEq (.bound 1) (.bound 2)) (Formula.extensionalEq .newest (.bound 3)))
      (.conj (.neg (Formula.extensionalEq (.bound 1) (.bound 2))) (.existsE
        (.conj (rd_entry0_m (.bound 2) .newest (.bound 5)) (KP.succ0_m (.bound 1) .newest)))) }
  have read a b : φ.denote ρ a b ↔
      (a = x ∧ b = o) ∨ (a ≠ x ∧ ∃ v, Rd_entry_d a v g ∧ M.SuccessorOf b v) := by
    simp only [φ,schema_eval,Formula.satisfies_disj_iff,Formula.satisfies_conj_iff,
      Formula.satisfies_extensionalEq_iff_eq Z.1,Formula.satisfies_neg_iff,Formula.satisfies_exists_iff,
      rd_entry0_sat_l Z.1,KP.succ0_sat_l Z.1]
    rfl
  have bound {a b} (h : φ.denote ρ a b) : M.mem b ω := by
    rcases (read a b).mp h with ⟨_,rfl⟩ | ⟨_,v,gv,succ⟩
    · exact ow
    · obtain_dep ⟨v',head,hw'⟩ := hw.1.2 v (inj.1.output_mem_of_pairMember gv)
      exact Structure.SuccessorOf.eq Z.1 head succ ▸ hw'
  obtain_dep ⟨f,fn,graph⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := T) (target := ω)
    (by
      intro a ha
      by_cases eq : a = x
      · exact ⟨o,(read a o).mpr (.inl ⟨eq,rfl⟩)⟩
      · obtain_dep ⟨v,vw,gv⟩ := inj.1.2.2 a ha
        obtain_dep ⟨b,succ,_⟩ := hw.1.2 v vw
        exact ⟨b,(read a b).mpr (.inr ⟨eq,v,gv,succ⟩)⟩)
    (by
      intro a _ b c hb hc
      rcases (read a b).mp hb with ⟨eq,rfl⟩ | ⟨ne,u,gu,su⟩ <;>
        rcases (read a c).mp hc with ⟨eq',rfl⟩ | ⟨ne',v,gv,sv⟩
      · rfl
      · exact (ne' eq).elim
      · exact (ne eq').elim
      · have uv := inj.1.1.2 _ _ _ gu gv
        exact Structure.SuccessorOf.eq Z.1 su (uv.symm ▸ sv))
    (fun _ _ _ => bound)
  have one a b c (ac : Rd_entry_d a c f) (bc : Rd_entry_d b c f) : a = b := by
    rcases (read a c).mp ((graph a c).mp ac).2 with ⟨rfl,rfl⟩ | ⟨_,u,gu,su⟩ <;>
      rcases (read b c).mp ((graph b c).mp bc).2 with ⟨rfl,he⟩ | ⟨_,v,gv,sv⟩
    · rfl
    · exact (empty v sv.predecessor_mem).elim
    · exact (empty u (he ▸ su.predecessor_mem)).elim
    · have ord := hw.members_areOrdinals (ZF.modelsKP Z) c (fn.output_mem_of_pairMember ac)
      have uv : u = v := by
        rcases (su v).mp sv.predecessor_mem with vu | same
        · rcases (sv u).mp su.predecessor_mem with uv | same
          · exact (KP.mem_irrefl_d (ZF.modelsKP Z) u ((ord.mem su.predecessor_mem).transitive v vu u uv)).elim
          · exact Z.1.eq_of_same_members _ _ same
        · exact (Z.1.eq_of_same_members _ _ same).symm
      exact inj.2 a b u gu (uv.symm ▸ gv)
  exact ⟨f,⟨fn,one⟩,(graph x o).mpr ⟨xT,(read x o).mpr (.inl ⟨rfl,rfl⟩)⟩⟩

/-- 实码保存整个给定的可数传递载体，并使其指定点位于零坐标。 -/
theorem rc_read_on_l {ω T x : M.Domain} (hw : M.IsOmega ω)
    (tr : M.TransitiveSet T) (xT : M.mem x T) (small : M.CardinalLessOrEqual I T ω) :
    ∃ b o D R g, Bc_binary_d ω b ∧ M.mem o ω ∧ (∀ y, ¬ M.mem y o) ∧
      Wo_read_d I ω b D R ∧ Wc_iso_d D R T g ∧ Rd_entry_d o x g := by
  obtain_dep ⟨o,empty,ow⟩ := hw.1.1
  obtain_dep ⟨f,number,xo⟩ := rc_number_l Z hw ow empty xT small
  obtain_dep ⟨D,range⟩ := ZF.exists_range_of_setFunction Z I number.1.1 number.1.2.1
  have fD : M.IsSetBijectionFromTo I f T D := by
    refine ⟨⟨⟨number.1.1,number.1.2.1,?_⟩,number.2⟩,?_⟩
    · intro x hx
      obtain_dep ⟨n,_,xn⟩ := number.1.2.2 x hx
      exact ⟨n,(range n).mpr ⟨x,xn⟩,xn⟩
    · intro n hn
      obtain_dep ⟨y,yn⟩ := (range n).mp hn
      exact ⟨y,number.1.input_mem_of_pairMember yn,yn⟩
  have dw n (hn : M.mem n D) : M.mem n ω := by
    obtain_dep ⟨y,yn⟩ := (range n).mp hn
    exact number.1.output_mem_of_pairMember yn
  obtain_dep ⟨g,inv,reads⟩ := ZF.exists_inverseBijectionWithPairs Z I fD
  let ρ : Env M 1 := ⟨fun _ => g,fun _ => g⟩
  let φ : BinarySchema 1 := {code := closedₛ set[3] ⟪∃ a b,
    ⌜rd_entry0_m⌝ₚ(⌜(.bound 1 : Term 3)⌝ₛ,a,⌜(.bound 2 : Term 3)⌝ₛ) ∧
    ⌜rd_entry0_m⌝ₚ(⌜(.newest : Term 3)⌝ₛ,b,⌜(.bound 2 : Term 3)⌝ₛ) ∧ a ∈ b⟫ }
  have sat i j : φ.denote ρ i j ↔ ∃ a b, Rd_entry_d i a g ∧ Rd_entry_d j b g ∧ M.mem a b := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      Formula.satisfies_mem_iff,rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨R,rel,edge⟩ := ZF.exists_setRelationOn_of_denote Z I φ ρ D
  have member i j a b (ia : Rd_entry_d i a g) (jb : Rd_entry_d j b g) :
      Rd_entry_d i j R ↔ M.mem a b := by
    refine (edge i j).trans ⟨?_,fun h => ⟨inv.1.1.input_mem_of_pairMember ia,
      inv.1.1.input_mem_of_pairMember jb,(sat i j).mpr ⟨a,b,ia,jb,h⟩⟩⟩
    rintro ⟨_,_,h⟩
    obtain_dep ⟨u,v,iu,jv,uv⟩ := (sat i j).mp h
    exact (inv.1.1.1.2 _ _ _ iu ia) ▸ (inv.1.1.1.2 _ _ _ jv jb) ▸ uv
  have irrefl i (hi : M.mem i D) (ii : Rd_entry_d i i R) : False := by
    obtain_dep ⟨y,_,iy⟩ := inv.1.1.2.2 i hi
    exact KP.mem_irrefl_d (ZF.modelsKP Z) y ((member i i y y iy iy).mp ii)
  obtain_dep ⟨b,binary,read⟩ := wo_encode_l Z hw dw rel irrefl
  have iso : Wc_iso_d D R T g :=
    ⟨tr,fn0_of_function_l (ZF.modelsKP Z) inv.1.1,inv.2,
      fun i _ j _ a _ => inv.1.2 i j a,fun i _ j _ a _ b _ => member i j a b⟩
  exact_pack ⟨b,o,D,R,g,binary,ow,empty,read,iso,(reads o x).mpr xo⟩

/-- 任意实际可数传递集合中的点都获得一个可读的实码。 -/
theorem rc_read_exists_l {ω T x : M.Domain} (hw : M.IsOmega ω)
    (tr : M.TransitiveSet T) (xT : M.mem x T) (small : M.CardinalLessOrEqual I T ω) :
    ∃ b, Rc_read_d I ω b x := by
  obtain_dep ⟨b,o,D,R,g,binary,ow,empty,read,iso,ox⟩ := rc_read_on_l Z hw tr xT small
  exact_pack ⟨b,binary,o,D,R,T,g,ow,empty,read,iso,ox⟩

end
end YesMetaZFC.SetTheory.Descriptive
