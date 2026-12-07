import YesMetaZFC.SetTheory.LargeCardinal.Absorption.MeasuredTailNext
import YesMetaZFC.Model.SetTheory.DirectedSystem.ElementaryFactor
import YesMetaZFC.SetTheory.Ord.Recursion

section _merged_0_MeasuredTailLimit
/-! # 同一终点中的源侧返回极限 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate Nm_return_range_d / nm_return_range_m (ω d Y H) in M using I₀ :=
  ⟪∃ c X R j, Smem_d(c,X,R) ∧ Formula.satisfies_isTransitive_iff(X) ∧
    smap_sat_l(ω,c,d,X,Y,j) ∧ Formula.satisfies_isRange_iff(H,j)⟫

/-- 把此前各条返回腿的像按包含合并。定向商的关系沿同一个终点回拉良基，
其传递坍塌的返回像恰为此前各像之并。 -/
theorem nm_return_union_l {ω d Y S J H : M.Domain}
    (hw : M.IsOmega ω) (target : Smem_d I d Y S) (ty : M.TransitiveSet Y) (union : M.IsUnionOf H J)
    (ne : ∃ A, M.mem A J)
    (directed : ∀ A B, M.mem A J → M.mem B J → ∃ C, M.mem C J ∧ M.MemberSubset A C ∧ M.MemberSubset B C)
    (rows : ∀ A, M.mem A J → Nm_return_range_d I ω d Y A) :
    ∃ L A p F V q C T b X R s u,
      Di_system_d J L A p F V ∧ Di_elementary_d I ω L A p F V ∧ Di_limit_d A p F V q C T ∧
      Wf_rel_d C T ∧ Wc_graph_d C T s ∧ M.IsSetBijectionFromTo I s C X ∧
      Smem_d I b X R ∧ M.TransitiveSet X ∧ Smap_d I ω b d X Y u ∧ M.IsRangeOf I H u := by
  let kp := ZF.modelsKP Z
  have sub A (hA : M.mem A J) : M.MemberSubset A Y := by
    obtain_dep ⟨c,X,R,j,src,tx,ej,range⟩ := rows A hA
    intro x hx
    obtain_dep ⟨y,yx⟩ := (range x).mp hx
    exact ej.1.1.output_mem_of_pairMember yx
  obtain_dep ⟨S₀,w,rs⟩ := wf_membership_l Z Y
  have wf : Wf_rel_d Y S := fun B sub hB => (w B sub hB).imp fun x hx =>
    ⟨hx.1,fun y hy yx => hx.2 y hy ((rs y x).mpr ((target.2 y x).mp yx))⟩
  obtain_dep ⟨L,A,p,F,V,q,C,T,g,sys,_,limit,well,fg,order,tag,range,e,fe,read,edge,rel,comm⟩ :=
    di_union_l Z sub directed wf
  have idx {a i : M.Domain} (ai : Rd_entry_d a i p) : M.mem i J := (sys.index.bound_l ai).2
  have value {a i x : M.Domain} (ai : Rd_entry_d a i p) (ax : Rd_entry_d a x e) : M.mem x i := by
    obtain_dep ⟨j,hj,y,hy,code⟩ := (tag a).mp (sys.index.bound_l ai).1
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M code (read a i x ai ax)
    exact hy
  have point i x (hi : M.mem i J) (hx : M.mem x i) : ∃ a, Rd_entry_d a i p ∧ Rd_entry_d a x e := by
    obtain_dep ⟨a,code⟩ := (I).total i x
    have ha := (tag a).mpr ⟨i,hi,x,hx,code⟩
    obtain_dep ⟨j,_,aj⟩ := sys.index.2.1 a ha
    obtain_dep ⟨y,_,ay⟩ := fe.2.1 a ha
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M code (read a j y aj ay)
    exact ⟨a,aj,ay⟩
  have cone i c X R (stage : Di_stage_d I A p V i c X R) :
      ∃ k, Smap_d I ω c d X Y k ∧ ∀ a x, Rd_entry_d a x k ↔ M.mem a X ∧ Rd_entry_d a x e := by
    obtain_dep ⟨a,ha⟩ := stage.1.2.1
    have hi := idx ((stage.2.1 a).mp ha).2
    obtain_dep ⟨b,N,K,j,mN,tn,ej,rj⟩ := rows i hi
    let ρ : Env M 2 := ⟨Fin.cases e (fun _ => j),fun _ => j⟩
    let φ : BinarySchema 2 := {code := closedₛ .existsE (.conj
      (rd_entry0_m (.bound 2) .newest (.bound 3)) (rd_entry0_m (.bound 1) .newest (.bound 4)))}
    have sat a y : φ.denote ρ a y ↔ ∃ x, Rd_entry_d a x e ∧ Rd_entry_d y x j := by
      simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,rd_entry0_sat_l Z.1]
      rfl
    obtain_dep ⟨l,fl,ls⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := X) (target := N) (by
      intro a ha
      obtain_dep ⟨h,ai⟩ := (stage.2.1 a).mp ha
      obtain_dep ⟨x,_,ax⟩ := fe.2.1 a h
      obtain_dep ⟨y,yx⟩ := (rj x).mp (value ai ax)
      exact ⟨y,(sat a y).mpr ⟨x,ax,yx⟩⟩)
      (fun a _ y z hy hz => by
        obtain_dep ⟨x,ax,yx⟩ := (sat a y).mp hy
        obtain_dep ⟨w,aw,zw⟩ := (sat a z).mp hz
        exact ej.1.2 y z x yx (((fn0_function_l kp fe).1.2 a x w ax aw).symm ▸ zw))
      (fun a y _ h => ej.1.1.input_mem_of_pairMember ((sat a y).mp h).choose_spec.2)
    have table a y := (ls a y).trans (and_congr_right fun _ => sat a y)
    have bl : M.IsSetBijectionFromTo I l X N := ⟨⟨fl,fun a b y ay by₀ => by
      obtain_dep ⟨ha,x,ax,yx⟩ := (table a y).mp ay
      obtain_dep ⟨hb,w,bw,yw⟩ := (table b y).mp by₀
      exact kpair_unique_l M Z.1 (read a i x ((stage.2.1 a).mp ha).2 ax)
        (read b i x ((stage.2.1 b).mp hb).2 ((ej.1.1.1.2 y x w yx yw).symm ▸ bw))⟩,fun y hy => by
      obtain_dep ⟨x,_,yx⟩ := ej.1.1.2.2 y hy
      obtain_dep ⟨a,ai,ax⟩ := point i x hi ((rj x).mpr ⟨y,yx⟩)
      have ha := (stage.2.1 a).mpr ⟨(sys.index.bound_l ai).1,ai⟩
      exact ⟨a,ha,(table a y).mpr ⟨ha,x,ax,yx⟩⟩⟩
    have le := smap_of_iso_l I Z hw stage.1 mN.1 bl (fun a b x y ax by₀ => by
      obtain_dep ⟨ha,u,au,xu⟩ := (table a x).mp ax
      obtain_dep ⟨hb,v,bv,yv⟩ := (table b y).mp by₀
      exact (stage.2.2 a b).trans ((and_iff_right ha).trans ((and_iff_right hb).trans
        ((rel a b i i u v ((stage.2.1 a).mp ha).2 ((stage.2.1 b).mp hb).2 au bv).trans
          ((and_iff_right rfl).trans (ej.relation_l I Z hw mN.1 target.1 xu yv).symm)))))
    obtain_dep ⟨k,ek,ks⟩ := smap_comp_l I Z le ej
    refine ⟨k,ek,fun a x => (ks a x).trans (and_congr_right fun ha => ?_)⟩
    refine ⟨fun ⟨y,ay,yx⟩ => ?_,fun ax => ?_⟩
    · obtain_dep ⟨_,u,au,yu⟩ := (table a y).mp ay
      exact ej.1.1.1.2 y u x yu yx ▸ au
    · obtain_dep ⟨y,yx⟩ := (rj x).mp (value ((stage.2.1 a).mp ha).2 ax)
      exact ⟨y,(table a y).mpr ⟨ha,x,ax,yx⟩,yx⟩
  have elm : Di_elementary_d I ω L A p F V := by
    intro i j c X R c' X' R' left right ij
    let ρ : Env M 2 := ⟨Fin.cases F (fun _ => X'),fun _ => F⟩
    let φ : BinarySchema 2 := {code := closedₛ .conj (.mem .newest (.bound 3)) (rd_entry0_m (.bound 1) .newest (.bound 2))}
    have sat a b : φ.denote ρ a b ↔ M.mem b X' ∧ Rd_entry_d a b F := by
      simp only [φ,schema_eval,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,rd_entry0_sat_l Z.1]
      rfl
    obtain_dep ⟨k,fk,ks⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := X) (target := X') (by
      intro a ha
      obtain_dep ⟨b,bj,ab⟩ := sys.total a i j ((left.2.1 a).mp ha).2 ij
      exact ⟨b,(sat a b).mpr ⟨(right.2.1 b).mpr ⟨(sys.index.bound_l bj).1,bj⟩,ab⟩⟩)
      (fun a _ b c ab ac => sys.unique a b c j ((right.2.1 b).mp ((sat a b).mp ab).1).2
        ((right.2.1 c).mp ((sat a c).mp ac).1).2 ((sat a b).mp ab).2 ((sat a c).mp ac).2)
      (fun a b _ h => ((sat a b).mp h).1)
    have table a b := (ks a b).trans (and_congr_right fun _ => sat a b)
    obtain_dep ⟨f,ef,fs⟩ := cone i c X R left
    obtain_dep ⟨g,eg,gs⟩ := cone j c' X' R' right
    refine ⟨k,smap_factor_l I Z ef eg fk (fun a b x ab bx => ?_),table⟩
    obtain_dep ⟨ha,hb,ab⟩ := (table a b).mp ab
    obtain_dep ⟨u,_,au⟩ := fe.2.1 a ((left.2.1 a).mp ha).1
    have bx := ((gs b x).mp bx).2
    have eq := ((edge a b i j u x ((left.2.1 a).mp ha).2 ((right.2.1 b).mp hb).2 au bx).mp ab).2
    exact (fs a x).mpr ⟨ha,eq ▸ au⟩
  obtain_dep ⟨i,iJ⟩ := ne
  obtain_dep ⟨c,N,R,j,mi,ti,ei,ri⟩ := rows i iJ
  obtain_dep ⟨x,hx⟩ := mi.1.2.1
  obtain_dep ⟨y,_,xy⟩ := ei.1.1.2.2 x hx
  obtain_dep ⟨a,ai,ay⟩ := point i y iJ ((ri y).mpr ⟨x,xy⟩)
  obtain_dep ⟨bC,bcode⟩ := (I).total C T
  have mc : Smdl_d I bC C T := ⟨bcode,(limit.projection.2.1 a (sys.index.bound_l ai).1).imp fun _ h => h.1,
    limit.graph,limit.bounded⟩
  obtain_dep ⟨r,er,rs,_⟩ := di_factor_elementary_l Z hw sys limit elm mc target.1 fe (fun a b x y ab ax by₀ => by
    obtain_dep ⟨i,_,ai⟩ := sys.index.2.1 a (sys.bound a b ab).1
    obtain_dep ⟨j,_,bj⟩ := sys.index.2.1 b (sys.bound a b ab).2
    exact ((edge a b i j x y ai bj ax by₀).mp ab).2) cone
  have eq : r = g := (fn0_of_function_l kp er.1.1).ext_l Z.1 fg (fun b hb => by
    obtain_dep ⟨a,ab⟩ := (limit.range b).mp hb
    obtain_dep ⟨x,_,ax⟩ := fe.2.1 a (limit.projection.bound_l ab).1
    exact ⟨x,rs a b x ab ax,comm a b x ab ax⟩)
  subst r
  have ext : Wc_ext_d Y S := by
    intro x hx y hy same
    apply Z.1.eq_of_same_members
    exact fun z => ⟨fun h => ((target.2 z y).mp ((same z (ty x hx z h)).mp ((target.2 z x).mpr ⟨ty x hx z h,hx,h⟩))).2.2,
      fun h => ((target.2 z x).mp ((same z (ty y hy z h)).mpr ((target.2 z y).mpr ⟨ty y hy z h,hy,h⟩))).2.2⟩
  obtain_dep ⟨n,P,r,hP,hr,extCode⟩ := sext_code_l Z hw
  obtain_dep ⟨D,hD,f,hf⟩ := senv_space_l I Z ω mc.2.1
  obtain_dep ⟨E,hE⟩ := ZF.exists_functionSpace Z I ω Y
  obtain_dep ⟨f',hf',ff'⟩ := smap_assign_exists_l I Z er.1.1 ((hD f).mp hf)
  have ec := (extCode C T D f mc.2.1 hD hf).mp
    ((er.ssat_l I Z.1 mc target.1 hP hr hD hE hf ((hE f').mpr hf') ff').mpr
      ((extCode Y S E f' target.1.2.1 hE ((hE f').mpr hf')).mpr ext))
  obtain_dep ⟨X,s,w,b,R₁,tx,wc,bi,mx,es,bw,inv,ew⟩ := wc_smaps_l Z hw mc well ec
  obtain_dep ⟨u,eu,us⟩ := smap_comp_l I Z ew er
  refine_pack ⟨L,A,p,F,V,q,C,T,b,X,R₁,s,u,sys,elm,limit,well,wc,bi,mx,tx,eu,fun y => (union y).trans ((range y).symm.trans ?_)⟩
  refine ⟨fun ⟨a,ay⟩ => ?_,fun ⟨x,xy⟩ => ?_⟩
  · obtain_dep ⟨x,hx,xa⟩ := bw.2 a (er.1.1.input_mem_of_pairMember ay)
    exact ⟨x,(us x y).mpr ⟨hx,a,xa,ay⟩⟩
  · obtain_dep ⟨_,a,_,ay⟩ := (us x y).mp xy
    exact ⟨a,ay⟩

end YesMetaZFC.SetTheory.LargeCardinal
end _merged_0_MeasuredTailLimit

section _merged_1_MeasuredTailRangeRecursion
/-! # 沿同一正规种子列递归构造源侧返回像 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 在末模型内，旧函数像在当前正规种子处的全部取值。 -/
set_predicate Nm_tail_eval_d / nm_tail_eval_m (Y K a P H) in M :=
  ⟪∀ y, y ∈ H ↔ y ∈ Y ∧ ∃ f ∈ P, (∃ C ∈ Y, fn0_sat_l(K,C,f)) ∧ esp_entry(a,y,f)⟫

private set_predicate Nm_tail_last_d / nm_tail_last_m (s i) in M :=
  ⟪(∃ P, esp_entry(i,P,s)) ∧ ∀ j P, esp_entry(j,P,s) → (j ∈ i ∨ esp_eq(j,i))⟫

private set_predicate Nm_tail_data_d / nm_tail_data_m (A s) in M :=
  ⟪∃ i P a, Nm_tail_last_d(s,i) ∧ esp_entry(i,P,s) ∧ esp_entry(i,a,A)⟫

private set_predicate Nm_tail_op_d / nm_tail_op_m (A Y K H₀ s H) in M :=
  ⟪((∀ i P, ¬ esp_entry(i,P,s)) ∧ esp_eq(H,H₀)) ∨
    (∃ i P a, Nm_tail_last_d(s,i) ∧ esp_entry(i,P,s) ∧ esp_entry(i,a,A) ∧ Nm_tail_eval_d(Y,K,a,P,H)) ∨
    ((∃ i P, esp_entry(i,P,s)) ∧ ¬ Nm_tail_data_d(A,s) ∧
      ∀ y, y ∈ H ↔ ∃ i P, esp_entry(i,P,s) ∧ y ∈ P)⟫

private theorem nm_tail_op_l {A Y K H₀ : M.Domain} (fa : M.IsSetFunction I A) :
    M.IsClassFunctionOnTransfiniteSequences I (Nm_tail_op_d A Y K H₀) := by
  intro s ⟨α,oa,fs,ds⟩
  have empty : (∀ i P, ¬ Rd_entry_d i P s) ∨ ∃ i P, Rd_entry_d i P s := by
    classical
    exact (Classical.em _).elim Or.inr fun h => Or.inl fun i P ip => h ⟨i,P,ip⟩
  rcases empty with none | nonempty
  · exact ⟨H₀,Or.inl ⟨none,rfl⟩,fun H h => by
      rcases h with ⟨_,eq⟩ | ⟨i,P,a,_,ip,_,_⟩ | ⟨⟨i,P,ip⟩,_,_⟩
      · exact eq
      · exact (none i P ip).elim
      · exact (none i P ip).elim⟩
  by_cases hd : Nm_tail_data_d A s
  · obtain_dep ⟨i,P,a,li,ip,ia⟩ := hd
    let φ : UnarySchema 4 := {
      code := closedₛ (Formula.existsMem (.bound 1) (.conj
        (Formula.existsMem (.bound 5) (fn0_m (.bound 5) .newest (.bound 1)))
        (rd_entry0_m (.bound 3) (.bound 1) .newest))) }
    let ρ : Env M 4 := ⟨fun i => [P,a,K,Y].get i,fun _ => P⟩
    have sat y : φ.denote ρ y ↔ ∃ f, M.mem f P ∧ (∃ C, M.mem C Y ∧ Fn0_d K C f) ∧ Rd_entry_d a y f := by
      simp only [φ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,fn0_sat_l Z.1,rd_entry0_sat_l Z.1]
      rfl
    obtain_dep ⟨H,hH⟩ := ZF.separation_exists_d Z φ ρ Y
    have ev : Nm_tail_eval_d Y K a P H := fun y => (hH y).trans (and_congr_right fun _ => sat y)
    have same : ∀ j Q b, Nm_tail_last_d s j → Rd_entry_d j Q s → Rd_entry_d j b A → j = i ∧ Q = P ∧ b = a := by
      intro j Q b lj jq jb
      have ji : j = i := by
        rcases li.2 j Q jq with h | h
        · rcases lj.2 i P ip with h' | h'
          · exact (KP.mem_irrefl_d (ZF.modelsKP Z) j ((oa.mem ((ds j).mpr ⟨Q,jq⟩)).transitive i h' j h)).elim
          · exact (KP.mem_irrefl_d (ZF.modelsKP Z) j (h' ▸ h)).elim
        · exact h
      subst j
      exact ⟨rfl,fs.2 i Q P jq ip,fa.2 i b a jb ia⟩
    refine ⟨H,Or.inr (Or.inl ⟨i,P,a,li,ip,ia,ev⟩),fun H' hh => ?_⟩
    rcases hh with ⟨none,_⟩ | ⟨j,Q,b,lj,jq,jb,e⟩ | ⟨_,no,_⟩
    · exact (none i P ip).elim
    · obtain ⟨rfl,rfl,rfl⟩ := same j Q b lj jq jb
      exact Z.1.eq_of_same_members H' H fun y => (e y).trans (ev y).symm
    · exact (no ⟨i,P,a,li,ip,ia⟩).elim
  · obtain_dep ⟨D,ran⟩ := ZF.exists_range_of_setFunction Z I fs ds
    obtain_dep ⟨H,hh⟩ := KP.exists_union (ZF.modelsKP Z) D
    have ru y : M.mem y H ↔ ∃ i P, Rd_entry_d i P s ∧ M.mem y P := (hh y).trans
      ⟨fun ⟨P,hP,yP⟩ => ((ran P).mp hP).imp fun i ip => ⟨P,ip,yP⟩,
        fun ⟨i,P,ip,yP⟩ => ⟨P,(ran P).mpr ⟨i,ip⟩,yP⟩⟩
    refine ⟨H,Or.inr (Or.inr ⟨nonempty,hd,ru⟩),fun H' h => ?_⟩
    rcases h with ⟨none,_⟩ | ⟨i,P,a,li,ip,ia,_⟩ | ⟨_,_,r⟩
    · obtain_dep ⟨i,P,ip⟩ := nonempty
      exact (none i P ip).elim
    · exact (hd ⟨i,P,a,li,ip,ia⟩).elim
    · exact Z.1.eq_of_same_members H' H fun y => (r y).trans (ru y).symm

/-- 源侧返回像具有实际集合图，末指标也包含在图的定义域内。 -/
theorem nm_tail_ranges_l {A Y K H₀ ℓ : M.Domain} (fa : M.IsSetFunctionFromTo I A ℓ Y)
    (ol : M.IsOrdinal ℓ) :
    ∃ β F, M.SuccessorOf β ℓ ∧ M.IsSequenceOfLength I F β ∧
      (∀ o H, (∀ x, ¬ M.mem x o) → Rd_entry_d o H F → H = H₀) ∧
      (∀ i j a P H, M.SuccessorOf j i → Rd_entry_d i a A → Rd_entry_d i P F → Rd_entry_d j H F →
        Nm_tail_eval_d Y K a P H) ∧
      ∀ α H, M.IsLimitOrdinal α → Rd_entry_d α H F →
        ∀ y, M.mem y H ↔ ∃ i P, M.mem i α ∧ Rd_entry_d i P F ∧ M.mem y P := by
  let kp := ZF.modelsKP Z
  obtain ⟨β,succ⟩ := KP.exists_successor kp ℓ
  let ρ : Env M 4 := ⟨fun i => [A,Y,K,H₀].get i,fun _ => H₀⟩
  let φ : BinarySchema 4 := {
    code := closedₛ (nm_tail_op_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest)}
  have sat s H : φ.denote ρ s H ↔ Nm_tail_op_d A Y K H₀ s H := readₛ nm_tail_op_sat_l Z.1 ..
  have det : M.IsClassFunctionOnTransfiniteSequences I (φ.denote ρ) := by
    intro s hs
    obtain_dep ⟨H,hH,un⟩ := nm_tail_op_l Z fa.1 s hs
    exact ⟨H,(sat s H).mpr hH,fun H' h => un H' ((sat s H').mp h)⟩
  obtain_dep ⟨F,seq,rec⟩ := ZF.recursiveSequence_exists Z I ρ φ det (KP.successor_isOrdinal kp ol succ)
  have row i H (ih : Rd_entry_d i H F) : ∃ s, M.IsRestrictionOf I s F i ∧ Nm_tail_op_d A Y K H₀ s H := by
    obtain_dep ⟨s,cut,h⟩ := rec i ((seq.2.2 i).mpr ⟨H,ih⟩) H ih
    exact ⟨s,cut,(sat s H).mp h⟩
  refine_pack ⟨β,F,succ,seq,?_,?_,?_⟩
  · intro o H empty oh
    obtain_dep ⟨s,cut,hs⟩ := row o H oh
    rcases hs with ⟨_,eq⟩ | ⟨i,P,a,_,ip,_,_⟩ | ⟨⟨i,P,ip⟩,_,_⟩
    · exact eq
    · exact (empty i ((cut.2 i P).mp ip).1).elim
    · exact (empty i ((cut.2 i P).mp ip).1).elim
  · intro i j a P H js ia iP jH
    obtain_dep ⟨s,cut,hs⟩ := row j H jH
    have ip := (cut.2 i P).mpr ⟨js.predecessor_mem,iP⟩
    have li : Nm_tail_last_d s i := ⟨⟨P,ip⟩,fun v B vb =>
      ((js v).mp ((cut.2 v B).mp vb).1).elim Or.inl (fun e => Or.inr (Z.1.eq_of_same_members v i e))⟩
    rcases hs with ⟨no,_⟩ | ⟨v,Q,b,lv,vq,vb,eval⟩ | ⟨_,no,_⟩
    · exact (no i P ip).elim
    · have eq : v = i := by
        rcases li.2 v Q vq with lt | eq
        · rcases lv.2 i P ip with gt | eq
          · exact (KP.mem_irrefl_d kp v
              (((seq.1.mem ((seq.2.2 j).mpr ⟨H,jH⟩)).mem ((cut.2 v Q).mp vq).1).transitive i gt v lt)).elim
          · exact (KP.mem_irrefl_d kp i (eq.symm ▸ lt)).elim
        · exact eq
      subst v
      exact (seq.2.1.2 i Q P ((cut.2 i Q).mp vq).2 iP) ▸ (fa.1.2 i b a vb ia) ▸ eval
    · exact (no ⟨i,P,a,li,ip,ia⟩).elim
  · intro α H lim αH y
    obtain_dep ⟨s,cut,hs⟩ := row α H αH
    rcases hs with ⟨none,_⟩ | ⟨i,P,a,li,ip,_,_⟩ | ⟨_,_,r⟩
    · obtain ⟨i,iα⟩ := lim.2.1
      obtain_dep ⟨P,iP⟩ := (seq.2.2 i).mp (seq.1.transitive α ((seq.2.2 α).mpr ⟨H,αH⟩) i iα)
      exact (none i P ((cut.2 i P).mpr ⟨iα,iP⟩)).elim
    · have iα := ((cut.2 i P).mp ip).1
      obtain_dep ⟨j,jα,ij⟩ := lim.2.2 i iα
      obtain_dep ⟨Q,jQ⟩ := (seq.2.2 j).mp (seq.1.transitive α ((seq.2.2 α).mpr ⟨H,αH⟩) j jα)
      rcases li.2 j Q ((cut.2 j Q).mpr ⟨jα,jQ⟩) with ji | eq
      · exact (KP.mem_irrefl_d kp i ((lim.1.mem iα).transitive j ji i ij)).elim
      · exact (KP.mem_irrefl_d kp i (eq ▸ ij)).elim
    · exact (r y).trans (exists_congr fun i => ⟨fun ⟨P,ip,h⟩ => ⟨P,((cut.2 i P).mp ip).1,((cut.2 i P).mp ip).2,h⟩,
        fun ⟨P,hi,ip,h⟩ => ⟨P,(cut.2 i P).mpr ⟨hi,ip⟩,h⟩⟩)

end YesMetaZFC.SetTheory.LargeCardinal
end _merged_1_MeasuredTailRangeRecursion
