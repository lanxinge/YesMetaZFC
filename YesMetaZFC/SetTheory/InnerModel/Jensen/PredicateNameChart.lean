import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateNameLanguage
import YesMetaZFC.Model.SetTheory.Internal.DefinableRange

/-! # 用原层对象给传递集命名

名字与外延值的对应只在背景模型中构造。原层能读取的是名字上的隶属表。
保留一类固定的名字 ⟨0,x⟩，使任意轮之后都能读回原层元素。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
  {ω X R E B f Q C g L c A a U : M.Domain}

variable (e : Extensional M) in
set_predicate Ra_chart_d / ra_chart_m (ω X R E B) in M using I,e :=
  ⟪Formula.satisfies_isTransitive_iff(B) ∧ X ⊆ B ∧ ∃ f Q, Idf_pres_d(ω,X,R,E,B,f,Q) ∧
    ∀ p ∈ X, ∀ x ∈ X, (∃ z ∈ X, num0_sat_l[0] (z) ∧ kpair0_sat_l(p,z,x)) → st_entry(p,x,f)⟫

variable (e : Extensional M) in
set_predicate Ra_named_d / ra_named_m (ω X R E U) in M using I,e :=
  ⟪∃ B, Ra_chart_d(ω,X,R,E,B) ∧ U ∈ B⟫

variable {I} (Z : M.Models ZF) {H : M.Domain → M.Domain → Prop}

/-- 已知每个旧名字的判定条件时，直接读出其新截面的外延。 -/
theoremₛ ra_cut_read_l (fn : M.IsSetFunctionFromTo I f X B) (onto : M.IsSetSurjectiveOnto I f X B)
    {p y} (pu : Idf_cut_d I X f H p y) {P : M.Domain → Prop}
    (spec : ∀ ⦃s x⦄, M.PairMember I s x f → (H p s ↔ P x)) :
    ∀ x, M.mem x y ↔ M.mem x B ∧ P x := by
  intro x
  refine (pu x).trans ⟨fun ⟨_,_,sx,ps⟩ => ⟨fn.output_mem_of_pairMember sx,(spec sx).mp ps⟩,?_⟩
  rintro ⟨xb,px⟩
  obtain_dep ⟨s,ss,sx⟩ := onto x xb
  exact ⟨s,ss,sx,(spec sx).mpr px⟩

include Z in
theoremₛ ra_cut_copy_l (fn : M.IsSetFunctionFromTo I f X B) (onto : M.IsSetSurjectiveOnto I f X B)
    {p y u} (pu : Idf_cut_d I X f H p y) (sub : M.MemberSubset u B)
    (spec : ∀ ⦃s x⦄, M.PairMember I s x f → (H p s ↔ M.mem x u)) : y = u :=
  Z.1.eq_of_same_members y u fun x => (ra_cut_read_l fn onto pu spec x).trans
    ⟨And.right,fun xu => ⟨sub x xu,xu⟩⟩

theoremₛ ra_chart_range_l (fn : M.IsSetFunctionFromTo I f X B)
    (pres : Idf_pres_d I ω X R E C g L) (cuts : ∀ p y, M.PairMember I p y g → Idf_cut_d I X f H p y)
    (sub : M.MemberSubset X B) (inc : M.MemberSubset B C)
    (zero : ∀ p, M.mem p X → ∀ x, M.mem x X → Ra_tag_d 0 X p x → M.PairMember I p x g) :
    Ra_chart_d I ω X R E C := by
  refine ⟨?_,fun x h => inc x (sub x h),g,L,pres,zero⟩
  intro y yc x xy
  obtain_dep ⟨p,_,py⟩ := pres.2.1 y yc
  obtain_dep ⟨_,_,sx,_⟩ := (cuts p y py x).mp xy
  exact inc x (fn.output_mem_of_pairMember sx)

include Z

/-- 第一轮，⟨0,x⟩ 读作 x，所有其余名字读作 X 自身。 -/
theoremₛ ra_named_base_l (hw : M.IsOmega ω) (oa : M.IsOrdinal a) (lev : Ja_value_d A a X)
    (hs : Spred_d I c X U R) (space : M.IsFunctionSpace I E ω X) :
    Ra_named_d I ω X R E X := by
  let k := ZF.modelsKP Z
  obtain_dep ⟨b,rfl,rfl,rfl,rfl,_⟩ :=
    Idf_rel_d.unpack_l I hw space (idf_rel_self_l I Z hw X R space)
  have tr := ja_value_trans_l (ZF.models_kpi_l Z) lev
  have cl := (ja_value_closed_l (ZF.models_kpi_l Z) oa lev).1
  let D := b.X
  let H (p s : M.Domain) := ∀ x, M.mem x D → Ra_tag_d 0 D p x → M.mem s x
  have h : b.test H :=
    ((ra_idf_tag_l Z (b := b) tr hs 0 (1 : Fin 3) 0).imp_l Z (ra_idf_mem_l Z tr hs 2 0)).all_l Z
  have d : b.test M.mem := ra_idf_mem_l Z tr hs 0 1
  obtainₛ (point) f,fn,val := ⟪s ∈ D ↦ x ∈ D | ∀ t, t ∈ s ↔ t ∈ x⟫ using I
  case value => exact fun s ss => ⟨s,ss,fun _ => Iff.rfl,fun x e => Z.1.eq_of_same_members s x e⟩
  have ident {s x} (e : M.PairMember I s x f) := Z.1.eq_of_same_members s x ((val s x).mp e).2
  have onto : M.IsSetSurjectiveOnto I f D D := fun x xx => ⟨x,xx,(val x x).mpr ⟨xx,fun _ => Iff.rfl⟩⟩
  have edge : ∀ ⦃s t u v⦄, M.PairMember I s u f → M.PairMember I t v f → (M.mem s t ↔ M.mem u v) := by
    intro s t u v su tv
    rw [ident su,ident tv]
  obtain_dep ⟨C,g,L,pres,cuts⟩ := idf_range_l Z tr fn onto edge d h
  have zero p (px : M.mem p D) x (xx : M.mem x D) (tag : Ra_tag_d 0 D p x) : M.PairMember I p x g := by
    obtain_dep ⟨y,_,py⟩ := pres.1.2.2 p px
    have eq : y = x := by
      apply ra_cut_copy_l Z fn onto (cuts p y py) (tr x xx)
      intro s u su
      obtain rfl := ident su
      exact ⟨fun hit => hit x xx tag,fun sx v _ t => (tag.unique_l k t).2 ▸ sx⟩
    exact eq ▸ py
  have inc : M.MemberSubset D C := by
    intro x xx
    obtain_dep ⟨p,px,tag⟩ := cl.tag_l k 0 xx
    exact pres.1.output_mem_of_pairMember (zero p px x xx tag)
  refine ⟨C,ra_chart_range_l fn pres cuts (fun _ h => h) inc zero,?_⟩
  obtain_dep ⟨p,hp⟩ := num_exists_l k 0
  obtain_dep ⟨t,tx⟩ := hs.1.2.1
  obtain_dep ⟨y,yc,py⟩ := pres.1.2.2 p (ja_natural_mem_l Z lev tx (num_natural_l Z.1 hp))
  have eq : y = D := by
    apply ra_cut_copy_l Z fn onto (cuts p y py) (fun _ h => h)
    intro s x sx
    refine ⟨fun _ => fn.output_mem_of_pairMember sx,fun _ v _ tag => ?_⟩
    obtain_dep ⟨_,_,_,pair⟩ := tag
    exact (pair.not_transitive_l M (KP.mem_irrefl_d k) (fun u pu => (hp u pu).elim)).elim
  change M.mem D C
  exact eq ▸ yc

end YesMetaZFC.SetTheory.InnerModel
