import YesMetaZFC.SetTheory.Ideal.ClubMultiples
import YesMetaZFC.SetTheory.Ord.TailCofinality
import YesMetaZFC.SetTheory.Card.Cofinality.Schedule

/-! # 共尾度约束下的延后编号

将 ν × δ 单射到 ν，使 (i,u) 的编号严格晚于 i，且早于任意在 i 之后、
共尾度为 δ 的序数。用 δ 作除数，只在同一块内增大余数。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    (Z : M.Models ZF) {ω δ ν γ i j a t y b c P R F U p q : M.Domain}
local_alias "k" => ZF.modelsKP Z
include Z

/-- 从 γ 以下出发，增加一个小于其共尾度的序数仍在 γ 中。 -/
theoremₛ ZF.add_below_cofinality_l (cf : M.IsCofinality I δ γ) (ag : M.mem a γ)
    (td : M.mem t δ) (add : M.IsOrdinalAddition I y a t) : M.mem y γ := by
  obtain_dep ⟨_,seq⟩ := cf.hasCofinalSequence
  have lim := seq.isLimitOrdinal
  have od := cf.1.1
  have oy := ZF.ordinalAddition_isOrdinal Z I (lim.1.mem ag) (od.mem td) add
  have no (gy : M.MemberSubset γ y) : False := by
    obtain_dep ⟨f,iso⟩ := ot_addition_tail_l Z I (lim.1.mem ag) (od.mem td) add
    obtain_dep ⟨r,pre⟩ := ev_preimage_l I Z iso.inject.1 γ
    obtain_dep ⟨rt,g,_,cof⟩ := iso.prefix_l I Z lim ag gy pre
    rcases cf.minimal ⟨g,cof⟩ with eq | lt
    · exact KP.mem_irrefl_d k t (rt t (eq ▸ td))
    · exact KP.mem_irrefl_d k δ (od.transitive t td δ (rt _ lt))
  rcases KP.ordinal_trichotomy_l k oy lim.1 with eq | lt | gt
  · exact (no (eq ▸ fun _ h => h)).elim
  · exact lt
  · exact (no (oy.transitive γ gt)).elim

private set_predicate Cf_at_d / cf_at_m (δ F R p y) in M using I :=
  ⟪∃ i u a b j q c t, OrderedPairConvention.Interpretation.satisfies_code_iff(p,i,u) ∧
    Formula.satisfies_isOrdinal_iff(a) ∧ Formula.satisfies_isOrdinalMultiplication_iff(b,δ,a) ∧
    j ∈ δ ∧ ordAdd(i,b,j) ∧ OrderedPairConvention.Interpretation.satisfies_code_iff(q,j,u) ∧
    Formula.satisfies_orderedPairMem_iff(q,c,F) ∧ t ∈ δ ∧ j ∈ t ∧ Formula.satisfies_orderedPairMem_iff(t,c,R) ∧ ordAdd(y,b,t)⟫

private set_predicate Cf_first_d / cf_first_m (δ ν F R p y) in M using I :=
  ⟪y ∈ ν ∧ Cf_at_d(δ,F,R,p,y) ∧ ∀ x ∈ y, ¬ Cf_at_d(δ,F,R,p,x)⟫

private theoremₛ Cf_at_d.injective_l (od : M.IsOrdinal δ) (ne : ∃ x, M.mem x δ)
    (code : M.IsSetInjectionFromTo I F U δ) (fn : M.IsSetFunction I R)
    (h : Cf_at_d I δ F R p y) (h' : Cf_at_d I δ F R q y) : p = q := by
  obtain_dep ⟨i,u,a,b,j,r,c,t,pi,oa,ab,jd,bi,rj,rc,td,_,tc,by'⟩ := h
  obtain_dep ⟨i',u',a',b',j',r',c',t',qi,oa',ab',jd',bi',rj',rc',td',_,tc',by''⟩ := h'
  obtain ⟨aa,tt⟩ := ZF.ordinalMultiplication_block_coordinates_unique Z I od ne oa oa' ab ab' td td' by' by''
  subst a' t'
  obtain rfl := fn.2 t c c' tc tc'
  obtain rfl := code.2 r r' c rc rc'
  obtain ⟨jj,uu⟩ := I.injective rj rj'
  subst j' u'
  obtain_dep ⟨_,_,mb⟩ := ZF.ordinalMultiplication_existsUnique Z I δ oa
  obtain rfl := (mb b ab).trans (mb b' ab').symm
  obtain_dep ⟨_,_,mi⟩ := ZF.ordinalAddition_existsUnique Z I b (od.mem jd)
  obtain rfl := (mi i bi).trans (mi i' bi').symm
  exact I.unique pi qi

private theoremₛ Cf_at_d.bounds_l {u} (od : M.IsOrdinal δ) (ip : I.Codes p i u)
    (h : Cf_at_d I δ F R p y) :
    M.mem i y ∧ ∀ γ, M.IsCofinality I δ γ → M.mem i γ → M.mem y γ := by
  obtain_dep ⟨x,_,a,b,j,_,_,t,px,oa,ab,jd,bx,_,_,td,jt,_,by'⟩ := h
  obtain rfl := (I.injective ip px).1
  have ob := ZF.ordinalMultiplication_isOrdinal Z I od oa ab
  refine ⟨(ZF.ordinalAddition_values_mem_iff Z I ob (od.mem jd) (od.mem td) bx by').mpr jt,?_⟩
  intro γ cf ig
  obtain_dep ⟨_,seq⟩ := cf.hasCofinalSequence
  have bg := (ZF.ordinalAddition_left_eq_or_mem Z I (od.mem jd) bx).elim (fun e => e.symm ▸ ig)
    (seq.isLimitOrdinal.1.transitive i ig b)
  exact ZF.add_below_cofinality_l I Z cf bg td by'

/-- 固定一份编号，所有共尾度为 δ 的截止点同时有效。 -/
theoremₛ ZF.cf_delay_l (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal I ω δ)
    (un : M.IsUncountableCardinal I ω ν) (dn : M.mem δ ν ∨ M.IsCofinality I δ ν)
    (prod : M.IsCartesianProduct I P ν δ) :
    ∃ f, M.IsSetInjectionFromTo I f P ν ∧ ∀ p i u y, I.Codes p i u → M.PairMember I p y f →
      M.mem i y ∧ ∀ γ, M.IsCofinality I δ γ → M.mem i γ → M.mem y γ := by
  have od := inf.1.1
  have o := un.1.1
  have ne := (ZF.infiniteCardinal_isLimitOrdinal Z I hw (ZF.omega_cardinal_l I Z hw) inf).2.1
  obtainₛ U,sq := ⟪δ × δ⟫ using I
  have self : M.CardinalLessOrEqual I δ δ := ZF.exists_inclusionInjection Z I (fun _ h => h)
  obtain_dep ⟨F,code⟩ := ZF.infinite_product_l I Z hw inf self self sq
  obtain_dep ⟨R,fn,recur⟩ := ZF.ord_repeat_l I Z hw inf
  have total p (hp : M.mem p P) : ∃ y, M.mem y ν ∧ Cf_at_d I δ F R p y := by
    obtain_dep ⟨i,hin,u,ud,pi⟩ := (prod p).mp hp
    obtain_dep ⟨a,j,⟨oa,jd,b,ab,bi⟩,_⟩ := ZF.ordinalDivision_existsUnique_pair Z I (o.mem hin) od ne
    obtain_dep ⟨q,qj⟩ := I.total j u
    obtain_dep ⟨c,cd,qc⟩ := code.1.2.2 q ((sq q).mpr ⟨j,jd,u,ud,qj⟩)
    obtain_dep ⟨t,td,jt,tc⟩ := recur c j cd jd
    obtain_dep ⟨y,by',_⟩ := ZF.ordinalAddition_existsUnique Z I b (od.mem td)
    have bn := (ZF.ordinalAddition_left_eq_or_mem Z I (od.mem jd) bi).elim (fun e => e.symm ▸ hin)
      (o.transitive i hin b)
    have yn := dn.elim (fun d => ZF.ordinal_add_mem_l I Z hw un bn (o.transitive δ d t td) by')
      (fun cf => ZF.add_below_cofinality_l I Z cf bn td by')
    exact ⟨y,yn,i,u,a,b,j,q,c,t,pi,oa,ab,jd,bi,qj,qc,td,jt,tc,by'⟩
  obtainₛ f,ff,read := ⟪p ∈ P ↦ y ∈ ν | Cf_first_d(δ,ν,F,R,p,y)⟫ using I
  case total =>
    intro p hp
    obtainₛ S,at' := ⟪y ∈ ν | Cf_at_d(δ,F,R,p,y)⟫ using I
    obtain_dep ⟨z,ready⟩ := total p hp
    obtain_dep ⟨y,ys,least⟩ := o.least_eq_l Z.1 (fun v hv => ((at' v).mp hv).1) ⟨z,(at' z).mpr ready⟩
    obtain ⟨yn,ok⟩ := (at' y).mp ys
    refine ⟨y,yn,ok,fun x xy hx => ?_⟩
    rcases least x ((at' x).mpr ⟨o.transitive y yn x xy,hx⟩) with eq | yx
    · exact KP.mem_irrefl_d k x (eq ▸ xy)
    · exact KP.mem_irrefl_d k y ((o.mem yn).transitive x xy y yx)
  case unique =>
    intro p _ x y hx hy
    rcases o.compare_eq_l Z.1 hx.1 hy.1 with eq | lt | gt
    · exact eq
    · exact (hy.2.2 x lt hx.2.1).elim
    · exact (hx.2.2 y gt hy.2.1).elim
  case bound => exact fun _ _ _ h => h.1
  have at' p y (py : M.PairMember I p y f) := ((read p y).mp py).2.2.1
  exact ⟨f,⟨ff,fun p q y py qy => (at' p y py).injective_l I Z od ne code fn.1 (at' q y qy)⟩,
    fun p _ _ y pi py => (at' p y py).bounds_l I Z od pi⟩

end YesMetaZFC.SetTheory
