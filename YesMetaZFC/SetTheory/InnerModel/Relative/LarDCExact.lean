import YesMetaZFC.SetTheory.InnerModel.Relative.LarDC
import YesMetaZFC.Model.SetTheory.Images.DecoderTransfer
open scoped YesMetaZFC.Tactic.Slim

/-! # 所有 L(A, ℝ) 满足 DC 的精确条件

在背景中给定实数子集 X 及其上的有后继关系 R。把 R 限制在 X × X，
用偶数位与奇数位的交织编码成单个实数集 A。L(A, ℝ) 可以恢复每条边。
由于每点都有后继，第一坐标投影恰好是 X。因此内部的链给出背景中的链。
-/
namespace YesMetaZFC.SetTheory
open Definitional.Project Descriptive InnerModel InnerModel.Relative Internal
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 将链沿成员满嵌入送回背景。只需链所用的有向边被保持。 -/
private theoremₛ dc_chain_image_l {N : Structure.{v}} (k : M.Models KP) (kn : N.Models KP)
    (e : M.Domain → N.Domain) (ei : Function.Injective e)
    (ef : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {ω D R a g} {T : N.Domain} (hw : M.IsOmega ω) (chain : Dc_chain_d (kp_pair_l k) ω D R a g)
    (edges : ∀ x y, Rd_entry_d x y R → Rd_entry_d (e x) (e y) T) :
    Dc_chain_d (kp_pair_l kn) (e ω) (e D) T (e a) (e g) := by
  refine ⟨image_function_l e ei ef chain.1,?_,?_⟩
  · intro o empty
    obtain ⟨z,hz,_⟩ := hw.1.1
    have ez : e z = o := kn.1.eq_of_empty_l (fun t ht => by
      obtain ⟨x,hx,_⟩ := (ef z t).mp ht
      exact hz x hx) empty
    exact ez ▸ (image_entry_iff_l e ei ef (KP.exists_pair k) kn.1 z a g).mp (chain.2.1 z hz)
  · intro i j x y succ ix jy
    obtain ⟨i',x',ix',rfl,rfl⟩ := image_entry_pull_l k kn.1 e ei ef ix
    obtain ⟨j',y',jy',rfl,rfl⟩ := image_entry_pull_l k kn.1 e ei ef jy
    exact edges x' y' (chain.2.2 i' j' x' y'
      ((image_successor_iff_l k kn.1 e ei ef).mpr succ) ix' jy')

/-- 实数集 A 编码关系在 X × X 上的全部边。两个位置表本身也都是实数。 -/
private theoremₛ dc_real_code_l {ω B} (base : Baire_d I ω B) {X R : M.Domain}
    (sub : M.MemberSubset X B) :
    ∃ A L H, M.MemberSubset A B ∧ M.mem L B ∧ M.mem H B ∧
      ∀ x y, (∃ t, M.mem t A ∧ Re_d I L t x ∧ Re_d I H t y) ↔
        M.mem x X ∧ M.mem y X ∧ Rd_entry_d x y R := by
  obtain ⟨F,E,V,L,H,g⟩ := alt_base_l Z base
  letₛ A := ⟪t ∈ B | ∃ x ∈ X, ∃ y ∈ X, Rd_entry_d(x,y,R) ∧ Re_d(L,t,x) ∧ Re_d(H,t,y)⟫ using I
  refine ⟨A,L,H,fun _ h => ((hA _).mp h).1,(base.2 _).mpr g.clock.first.1,
    (base.2 _).mpr g.clock.second.1,fun x y => ⟨?_,?_⟩⟩
  · rintro ⟨t,ht,u,v⟩
    obtain ⟨_,x',hx,y',hy,r,u',v'⟩ := (hA _).mp ht
    exact re_unique_l I Z.1 u' u ▸ re_unique_l I Z.1 v' v ▸ And.intro hx ⟨hy,r⟩
  · rintro ⟨hx,hy,r⟩
    obtain ⟨t,ht,l,h⟩ := g.interleave_l Z (sub _ hx) (sub _ hy)
    exact ⟨t,(hA _).mpr ⟨ht,x,hx,y,hy,r,l,h⟩,l,h⟩

include Z in
/-- 要求每个实数集参数都给出完整 DC，恰好刻画背景的 DC_ℝ。 -/
theoremₛ lar_dc_all_iff_real_l :
    M.SatisfiesSentence Axioms.lar_dc ↔ M.SatisfiesSentence Axioms.dc_real := by
  refine ⟨?_,lar_dc_background_l Z⟩
  intro all
  obtain ⟨ω,B,_,base,_⟩ := lr_seed_exists_l Z
  apply (dc_real_axiom_sat_l I Z.1).mpr
  refine ⟨ω,B,base,?_⟩
  intro X R a sub ha next
  obtain ⟨A,L,H,sa,lb,hb,code⟩ := dc_real_code_l Z (R := R) base sub
  have dc := (lar_dc_axiom_sat_l Z).mp all A ⟨ω,B,base,sa⟩
  obtain ⟨S,tc⟩ := lar_tc_exists_l Z A B
  have seed : Lar_seed_d Z ω A B S := ⟨base,tc⟩
  rw [lar_model_eq_l Z seed] at dc
  let k := ZF.models_kpi_l Z
  let N := la_model_l S k
  have zn := la_model_zf_l S Z tc.1
  let J := kp_pair_l (ZF.modelsKP zn)
  let e : N.Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ eq => Subtype.ext eq
  have ef := la_full_l S k tc.1
  obtain ⟨w,u,b,_,ew,eu,eb,_,native,_⟩ := lar_native_l Z seed
  have take (x : M.Domain) (hx : M.mem x B) : ∃ p : N.Domain, N.mem p b ∧ e p = x :=
    (ef b _).mp (eb.symm ▸ hx)
  obtain ⟨l,_,el⟩ := take L lb
  obtain ⟨h,_,eh⟩ := take H hb
  obtain ⟨c,_,ec⟩ := take a (sub a ha)
  -- 两个位置表和起点都是实数，因而属于相对并类。
  obtainₛ T,rel,read := ⟪p, q ∈ b | ∃ t ∈ u, Re_d(l,t,p) ∧ Re_d(h,t,q)⟫ using J
  have edges (p q : N.Domain) : Rd_entry_d p q T ↔
      M.mem (e p) X ∧ M.mem (e q) X ∧ Rd_entry_d (e p) (e q) R := by
    constructor
    · intro pq
      obtain ⟨_,_,v,vu,f,g⟩ := (read _ _).mp pq
      exact (code (e p) (e q)).mp ⟨e v,eu ▸ (show M.mem (e v) u.val from vu),
        el ▸ (re_image_iff_l zn Z e ei ef).mp f,eh ▸ (re_image_iff_l zn Z e ei ef).mp g⟩
    · intro xy
      obtain ⟨t,ht,f,g⟩ := (code (e p) (e q)).mpr xy
      obtain ⟨v,vu,rfl⟩ := (ef u t).mp (eu.symm ▸ ht)
      exact (read p q).mpr ⟨(show M.mem (e p) b.val from eb.symm ▸ sub _ xy.1),
        (show M.mem (e q) b.val from eb.symm ▸ sub _ xy.2.1),v,vu,
        (re_image_iff_l zn Z e ei ef).mpr (el.symm ▸ f),
        (re_image_iff_l zn Z e ei ef).mpr (eh.symm ▸ g)⟩
  -- 定义域也必须在相对并类中生成。
  letₛ D := ⟪p ∈ b | ∃ q ∈ b, Rd_entry_d(p,q,T)⟫ using J
  have move p (hp : M.mem (e p) X) : ∃ q, N.mem q b ∧ Rd_entry_d p q T := by
    obtain ⟨y,hy,xy⟩ := next _ hp
    obtain ⟨q,qb,eq⟩ := take y (sub _ hy)
    exact ⟨q,qb,(edges p q).mpr ⟨hp,eq.symm ▸ hy,eq.symm ▸ xy⟩⟩
  have dom (p : N.Domain) : N.mem p D ↔ M.mem (e p) X := by
    constructor
    · intro hp
      obtain ⟨_,q,_,pq⟩ := (hD p).mp hp
      exact ((edges p q).mp pq).1
    · intro hp
      exact (hD p).mpr ⟨(show M.mem (e p) b.val from eb.symm ▸ sub _ hp),move _ hp⟩
  have eq : e D = X := by
    apply Z.1.eq_of_same_members
    intro x
    constructor
    · intro hx
      obtain ⟨p,hp,ex⟩ := (ef D x).mp hx
      exact ex ▸ (dom p).mp hp
    · intro hx
      obtain ⟨p,_,ex⟩ := take _ (sub _ hx)
      exact (ef D x).mpr ⟨p,(dom p).mpr (ex.symm ▸ hx),ex⟩
  have total p (hp : N.mem p D) : ∃ q, N.mem q D ∧ Rd_entry_d p q T := by
    obtain ⟨q,_,pq⟩ := move p ((dom p).mp hp)
    exact ⟨q,(dom q).mpr ((edges _ _).mp pq).2.1,pq⟩
  -- 在相对并类中应用完整 DC，保留给定的起点和内部 ω。
  obtain ⟨g,chain⟩ := (dc_axiom_sat_l J zn.1).mp dc w native.1.1 D T c
    ((dom _).mpr (ec.symm ▸ ha)) total
  have ans := dc_chain_image_l (ZF.modelsKP zn) (ZF.modelsKP Z) e ei ef (T := R) native.1.1 chain
    (fun p q pq => ((edges p q).mp pq).2.2)
  have time : e w = ω := ew
  exact ⟨e g,time ▸ eq ▸ ec ▸ ans⟩

/-- 背景的实数依赖选择等价于对每个实数集参数都得到完整 DC。 -/
noncomputable def Axioms.dcr_iff_lar_dc : Sentence :=
  Sentence.equiv Axioms.dc_real Axioms.lar_dc

theoremₛ dcr_iff_lar_dc_d : Definitional.Project.Derives ZF Axioms.dcr_iff_lar_dc := by
  apply FirstOrderSemantics.complete_l
    (Logic.FirstOrder.Derives.theory_axiom ⟨_,.extensionality,rfl⟩)
  intro N z
  exact (Sentence.equiv_sat_l _ _).mpr (lar_dc_all_iff_real_l z).symm

end YesMetaZFC.SetTheory
