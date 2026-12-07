import YesMetaZFC.SetTheory.Pmax.Closure.CanonicalInside
import YesMetaZFC.Model.SetTheory.ReducedPower.SourceModel

/-! # 共同代表池中的规范函数与全部前驱 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal FilterZF
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 有限多个并模型成员可进入同一个实际工作行。 -/
noncomputable def Cl_kp_cover_d (X : M.Domain) : Prop :=
  ∀ v : List M.Domain, (∀ a, a ∈ v → M.mem a X) →
    ∃ D c R, M.MemberSubset D X ∧ (∀ a, a ∈ v → M.mem a D) ∧ M.TransitiveSet D ∧
      ∃ src : Smem_d I c D R,
        (smdl_structure_l I (R := R) src.1.2.1).Models KP ∧ Sep_schema_d (smdl_structure_l I (R := R) src.1.2.1)

/-- 从内部递增行表为任意有限多个并模型参数找到同一个原行。 -/
theorem cl_chain_finite_row_l (K₀ : M.Models KP) {α T X : M.Domain} (oa : M.IsOrdinal α) (ne : ∃ i, M.mem i α)
    (fn : M.IsSetFunction (kp_pair_l K₀) T) (dom : M.IsDomainOf (kp_pair_l K₀) α T)
    (union : ∀ x, M.mem x X ↔ ∃ i, M.mem i α ∧ ∃ D, Rd_entry_d i D T ∧ M.mem x D)
    (nested : ∀ i j D E, M.mem i j → Rd_entry_d i D T → Rd_entry_d j E T → M.MemberSubset D E)
    (v : List M.Domain) (h : ∀ a, a ∈ v → M.mem a X) :
    ∃ i D, M.mem i α ∧ Rd_entry_d i D T ∧ ∀ a, a ∈ v → M.mem a D := by
  induction v with
  | nil =>
    obtain_dep ⟨i,hi⟩ := ne
    obtain_dep ⟨D,id⟩ := (dom i).mp hi
    exact ⟨i,D,hi,id,fun a no => (List.not_mem_nil no).elim⟩
  | cons x xs ih =>
    obtain_dep ⟨i,D,hi,id,read⟩ := ih (fun a h₀ => h a (List.mem_cons.mpr (.inr h₀)))
    obtain_dep ⟨j,hj,E,je,xe⟩ := (union x).mp (h x (List.mem_cons.mpr (.inl rfl)))
    rcases oa.wellOrder.linear.compare i hi j hj with eq | ij | ji
    · have e := K₀.1.eq_of_same_members i j eq
      have d := fn.2 i E D (e.symm ▸ je) id
      exact ⟨i,D,hi,id,fun a ha => ((List.mem_cons).mp ha).elim (fun hx => hx.symm ▸ d ▸ xe) (read a)⟩
    · exact ⟨j,E,hj,je,fun a ha => (List.mem_cons.mp ha).elim (fun hx => hx.symm ▸ xe)
        (fun hx => nested i j D E ij id je a (read a hx))⟩
    · exact ⟨i,D,hi,id,fun a ha => (List.mem_cons.mp ha).elim (fun hx => hx.symm ▸ nested j i E D ji je id x xe) (read a)⟩

/-- 从内部递增行表与精确并集得到有限参数共同工作行。 -/
theorem cl_kp_cover_chain_l {α T X : M.Domain} (oa : M.IsOrdinal α) (ne : ∃ i, M.mem i α)
    (fn : M.IsSetFunction I T) (dom : M.IsDomainOf I α T)
    (union : ∀ x, M.mem x X ↔ ∃ i, M.mem i α ∧ ∃ D, Rd_entry_d i D T ∧ M.mem x D)
    (nested : ∀ i j D E, M.mem i j → Rd_entry_d i D T → Rd_entry_d j E T → M.MemberSubset D E)
    (model : ∀ i D, Rd_entry_d i D T → ∃ c R, M.TransitiveSet D ∧ ∃ src : Smem_d I c D R,
      (smdl_structure_l I (R := R) src.1.2.1).Models KP ∧ Sep_schema_d (smdl_structure_l I (R := R) src.1.2.1)) :
    Cl_kp_cover_d Z X := by
  intro v h
  obtain_dep ⟨i,D,hi,id,read⟩ := cl_chain_finite_row_l K oa ne fn dom union nested v h
  obtain_dep ⟨c,R,tr,src,k,sep⟩ := model i D id
  exact_pack ⟨D,c,R,fun x hx => (union x).mpr ⟨i,hi,D,id,hx⟩,read,tr,src,k,sep⟩

noncomputable def Cl_normal_d (X κ U : M.Domain) : Prop :=
  ∀ A r, M.mem A U → M.mem r X → Fn0_d A κ r →
    (∀ i n, Rd_entry_d i n r → M.mem n i) → ∃ n, M.mem n κ ∧
      ∃ B, M.mem B U ∧ M.MemberSubset B A ∧ ∀ i, M.mem i B → Rd_entry_d i n r

variable (K' : M.Models KP) in
set_predicate Cl_canonical_d / cl_canonical_m (β p f) in M using K', K'.1 :=
  ⟪∀ i θ, rd_entry0_sat_l(i,θ,f) → ∃ A R F, Cl_slice0_d(i,β,p,A,R,θ,F)⟫

/-- 规范函数可在包含三个原参数的任意工作行中构造。 -/
theorem cl_canonical_cover_l {X κ β p : M.Domain} (cover : Cl_kp_cover_d Z X)
    (kX : M.mem κ X) (bX : M.mem β X) (pX : M.mem p X) (o : M.IsOrdinal β) :
    ∃ f, M.mem f X ∧ Fn0_d κ X f ∧ Cl_canonical_d β p f := by
  obtain_dep ⟨D,c,R,sub,own,tr,src,k,sep⟩ := cover [κ,β,p] (by simpa using ⟨kX,bX,pX⟩)
  obtain_dep ⟨f,fD,fn,read⟩ := cl_canonical_inside_l Z src tr k sep
    (own κ (by simp)) (own β (by simp)) (own p (by simp)) o
  exact ⟨f,sub f fD,fn.mono_target_l sub,fun i θ h => ((read i θ).mp h).2⟩

include Z in
/-- 同一截面的两个规范函数在整个实际定义域上相等。 -/
theorem cl_canonical_unique_l {X κ β p f g : M.Domain}
    (hf : Fn0_d κ X f) (hg : Fn0_d κ X g) (cf : Cl_canonical_d β p f) (cg : Cl_canonical_d β p g) : f = g := by
  apply hf.ext_l Z.1 hg
  intro i iκ
  obtain_dep ⟨x,_,ix⟩ := hf.2.1 i iκ
  obtain_dep ⟨y,_,iy⟩ := hg.2.1 i iκ
  obtain_dep ⟨A,R,F,a⟩ := cf i x ix
  obtain_dep ⟨B,S,G,b⟩ := cg i y iy
  exact ⟨x,ix,(cl_slice_unique_l K (ZF.separates_l Z) a b).symm ▸ iy⟩

/-- 尾集上较小分界点进入同一实际截面，其序位严格小于大截面的序型。 -/
theorem cl_canonical_less_l {X κ U R β γ p f g n : M.Domain}
    (base : Base_d κ U) (rel : Rd_fun_d .mem X X X R)
    (tail : ∀ n, M.mem n κ → ∃ A, M.mem A U ∧ ∀ i, M.mem i A → M.mem n i)
    (o : M.IsOrdinal γ) (bγ : M.mem β γ) (nκ : M.mem n κ) (nb : Rd_entry_d n β p)
    (hf : Fn0_d κ X f) (hg : Fn0_d κ X g) (cf : Cl_canonical_d β p f) (cg : Cl_canonical_d γ p g) :
    Rp_rel_d I X U R f g := by
  obtain_dep ⟨A,aU,read⟩ := tail n nκ
  refine ⟨A,aU,fun i ia => ?_⟩
  have iκ := base.bounds A aU i ia
  obtain_dep ⟨x,xX,ix⟩ := hf.2.1 i iκ
  obtain_dep ⟨y,yX,iy⟩ := hg.2.1 i iκ
  obtain_dep ⟨S,T,F,s⟩ := cf i x ix
  obtain_dep ⟨B,V,G,t⟩ := cg i y iy
  have bB := t.carrier_l.mpr ⟨bγ,n,read i ia,nb⟩
  obtain_dep ⟨v,vy,bv⟩ := t.2.2.2.function.2.1 β bB
  have e := cl_slice_point_l K (ZF.separates_l Z) o s t bv
  exact_pack ⟨x,xX,y,yX,ix,iy,(cl_mem_graph_l K rel).mpr ⟨xX,yX,e.symm ▸ vy⟩⟩

/-- 每个低于大规范函数的原代表，都在正规滤基上等同于某个旧分界点的规范函数。 -/
theorem cl_canonical_predecessor_l {X κ U R γ p h g : M.Domain}
    (cover : Cl_kp_cover_d Z X) (base : Base_d κ U) (inSource : M.MemberSubset U X)
    (normal : Cl_normal_d X κ U) (rel : Rd_fun_d .mem X X X R)
    (ok : M.IsOrdinal κ) (o : M.IsOrdinal γ)
    (kX : M.mem κ X) (gX : M.mem γ X) (pX : M.mem p X) (hX : M.mem h X)
    (pf : Fn0_d κ γ p) (hf : Fn0_d κ X h) (cg : Cl_canonical_d γ p g) (lt : Rp_rel_d I X U R h g) :
    ∃ β f, M.mem β γ ∧ M.mem f X ∧ Fn0_d κ X f ∧ Cl_canonical_d β p f ∧ Rp_eq_d X U h f := by
  obtain_dep ⟨C,cU,below⟩ := lt
  have cX := inSource C cU
  obtain_dep ⟨D,c,S,sub,own,tr,src,k,sep⟩ := cover [κ,γ,p,h,C] (by simpa using ⟨kX,gX,pX,hX,cX⟩)
  obtain_dep ⟨r,rD,rf,reg,wit⟩ := cl_regressive_inside_l Z src tr k sep
    (own κ (by simp)) (own γ (by simp)) (own p (by simp)) (own h (by simp)) (own C (by simp))
    ok o (base.bounds C cU) (fn0_function_l K pf).1 (fn0_function_l K hf).1 (by
      intro i ic
      obtain_dep ⟨x,_,y,_,ix,iy,xy⟩ := below i ic
      exact ⟨x,y,ix,cg i y iy,((cl_mem_graph_l K rel).mp xy).2.2⟩)
  obtain_dep ⟨n,nκ,B,bU,bc,hit⟩ := normal C r cU (sub r rD) rf reg
  obtain_dep ⟨β,bγ,nb⟩ := pf.2.1 n nκ
  have bD := tr γ (own γ (by simp)) β bγ
  obtain_dep ⟨f,fD,fn,read⟩ := cl_canonical_inside_l Z src tr k sep (own κ (by simp)) bD (own p (by simp)) (o.mem bγ)
  refine_pack ⟨β,f,bγ,sub f fD,fn.mono_target_l sub,fun i θ q => ((read i θ).mp q).2,B,bU,?_⟩
  intro i ib
  have iκ := base.bounds B bU i ib
  obtain_dep ⟨x,xX,ix⟩ := hf.2.1 i iκ
  obtain_dep ⟨y,_,iy⟩ := fn.2.1 i iκ
  obtain_dep ⟨A,T,F,s⟩ := ((read i y).mp iy).2
  obtain_dep ⟨D,V,θ,G,u,bx⟩ := wit i n x β (hit i ib) ix nb
  exact ⟨x,xX,ix,cl_slice_point_l K (ZF.separates_l Z) o s u bx ▸ iy⟩

end YesMetaZFC.SetTheory.Pmax
