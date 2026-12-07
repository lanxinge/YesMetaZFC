import YesMetaZFC.SetTheory.Pmax.Closure.CanonicalQuotient
import YesMetaZFC.SetTheory.Filter.SourceUltrafilter

/-! # 共同原商中临界像以下的有界代表 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal FilterZF
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

private set_predicate Cl_clip0_d / cl_clip0_m (q κ A h B z) in M using (Extensional M) :=
  ⟪∃ i ∈ κ, ∃ y ∈ A, kpair0_sat_l(q,i,y) ∧ ∃ x ∈ B, rd_entry0_sat_l(i,x,h) ∧
    ((x ∈ A ∧ Formula.satisfies_extensionalEq_iff_eq(y,x)) ∨ (x ∉ A ∧ Formula.satisfies_extensionalEq_iff_eq(y,z)))⟫

private theorem cl_clip0_delta_l {n} (q κ A h B z : Term n) : (cl_clip0_m q κ A h B z).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (.existsMem _ (.conj (rd_entry0_delta_l ..)
    (.disj (.conj (.mem ..) (.atom ..)) (.conj (.neg (.mem ..)) (.atom ..)))))))

/-- 同一工作行以固定值替换目标外的值，保留落在目标内的原取值。 -/
theorem cl_clip_cover_l {X κ A h z : M.Domain} (cover : Cl_kp_cover_d Z X)
    (kX : M.mem κ X) (aX : M.mem A X) (hX : M.mem h X) (zA : M.mem z A) (hf : Fn0_d κ X h) :
    ∃ r, M.mem r X ∧ Fn0_d κ A r ∧ ∀ i x, Rd_entry_d i x h → M.mem x A → Rd_entry_d i x r := by
  obtain_dep ⟨D,c,S,sub,own,tr,src,k,_⟩ := cover [κ,A,h] (by simpa using ⟨kX,aX,hX⟩)
  have kD := own κ (by simp)
  have aD := own A (by simp)
  have hD := own h (by simp)
  have close := il_kp_rudimentary_l Z src tr k
  obtain_dep ⟨B,range⟩ := rd_fun_exists_l K .range h h h
  have bD := close .range h h h hD hD hD B range
  obtain_dep ⟨P,prod⟩ := rd_fun_exists_l K .prod κ A A
  have pD := close .prod κ A A kD aD aD P prod
  let φ : Delta0UnarySchema 5 := {
    code := closedₛ cl_clip0_m .newest (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
    delta0 := deltaₛ cl_clip0_delta_l .. }
  let ρ : Env M 5 := ⟨fun j => [κ,A,h,B,z].get j,fun _ => z⟩
  obtain_dep ⟨r,rD,cut⟩ := il_delta_separate_l Z src tr k φ ρ
    (Fin.cases kD (Fin.cases aD (Fin.cases hD (Fin.cases bD (Fin.cases (tr A aD z zA) (fun j => Fin.elim0 j)))))) pD
  have pair q : M.mem q r ↔ Cl_clip0_d q κ A h B z := by
    have sat : φ.toUnarySchema.denote ρ q ↔ Cl_clip0_d q κ A h B z := readₛ cl_clip0_sat_l Z.1 ..
    exact (cut q).trans ((and_congr_right fun _ => sat).trans ⟨And.right,fun t => by
      obtain_dep ⟨i,ik,y,yk,tag,_⟩ := show Cl_clip0_d q κ A h B z from t
      exact ⟨(prod q).mpr ⟨i,y,ik,yk,tag⟩,t⟩⟩)
  have pick {i x y} (ik : M.mem i κ) (ya : M.mem y A) (ix : Rd_entry_d i x h)
      (val : (M.mem x A ∧ y = x) ∨ (¬ M.mem x A ∧ y = z)) : Rd_entry_d i y r := by
    obtain_dep ⟨q,tag⟩ := (I).total i y
    exact ⟨q,tag,(pair q).mpr ⟨i,ik,y,ya,tag,x,(range x).mpr ⟨i,ix⟩,ix,val⟩⟩
  have read {i y} (iy : Rd_entry_d i y r) : ∃ x, Rd_entry_d i x h ∧
      ((M.mem x A ∧ y = x) ∨ (¬ M.mem x A ∧ y = z)) := by
    obtain_dep ⟨q,tag,qr⟩ := iy
    obtain_dep ⟨j,_,v,_,tag',x,_,jx,val⟩ := (pair q).mp qr
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag tag'
    exact ⟨x,jx,val⟩
  refine ⟨r,sub r rD,⟨?_,?_,?_⟩,fun i x ix xκ => pick (hf.bound_l ix).1 xκ ix (.inl ⟨xκ,rfl⟩)⟩
  · intro q qr
    obtain_dep ⟨i,ik,y,yk,tag,_⟩ := (pair q).mp qr
    exact ⟨i,ik,y,yk,tag⟩
  · intro i ik
    obtain_dep ⟨x,_,ix⟩ := hf.2.1 i ik
    by_cases xκ : M.mem x A
    · exact ⟨x,xκ,pick ik xκ ix (.inl ⟨xκ,rfl⟩)⟩
    · exact ⟨z,zA,pick ik zA ix (.inr ⟨xκ,rfl⟩)⟩
  · intro i _ y _ v _ iy iv
    obtain_dep ⟨x,ix,hy⟩ := read iy
    obtain_dep ⟨t,it,hv⟩ := read iv
    have e := (fn0_function_l K hf).1.2 i x t ix it
    subst t
    rcases hy with ⟨xκ,h⟩ | ⟨xκ,h⟩ <;> rcases hv with ⟨yκ,g⟩ | ⟨yκ,g⟩
    · exact h.trans g.symm
    · exact (yκ xκ).elim
    · exact (xκ yκ).elim
    · exact h.trans g.symm

/-- 常值图是同一个工作行里的有序积。外层只需 KP。 -/
theorem cl_constant_row_l (K₀ : M.Models KP) {D c S κ a : M.Domain}
    (src : Smem_d (kp_pair_l K₀) c D S) (tr : M.TransitiveSet D)
    (k : (smdl_structure_l (kp_pair_l K₀) (R := S) src.1.2.1).Models KP)
    (kD : M.mem κ D) (aD : M.mem a D) :
    ∃ f, M.mem f D ∧ Fn0_d κ D f ∧ ∀ i x, Rd_entry_d i x f ↔ M.mem i κ ∧ x = a := by
  have close := il_rudimentary_of_kp_l K₀ src tr k
  obtain_dep ⟨B,single⟩ := rd_fun_exists_l K₀ .pair a a a
  have bD := close .pair a a a aD aD aD B single
  obtain_dep ⟨f,prod⟩ := rd_fun_exists_l K₀ .prod κ B B
  have fD := close .prod κ B B kD bD bD f prod
  have read i x : Rd_entry_d i x f ↔ M.mem i κ ∧ x = a := by
    constructor
    · rintro ⟨q,tag,qf⟩
      obtain_dep ⟨j,y,jκ,yB,tag'⟩ := (prod q).mp qf
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag tag'
      exact ⟨jκ,((single x).mp yB).elim id id⟩
    · rintro ⟨iκ,eq⟩
      subst x
      obtain_dep ⟨q,tag⟩ := (kp_pair_l K₀).total i a
      exact ⟨q,tag,(prod q).mpr ⟨i,a,iκ,(single a).mpr (.inl rfl),tag⟩⟩
  refine ⟨f,fD,⟨?_,fun i ik => ⟨a,aD,(read i a).mpr ⟨ik,rfl⟩⟩,
    fun i _ x _ y _ ix iy => ((read i x).mp ix).2.trans ((read i y).mp iy).2.symm⟩,read⟩
  intro q qf
  obtain_dep ⟨i,x,ik,xB,tag⟩ := (prod q).mp qf
  exact ⟨i,ik,x,((single x).mp xB).elim id id ▸ aD,tag⟩

/-- 常值图属于包含定义域和常值的同一个实际工作行。 -/
theorem cl_constant_cover_l {X κ a : M.Domain} (cover : Cl_kp_cover_d Z X) (kX : M.mem κ X) (aX : M.mem a X) :
    ∃ f, M.mem f X ∧ Fn0_d κ X f ∧ ∀ i x, Rd_entry_d i x f ↔ M.mem i κ ∧ x = a := by
  obtain_dep ⟨D,_,_,sub,own,tr,src,k,_⟩ := cover [κ,a] (by simpa using ⟨kX,aX⟩)
  obtain_dep ⟨f,fD,fn,read⟩ := cl_constant_row_l K src tr k (own κ (by simp)) (own a (by simp))
  exact ⟨f,sub f fD,fn.mono_target_l sub,read⟩

/-- 属于常值类的每个商元素都有同类的目标值代表。 -/
theorem cl_member_representative_l {X κ U R G c P C T b g x a z : M.Domain}
    (cover : Cl_kp_cover_d Z X) (base : Base_d κ U) (Rmem : Rd_fun_d .mem X X X R)
    (pool : ∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d κ X f)
    (model : Rp_model_d I κ X U R c G P C T) (kX : M.mem κ X) (aX : M.mem a X) (za : M.mem z a)
    (constant : ∀ i y, Rd_entry_d i y g ↔ M.mem i κ ∧ y = a) (gb : Rd_entry_d g b P)
    (xC : M.mem x C) (xb : Rd_entry_d x b T) :
    ∃ h, M.mem h G ∧ Fn0_d κ a h ∧ Rd_entry_d h x P := by
  obtain_dep ⟨f,fx⟩ := (model.map.range x).mp xC
  obtain_dep ⟨fX,ff⟩ := (pool f).mp (model.map.projection.input_mem_of_pairMember fx)
  obtain_dep ⟨A,aU,small⟩ := (model.relation f g x b fx gb).mp xb
  obtain_dep ⟨h,hX,hf,read⟩ := cl_clip_cover_l Z cover kX aX fX za ff
  have sub : M.MemberSubset a X := by
    obtain_dep ⟨D,_,_,ss,own,tr,_,_,_⟩ := cover [a] (by simpa using aX)
    exact fun t ht => ss t (tr a (own a (by simp)) t ht)
  have hG := (pool h).mpr ⟨hX,hf.mono_target_l sub⟩
  obtain_dep ⟨y,_,hy⟩ := model.map.projection.2.2 h hG
  have eq : Rp_eq_d X U f h := by
    refine ⟨A,aU,fun i ia => ?_⟩
    obtain_dep ⟨v,vX,w,_,iv,iw,vw⟩ := small i ia
    have vκ := ((constant i w).mp iw).2 ▸ ((cl_mem_graph_l K Rmem).mp vw).2.2
    exact ⟨v,vX,iv,read i v iv vκ⟩
  have same := (rp_kernel_l I Z.1 base model.map fx hy).mpr eq
  exact ⟨h,hG,hf,same.symm ▸ hy⟩

/-- 若最后一项逐点为序数，前两次商比较在共同大集上由序数传递性合成。 -/
theorem cl_rp_ord_trans_l {X κ U R f g h : M.Domain}
    (base : Base_d κ U) (Rmem : Rd_fun_d .mem X X X R) (gf : Fn0_d κ X g)
    (ord : ∀ i t, Rd_entry_d i t h → M.IsOrdinal t)
    (fg : Rp_rel_d I X U R f g) (gh : Rp_rel_d I X U R g h) : Rp_rel_d I X U R f h := by
  obtain_dep ⟨A,aU,large⟩ := fg
  obtain_dep ⟨B,bU,larger⟩ := gh
  obtain_dep ⟨C,cU,ca,cb⟩ := base.meet A B aU bU
  refine ⟨C,cU,fun i ic => ?_⟩
  obtain_dep ⟨x,xX,y,_,ix,iy,xy⟩ := large i (ca i ic)
  obtain_dep ⟨v,_,w,wX,iv,iw,vw⟩ := larger i (cb i ic)
  have e := (fn0_function_l K gf).1.2 i v y iv iy
  have yw := e ▸ ((cl_mem_graph_l K Rmem).mp vw).2.2
  have xw := (ord i w iw).transitive y yw x ((cl_mem_graph_l K Rmem).mp xy).2.2
  exact_pack ⟨x,xX,w,wX,ix,iw,(cl_mem_graph_l K Rmem).mpr ⟨xX,wX,xw⟩⟩

private set_predicate Cl_less0_d / cl_less0_m (i κ f g) in M using (Extensional M) :=
  ⟪∃ x ∈ κ, ∃ y ∈ κ, rd_entry0_sat_l(i,x,f) ∧ rd_entry0_sat_l(i,y,g) ∧ x ∈ y⟫

private set_predicate Cl_equal0_d / cl_equal0_m (i κ f g) in M using (Extensional M) :=
  ⟪∃ x ∈ κ, rd_entry0_sat_l(i,x,f) ∧ rd_entry0_sat_l(i,x,g)⟫

/-- 相对超滤子只决定同一工作行内形成的两份真值集，足以比较两个 κ 值代表。 -/
theorem cl_bounded_compare_l {X κ U R f g : M.Domain}
    (cover : Cl_kp_cover_d Z X) (u : Sf_ultra_d X κ U) (Rmem : Rd_fun_d .mem X X X R)
    (o : M.IsOrdinal κ) (kX : M.mem κ X) (fX : M.mem f X) (gX : M.mem g X)
    (ff : Fn0_d κ κ f) (gf : Fn0_d κ κ g) :
    Rp_eq_d X U f g ∨ Rp_rel_d I X U R f g ∨ Rp_rel_d I X U R g f := by
  obtain_dep ⟨D,c,S,sub,own,tr,src,k,_⟩ := cover [κ,f,g] (by simpa using ⟨kX,fX,gX⟩)
  have kD := own κ (by simp)
  have fD := own f (by simp)
  have gD := own g (by simp)
  have toX x (hk : M.mem x κ) := sub x (tr κ kD x hk)
  have close := il_kp_rudimentary_l Z src tr k
  let ρ : Env M 3 := ⟨fun i => [κ,f,g].get i,fun _ => κ⟩
  have dec (φ : Delta0UnarySchema 3) : ∃ A B, M.mem A X ∧ M.mem B X ∧
      (∀ i, M.mem i A ↔ M.mem i κ ∧ φ.toUnarySchema.denote ρ i) ∧
      (∀ i, M.mem i B ↔ M.mem i κ ∧ ¬ M.mem i A) := by
    obtain_dep ⟨A,aD,read⟩ := il_delta_separate_l Z src tr k φ ρ
      (Fin.cases kD (Fin.cases fD (Fin.cases gD (fun i => Fin.elim0 i)))) kD
    obtain_dep ⟨B,cut⟩ := rd_fun_exists_l K .diff κ A A
    exact_pack ⟨A,B,sub A aD,sub B (close .diff κ A A kD aD aD B cut),read,cut⟩
  let lt : Delta0UnarySchema 3 := {
    code := closedₛ cl_less0_m .newest (.bound 1) (.bound 2) (.bound 3)
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (.mem ..)))) }
  let eq : Delta0UnarySchema 3 := {
    code := closedₛ cl_equal0_m .newest (.bound 1) (.bound 2) (.bound 3)
    delta0 := deltaₛ .existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)) }
  obtain_dep ⟨A,B,aX,bX,a,b⟩ := dec lt
  have readA i : M.mem i A ↔ M.mem i κ ∧ Cl_less0_d i κ f g :=
    (a i).trans (and_congr_right fun _ => readₛ cl_less0_sat_l Z.1 ..)
  rcases u.decides A B aX (fun i hi => ((a i).mp hi).1) bX b with aU | bU
  · exact .inr (.inl ⟨A,aU,fun i ia => by
      obtain_dep ⟨_,x,xκ,y,yκ,ix,iy,xy⟩ := (readA i).mp ia
      exact ⟨x,toX x xκ,y,toX y yκ,ix,iy,(cl_mem_graph_l K Rmem).mpr ⟨toX x xκ,toX y yκ,xy⟩⟩⟩)
  · obtain_dep ⟨E,F,eX,fX,e,d⟩ := dec eq
    have readE i : M.mem i E ↔ M.mem i κ ∧ Cl_equal0_d i κ f g :=
      (e i).trans (and_congr_right fun _ => readₛ cl_equal0_sat_l Z.1 ..)
    rcases u.decides E F eX (fun i hi => ((e i).mp hi).1) fX d with eU | fU
    · exact .inl ⟨E,eU,fun i ie => by
        obtain_dep ⟨_,x,xκ,ix,jx⟩ := (readE i).mp ie
        exact ⟨x,toX x xκ,ix,jx⟩⟩
    · obtain_dep ⟨W,wU,WB,WF⟩ := u.base.meet B F bU fU
      refine .inr (.inr ⟨W,wU,fun i iw => ?_⟩)
      obtain_dep ⟨ik,notA⟩ := (b i).mp (WB i iw)
      have notE := ((d i).mp (WF i iw)).2
      obtain_dep ⟨x,xκ,ix⟩ := ff.2.1 i ik
      obtain_dep ⟨y,yκ,iy⟩ := gf.2.1 i ik
      rcases o.wellOrder.linear.compare x xκ y yκ with h | xy | yx
      · exact (notE ((readE i).mpr ⟨ik,x,xκ,ix,(Z.1.eq_of_same_members x y h).symm ▸ iy⟩)).elim
      · exact (notA ((readA i).mpr ⟨ik,x,xκ,y,yκ,ix,iy,xy⟩)).elim
      · exact_pack ⟨y,toX y yκ,x,toX x xκ,iy,ix,(cl_mem_graph_l K Rmem).mpr ⟨toX y yκ,toX x xκ,yx⟩⟩

end YesMetaZFC.SetTheory.Pmax
