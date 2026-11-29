import YesMetaZFC.SetTheory.Pmax.Closure.NativeLimitCount

/-! # 条件内原极限腿的完整初等性 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {W : Structure.{v}}

/-- 传递坍塌的载体在准备行内时，同一实际成员关系和结构码也在行内。 -/
theorem cl_smem_code_pull_l (Z : M.Models ZF) (k : W.Models KP)
    (e : W.Domain → M.Domain) (ei : Function.Injective e)
    (full : ∀ a y, M.mem y (e a) ↔ ∃ x, W.mem x a ∧ e x = y)
    {X : W.Domain} {d R : M.Domain} (sm : Smem_d (kp_pair_l (ZF.modelsKP Z)) d (e X) R) :
    ∃ d₀ R₀, Smem_d (kp_pair_l k) d₀ X R₀ ∧ e d₀ = d ∧ e R₀ = R := by
  have ne : ∃ x, W.mem x X := by
    obtain ⟨x,hx⟩ := sm.1.2.1
    obtain ⟨x,hx₀,_⟩ := (full X x).mp hx
    exact ⟨x,hx₀⟩
  let φ : Delta0BinarySchema 0 := {body := .mem (.bound 1) .newest,delta0 := .mem ..}
  let ρ : Env W 0 := ⟨Fin.elim0,fun _ => X⟩
  obtain ⟨R₀,hR⟩ := rw_rel_exists_l k φ ρ X
  obtain ⟨d₀,tag⟩ := (kp_pair_l k).total X R₀
  have sm₀ : Smem_d (kp_pair_l k) d₀ X R₀ := by
    refine ⟨⟨tag,ne,?_,fun _ _ => hR.bounded_l.entry_l⟩,fun x y => ?_⟩
    · intro p hp
      obtain ⟨x,_,y,_,tag,_⟩ := (hR p).mp hp
      exact ⟨x,y,tag⟩
    · exact hR.entry_l k
  obtain ⟨ed,eR⟩ := smem_unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1
    (image_smem_l e ei full k (ZF.modelsKP Z) sm₀) sm
  exact ⟨d₀,R₀,sm₀,ed,eR⟩

/-- 用实际赋值空间逐公式反映原投影腿的背景真值，
    交换和满覆盖则逐边从同一张实际腿表读回。 -/
theorem cl_native_limit_cone_l (Z : M.Models ZF) (k : W.Models KP) (sep : Sep_schema_d W)
    (e : W.Domain → M.Domain) (ei : Function.Injective e)
    (full : ∀ a y, M.mem y (e a) ↔ ∃ x, W.mem x a ∧ e x = y)
    {ω κ C α Q G X P E : W.Domain} {d R : M.Domain}
    (wf : WellFounded M.mem) (hw : W.IsOmega ω) (nw : M.IsOmega (e ω))
    (lim : W.IsLimitOrdinal κ) (branch : Mb_branch_schema_d W κ) (sub : W.MemberSubset ω κ)
    (codes : Scode_d (kp_pair_l k) ω C)
    (space : ∀ i b Y S, Rd_entry_d i b Q → Smdl_d (kp_pair_l k) b Y S →
      ∃ D, W.IsFunctionSpace (kp_pair_l k) D ω Y)
    (spaceX : W.IsFunctionSpace (kp_pair_l k) E ω X)
    (sm : Smem_d (kp_pair_l (ZF.modelsKP Z)) d (e X) R)
    (cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) (e ω) (e α) (e Q) (e G) d (e X) R (e P))
    (pf : W.IsSetFunction (kp_pair_l k) P) (pd : W.IsDomainOf (kp_pair_l k) α P) :
    ∃ d₀ R₀, Smem_d (kp_pair_l k) d₀ X R₀ ∧ e d₀ = d ∧ e R₀ = R ∧
      It_cone_d (kp_pair_l k) ω α Q G d₀ X R₀ P := by
  let K := ZF.modelsKP Z
  have rd a b F := image_entry_iff_l e ei full (KP.exists_pair k) K.1 a b F
  obtain ⟨d₀,R₀,sm₀,ed,eR⟩ := cl_smem_code_pull_l Z k e ei full sm
  refine ⟨d₀,R₀,sm₀,ed,eR,⟨⟨sm₀.1,pf,pd,?_,?_⟩,?_⟩⟩
  · intro i f c Y S ig ic ms
    obtain ⟨D,Dspace⟩ := space i c Y S ic ms
    have map := cone.elementary (e i) (e f) (e c) (e Y) (e S) ((rd i f P).mp ig)
      ((rd i c Q).mp ic) (image_smdl_l e ei full k K ms)
    exact cl_smap_pull_l k Z e ei full wf sep lim branch sub hw nw codes ms sm₀.1 Dspace spaceX (ed.symm ▸ map)
  · intro i t f g h it ig th x y z xy yz
    exact (rd x z g).mpr (cone.commute (e i) (e t) (e f) (e g) (e h)
      ((cl_image_it_map_iff_l K k e ei full).mp it) ((rd i g P).mp ig) ((rd t h P).mp th) (e x) (e y) (e z)
      ((rd x y f).mp xy) ((rd y z h).mp yz))
  · intro y hy
    obtain ⟨i,f,x,if',xy⟩ := cone.cover (e y) ((image_member_l e ei full).mpr hy)
    obtain ⟨i,f,if₀,rfl,rfl⟩ := cl_image_entry_pull_l K k e ei full if'
    obtain ⟨x,y',xy₀,_,eq⟩ := cl_image_entry_pull_l K k e ei full xy
    exact ⟨i,f,x,if₀,ei eq ▸ xy₀⟩

end YesMetaZFC.SetTheory.Pmax

namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Model.Forcing.Internal

/-- 整张原极限腿表保持到成员满背景，赋值空间只在源模型重建。 -/
theorem cl_limit_cone_image_l {M : Structure.{u}} {W : Structure.{v}}
    (Z : M.Models ZF) (k : W.Models KP) (sep : Sep_schema_d W)
    (e : W.Domain → M.Domain) (ei : Function.Injective e)
    (full : ∀ a y, M.mem y (e a) ↔ ∃ x, W.mem x a ∧ e x = y)
    {ω κ α T Q G c X R P : W.Domain} (wf : WellFounded M.mem)
    (hw : W.IsOmega ω) (nw : M.IsOmega (e ω)) (lim : W.IsLimitOrdinal κ)
    (branch : Mb_branch_schema_d W κ) (sub : W.MemberSubset ω κ)
    (d : It_diagram_d (kp_pair_l k) ω α T Q G)
    (space : ∀ i b Y S, Rd_entry_d i b Q → Smdl_d (kp_pair_l k) b Y S →
      ∃ E, W.IsFunctionSpace (kp_pair_l k) E ω Y)
    {D : W.Domain} (spaceX : W.IsFunctionSpace (kp_pair_l k) D ω X)
    (cone : It_cone_d (kp_pair_l k) ω α Q G c X R P) :
    It_cone_d (kp_pair_l (ZF.modelsKP Z)) (e ω) (e α) (e Q) (e G) (e c) (e X) (e R) (e P) := by
  let K := ZF.modelsKP Z
  have rd a b F := image_entry_iff_l e ei full (KP.exists_pair k) K.1 a b F
  have pull {F : W.Domain} {a b : M.Domain} (ab : Rd_entry_d a b (e F)) :=
    cl_image_entry_pull_l K k e ei full ab
  have f := cl_fn_domain_image_l K k e ei full cone.function cone.domain
  refine ⟨⟨image_smdl_l e ei full k K cone.model,f.1,f.2,?_,?_⟩,?_⟩
  · intro i f b Y S if' ib sm
    obtain ⟨i,f,if₀,rfl,rfl⟩ := pull if'
    obtain ⟨i',b,ib₀,eq,rfl⟩ := pull ib
    have ib₀ : Rd_entry_d i b Q := ei eq ▸ ib₀
    obtain ⟨A,V,src⟩ := d.models i b ib₀
    obtain ⟨eA,_⟩ := smdl_unique_l (kp_pair_l K) (image_smdl_l e ei full k K src) sm
    obtain ⟨E,spaceY⟩ := space i b A V ib₀ src
    exact eA ▸ cl_smap_image_l k Z e ei full wf sep lim branch sub hw nw src cone.model spaceY spaceX
      (cone.elementary i f b A V if₀ ib₀ src)
  · intro i t f g h it ig th x y z xy yz
    obtain ⟨i,t,f,it₀,rfl,rfl,rfl⟩ := cl_image_it_map_pull_l K k e ei full it
    obtain ⟨i',g,ig₀,ei',rfl⟩ := pull ig
    obtain ⟨t',h,th₀,et,rfl⟩ := pull th
    obtain ⟨x,y,xy₀,rfl,rfl⟩ := pull xy
    obtain ⟨y',z,yz₀,ey,rfl⟩ := pull yz
    exact (rd x z g).mp (cone.commute i t f g h it₀ (ei ei' ▸ ig₀) (ei et ▸ th₀)
      x y z xy₀ (ei ey ▸ yz₀))
  · intro y hy
    obtain ⟨b,hb,rfl⟩ := (full X y).mp hy
    obtain ⟨i,f,x,if',xb⟩ := cone.cover b hb
    exact ⟨e i,e f,e x,(rd i f P).mp if',(rd x b f).mp xb⟩

end YesMetaZFC.SetTheory.Pmax
