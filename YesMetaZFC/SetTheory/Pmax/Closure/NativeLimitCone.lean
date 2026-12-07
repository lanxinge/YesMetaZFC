import YesMetaZFC.SetTheory.Pmax.Closure.NativeLimitProjects

section _merged_0_NativeLimitCount
/-! # 极限带标号载体的内部计数 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}}

variable (K : M.Models KP) in
private set_predicate Cl_limit_count_pick_d / cl_limit_count_pick_m (ω Q i f) in M using K.1 :=
  ⟪∃ c X R, rd_entry0_sat_l(i,c,Q) ∧ kpair0_sat_l(c,X,R) ∧ co_inj0_sat_l(X,ω,f)⟫

private set_predicate Cl_limit_index_d / cl_limit_index_m (α V ω E P a F J ν t y) in M using (Extensional M) :=
  ⟪∃ i ∈ α, ∃ x ∈ V, ∃ n ∈ ν, ∃ m ∈ ω, ∃ f ∈ E, ∃ p ∈ P,
    kpair0_sat_l(t,i,x) ∧ rd_entry0_sat_l(i,n,a) ∧ rd_entry0_sat_l(i,f,F) ∧
    rd_entry0_sat_l(x,m,f) ∧ kpair0_sat_l(p,n,m) ∧ rd_entry0_sat_l(p,y,J)⟫

/-- 阶段的编号可以达到整个 κ。每个阶段的值仍用原计数图编号。 -/
theorem cl_native_limit_count_l (K : M.Models KP) {ω κ ν α Q A p R P J V : M.Domain}
    (sub : M.MemberSubset α κ) (uniform : Sc_uniform_schema_d M κ)
    (choice : M.CardinalLessOrEqual (kp_pair_l K) α ν) (wν : M.MemberSubset ω ν)
    (square : M.IsCartesianProduct (kp_pair_l K) P ν ν)
    (pack : M.IsSetInjectionFromTo (kp_pair_l K) J P ν)
    (tr : M.TransitiveSet V) (aV : M.mem A V) (tags : It_tag_d α Q A p R)
    {D : M.Domain} (qfn : Fn0_d α D Q)
    (count : ∀ i c, Rd_entry_d i c Q → ∃ X S, KPair_d M c X S ∧ M.CardinalLessOrEqual (kp_pair_l K) X ω) :
    M.CardinalLessOrEqual (kp_pair_l K) A ν := by
  obtain_dep ⟨a,afn⟩ := choice
  let φ : BinarySchema 2 := {code := closedₛ cl_limit_count_pick_m (.bound 2) (.bound 3) (.bound 1) .newest}
  let ρ : Env M 2 := ⟨Fin.cases ω (fun _ => Q),fun _ => ω⟩
  have sat i f : φ.denote ρ i f ↔ Cl_limit_count_pick_d ω Q i f := readₛ cl_limit_count_pick_sat_l K ..
  obtain_dep ⟨F,E,ff,read⟩ := uniform φ ρ α sub (fun i hi => by
    obtain_dep ⟨c,_,ic⟩ := qfn.2.1 i hi
    obtain_dep ⟨X,S,tag,f,hf⟩ := count i c ic
    exact ⟨f,(sat i f).mpr ⟨c,X,S,ic,tag,(co_inj0_iff_l K).mpr hf⟩⟩)
  have row {i f : M.Domain} (edge : Rd_entry_d i f F) :
      ∃ c X S, Rd_entry_d i c Q ∧ KPair_d M c X S ∧ M.IsSetInjectionFromTo (kp_pair_l K) f X ω := by
    obtain_dep ⟨c,X,S,ic,tag,hf⟩ := (sat i f).mp (read i f edge)
    exact_pack ⟨c,X,S,ic,tag,(co_inj0_iff_l K).mp hf⟩
  let ψ : Delta0BinarySchema 9 := {
    code := closedₛ cl_limit_index_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7)
      (.bound 8) (.bound 9) (.bound 10) (.bound 1) .newest
    delta0 := deltaₛ by
      unfold cl_limit_index_m
      iterate 6 apply Formula.IsDelta0.existsMem
      exact .conj (kpair0_delta_l ..) <| .conj (rd_entry0_delta_l ..) <| .conj (rd_entry0_delta_l ..) <|
        .conj (rd_entry0_delta_l ..) <| .conj (kpair0_delta_l ..) (rd_entry0_delta_l ..) }
  let η : Env M 9 := ⟨fun i => [α,V,ω,E,P,a,F,J,ν].get i,fun _ => α⟩
  have spec t y : ψ.toBinarySchema.denote η t y ↔ Cl_limit_index_d α V ω E P a F J ν t y :=
    readₛ cl_limit_index_sat_l K.1 ..
  have single {t u y z} (h : Cl_limit_index_d α V ω E P a F J ν t y)
      (g : Cl_limit_index_d α V ω E P a F J ν u z)
      (eq : t = u ∨ y = z) : t = u ∧ y = z := by
    obtain_dep ⟨i,_,x,_,n,_,m,_,f,_,s,_,tag,in',if',xm,pair,sy⟩ := h
    obtain_dep ⟨j,_,w,_,n',_,m',_,g,_,s',_,tag',jn,jg,wm,pair',sz⟩ := g
    rcases eq with rfl | rfl
    · obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag tag'
      obtain rfl := afn.1.1.2 i n n' in' jn
      obtain rfl := (fn0_function_l K ff).1.2 i f g if' jg
      obtain_dep ⟨_,_,_,_,_,inj⟩ := row if'
      obtain rfl := inj.1.1.2 x m m' xm wm
      exact ⟨rfl,pack.1.1.2 s y z sy (kpair_unique_l M K.1 pair' pair ▸ sz)⟩
    · obtain rfl := pack.2 s s' y sy sz
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair pair'
      obtain rfl := afn.2 i j n in' jn
      obtain rfl := (fn0_function_l K ff).1.2 i f g if' jg
      obtain_dep ⟨_,_,_,_,_,inj⟩ := row if'
      obtain rfl := inj.2 x w m xm wm
      exact ⟨kpair_unique_l M K.1 tag tag',rfl⟩
  obtain_dep ⟨g,fn,edge⟩ := co_bounded_graph_l K ψ η (A := A) (B := ν) (by
    intro t ht
    obtain_dep ⟨i,x,hi,tag,hx⟩ := (tags.nodes t).mp ht
    have xV : M.mem x V := by
      obtain_dep ⟨v,vt,xv⟩ := (kpair_union_l M tag x).mpr (.inr rfl)
      exact tr v (tr t (tr A aV t ht) v vt) x xv
    obtain_dep ⟨f,hf,if'⟩ := ff.2.1 i hi
    obtain_dep ⟨c,X,S,ic,code,inj⟩ := row if'
    obtain_dep ⟨n,hn,in'⟩ := afn.1.2.2 i hi
    obtain_dep ⟨m,hm,xm⟩ := inj.1.2.2 x ((ep_at_read_l qfn ic code).mp hx)
    obtain_dep ⟨s,pair⟩ := (kp_pair_l K).total n m
    have hs := (square s).mpr ⟨n,hn,m,wν m hm,pair⟩
    obtain_dep ⟨y,hy,sy⟩ := pack.1.2.2 s hs
    exact ⟨y,hy,(spec t y).mpr ⟨i,hi,x,xV,n,hn,m,hm,f,hf,s,hs,tag,in',if',xm,pair,sy⟩⟩)
    (fun t _ y z hy hz => (single ((spec t y).mp hy) ((spec t z).mp hz) (.inl rfl)).2)
  exact ⟨g,fn0_function_l K fn,fun t u y ty uy =>
    (single ((spec t y).mp ((edge t y).mp ty).2) ((spec u y).mp ((edge u y).mp uy).2) (.inr rfl)).1⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_0_NativeLimitCount

section _merged_1_NativeLimitCone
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
    obtain_dep ⟨x,hx⟩ := sm.1.2.1
    obtain_dep ⟨x,hx₀,_⟩ := (full X x).mp hx
    exact ⟨x,hx₀⟩
  let φ : Delta0BinarySchema 0 := {code := .mem 1 0,delta0 := .mem ..}
  let ρ : Env W 0 := ⟨Fin.elim0,fun _ => X⟩
  obtain ⟨R₀,hR⟩ := rw_rel_exists_l k φ ρ X
  obtain ⟨d₀,tag⟩ := (kp_pair_l k).total X R₀
  have sm₀ : Smem_d (kp_pair_l k) d₀ X R₀ := by
    refine ⟨⟨tag,ne,?_,fun _ _ => hR.bounded_l.entry_l⟩,fun x y => ?_⟩
    · intro p hp
      obtain_dep ⟨x,_,y,_,tag,_⟩ := (hR p).mp hp
      exact ⟨x,y,tag⟩
    · exact hR.entry_l k
  obtain_dep ⟨ed,eR⟩ := smem_unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1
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
  obtain_dep ⟨d₀,R₀,sm₀,ed,eR⟩ := cl_smem_code_pull_l Z k e ei full sm
  refine_pack ⟨d₀,R₀,sm₀,ed,eR,⟨⟨sm₀.1,pf,pd,?_,?_⟩,?_⟩⟩
  · intro i f c Y S ig ic ms
    obtain_dep ⟨D,Dspace⟩ := space i c Y S ic ms
    have map := cone.elementary (e i) (e f) (e c) (e Y) (e S) ((rd i f P).mp ig)
      ((rd i c Q).mp ic) (image_smdl_l e ei full k K ms)
    exact cl_smap_pull_l k Z e ei full wf sep lim branch sub hw nw codes ms sm₀.1 Dspace spaceX (ed.symm ▸ map)
  · intro i t f g h it ig th x y z xy yz
    exact (rd x z g).mpr (cone.commute (e i) (e t) (e f) (e g) (e h)
      ((cl_image_it_map_iff_l K k e ei full).mp it) ((rd i g P).mp ig) ((rd t h P).mp th) (e x) (e y) (e z)
      ((rd x y f).mp xy) ((rd y z h).mp yz))
  · intro y hy
    obtain_dep ⟨i,f,x,if',xy⟩ := cone.cover (e y) ((image_member_l e ei full).mpr hy)
    obtain_dep ⟨i,f,if₀,rfl,rfl⟩ := cl_image_entry_pull_l K k e ei full if'
    obtain_dep ⟨x,y',xy₀,_,eq⟩ := cl_image_entry_pull_l K k e ei full xy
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
    obtain_dep ⟨i,f,if₀,rfl,rfl⟩ := pull if'
    obtain_dep ⟨i',b,ib₀,eq,rfl⟩ := pull ib
    have ib₀ : Rd_entry_d i b Q := ei eq ▸ ib₀
    obtain_dep ⟨A,V,src⟩ := d.models i b ib₀
    obtain_dep ⟨eA,_⟩ := smdl_unique_l (kp_pair_l K) (image_smdl_l e ei full k K src) sm
    obtain_dep ⟨E,spaceY⟩ := space i b A V ib₀ src
    exact eA ▸ cl_smap_image_l k Z e ei full wf sep lim branch sub hw nw src cone.model spaceY spaceX
      (cone.elementary i f b A V if₀ ib₀ src)
  · intro i t f g h it ig th x y z xy yz
    obtain_dep ⟨i,t,f,it₀,rfl,rfl,rfl⟩ := cl_image_it_map_pull_l K k e ei full it
    obtain_dep ⟨i',g,ig₀,ei',rfl⟩ := pull ig
    obtain_dep ⟨t',h,th₀,et,rfl⟩ := pull th
    obtain_dep ⟨x,y,xy₀,rfl,rfl⟩ := pull xy
    obtain_dep ⟨y',z,yz₀,ey,rfl⟩ := pull yz
    exact (rd x z g).mp (cone.commute i t f g h it₀ (ei ei' ▸ ig₀) (ei et ▸ th₀)
      x y z xy₀ (ei ey ▸ yz₀))
  · intro y hy
    obtain ⟨b,hb,rfl⟩ := (full X y).mp hy
    obtain_dep ⟨i,f,x,if',xb⟩ := cone.cover b hb
    exact ⟨e i,e f,e x,(rd i f P).mp if',(rd x b f).mp xb⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_1_NativeLimitCone
