import YesMetaZFC.SetTheory.LargeCardinal.Extender.DerivedSingleton

/-! # 共同测度测试决定两个图在低层的值

在两边以相同的有限支撑和函数求值。两个名字的隶属关系化为同一份
低真值表上的询问，因而同时成立。两边都覆盖对应传递集合时，
对有分歧的名字值取隶属极小元即可认回每个值。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω X Y c e R S j d d' γ γ' f f' g g' P P' i x y a b r δ : M.Domain}
variable {A V n z t h H D D' F F' q p u v w : M.Domain}
variable {α β η χ μ m u' v' w' E E' B B' C J L Q s T c' r : M.Domain}
variable {U W G N ξ ζ Q' Y' T' X' V' W' H' U' A' a' b' x' y' i' m' n' k' : M.Domain}
variable {ρ σ τ γ₀ Y₀ S₀ W₀ D₀ U₀ A₀ X₀ V₀ H₀ d₀ b₀ j₀ : M.Domain}
variable {π κ ν θ τ' h' L' N' ι G' T₀ α' δ' C' R' p' q' : M.Domain}

set_predicate Eg_parallel_d / eg_parallel_m (ω V d ζ C j π x y) in M using (Extensional M) :=
  ⟪∃ n a f, Eg_name_d(ω,V,d,ζ,C,n,a,f) ∧ Ee_value_d(j,a,f,x) ∧ Ee_value_d(π,a,f,y)⟫

variable (hw : M.IsOmega ω) (ob : M.IsOrdinal b) (lv : InnerModel.Ja_value_d A b V)
    (agree : Ra_agree_d d V X) (src : Eg_source_d ω d X)
    (emb : Ra_delta_map_d k X Y j) (dd : Rd_entry_d d d' j)
    (map : Ra_delta_map_d k V W π) (dz : Rd_entry_d d ζ π)
    (first : Eg_trace_d ω d ζ X j F) (second : Eg_trace_d ω d ζ V π F)
include hw ob lv agree src emb dd map dz first second

theoremₛ Eg_trace_d.support_l : M.MemberSubset ζ d' := by
  have low := ja_generated_source_l Z hw ob lv agree.index
  obtain_dep ⟨z,zero,zw⟩ := hw.1.1
  obtain_dep ⟨n,succ,nw⟩ := hw.1.2 z zw
  obtain_dep ⟨D,E,dv,pow,de,img⟩ := low.spaces_l Z hw map dz nw
  obtain_dep ⟨G,_,dg⟩ := emb.inject.1.2.2 D (agree.sub _ dv)
  have high := src.space_l Z hw emb dd nw pow dg
  intro i iz
  obtain_dep ⟨a,inj,zi⟩ := eg_single_support_l Z (show Num_d 0 z from zero) succ iz
  have hit := (second n nw a inj D dv).mpr
    ⟨fun t h => (pow t).mp h,E,de,(img a).mpr inj.1⟩
  obtain_dep ⟨_,T,dt,at'⟩ := (first n nw a inj D (agree.sub _ dv)).mp hit
  have ag : M.mem a G := emb.inject.1.1.2 D T G dt dg ▸ at'
  exact (((high a).mp ag).bound_l zi).2

theoremₛ Eg_parallel_d.member_l (cv : M.mem C V)
    (p : Eg_parallel_d ω V d ζ C j π x y) (q : Eg_parallel_d ω V d ζ C j π x' y') :
    M.mem x x' ↔ M.mem y y' := by
  obtain_dep ⟨m,a,f,left,ax,ay⟩ := p
  obtain_dep ⟨n,r,g,right,bx,by'⟩ := q
  have bound := first.support_l Z hw ob lv agree src emb dd map dz second
  have low := ja_generated_source_l Z hw ob lv agree.index
  obtain_dep ⟨u,T,tv,test⟩ := eg_check_exists_l Z hw ob lv agree.index cv left right false
  have left' : Eg_hit_d F u T ↔ M.mem x x' :=
    test.read_l Z hw ob lv agree.index cv left right src emb dd agree.sub bound first (fun _ h => h) ax bx tv
  have right' : Eg_hit_d F u T ↔ M.mem y y' :=
    test.read_l Z hw ob lv agree.index cv left right low map dz (fun _ h => h) (fun _ h => h)
      second (fun _ h => h) ay by' tv
  exact left'.symm.trans right'

omit map dz first second in
theoremₛ Eg_hull_d.named_l (ty : M.TransitiveSet Y) (sub : M.MemberSubset ζ d')
    (hull : Eg_hull_d ω X j d ζ Y) (cv : M.mem C V) (cc : Rd_entry_d C C' j)
    (yc : M.mem y C') : Eg_named_d ω V j d ζ C y := by
  obtain_dep ⟨n,nw,q,inj,rep⟩ := (hull.read y).mp (ty _ (emb.inject.1.output_mem_of_pairMember cc) _ yc)
  obtain_dep ⟨f,fx,fun',val⟩ := rep.restrict_l Z hw src emb dd nw (inj.1.mono_target_l sub) cc yc
  obtain_dep ⟨D,dv,pow⟩ := (ja_generated_source_l Z hw ob lv agree.index).space n nw
  have cl := (ja_value_closed_l K ob lv).1
  obtain_dep ⟨B,bv,prod⟩ := ja_prod_l k cl dv cv
  have fb : M.MemberSubset f B := by
    intro p pf
    obtain_dep ⟨u,ud,z,zc,tag⟩ := (fun'.at_l Z.1 pow).1 p pf
    exact (prod p).mpr ⟨u,ud,z,zc,tag⟩
  exact ⟨n,q,f,⟨nw,inj,agree.subset_l k cl src.closed bv fx fb,fun'⟩,val⟩

omit first second dd dz in
/-- 常值名字只用空支撑，所以给出两个像中的同一组坐标。 -/
theoremₛ eg_parallel_constant_l (cv : M.mem C V) (xc : M.mem x C)
    (xy : Rd_entry_d x y j) (xt : Rd_entry_d x t π) (ζ : M.Domain) :
    Eg_parallel_d ω V d ζ C j π y t := by
  have cl := (ja_value_closed_l K ob lv).1
  obtain_dep ⟨z,zero,zw⟩ := hw.1.1
  have zv := ja_nat_subset_l Z hw lv cv z zw
  obtain_dep ⟨p,pv,tag⟩ := cl.pair_l k zv (ja_value_trans_l K lv _ cv _ xc)
  obtain_dep ⟨f,fv,pair⟩ := cl.exists_l k .pair pv pv pv
  have zx : Rd_entry_d z x f := ⟨p,tag,(pair p).mpr (.inl rfl)⟩
  have zj := emb.natural_l Z hw src.transitive zw (agree.sub _ zv)
  have zp := map.natural_l Z hw (ja_value_trans_l K lv) zw zv
  obtain_dep ⟨g,_,fg⟩ := emb.inject.1.2.2 f (agree.sub _ fv)
  obtain_dep ⟨u,_,fu⟩ := map.inject.1.2.2 f fv
  have gy : Rd_entry_d z y g := by
    transferₛ from zx via emb.delta using [zj,xy,fg,rd_entry0_delta_l] reading rd_entry0_sat_l
  have ut : Rd_entry_d z t u := by
    transferₛ from zx via map.delta using [zp,xt,fu,rd_entry0_delta_l] reading rd_entry0_sat_l
  have empty a : Fn0_d z a z :=
    ⟨fun _ h => (zero _ h).elim,fun _ h => (zero _ h).elim,fun _ h => (zero _ h).elim⟩
  obtainₛ D,one := ⟪{z}⟫
  have sp : Ep_space_d d z D := fun s => (one s).trans
    ⟨fun h => h.symm ▸ empty d,fun h => h.ext_l Z.1 (empty d) fun i iz => (zero i iz).elim⟩
  refine ⟨z,z,f,⟨zw,⟨empty ζ,fun i h => (zero i h).elim⟩,fv,D,sp,?_,?_,?_⟩,⟨g,fg,gy⟩,u,fu,ut⟩
  · intro w wf
    have eq : w = p := ((pair w).mp wf).elim id id
    exact ⟨z,(one z).mpr rfl,x,xc,eq.symm ▸ tag⟩
  · intro s sd
    exact ⟨x,xc,((one s).mp sd).symm ▸ zx⟩
  · rintro i _ u _ v _ ⟨r,ir,rf⟩ ⟨s,is',sf⟩
    have rp : r = p := ((pair r).mp rf).elim id id
    have sp : s = p := ((pair s).mp sf).elim id id
    exact (kpair_injective_l M (rp ▸ ir) (sp ▸ is')).2

variable (ty : M.TransitiveSet Y) (hull : Eg_hull_d ω X j d ζ Y)
include ty hull

theoremₛ Eg_parallel_d.equal_l (cv : M.mem C V) (tc : M.TransitiveSet C)
    (hv : M.mem h V) (fn : Fn0_d d C h) (onto : ∀ y, M.mem y C → ∃ i, Rd_entry_d i y h)
    (p : Eg_parallel_d ω V d ζ C j π x y) : x = y := by
  have low := ja_generated_source_l Z hw ob lv agree.index
  have sub := first.support_l Z hw ob lv agree src emb dd map dz second
  obtain_dep ⟨U,_,cu⟩ := emb.inject.1.2.2 C (agree.sub _ cv)
  obtain_dep ⟨T,_,ct⟩ := map.inject.1.2.2 C cv
  have tu : M.TransitiveSet U := by
    transferₛ from tc via emb.delta using [cu] reading Formula.satisfies_isTransitive_iff
  have tt : M.TransitiveSet T := by
    transferₛ from tc via map.delta using [ct] reading Formula.satisfies_isTransitive_iff
  have cover u (uu : M.mem u U) : ∃ v, M.mem v T ∧ Eg_parallel_d ω V d ζ C j π u v := by
    obtain_dep ⟨n,a,f,name,au⟩ := hull.named_l Z hw ob lv agree src emb dd ty sub cv cu uu
    obtain_dep ⟨v,vt,av,_⟩ := name.value_l Z hw low map dz (fun _ h => h) (fun _ h => h) ct
    exact ⟨v,vt,n,a,f,name,au,av⟩
  have back v (vt : M.mem v T) : ∃ u, M.mem u U ∧ Eg_parallel_d ω V d ζ C j π u v := by
    obtain_dep ⟨n,a,f,name,av⟩ := eg_single_names_l Z hw low map dz ct hv fn onto vt
    obtain_dep ⟨u,uu,au,_⟩ := name.value_l Z hw src emb dd agree.sub sub cu
    exact ⟨u,uu,n,a,f,name,au,av⟩
  obtainₛ B,read := ⟪u ∈ U | ∃ v ∈ T, Eg_parallel_d(ω,V,d,ζ,C,j,π,u,v) ∧ u ≠ v⟫
  apply Classical.byContradiction
  intro bad
  have ex : ∃ u, M.mem u B := by
    obtain_dep ⟨n,a,f,name,ax,ay⟩ := p
    obtain_dep ⟨s,su,_,same⟩ := name.value_l Z hw src emb dd agree.sub sub cu
    obtain_dep ⟨t,tT,_,eq⟩ := name.value_l Z hw low map dz (fun _ h => h) (fun _ h => h) ct
    exact ⟨x,(read x).mpr ⟨same x ax ▸ su,y,eq y ay ▸ tT,⟨n,a,f,name,ax,ay⟩,bad⟩⟩
  obtain_dep ⟨u,ub,min⟩ := KP.mem_minimal_exists_d k ex
  obtain_dep ⟨uu,v,vt,hit,ne⟩ := (read _).mp ub
  have match' {r s} (rs : Eg_parallel_d ω V d ζ C j π r s) :=
    rs.member_l Z hw ob lv agree src emb dd map dz first second cv hit
  have same {r s} (ru : M.mem r u) (st : M.mem s T) (rs : Eg_parallel_d ω V d ζ C j π r s) : r = s :=
    Classical.byContradiction fun neq => min r ((read r).mpr ⟨tu _ uu _ ru,s,st,rs,neq⟩) ru
  apply ne
  refine Z.1.eq_of_same_members u v fun r => ⟨?_,?_⟩
  · intro ru
    obtain_dep ⟨s,st,rs⟩ := cover r (tu _ uu r ru)
    exact (same ru st rs).symm ▸ (match' rs).mp ru
  · intro rv
    have rt := tt _ vt _ rv
    obtain_dep ⟨s,_,sr⟩ := back r rt
    have su := (match' sr).mpr rv
    exact same su rt sr ▸ su

theoremₛ Eg_hull_d.agreement_l (x : M.Domain) (xv : M.mem x V) (y : M.Domain) :
    Rd_entry_d x y j ↔ Rd_entry_d x y π := by
  obtain_dep ⟨C,h,cv,tc,xc,hv,fn,onto⟩ := agree.small x xv
  obtain_dep ⟨u,_,xu⟩ := emb.inject.1.2.2 x (agree.sub _ xv)
  obtain_dep ⟨v,_,xv'⟩ := map.inject.1.2.2 x xv
  have p := eg_parallel_constant_l Z hw ob lv agree src emb map cv xc xu xv' ζ
  have eq := p.equal_l Z hw ob lv agree src emb dd map dz first second ty hull cv tc hv fn onto
  chaseₛ [emb.inject.1.1, map.inject.1.1]

end YesMetaZFC.SetTheory.LargeCardinal
