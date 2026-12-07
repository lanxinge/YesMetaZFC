import YesMetaZFC.SetTheory.LargeCardinal.Iteration.BranchOrdinalWitness
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.NiceReturn

/-! # 用可数反射与现有返回定理排除整棵 nice 树的序数下降图 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

private set_predicate It_cone_desc_value_d / it_cone_desc_value_m (B D P x) in M using Z.1 :=
  ⟪∃ i ∈ B, ∃ a f, rd_entry0_sat_l(i,a,D) ∧ rd_entry0_sat_l(i,f,P) ∧ rd_entry0_sat_l(a,x,f)⟫

/-- 下降图的各值沿返回锥进入实际良基极限。其像集的极小值会被同枝的后续值反驳。 -/
theorem It_return_at_d.no_desc_l {ω o T Q G d Y π B D : M.Domain}
    (hw : M.IsOmega ω) (diagram : It_diagram_d I ω ω T Q G)
    (models : ∀ i c, Rd_entry_d i c Q → ∃ X R, Smem_d I c X R)
    (returned : It_return_at_d Z ω o T Q G d Y π B) (desc : It_ordinal_desc_d ω Q G D) : False := by
  obtain_dep ⟨L,A,p,H,R,r,c,N,V,P,σ,branch,_,_,mN,cone,_,_,_,_,_,_,wf⟩ := returned
  obtain ⟨Θ,fn⟩ := desc.1
  let ρ : Env M 3 := ⟨fun i => [P,D,B].get i,fun _ => B⟩
  let φ : UnarySchema 3 := { code := closedₛ it_cone_desc_value_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have sat x : φ.denote ρ x ↔ It_cone_desc_value_d B D P x := readₛ it_cone_desc_value_sat_l Z (ρ.push x) ..
  obtain_dep ⟨U,uu⟩ := ZF.separation_exists_d Z φ ρ N
  have src {i a} (ia : Rd_entry_d i a D) : ∃ ci X S, Rd_entry_d i ci Q ∧ Smem_d I ci X S ∧ M.mem a X := by
    obtain_dep ⟨_,ci,X,S,ic,p,ax⟩ := desc.2.1 i a ia
    obtain_dep ⟨X',S',m⟩ := models i ci ic
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M p m.1.1
    exact_pack ⟨ci,X,S,ic,m,ax⟩
  have value i (hi : M.mem i B) : ∃ a f x, Rd_entry_d i a D ∧ Rd_entry_d i f P ∧ Rd_entry_d a x f ∧ M.mem x N := by
    obtain_dep ⟨a,_,ia⟩ := fn.2.1 i (branch.subset i hi)
    obtain_dep ⟨f,fi⟩ := (cone.domain i).mp hi
    obtain_dep ⟨ci,X,S,ic,m,ax⟩ := src ia
    obtain_dep ⟨x,xN,ax⟩ := (cone.elementary i f ci X S fi ic m.1).1.1.2.2 a ax
    exact_pack ⟨a,f,x,ia,fi,ax,xN⟩
  have nonempty : ∃ x, M.mem x U := by
    obtain_dep ⟨o,_,ow⟩ := hw.1.1
    obtain_dep ⟨i,ib,_⟩ := branch.cofinal o ow
    obtain_dep ⟨a,f,x,ia,fi,ax,xN⟩ := value i ib
    exact ⟨x,(uu x).mpr ⟨xN,(sat x).mpr ⟨i,ib,a,f,ia,fi,ax⟩⟩⟩
  obtain_dep ⟨x,xU,min⟩ := wf.2 U (fun y h => ((uu y).mp h).1) nonempty
  obtain_dep ⟨i,ib,a,f,ia,fi,ax⟩ := (sat x).mp ((uu x).mp xU).2
  obtain_dep ⟨l,succ,lw⟩ := hw.1.2 i (branch.subset i ib)
  obtain_dep ⟨j,jb,h⟩ := branch.cofinal l lw
  have ij : M.mem i j := h.elim (fun eq => eq ▸ succ.predecessor_mem)
    (fun h => (hw.isOrdinal (ZF.modelsKP Z)).mem (branch.subset j jb) |>.transitive l h i succ.predecessor_mem)
  obtain_dep ⟨g,ig⟩ := diagram.map_l Z (branch.forward_l diagram.order ib jb (.inr ij))
  obtain_dep ⟨b,h,y,jd,jh,by₀,yN⟩ := value j jb
  obtain_dep ⟨t,at₀,bt⟩ := desc.2.2 i j g a b ij ig ia jd
  obtain_dep ⟨ci,X,S,ic,m,aX⟩ := src ia
  obtain_dep ⟨cj,Y,T₀,jc,n,bY⟩ := src jd
  have map := diagram.elementary i j g ci X S cj Y T₀ ig ic jc m.1 n.1
  have tY := map.1.1.output_mem_of_pairMember at₀
  have leg := cone.elementary j h cj Y T₀ jh jc n.1
  obtain_dep ⟨s,_,ts⟩ := leg.1.1.2.2 t tY
  have a_s := cone.commute i j g f h ig fi jh a t s at₀ ts
  have eq := (cone.elementary i f ci X S fi ic m.1).1.1.1.2 a s x a_s ax
  have yx := (leg.relation_l I Z hw n.1 mN.1 by₀ (eq ▸ ts)).mp ((n.2 b t).mpr ⟨bY,tY,bt⟩)
  exact min y ((uu y).mpr ⟨yN,(sat y).mpr ⟨j,jb,b,h,jd,jh,by₀⟩⟩) yx

/-- 将整棵树和序数下降图放入同一可数反射壳。小树可调用已完成的可数返回定理，
    它的返回锥与回拉的下降图矛盾。这里直接复用返回定理的正则秩段构造。 -/
theorem it_pnice_no_ordinal_descent_l (CM : M.Models ZFC)
    {ω T Q G E L o z W S η D K : M.Domain}
    (nice : It_pnice_d Z ω z ω T Q G E L) (zero : ∀ x, ¬ M.mem x o)
    (root : Ep_source_d I ω ω K W S) (mW : Smem_d I z W S) (rank : V_d I η W)
    (nodes : ∀ i c, Rd_entry_d i c Q → ∃ X R J, Smem_d I c X R ∧ Ic_model_d Z ω ω J X R)
    (desc : It_ordinal_desc_d ω Q G D) : False := by
  let kp := ZF.modelsKP Z
  have hw := nice.tree.omega
  let v : Fin 4 → M.Domain := fun i => [z,E,L,D].get i
  obtain_dep ⟨B,Rb,b,J,U,Ru,u,J',C,V,π,Q₀,G₀,sb,su,mb,mu,hπ,count,hC,fs,vt,hCV,hT,hQ,hG,hTT,hQQ,hGG,
    diagram,_,reflect,params⟩ := it_diagram_hull_l CM hw nice.tree.diagram nice.tree.sources v
  obtain_dep ⟨z₀,_,hz⟩ := params 0
  obtain_dep ⟨E₀,hE,hEE⟩ := params 1
  obtain_dep ⟨L₀,hL,hLL⟩ := params 2
  obtain_dep ⟨D₀,hD,hDD⟩ := params 3
  have bt := sb.transitive
  have ut := su.transitive
  have nat := hπ.natural_l Z hw bt ut mb mu sb.omega_mem
  have mw := hπ.omega_l I Z hw bt ut mb mu sb.omega_mem
  have small := it_pnice_pull_l CM sb su mb mu hπ hC fs vt hCV hQ hG hE hL
    hz hTT hQQ hGG hEE hLL diagram nice
    (fun i c ic => by
      obtain_dep ⟨X,R,_,m,s⟩ := nodes i c ic
      exact ⟨X,R,m,s.source.transitive⟩)
    (fun i c X R ic m => by
      obtain_dep ⟨X',R',_,m',s⟩ := nodes i c ic
      obtain ⟨rfl,rfl⟩ := smdl_unique_l I m'.1 m.1
      exact (s.read_l Z).2.1) reflect
  have stage i a (ia : Rd_entry_d i a Q₀) :
      ∃ c X R Y S J, Rd_entry_d i c Q ∧ Rd_entry_d a c π ∧
        Smem_d I a X R ∧ Ep_source_d I ω ω J X R ∧ Smem_d I c Y S ∧ Rd_entry_d X Y π := by
    have hi := (diagram.model_domain i).mpr ⟨a,ia⟩
    have hA := bt C hC a (rd_entry_transitive_l fs.transitive hQ ia).2
    obtain_dep ⟨c,_,ac⟩ := hπ.1.1.2.2 a hA
    have ic := (hπ.entry_l Z hw bt ut mb mu (nat i hi) ac hQQ).mp ia
    obtain_dep ⟨Y,S,_,m,s⟩ := nodes i c ic
    obtain_dep ⟨X,R,J,p,mx,sx,im,_,_⟩ := ep_set_source_pull_l Z sb su mb mu hπ ac m s.source
    exact_pack ⟨c,X,R,Y,S,J,ic,ac,mx,sx,m,im⟩
  obtain ⟨Θ,large⟩ := desc.1
  have lf := fn0_function_l kp large
  have smallFn := hπ.column_l Z hw bt ut vt mb mu hCV mw hDD hD lf.1 lf.2.1
  have smallDesc : It_ordinal_desc_d ω Q₀ G₀ D₀ := by
    refine ⟨⟨C,smallFn⟩,?_,?_⟩
    · intro i x ix
      have hi := (smallFn.bound_l ix).1
      obtain_dep ⟨y,_,xy⟩ := hπ.1.1.2.2 x (bt C hC x (smallFn.bound_l ix).2)
      have iy := (hπ.entry_l Z hw bt ut mb mu (nat i hi) xy hDD).mp ix
      obtain_dep ⟨oy,c,Y,S,ic,cs,yY⟩ := desc.2.1 i y iy
      obtain_dep ⟨a,ia⟩ := (diagram.model_domain i).mp hi
      obtain_dep ⟨c',X,R,Y',S',_,ic',_,m,_,n,jX⟩ := stage i a ia
      have eq := nice.tree.diagram.model_function.2 i c' c ic' ic
      subst c'
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M cs n.1.1
      have xx := (Smap_d.member_l I Z hw mb mu hπ xy jX).mpr yY
      let ρ : Env M 1 := ⟨fun _ => x,fun _ => x⟩
      let ξ : Env M 1 := ⟨fun _ => y,fun _ => y⟩
      have law := smap_delta_l I Z hw bt ut mb mu hπ (KP.ord0_m .newest)
        (by decide) (KP.ord0_delta_l _) ρ ξ (fun _ => xy)
      have ox := (KP.ord0_sat_l kp ρ .newest).mp (law.mpr ((KP.ord0_sat_l kp ξ .newest).mpr oy))
      exact_pack ⟨ox,a,X,R,ia,m.1.1,xx⟩
    · intro i j g x y ij hg ix jy
      apply it_drop_pull_l Z hw bt ut mb mu hπ sb.omega_mem hGG hDD
        (fun k l g x y kg kl kx ly => desc.2.2 k l g x y kl kg kx ly)
        i j g x y hg ij (smallFn.bound_l ix).1 (smallFn.bound_l jy).1 ix jy
  obtain_dep ⟨X,R,J,p,m,s,hXW,_,restrict⟩ := ep_set_source_pull_l Z sb su mb mu hπ hz mW root
  obtain_dep ⟨a,ai⟩ := count
  obtain_dep ⟨e,ei⟩ := ZF.exists_inclusionInjection Z I (bt X (hπ.1.1.input_mem_of_pairMember hXW))
  have countX := ZF.exists_compositionInjection Z I ei ai
  obtain_dep ⟨branch,returned⟩ := it_copyable_return_l CM small.tree (small.copyable_l CM)
    m s.transitive countX zero rank mW restrict
  exact returned.no_desc_l Z hw diagram (fun i c ic => by
    obtain_dep ⟨_,X,R,_,_,_,_,_,m,_,_,_⟩ := stage i c ic
    exact ⟨X,R,m⟩) smallDesc

end YesMetaZFC.SetTheory.LargeCardinal
