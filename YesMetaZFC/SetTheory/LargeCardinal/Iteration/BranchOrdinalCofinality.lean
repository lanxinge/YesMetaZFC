import YesMetaZFC.SetTheory.LargeCardinal.Iteration.BranchOrdinalRank
import YesMetaZFC.SetTheory.LargeCardinal.Extender.UltraCertificate

/-! # 实际复制边上的序数共尾性 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 原后继中的序数有实际代表函数。该图的相对秩层界住全部函数值，
    其常值像遂给出一个严格较大的目标序数。 -/
theorem It_active_d.ordinal_cofinal_l {ω c d b j p κ ℓ F X R Y S N T K K' : M.Domain}
    (owner : Ic_model_d Z ω ω K X R) (parent : Ic_model_d Z ω ω K' Y S)
    (mx : Smem_d I c X R) (my : Smem_d I d Y S) (mt : Smem_d I b N T) (tr : M.TransitiveSet N)
    (payload : It_payload_d p κ ℓ F) (active : It_active_d Z ω c d b j p)
    (ranks : ∀ x, M.mem x Y → ∃ a, M.mem a Y ∧ It_rank_at_d Y x a) :
    ∀ y, M.mem y N → M.IsOrdinal y → ∃ a a', M.mem a Y ∧ M.IsOrdinal a ∧ Rd_entry_d a a' j ∧ M.mem y a' := by
  obtain_dep ⟨loc,agree,K₀,J,O,Z₀,A,q,V,W,r,N₀,T₀,source,system,limit,mdl,map,constants⟩ :=
    active.system_l Z owner.source parent.source mx my payload
  obtain_dep ⟨eqN,eqT⟩ := smdl_unique_l I mdl mt.1
  subst N₀ T₀
  have power := (owner.read_l Z).2.1
  have family := (loc.measures_l Z owner.source.omega (owner.source.read_source_l Z)
    ⟨c,mx⟩ owner.source.theory (fun _ D _ hD _ => power D hD)).transfer_l agree
  intro y hy ord
  obtain_dep ⟨n,a,D,f,hn,_,ha,space,hf,ff,value⟩ := ep_repr_surjective_l Z family system limit hy
  obtain_dep ⟨α,hα,first⟩ := ranks f hf
  obtain_dep ⟨B,hB,rank,fB⟩ := first.1
  have bounded : Fn0_d D B f := ff.retarget_l (fun _ _ edge => (rd_entry_transitive_l
    (rank.transitive_l source.transitive hB) fB edge).2)
  obtain_dep ⟨B',hB',BB'⟩ := map.1.1.2.2 B hB
  obtain_dep ⟨β,_,αβ⟩ := map.1.1.2.2 α hα
  obtain_dep ⟨u,s,E,g,D₀,_,gf,constant,gE,pair,uB'⟩ := constants B B' BB'
  have rep : Ep_repr_d r s g B' := ⟨u,E,pair,gE,uB'⟩
  have rel := ep_repr_bound_mem_l Z source family system limit (gf.function_l source.transitive)
    constant rep hB hn ha space bounded value
  have yB' := ((mt.2 y B').mp rel).2.2
  have rank' := (map.hierarchy_l Z source.omega source.transitive tr my mt αβ BB').mp rank
  exact_pack ⟨α,β,hα,rank.ordinal_l hB,αβ,rank'.ordinal_height_l Z tr hB' ord yB'⟩

set_predicate It_ord_cofinal_d / it_ord_cofinal_m (Q i j f) in M using Z.1 :=
  ⟪∀ c d X R Y S, rd_entry0_sat_l(i,c,Q) → rd_entry0_sat_l(j,d,Q) →
    kpair0_sat_l(c,X,R) → kpair0_sat_l(d,Y,S) →
    ∀ y ∈ Y, Formula.satisfies_isOrdinal_iff(y) → ∃ a ∈ X, Formula.satisfies_isOrdinal_iff(a) ∧
      ∃ b, rd_entry0_sat_l(a,b,f) ∧ y ∈ b⟫

private set_predicate It_ord_legs_d / it_ord_legs_m (ω Q G j) in M using Z.1 :=
  ⟪j ∈ ω → ∀ i f, it_map_sat_l(G,i,j,f) → it_ord_cofinal_sat_l(Q,i,j,f)⟫

/-- 实际秩复制的每条树边在目标序数上共尾。沿树前驱作模型内归纳，
    因此内部自然数阶段即便外部非标准也包含在结论中。 -/
theorem It_tree_d.ordinal_cofinal_l {ω z T Q G E : M.Domain} (tree : It_tree_d Z ω z ω T Q G E)
    (present : ∀ i c, Rd_entry_d i c Q → ∃ X R K, Smem_d I c X R ∧ Ic_model_d Z ω ω K X R ∧
      ∀ x, M.mem x X → ∃ a, M.mem a X ∧ It_rank_at_d X x a) :
    ∀ i j f, It_map_d G i j f → It_ord_cofinal_d Q i j f := by
  let hw := tree.omega
  let d := tree.diagram
  have data {i c X R} (hc : Rd_entry_d i c Q) (p : KPair_d M c X R) :
      ∃ K, Smem_d I c X R ∧ Ic_model_d Z ω ω K X R ∧
        ∀ x, M.mem x X → ∃ a, M.mem a X ∧ It_rank_at_d X x a := by
    obtain_dep ⟨Y,S,K,m,rest⟩ := present i c hc
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M m.1.1 p
    exact ⟨K,m,rest⟩
  have fixed i j f (hf : It_map_d G i j f) (same : ∀ x y, Rd_entry_d x y f → x = y)
      (code : ∀ c e, Rd_entry_d i c Q → Rd_entry_d j e Q → c = e) : It_ord_cofinal_d Q i j f := by
    intro c e X R Y S hc he cp ep y hy oy
    have eq := code c e hc he
    subst e
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M cp ep
    obtain_dep ⟨_,m,source,ranks⟩ := data hc cp
    obtain_dep ⟨a,ha,⟨B,hB,rank,yB⟩,_⟩ := ranks y hy
    have map := d.elementary i j f c X R c X R hf hc he m.1 m.1
    obtain_dep ⟨b,_,ab⟩ := map.1.1.2.2 a ha
    exact_pack ⟨a,ha,rank.ordinal_l hB,b,ab,(same a b ab) ▸ rank.ordinal_height_l Z source.source.transitive hB oy yB⟩
  have composed {i k j f g h} (fi : It_map_d G i k f) (gk : It_map_d G k j g) (hj : It_map_d G i j h)
      (a₀ : It_ord_cofinal_d Q i k f) (a₁ : It_ord_cofinal_d Q k j g) : It_ord_cofinal_d Q i j h := by
    intro c e X R Y S hc he cp ep y hy oy
    obtain_dep ⟨u,hu⟩ := (d.model_domain k).mp (d.order.bound i k (d.map_bound_l Z fi)).2
    obtain_dep ⟨U,V,_,m,source,_⟩ := present k u hu
    obtain_dep ⟨_,mx,origin,_⟩ := data hc cp
    obtain_dep ⟨_,mn,target,_⟩ := data he ep
    have previous := d.elementary i k f c X R u U V fi hc hu mx.1 m.1
    have map := d.elementary k j g u U V e Y S gk hu he m.1 mn.1
    obtain_dep ⟨a,ha,oa,b,ab,yb⟩ := a₁ u e U V Y S hu he m.1.1 ep y hy oy
    obtain_dep ⟨s,hs,os,t,st,at₀⟩ := a₀ c u X R U V hc hu cp m.1.1 a ha oa
    have ht := previous.1.1.output_mem_of_pairMember st
    obtain_dep ⟨v,_,tv⟩ := map.1.1.2.2 t ht
    have at' := (m.2 a t).mpr ⟨ha,ht,at₀⟩
    have bv := ((mn.2 b v).mp ((map.relation_l I Z hw m.1 mn.1 ab tv).mp at')).2.2
    have ot := previous.ordinal_l Z hw origin.source.transitive source.source.transitive mx m st os
    have ov := map.ordinal_l Z hw source.source.transitive target.source.transitive m mn tv ot
    exact_pack ⟨s,hs,os,v,d.comp i k j f g h fi gk hj s t v st tv,ov.transitive b bv y yb⟩
  let ρ : Env M 3 := ⟨fun i => [G,Q,ω].get i,fun _ => ω⟩
  let φ : UnarySchema 3 := {code := closedₛ it_ord_legs_m (.bound 3) (.bound 2) (.bound 1) .newest}
  have sat j : φ.denote ρ j ↔ It_ord_legs_d ω Q G j := readₛ it_ord_legs_sat_l Z Z (ρ.push j) ..
  have all j : φ.denote ρ j := ZF.mem_ind_l M Z I φ ρ (fun j ih => (sat j).mpr (by
    intro hj i f hf
    by_cases e : i = j
    · subst i
      exact fixed j j f hf (d.identity j f hf) (fun c e => d.model_function.2 j c e)
    have ij := (d.order.forward i j (d.map_bound_l Z hf)).resolve_left e
    obtain_dep ⟨n,_,su⟩ := hw.exists_predecessor_of_mem_of_nonempty Z hj ⟨i,ij⟩
    obtain_dep ⟨k,c,u,v,g,p,pred,hc,hu,hv,hg,_,step⟩ := tree.steps n j hj su
    have kg : It_ord_cofinal_d Q k j g := by
      rcases step with ⟨_,nk,eq,same⟩ | act
      · have uc := d.model_function.2 k u c hu (nk.symm ▸ hc)
        exact fixed k j g hg same (fun a b ha hb => (d.model_function.2 k a u ha hu).trans
          (uc.trans (eq.symm.trans (d.model_function.2 j v b hv hb))))
      · obtain_dep ⟨κ,ℓ,F,u₀,v₀,R₀,S₀,payload,active₀⟩ := act
        have active : It_active_d Z ω c u v g p := ⟨κ,ℓ,F,u₀,v₀,R₀,S₀,payload,active₀⟩
        intro a b X R Y S ha hb pa pb y hy oy
        have au := d.model_function.2 k a u ha hu
        have bv := d.model_function.2 j b v hb hv
        subst a b
        obtain_dep ⟨U,V,K,mo,owner,_⟩ := present n c hc
        obtain_dep ⟨_,mp,parent,ranks⟩ := data hu pa
        obtain_dep ⟨_,mt,target,_⟩ := data hv pb
        obtain_dep ⟨a,b,ha,oa,ab,yb⟩ := active.ordinal_cofinal_l Z owner parent mo mp mt target.source.transitive payload ranks y hy oy
        exact_pack ⟨a,ha,oa,b,ab,yb⟩
    have ik := ((pred.2 i).mp (d.map_bound_l Z hf)).resolve_left e
    obtain_dep ⟨l,il⟩ := d.map_l Z ik
    exact composed il hg hf ((sat k).mp (ih k pred.1) (d.order.ordinal.transitive j hj k pred.1) i l il) kg)) j
  intro i j f hf
  exact (sat j).mp (all j) (d.order.bound i j (d.map_bound_l Z hf)).2 i f hf

end YesMetaZFC.SetTheory.LargeCardinal
