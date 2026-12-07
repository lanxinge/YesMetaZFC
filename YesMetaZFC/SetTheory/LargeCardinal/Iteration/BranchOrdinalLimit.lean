import YesMetaZFC.SetTheory.LargeCardinal.Iteration.BranchOrdinalCofinality

/-! # 坏枝原始商中的实际序数直极限 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 仍用原商投影，读出结点上的序数代表。 -/
set_predicate It_ov_d / it_ov_m (B Q q i x v) in M using Z.1 :=
  ⟪i ∈ B ∧ Formula.satisfies_isOrdinal_iff(x) ∧ ep_at_sat_l(Q,i,x) ∧
    ∃ u, kpair0_sat_l(u,i,x) ∧ rd_entry0_sat_l(u,v,q)⟫

private set_predicate It_oc_d / it_oc_m (B Q q v) in M using Z.1 :=
  ⟪∃ i x, it_ov_sat_l(B,Q,q,i,x,v)⟫

/-- 序数子序沿原商关系比较，规范投影使用原树的全部初等边。 -/
structure It_ordinal_limit_d (B Q G q O V : M.Domain) : Prop where
  carrier : ∀ a, M.mem a O ↔ ∃ i x, It_ov_d B Q q i x a
  function : M.IsSetFunction I q
  linear : M.IsSetCodedLinearOrder I V O
  value : ∀ i x, M.mem i B → M.IsOrdinal x → Ep_at_d Q i x → ∃ a, It_ov_d B Q q i x a
  same : ∀ i x y a b, It_ov_d B Q q i x a → It_ov_d B Q q i y b →
    (a = b ↔ x = y) ∧ (Rd_entry_d a b V ↔ M.mem x y)
  move : ∀ i j g x y a, M.mem j B → It_map_d G i j g → Rd_entry_d x y g →
    It_ov_d B Q q i x a → It_ov_d B Q q j y a
  cofinal : ∀ i, M.mem i B → ∀ a, M.mem a O → ∃ x b, It_ov_d B Q q i x b ∧ Rd_entry_d a b V

/-- 在原成员商中分离所有序数像。比较双方时转到同一后继，序数共尾性同样在该结点读取。 -/
theorem it_ordinal_limit_l {ω T Q G B : M.Domain} (hw : M.IsOmega ω)
    (d : It_diagram_d I ω ω T Q G) (br : It_branch_d ω T B)
    (models : ∀ i c, Rd_entry_d i c Q → ∃ X R, Smem_d I c X R ∧ M.TransitiveSet X)
    (cofinal : ∀ i j f, It_map_d G i j f → It_ord_cofinal_d Q i j f) :
    ∃ q O V, It_ordinal_limit_d Z B Q G q O V := by
  obtain_dep ⟨n,_,hn⟩ := hw.1.1
  obtain_dep ⟨i,hi,_⟩ := br.cofinal n hn
  obtain_dep ⟨L,A,p,H,R,q,_,C,V,ls,s,_,limit,_⟩ := it_branch_data_l Z hw d br ⟨i,hi⟩
  let fn := fn0_function_l (ZF.modelsKP Z) limit.projection
  let ρ : Env M 3 := ⟨fun j => [q,Q,B].get j,fun _ => q⟩
  let φ : UnarySchema 3 := {code := closedₛ it_oc_m (.bound 3) (.bound 2) (.bound 1) .newest}
  obtain_dep ⟨O,spec⟩ := ZF.separation_exists_d Z φ ρ C
  have read a : M.mem a O ↔ ∃ i x, It_ov_d B Q q i x a := by
    have sat : φ.denote ρ a ↔ ∃ i x, It_ov_d B Q q i x a := readₛ it_oc_sat_l Z (ρ.push a) ..
    exact (spec a).trans ⟨fun h => sat.mp h.2,fun h => by
      have aC : M.mem a C := by
        obtain_dep ⟨i,x,_,_,_,u,_,v⟩ := h
        exact fn.output_mem_of_pairMember v
      exact ⟨aC,sat.mpr h⟩⟩
  have tag {i x} (hi : M.mem i B) (hx : Ep_at_d Q i x) : ∃ u, KPair_d M u i x ∧ M.mem u A := by
    obtain_dep ⟨u,hu⟩ := (I).total i x
    exact ⟨u,hu,(s.tags.nodes u).mpr ⟨i,x,hi,hu,hx⟩⟩
  have val i x (hi : M.mem i B) (ord : M.IsOrdinal x) (hx : Ep_at_d Q i x) : ∃ a, It_ov_d B Q q i x a := by
    obtain_dep ⟨u,hu,uA⟩ := tag hi hx
    obtain_dep ⟨a,_,ua⟩ := fn.2.2 u uA
    exact_pack ⟨a,hi,ord,hx,u,hu,ua⟩
  have stage {i c} (hc : Rd_entry_d i c Q) {x} (hx : Ep_at_d Q i x) :
      ∀ X R, KPair_d M c X R → M.mem x X := by
    intro X R cp
    obtain_dep ⟨e,Y,S,he,ep,hy⟩ := hx
    have eq := d.model_function.2 i e c he hc
    subst e
    exact (kpair_injective_l M ep cp).1 ▸ hy
  have same i x y a b (hx : It_ov_d B Q q i x a) (hy : It_ov_d B Q q i y b) :
      (a = b ↔ x = y) ∧ (Rd_entry_d a b V ↔ M.mem x y) := by
    obtain_dep ⟨hi,_,xx,u,up,ua⟩ := hx
    obtain_dep ⟨_,_,yy,v,vp,vb⟩ := hy
    have uA := fn.input_mem_of_pairMember ua
    have vA := fn.input_mem_of_pairMember vb
    have ui := (s.tags.index u i x up).mpr uA
    have vi := (s.tags.index v i y vp).mpr vA
    refine ⟨((limit.kernel u v a b ua vb).trans (s.system.eq_at_l ui vi)).trans
      ⟨fun e => (kpair_injective_l M (e ▸ up) vp).2,fun e => (I).unique (e ▸ up) vp⟩,?_⟩
    have rel := (limit.relation u v a b ua vb).trans
      ((s.system.rel_at_l ui vi (s.system.identity u uA) (s.system.identity v vA)).trans
        (s.tags.relation_l up vp))
    obtain_dep ⟨c,hc⟩ := (d.model_domain i).mp (br.subset i hi)
    obtain_dep ⟨X,S,m,tr⟩ := models i c hc
    have xX := stage hc xx X S m.1.1
    have yX := stage hc yy X S m.1.1
    refine rel.trans ⟨fun ⟨_,_,e,Y,W,he,ep,xy⟩ => ?_,fun xy =>
      ⟨uA,vA,c,X,S,hc,m.1.1,(m.2 x y).mpr ⟨xX,yX,xy⟩⟩⟩
    have eq := d.model_function.2 i e c he hc
    subst e
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M ep m.1.1
    exact ((m.2 x y).mp xy).2.2
  have move i j g x y a (hj : M.mem j B) (hg : It_map_d G i j g) (xy : Rd_entry_d x y g)
      (hx : It_ov_d B Q q i x a) : It_ov_d B Q q j y a := by
    obtain_dep ⟨hi,ord,_,u,up,ua⟩ := hx
    obtain_dep ⟨c,hc⟩ := (d.model_domain i).mp (br.subset i hi)
    obtain_dep ⟨e,he⟩ := (d.model_domain j).mp (br.subset j hj)
    obtain_dep ⟨X,S,m,tr⟩ := models i c hc
    obtain_dep ⟨Y,W,m',tr'⟩ := models j e he
    have map := d.elementary i j g c X S e Y W hg hc he m.1 m'.1
    have hx' : Ep_at_d Q j y := ⟨e,Y,W,he,m'.1.1,map.1.1.output_mem_of_pairMember xy⟩
    obtain_dep ⟨v,vp,vA⟩ := tag hj hx'
    obtain_dep ⟨b,_,vb⟩ := fn.2.2 v vA
    have uv := (s.arrows u v i j x y up vp).mpr ⟨fn.input_mem_of_pairMember ua,vA,g,hg,xy⟩
    have eq := limit.commute_l s.system uv ua vb
    exact_pack ⟨hj,map.ordinal_l Z hw tr tr' m m' xy ord,hx',v,vp,eq.symm ▸ vb⟩
  have raise {i j x a} (hj : M.mem j B) (ij : Rd_entry_d i j L) (hx : It_ov_d B Q q i x a) :
      ∃ y, It_ov_d B Q q j y a := by
    obtain_dep ⟨g,hg⟩ := d.map_l Z ((ls i j).mp ij).2.2
    obtain_dep ⟨c,X,S,hc,m⟩ := d.model_l Z (br.subset i hx.1)
    obtain_dep ⟨e,Y,W,he,m'⟩ := d.model_l Z (br.subset j hj)
    obtain_dep ⟨y,_,xy⟩ := (d.elementary i j g c X S e Y W hg hc he m m').1.1.2.2 x (stage hc hx.2.2.1 X S m.1)
    exact ⟨y,move i j g x y a hj hg xy hx⟩
  have lin : M.IsSetCodedLinearOrder I V O := by
    refine ⟨limit.graph,⟨?_,?_⟩,?_⟩
    · intro a ha aa
      obtain_dep ⟨i,x,hx⟩ := (read a).mp ha
      exact KP.mem_irrefl_d (ZF.modelsKP Z) x ((same i x x a a hx hx).2.mp aa)
    · intro a ha b hb c hc ab bc
      obtain_dep ⟨i,x,hx⟩ := (read a).mp ha
      obtain_dep ⟨j,y,hy⟩ := (read b).mp hb
      obtain_dep ⟨k,t,ht⟩ := (read c).mp hc
      obtain_dep ⟨l,hl,il,jl⟩ := s.system.order.directed i j hx.1 hy.1
      obtain_dep ⟨m,hm,lm,km⟩ := s.system.order.directed l k hl ht.1
      obtain_dep ⟨u,hu⟩ := raise hm (s.system.order.trans i l m il lm) hx
      obtain_dep ⟨v,hv⟩ := raise hm (s.system.order.trans j l m jl lm) hy
      obtain_dep ⟨w,hw'⟩ := raise hm km ht
      exact (same m u w a c hu hw').2.mpr (hw'.2.1.transitive v ((same m v w b c hv hw').2.mp bc)
        u ((same m u v a b hu hv).2.mp ab))
    · intro a ha b hb
      obtain_dep ⟨i,x,hx⟩ := (read a).mp ha
      obtain_dep ⟨j,y,hy⟩ := (read b).mp hb
      obtain_dep ⟨k,hk,ik,jk⟩ := s.system.order.directed i j hx.1 hy.1
      obtain_dep ⟨u,hu⟩ := raise hk ik hx
      obtain_dep ⟨v,hv⟩ := raise hk jk hy
      rcases hu.2.1.trichotomy Z.1 hv.2.1 (KP.difference_exists_d (ZF.modelsKP Z))
        (KP.intersection_exists_d (ZF.modelsKP Z) u v) with eq | lt | gt
      · exact .inl (((same k u v a b hu hv).1.mpr (Z.1.eq_of_same_members u v eq)) ▸ fun _ => Iff.rfl)
      · exact .inr (.inl ((same k u v a b hu hv).2.mpr lt))
      · exact .inr (.inr ((same k v u b a hv hu).2.mpr gt))
  refine_pack ⟨q,O,V,read,fn.1,lin,val,same,move,?_⟩
  intro i hi a ha
  obtain_dep ⟨j,x,hx⟩ := (read a).mp ha
  obtain_dep ⟨k,hk,ik,jk⟩ := s.system.order.directed i j hi hx.1
  obtain_dep ⟨y,hy⟩ := raise hk jk hx
  obtain_dep ⟨f,hf⟩ := d.map_l Z ((ls i k).mp ik).2.2
  obtain_dep ⟨c,ci⟩ := (d.model_domain i).mp (br.subset i hi)
  obtain_dep ⟨e,ek⟩ := (d.model_domain k).mp (br.subset k hk)
  obtain_dep ⟨X,S,m,_⟩ := models i c ci
  obtain_dep ⟨Y,W,m',_⟩ := models k e ek
  obtain_dep ⟨u,hu,ou,v,uv,yv⟩ := cofinal i k f hf c e X S Y W ci ek m.1.1 m'.1.1
    y (stage ek hy.2.2.1 Y W m'.1.1) hy.2.1
  obtain_dep ⟨b,hb⟩ := val i u hi ou ⟨c,X,S,ci,m.1.1,hu⟩
  exact ⟨u,b,hb,(same k y v a b hy (move i k f u v b hk hf uv hb)).2.mpr yv⟩

private set_predicate It_ot_value_d / it_ot_value_m (f q v) in M :=
  ⟪∃ n u, rd_entry0_sat_l(n,u,f) ∧ rd_entry0_sat_l(u,v,q)⟫

/-- 实际共尾下降迹的投影值组成一个非空集合，每一项都有同集合中的严格前驱。 -/
theorem It_ordinal_trace_d.bad_range_l {ω B Q G f q O V : M.Domain} (hw : M.IsOmega ω)
    (trace : It_ordinal_trace_d ω B Q G f) (lim : It_ordinal_limit_d Z B Q G q O V) :
    ∃ A, M.MemberSubset A O ∧ (∃ a, M.mem a A) ∧
      ∀ a, M.mem a A → ∃ b, M.mem b A ∧ Rd_entry_d b a V := by
  obtain_dep ⟨_,ff⟩ := trace.1
  let F := fn0_function_l (ZF.modelsKP Z) ff
  let ρ : Env M 2 := ⟨Fin.cases q (fun _ => f),fun _ => f⟩
  let φ : UnarySchema 2 := {code := closedₛ it_ot_value_m (.bound 2) (.bound 1) .newest}
  obtain_dep ⟨A,spec⟩ := ZF.separation_exists_d Z φ ρ O
  have read a : M.mem a A ↔ M.mem a O ∧ It_ot_value_d f q a :=
    (spec a).trans (and_congr_right fun _ => readₛ it_ot_value_sat_l Z.1 (ρ.push a) ..)
  have project {n u} (nu : Rd_entry_d n u f) : ∃ i x a, It_ov_d B Q q i x a ∧ KPair_d M u i x ∧ Rd_entry_d u a q := by
    obtain_dep ⟨i,x,c,X,R,hi,p,ord,hc,cp,hx⟩ := trace.2.1 n u nu
    obtain_dep ⟨a,ha⟩ := lim.value i x hi ord ⟨c,X,R,hc,cp,hx⟩
    obtain_dep ⟨v,vp,va⟩ := ha.2.2.2
    have eq := (I).unique vp p
    exact_pack ⟨i,x,a,ha,p,eq ▸ va⟩
  refine ⟨A,fun a ha => ((read a).mp ha).1,?_,?_⟩
  · obtain_dep ⟨n,_,hn⟩ := hw.1.1
    obtain_dep ⟨u,_,nu⟩ := F.2.2 n hn
    obtain_dep ⟨i,x,a,ha,_,ua⟩ := project nu
    exact ⟨a,(read a).mpr ⟨(lim.carrier a).mpr ⟨i,x,ha⟩,n,u,nu,ua⟩⟩
  · intro a ha
    obtain_dep ⟨_,n,u,nu,ua⟩ := (read a).mp ha
    obtain_dep ⟨m,su,hm⟩ := hw.1.2 n (F.input_mem_of_pairMember nu)
    obtain_dep ⟨v,_,mv⟩ := F.2.2 m hm
    obtain_dep ⟨i,x,a',ha',up,ua'⟩ := project nu
    obtain_dep ⟨j,y,b,hb,vp,vb⟩ := project mv
    have eq := lim.function.2 u a' a ua' ua
    subst a'
    obtain_dep ⟨i₀,j₀,x₀,y₀,g,t,up₀,vp₀,_,hg,xt,yt⟩ := trace.2.2.2 n m u v su nu mv
    obtain_dep ⟨ei,ex⟩ := kpair_injective_l M up₀ up
    obtain_dep ⟨ej,ey⟩ := kpair_injective_l M vp₀ vp
    subst i₀ j₀ x₀ y₀
    have ht := lim.move i j g x t a hb.1 hg xt ha'
    exact ⟨b,(read b).mpr ⟨(lim.carrier b).mpr ⟨j,y,hb⟩,m,v,mv,vb⟩,(lim.same j y t b a hb ht).2.mpr yt⟩

end YesMetaZFC.SetTheory.LargeCardinal
