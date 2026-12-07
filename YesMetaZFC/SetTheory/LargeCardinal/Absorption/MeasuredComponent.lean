import YesMetaZFC.SetTheory.LargeCardinal.Extender.ValueApply
import YesMetaZFC.SetTheory.LargeCardinal.Extender.RawCoherence
import YesMetaZFC.Model.SetTheory.Source.Field
import YesMetaZFC.Model.SetTheory.ReducedPower.Copy

section _merged_0_MeasuredSeed
/-! # 吸收边的种子与高层返回图 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 在已经实现的传递吸收后继中，同一个支撑列判定它的原测度。
比较恒等代表与集合常值代表即可，判定仍使用原行中的实际测度。 -/
theorem It_ultra_d.seed_measure_l {ω κ K L X R F c d j N S : M.Domain}
    (ultra : It_ultra_d I ω κ L F c d j)
    (source : Ep_source_d I ω κ K X R)
    (mx : Smem_d I c X R) (mn : Smem_d I d N S)
    (family : Em_source_d ω κ L X F) (coherent : Ec_source_d I ω κ L X F)
    (atoms : Ea_atoms_d ω κ L F) (normal : En_source_d ω κ L X F)
    (hκ : M.IsOrdinal κ) (hL : M.IsOrdinal L) :
    ∀ {n a D U}, M.mem n ω → Fn0_d n L a → Ep_space_d κ n D → Rd_entry_d a U F →
    ∀ {B B'}, M.MemberSubset B D → Rd_entry_d B B' j → (M.mem B U ↔ M.mem a B') := by
  have nt := ultra.transitive_l Z mn.1
  have hj := ultra.elementary_l Z mx.1 mn.1
  obtain_dep ⟨X₀,R₀,N₀,S₀,J,O,W,A,p,T,V,q,b,C,E,i,e,
    mx₀,mn₀,system,lim,model,wc,bij,he,_,constants,_,comp⟩ := ultra
  obtain_dep ⟨ex,er⟩ := smdl_unique_l I mx₀.1 mx.1
  obtain_dep ⟨en,es⟩ := smdl_unique_l I mn₀.1 mn.1
  subst X₀ R₀ N₀ S₀
  intro n a D U hn ha hD hU B B' sub BB
  obtain_dep ⟨a₁,r,ha₁,cover⟩ := ep_support_cover_l Z source.omega system hn ha
  obtain_dep ⟨m,l,_,hm,hr,h₁,hcomp⟩ := cover
  have em := hcomp.1.domain_eq_l Z.1 ha
  subst m
  obtain_dep ⟨D₁,_,ds⟩ := source.space_l Z hm
  obtain_dep ⟨g,hg,fg,gs⟩ := source.projection_l Z hn hm hr hD ds
  have fixed := (ep_seed_collapse_l Z source hκ.transitive hL.transitive family coherent atoms normal
    system lim wc (fn0_of_function_l (ZF.modelsKP Z) bij.1.1)).2
  have value := ep_tuple_value_l hZFC source family coherent system lim model nt mn he fixed
    ha₁ hm hn h₁ hr hcomp ds hD hg fg (fun x y xy => ((gs x y).mp xy).2)
  have hB : M.mem B X := (hj.1.1.input_mem_of_pairMember BB)
  obtain_dep ⟨f,_,hf,fc,hfB⟩ := ep_value_constant_l Z source family system lim constants comp
    hm ha₁ h₁ ds hB BB
  obtain ⟨U₁,haU⟩ := family.total l a₁ hm h₁
  have ultra₁ := family.at_l Z.1 haU h₁ ds
  obtain_dep ⟨Z₀,pull,large⟩ := coherent n l r a₁ a U U₁ B hn hm hB
    hr h₁ hcomp haU hU (fun s hs => (hD s).mp (sub s hs))
  obtain_dep ⟨G,gG,Ga⟩ := value
  obtain_dep ⟨H,fH,HB⟩ := hfB
  have raw := (ep_repr_atoms_l Z family system lim haU gG fH).2
  have spec s x (hs : M.mem s D₁) (sx : Rd_entry_d s x g) :
      M.mem s Z₀ ↔ M.mem x B := by
    refine ⟨?_,fun hx => (pull s).mpr ⟨(ds s).mp hs,x,hx,((gs s x).mp sx).2⟩⟩
    intro h
    obtain_dep ⟨_,y,hy,sy⟩ := (pull s).mp h
    exact ((gs s y).mpr ⟨hs,sy⟩ |> fun hsy =>
      (fn0_function_l (ZF.modelsKP Z) fg).1.2 s y x hsy sx) ▸ hy
  have mraw : Rp_rel_d I X U₁ R g f ↔ M.mem Z₀ U₁ := by
    constructor
    · rintro ⟨B₀,hB₀,rel⟩
      refine ultra₁.upward B₀ Z₀ hB₀ ?_ (fun s hs => ((pull s).mp hs).1 |> (ds s).mpr) ?_
      · let φ : UnarySchema 2 := { code := closedₛ Formula.existsMem (.bound 2) (rd_entry0_m (.bound 1) .newest (.bound 2)) }
        let ρ : Env M 2 := ⟨Fin.cases g (fun _ => B),fun _ => B⟩
        obtain_dep ⟨Z₁,hZ₁,tr₀⟩ := sc_separate_source_l I Z source.omega source.transitive mx source.theory φ
          (by simp only [φ,schema_read]; exact .existsMem _ (rd_entry0_delta_l ..)) ρ (Fin.cases hg (fun _ => hB)) (source.space_mem_l Z hm ds)
        have tr s : M.mem s Z₁ ↔ M.mem s D₁ ∧ ∃ x, M.mem x B ∧ Rd_entry_d s x g :=
          (tr₀ s).trans (and_congr_right fun _ => by
            simp only [φ,schema_eval,Formula.satisfies_existsMem_iff,rd_entry0_sat_l Z.1]; rfl)
        have eq := Z.1.eq_of_same_members Z₀ Z₁ (fun s => (pull s).trans (by
          refine ⟨?_,?_⟩
          · rintro ⟨sd,x,hx,sx⟩
            exact (tr s).mpr ⟨(ds s).mpr sd,x,hx,(gs s x).mpr ⟨(ds s).mpr sd,sx⟩⟩
          · intro hs
            obtain_dep ⟨sd,x,hx,sx⟩ := (tr s).mp hs
            exact ⟨(ds s).mp sd,x,hx,((gs s x).mp sx).2⟩))
        exact eq.symm ▸ hZ₁
      · intro s hs
        obtain_dep ⟨x,_,y,_,sx,sy,xy⟩ := rel s hs
        have h := ultra₁.base.bounds B₀ hB₀ s hs
        have eq := (fn0_function_l (ZF.modelsKP Z) hf).1.2 s y B sy (fc s h)
        exact (spec s x h sx).mpr (eq ▸ ((mx.2 x y).mp xy).2.2)
    · intro hZ
      refine ⟨Z₀,hZ,fun s hs => ?_⟩
      have sd := ultra₁.base.bounds Z₀ hZ s hs
      obtain_dep ⟨x,hx,sx⟩ := fg.2.1 s sd
      have hxX := source.transitive D (source.space_mem_l Z hn hD) x hx
      have bx := (spec s x sd sx).mp hs
      exact_pack ⟨x,hxX,B,hB,sx,fc s sd,(mx.2 x B).mpr ⟨hxX,hB,bx⟩⟩
  exact large.symm.trans (mraw.symm.trans (raw.symm.trans
    ((he.relation_l I Z source.omega model mn.1 Ga HB).trans
      ((mn.2 a B').trans ⟨fun h => h.2.2,fun h =>
        ⟨he.1.1.output_mem_of_pairMember Ga,he.1.1.output_mem_of_pairMember HB,h⟩⟩))))


/-- 沿已经选定的低层返回枝读取高层种子。临界点的有限幂子集已经属于
低秩段，所以高层代表使用的仍是原测度行，返回目标中的判定由该支撑的像给出。 -/
theorem It_ultra_d.seed_return_l
    {ω κ K L X R F c d j N S k P π η σ e Y W b e₀ V : M.Domain}
    (ultra : It_ultra_d I ω κ L F c d j)
    (source : Ep_source_d I ω κ K X R)
    (mx : Smem_d I c X R) (mn : Smem_d I d N S)
    (family : Em_source_d ω κ L X F) (coherent : Ec_source_d I ω κ L X F)
    (atoms : Ea_atoms_d ω κ L F) (normal : En_source_d ω κ L X F)
    (hκ : M.IsOrdinal κ) (hL : M.IsOrdinal L)
    (pt : M.TransitiveSet P) (xP : M.mem X P) (rank : Vr_d P k X)
    (my : Smem_d I e₀ V W) (map : Smap_d I ω b e P Y σ)
    (ret : Smap_d I ω d e₀ N V η) (comp : It_comp_d j η π)
    (cut : M.IsRestrictionOf I π σ X) :
    ∀ {n a D U}, M.mem n ω → Fn0_d n L a → Ep_space_d κ n D → Rd_entry_d a U F →
      ∃ D' a', Rd_entry_d D D' σ ∧ Rd_entry_d a a' η ∧ M.mem a' D' ∧
        ∀ B B', M.mem B P → M.MemberSubset B D → Rd_entry_d B B' σ →
          (M.mem B U ↔ M.mem a' B') := by
  intro n a D U hn ha hD hu
  have hj := ultra.elementary_l Z mx.1 mn.1
  have eq {B B'} (sub : M.MemberSubset B D) (BB : Rd_entry_d B B' j) :=
    ultra.seed_measure_l hZFC source mx mn family coherent atoms normal hκ hL hn ha hD hu sub BB
  have dx := source.space_mem_l Z hn hD
  obtain_dep ⟨D₀,_,dd⟩ := hj.1.1.2.2 D dx
  have aD := (eq (fun _ h => h) dd).mp (family.at_l Z.1 hu ha hD).base.top
  obtain_dep ⟨D',_,δ⟩ := ret.1.1.2.2 D₀ (hj.1.1.output_mem_of_pairMember dd)
  obtain_dep ⟨a',_,aa⟩ := ret.1.1.2.2 a
    (ultra.transitive_l Z mn.1 D₀ (hj.1.1.output_mem_of_pairMember dd) a aD)
  refine_pack ⟨D',a',((cut.2 D D').mp ((comp.2 D D').mpr ⟨D₀,dd,δ⟩)).2,aa,
    (ret.member_l I Z source.omega mn my aa δ).mp aD,?_⟩
  intro B B' hb sub BB
  have bx := rank.subset_mem_l pt xP dx hb sub
  obtain_dep ⟨B₀,b₀,jb⟩ := hj.1.1.2.2 B bx
  obtain_dep ⟨B₁,_,β⟩ := ret.1.1.2.2 B₀ b₀
  have bb := ((cut.2 B B₁).mp ((comp.2 B B₁).mpr ⟨B₀,jb,β⟩)).2
  have same := map.1.1.1.2 B B₁ B' bb BB
  exact (eq sub jb).trans (same ▸ ret.member_l I Z source.omega mn my aa β)

end YesMetaZFC.SetTheory.LargeCardinal
end _merged_0_MeasuredSeed

section _merged_1_MeasuredComponent
/-! # 吸收种子上的高层超幂分量 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal FilterZF
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 用返回目标中的种子读出一个完整初等分量。
目标主超幂的每个代表等于种子处的常值，两次初等图复合得到求值图。 -/
theorem ep_seed_component_l {ω c d X R Y S π D D' a P U G b p C T : M.Domain}
    (hw : M.IsOmega ω) (xt : M.TransitiveSet X) (yt : M.TransitiveSet Y)
    (mx : Smem_d I c X R) (my : Smem_d I d Y S) (map : Smap_d I ω c d X Y π)
    (theory : Sc_theory_d I ω X R) (collect : Sc_collection_d I ω X R)
    (small : Rf_small_d I X R D) (dd : Rd_entry_d D D' π) (ha : M.mem a D')
    (field : Source_d X D P) (ultra : Rel_ultra_d D P U)
    (seed : ∀ B B', M.mem B P → Rd_entry_d B B' π → (M.mem B U ↔ M.mem a B'))
    (family : ∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d D X f)
    (source : Rp_model_d I D X U R b G p C T) :
    ∃ e, Smap_d I ω b d C Y e ∧
      ∀ f F B x, Rd_entry_d f F π → Rd_entry_d f B p → Rd_entry_d a x F → Rd_entry_d B x e := by
  have kp := ZF.modelsKP Z
  have dY := map.1.1.output_mem_of_pairMember dd
  have aY := yt D' dY a ha
  have th := theory.map_l I Z hw mx.1 my.1 map
  have cy := Sc_collection_d.map_l I Z hw collect mx.1 my.1 (smem_ext_l I mx.1 mx.2 xt Z.1)
    (smem_ext_l I my.1 my.2 yt Z.1) map
  have sx := collect.uniform_l I small
  have sy := cy.uniform_l I ((map.small_l I Z hw mx.1 my.1 dd).mp small)
  obtain_dep ⟨Q,hQ,q⟩ := sc_source_field_l I Z hw yt my th dY
  let φ : Delta0UnarySchema 1 := {code := .mem 1 0, delta0 := .mem ..}
  obtain ⟨V,hv₀⟩ := KP.separation_exists_d kp φ ⟨fun _ => a,fun _ => a⟩ Q
  have hv B : M.mem B V ↔ M.mem B Q ∧ M.mem a B := hv₀ B
  have v : Rel_ultra_d D' Q V := by
    refine_pack ⟨q,⟨fun B h => q.bounds B ((hv B).mp h).1,(hv D').mpr ⟨q.top,ha⟩,?_⟩,
      fun B h => ((hv B).mp h).1,fun B E hB hE sub => (hv E).mpr ⟨hE,sub a ((hv B).mp hB).2⟩,
      fun B hB => ⟨a,((hv B).mp hB).2⟩,?_⟩
    · intro B E hB hE
      obtain_dep ⟨L,lQ,l⟩ := q.inter B E ((hv B).mp hB).1 ((hv E).mp hE).1
      exact ⟨L,(hv L).mpr ⟨lQ,(l a).mpr ⟨((hv B).mp hB).2,((hv E).mp hE).2⟩⟩,
        fun x hx => ((l x).mp hx).1,fun x hx => ((l x).mp hx).2⟩
    · intro B E hB hE diff
      by_cases h : M.mem a B
      · exact .inl ((hv B).mpr ⟨hB,h⟩)
      · exact .inr ((hv E).mpr ⟨hE,(diff a).mpr ⟨ha,h⟩⟩)
  have read B B' (bP : M.mem B P) (bb : Rd_entry_d B B' π) : M.mem B U ↔ M.mem B' V := by
    have bd := (map.subset_l Z hw xt yt mx my bb dd).mp ((field B).mp bP).2
    exact (seed B B' bP bb).trans ((hv B').trans
      ⟨And.right,fun h => ⟨(hQ B').mpr ⟨map.1.1.output_mem_of_pairMember bb,bd⟩,h⟩⟩).symm
  obtain_dep ⟨H,hH⟩ := rp_family_exists_l kp D' Y Y
  have constant x (hx : M.mem x Y) : ∃ f, M.mem f H ∧ Rs_const_d D' x f := by
    obtain_dep ⟨f,B,hf,hB,ff,fs⟩ := sc_constant_l Z hw yt my th dY hx
    exact ⟨f,(hH f).mpr ⟨hf,ff.mono_target_l (yt B hB)⟩,fun s hs => (fs s x).mpr ⟨hs,rfl⟩⟩
  obtain_dep ⟨z,r,E,W,mod⟩ := rp_model_exists_l I Z v.base (fun f hf => ((hH f).mp hf).2)
    ((constant a aY).imp fun _ h => h.1) S
  obtain_dep ⟨i,ei,ci⟩ := rs_constant_embedding_l Z hw yt my th sy dY hQ v hH mod
  obtain_dep ⟨K,j,hK,ks,ej,lift⟩ := rs_copy_embedding_l Z hw xt yt mx my map theory sx sy dd field hQ ultra v
    read family hH source mod
  obtain_dep ⟨A,aY',as⟩ := (th.algebra_l I kp yt my).pair a a aY aY
  have aA : M.mem a A := (as a).mpr (.inl rfl)
  have aV := (hv A).mpr ⟨(hQ A).mpr ⟨aY',fun s hs => ((as s).mp hs).elim (fun h => h ▸ ha) (fun h => h ▸ ha)⟩,aA⟩
  have value {f B x} (fr : Rd_entry_d f B r) (ax : Rd_entry_d a x f) : Rd_entry_d x B i := by
    have hfun := mod.map.functions f (mod.map.projection.input_mem_of_pairMember fr)
    have hx := (hfun.bound_l ax).2
    obtain_dep ⟨g,hg,gx⟩ := constant x hx
    obtain_dep ⟨B',_,gr⟩ := mod.map.projection.2.2 g hg
    have eq := (rp_kernel_l I Z.1 v.base mod.map fr gr).mpr ⟨A,aV,fun s hs => by
      have es := ((as s).mp hs).elim id id
      subst s
      exact ⟨x,hx,ax,gx a ha⟩⟩
    exact (ci x B).mpr ⟨hx,g,hg,gx,eq.symm ▸ gr⟩
  have onto B (hB : M.mem B E) : ∃ x, M.mem x Y ∧ Rd_entry_d x B i := by
    obtain_dep ⟨f,fr⟩ := (mod.map.range B).mp hB
    obtain_dep ⟨x,hx,ax⟩ := (mod.map.functions f (mod.map.projection.input_mem_of_pairMember fr)).2.1 a ha
    exact ⟨x,hx,value fr ax⟩
  obtain_dep ⟨k,bj,inv⟩ := ZF.exists_inverseBijectionWithPairs Z I ⟨ei.1,onto⟩
  have ek : Smap_d I ω z d E Y k := smap_of_iso_l I Z hw mod.code my.1 bj
    (fun x y a b xa yb => (ei.relation_l I Z hw my.1 mod.code ((inv x a).mp xa) ((inv y b).mp yb)).symm)
  obtain_dep ⟨e,elem,comp⟩ := smap_comp_l I Z ej ek
  refine ⟨e,elem,fun f F B x ff fB ax => ?_⟩
  have fK := (ks f F).mpr ⟨source.map.projection.input_mem_of_pairMember fB,ff⟩
  obtain_dep ⟨B',_,fr⟩ := mod.map.projection.2.2 F (hK.output_mem_of_pairMember fK)
  exact (comp B x).mpr ⟨source.map.projection.output_mem_of_pairMember fB,B',lift f F B B' fK fB fr,
    (inv B' x).mpr (value fr ax)⟩

end YesMetaZFC.SetTheory.LargeCardinal
end _merged_1_MeasuredComponent
