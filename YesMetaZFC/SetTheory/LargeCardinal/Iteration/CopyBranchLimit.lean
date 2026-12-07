import YesMetaZFC.SetTheory.LargeCardinal.Iteration.NiceReturn
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.BranchVectorDescent
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.BranchDescentReflect
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.CopyContinuum
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.EmbeddingSetImage

/-! # 同枝的复制极限与原极限的整层因子 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

private set_predicate Ic_branch_leg_d / ic_branch_leg_m (H P i f) in M using Z.1 :=
  ⟪∃ X A π z W α g, ic_at_sat_l(H,i,X,A,π,z,W,α) ∧
    rd_entry0_sat_l(i,g,P) ∧ it_comp_sat_l(π,g,f)⟫

/-- 同一枝的两个实际锥，以及原枝到背景根秩段像的整层因子。 -/
noncomputable def Ic_branch_limit_d (ω T Q G H Q' G' o A π α B : M.Domain) : Prop :=
    It_wf_branch_d Z ω ω T Q G B ∧
    ∃ d₁ N₁ R₁ P₁ d₂ N₂ R₂ P₂ A₂ α₂ a₂ S₂ σ,
      Smem_d I d₁ N₁ R₁ ∧ M.TransitiveSet N₁ ∧ It_cone_d I ω B Q G d₁ N₁ R₁ P₁ ∧
      Smem_d I d₂ N₂ R₂ ∧ M.TransitiveSet N₂ ∧ It_cone_d I ω B Q' G' d₂ N₂ R₂ P₂ ∧
      M.mem A₂ N₂ ∧ Vr_d N₂ α₂ A₂ ∧ Smem_d I a₂ A₂ S₂ ∧ Smap_d I ω d₁ a₂ N₁ A₂ σ ∧
      (∀ g, Rd_entry_d o g P₂ → Rd_entry_d A A₂ g ∧ Rd_entry_d α α₂ g ∧
        ∃ a S l, Smem_d I a A S ∧ M.IsRestrictionOf I l g A ∧ Smap_d I ω a a₂ A A₂ l) ∧
      (∀ i X₀ A₀ π₀ z₀ W₀ α₀ f g x y t, Ic_at_d H i X₀ A₀ π₀ z₀ W₀ α₀ →
        Rd_entry_d i f P₁ → Rd_entry_d i g P₂ → Rd_entry_d x y f → Rd_entry_d x t π₀ →
        ∀ v, Rd_entry_d t v g → Rd_entry_d y v σ) ∧
      (∀ v, M.mem v A₂ ↔ ∃ i f a, Rd_entry_d i f P₂ ∧ Rd_entry_d a v f ∧
        ∃ X₀ A₀ π₀ z₀ W₀ α₀, Ic_at_d H i X₀ A₀ π₀ z₀ W₀ α₀ ∧ M.mem a A₀) ∧
      (∀ d N R P f g, It_cone_d I ω B Q G d N R P → Rd_entry_d o f P → Rd_entry_d o g P₂ →
        ∃ k, Smap_d I ω d a₂ N A₂ k ∧
          ∀ x y t v, Rd_entry_d x y f → Rd_entry_d x t π → Rd_entry_d t v g → Rd_entry_d y v k)

/-- 同一背景复制枝的良基性给出原枝良基性。原枝极限到背景极限的因子
    精确落在根秩段的像内，每个有限阶段的秩段像也在该层中。 -/
theorem Ic_history_d.branch_limit_l {ω c T Q G E L H Q' G' o X A π z W α B : M.Domain}
    (tree : It_tree_d Z ω c ω T Q G E) (hist : Ic_history_d Z ω T Q G E L ω H T Q' G')
    (ho : ∀ a, ¬ M.mem a o) (first : Ic_at_d H o X A π z W α)
    (good : It_wf_branch_d Z ω ω T Q' G' B) :
    Ic_branch_limit_d Z ω T Q G H Q' G' o A π α B := by
  let hw := tree.omega
  obtain_dep ⟨branch,L₂,D₂,p₂,H₂,V₂,q₂,c₂,C₂,S₂',_,sys₂,el₂,lim₂,mdl₂,wf₂⟩ := good
  obtain_dep ⟨n,hn₀,hn⟩ := hw.1.1
  obtain_dep ⟨i,hi,_⟩ := branch.cofinal n hn
  have hbo := branch.down o i (tree.diagram.order.root_l Z ho i (branch.subset i hi)) hi
  obtain_dep ⟨c₀,hc,hz,row⟩ := hist.row_l Z first
  obtain_dep ⟨R,S,W₀,a,K,K',mx,ma,mW,ep,full,hA,rank,_,map⟩ := row
  let root₂ := it_source_mem_l Z mW full.source
  obtain_dep ⟨d₂,N₂,R₂,P₂,_,_,cone₂,src₂,m₂,t₂,_,_,_,_,_,_⟩ :=
    it_limit_model_l Z hist.diagram branch.subset sys₂ el₂ lim₂ mdl₂ wf₂ hbo hz mW.1 root₂
  obtain_dep ⟨N₂',R₂',K₂,m₂',ep₂⟩ := src₂.mem_l Z ⟨N₂,R₂,m₂,t₂⟩
  obtain_dep ⟨eN,eR⟩ := smdl_unique_l I m₂'.1 m₂.1
  subst N₂' R₂'
  obtain ⟨g₀,hg₀⟩ := (cone₂.domain o).mp hbo
  have g₀map := cone₂.elementary o g₀ z W W₀ hg₀ hz mW.1
  obtain_dep ⟨A₂,aN,ag₀⟩ := g₀map.1.1.2.2 A hA
  have αW : M.mem α W := by
    obtain_dep ⟨_,_,_,hF,cert⟩ := rank
    exact sc_function_domain_mem_l Z hw full.source.transitive mW full.source.theory hF (cert A hA).2.1
  obtain_dep ⟨α₂,_,αg₀⟩ := g₀map.1.1.2.2 α αW
  have rank₂ := (g₀map.hierarchy_l Z hw full.source.transitive t₂ mW m₂ αg₀ ag₀).mp rank
  obtain_dep ⟨x,hx⟩ := ma.1.2.1
  obtain_dep ⟨y,hy,xy⟩ := g₀map.1.1.2.2 x (full.source.transitive A hA x hx)
  have yA : M.mem y A₂ := ((m₂.2 y A₂).mp
    ((g₀map.relation_l I Z hw mW.1 m₂.1 xy ag₀).mp
      ((mW.2 x A).mpr ⟨full.source.transitive A hA x hx,hA,hx⟩))).2.2
  obtain_dep ⟨a₂,S₂,ma₂⟩ := smdl_membership_l I Z ⟨y,yA⟩
  -- 每个上方腿在该阶段的秩段上限制到同一个根秩段像。
  have stage {i Xᵢ Aᵢ πᵢ zᵢ Wᵢ αᵢ g} (atᵢ : Ic_at_d H i Xᵢ Aᵢ πᵢ zᵢ Wᵢ αᵢ)
      (hg : Rd_entry_d i g P₂) : ∃ cᵢ Rᵢ aᵢ Sᵢ p,
      Rd_entry_d i cᵢ Q ∧ Smdl_d I cᵢ Xᵢ Rᵢ ∧ Smap_d I ω cᵢ aᵢ Xᵢ Aᵢ πᵢ ∧
      Smem_d I aᵢ Aᵢ Sᵢ ∧ Rd_entry_d Aᵢ A₂ g ∧
      M.IsRestrictionOf I p g Aᵢ ∧ Smap_d I ω aᵢ a₂ Aᵢ A₂ p := by
    obtain_dep ⟨cᵢ,hcᵢ,hzᵢ,row⟩ := hist.row_l Z atᵢ
    obtain_dep ⟨Rᵢ,Sᵢ,WᵢR,aᵢ,_,_,mxᵢ,maᵢ,mwᵢ,_,epᵢ,aW,_,_,πmap⟩ := row
    have hωi : M.mem i ω := branch.subset i ((cone₂.domain i).mpr ⟨g,hg⟩)
    obtain_dep ⟨j,hj⟩ := hist.diagram.map_l Z (tree.diagram.order.root_l Z ho i hωi)
    have cut := hist.cuts o i X A π z W α Xᵢ Aᵢ πᵢ zᵢ Wᵢ αᵢ j first atᵢ hj
    have gm := cone₂.elementary i g zᵢ Wᵢ WᵢR hg hzᵢ mwᵢ.1
    obtain_dep ⟨v,_,av⟩ := gm.1.1.2.2 Aᵢ aW
    have vA := g₀map.1.1.1.2 A v A₂ (cone₂.commute o i j g₀ g hj hg₀ hg A Aᵢ v cut av) ag₀
    have haᵢ := vA ▸ av
    obtain_dep ⟨p,res,elem⟩ := ep_set_restriction_l Z epᵢ.source ep₂ mwᵢ m₂ gm maᵢ.1 ma₂.1 haᵢ
      (ep_set_membership_l Z epᵢ.source ep₂ mwᵢ m₂ gm maᵢ ma₂ haᵢ)
    exact_pack ⟨cᵢ,Rᵢ,aᵢ,Sᵢ,p,hcᵢ,mxᵢ,πmap,maᵢ,haᵢ,res,elem⟩
  have compose {i Xᵢ Aᵢ πᵢ zᵢ Wᵢ αᵢ g} (atᵢ : Ic_at_d H i Xᵢ Aᵢ πᵢ zᵢ Wᵢ αᵢ)
      (hg : Rd_entry_d i g P₂) : ∃ f cᵢ Rᵢ, Rd_entry_d i cᵢ Q ∧ Smdl_d I cᵢ Xᵢ Rᵢ ∧
      Smap_d I ω cᵢ a₂ Xᵢ A₂ f ∧ It_comp_d πᵢ g f := by
    obtain_dep ⟨cᵢ,Rᵢ,aᵢ,Sᵢ,p,hcᵢ,mxᵢ,pm,maᵢ,_,res,elem⟩ := stage atᵢ hg
    obtain_dep ⟨f,fe,values⟩ := it_comp_elementary_l Z pm elem
    refine_pack ⟨f,cᵢ,Rᵢ,hcᵢ,mxᵢ,fe,fe.1.1.1.1,fun x v => ?_⟩
    exact (values.2 x v).trans ⟨fun ⟨t,xt,tv⟩ => ⟨t,xt,((res.2 t v).mp tv).2⟩,
      fun ⟨t,xt,tv⟩ => ⟨t,xt,(res.2 t v).mpr ⟨pm.1.1.output_mem_of_pairMember xt,tv⟩⟩⟩
  let ρ : Env M 2 := ⟨Fin.cases H (fun _ => P₂),fun _ => H⟩
  let φ : BinarySchema 2 := { code := closedₛ ic_branch_leg_m (.bound 2) (.bound 3) (.bound 1) .newest }
  have sat i f : φ.denote ρ i f ↔ Ic_branch_leg_d H P₂ i f := by
    exact readₛ ic_branch_leg_sat_l Z ..
  have total i (hi : M.mem i B) : ∃ f, φ.denote ρ i f := by
    obtain_dep ⟨_,Xᵢ,Aᵢ,πᵢ,zᵢ,Wᵢ,αᵢ,atᵢ,_⟩ := hist.at_l Z (branch.subset i hi)
    obtain_dep ⟨g,hg⟩ := (cone₂.domain i).mp hi
    obtain_dep ⟨f,_,_,_,_,_,cmp⟩ := compose atᵢ hg
    exact ⟨f,(sat i f).mpr ⟨Xᵢ,Aᵢ,πᵢ,zᵢ,Wᵢ,αᵢ,g,atᵢ,hg,cmp⟩⟩
  have unique i f f' (hf : φ.denote ρ i f) (hf' : φ.denote ρ i f') : f = f' := by
    obtain_dep ⟨_,_,_,_,_,_,g,atᵢ,hg,h⟩ := (sat i f).mp hf
    obtain_dep ⟨_,_,_,_,_,_,g',atᵢ',hg',h'⟩ := (sat i f').mp hf'
    obtain_dep ⟨_,_,eq,_,_,_⟩ := atᵢ.unique_l (ZF.modelsKP Z) hist.function atᵢ'
    exact h.unique_l Z.1 ((cone₂.function.2 i g' g hg' hg) ▸ eq.symm ▸ h')
  obtain_dep ⟨J,js⟩ := ZF.exists_functionalImage Z φ ρ B total unique
  obtain_dep ⟨P',fn,spec⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ total (fun i _ f g => unique i f g)
    (fun i f hi hf => (js f).mpr ⟨i,hi,hf⟩)
  have values i f : Rd_entry_d i f P' ↔ M.mem i B ∧ Ic_branch_leg_d H P₂ i f :=
    (spec i f).trans (and_congr_right fun _ => sat i f)
  have typed i f (hit : Rd_entry_d i f P') : ∀ c X R, Rd_entry_d i c Q → Smdl_d I c X R → Smap_d I ω c a₂ X A₂ f := by
    intro c X R hc mx
    obtain_dep ⟨_,Y,A,π,z,W,α,g,here,hg,h⟩ := (values i f).mp hit
    obtain_dep ⟨f',c',R',hc',mx',map',comp'⟩ := compose here hg
    have ec := tree.diagram.model_function.2 i c' c hc' hc
    subst c'
    obtain ⟨rfl,rfl⟩ := smdl_unique_l I mx' mx
    exact (h.unique_l Z.1 comp').symm ▸ map'
  have commute i j f u v (edge : It_map_d G i j f) (hu : Rd_entry_d i u P') (hv : Rd_entry_d j v P') :
      ∀ x y a, Rd_entry_d x y f → Rd_entry_d y a v → Rd_entry_d x a u := by
    intro x y a xy ya
    obtain_dep ⟨_,X,A,π,z,W,α,g,here,hg,comp⟩ := (values i u).mp hu
    obtain_dep ⟨_,Y,D,σ,t,V,β,k,there,hk,comp'⟩ := (values j v).mp hv
    obtain_dep ⟨ci,hci,hz,row⟩ := hist.row_l Z here
    obtain_dep ⟨cj,hcj,ht,row'⟩ := hist.row_l Z there
    obtain_dep ⟨R,S,Rw,b,K,J,mx,ma,mW,ep,w,aW,_,_,pm⟩ := row
    obtain_dep ⟨R',_,Rv,_,_,_,my,_,mV,_,_,_,_,_,sm⟩ := row'
    obtain_dep ⟨l,hl⟩ := hist.diagram.map_l Z (tree.diagram.map_bound_l Z edge)
    have fg := hist.diagram.elementary i j l z W Rw t V Rv hl hz ht mW.1 mV.1
    obtain_dep ⟨y',yy,ya'⟩ := (comp'.2 y a).mp ya
    have lower := tree.diagram.elementary i j f ci X R cj Y R' edge hci hcj mx my
    obtain_dep ⟨x',hx',xx⟩ := pm.1.1.2.2 x (lower.1.1.input_mem_of_pairMember xy)
    obtain_dep ⟨z',_,xz⟩ := fg.1.1.2.2 x' (w.source.transitive A aW x' hx')
    have zz := hist.squares i j X A π z W α Y D σ t V β f l here there edge hl x x' y z' xx xy xz
    have eq := sm.1.1.1.2 y z' y' zz yy
    exact (comp.2 x a).mpr ⟨x',xx,cone₂.commute i j l g k hl hg hk x' z' a xz (eq.symm ▸ ya')⟩
  have maps : It_embedding_d I ω B Q G a₂ A₂ S₂ P' :=
    ⟨ma₂.1,fn.1,fn.2.1,fun i f c X R hit hc mx => typed i f hit c X R hc mx,commute⟩
  obtain_dep ⟨L₁,D₁,p₁,H₁,V₁,q₁,d₁,N₁,R₁,P₁,σ,sys₁,lim₁,m₁,cone₁,⟨K₁,ep₁⟩,mapσ,project,factor,ls₁,wf₁⟩ :=
    it_embedding_limit_l Z hw tree.diagram branch hbo hc (tree.sources o c₀ hc) ma₂ maps
  have elem := sys₁.elementary_l Z hw tree.diagram branch.subset ls₁
  have tn₁ := ep₁.transitive
  refine_pack ⟨⟨branch,L₁,D₁,p₁,H₁,V₁,q₁,d₁,N₁,R₁,ls₁,sys₁,elem,lim₁,m₁.1,wf₁⟩,
    d₁,N₁,R₁,P₁,d₂,N₂,R₂,P₂,A₂,α₂,a₂,S₂,σ,m₁,tn₁,cone₁,m₂,t₂,cone₂,aN,rank₂,ma₂,mapσ,?_,?_,?_,?_⟩
  · intro g hg
    have eq := cone₂.function.2 o g₀ g hg₀ hg
    obtain_dep ⟨_,_,a,S,l,_,_,_,sm,_,cut,ml⟩ := stage first hg
    exact_pack ⟨eq ▸ ag₀,eq ▸ αg₀,a,S,l,sm,cut,ml⟩
  · intro i Xᵢ Aᵢ πᵢ zᵢ Wᵢ αᵢ f g x y t atᵢ hf hg xy xt v tv
    obtain_dep ⟨l,_,_,_,_,_,cmp⟩ := compose atᵢ hg
    have entry := (values i l).mpr ⟨(cone₂.domain i).mpr ⟨g,hg⟩,Xᵢ,Aᵢ,πᵢ,zᵢ,Wᵢ,αᵢ,g,atᵢ,hg,cmp⟩
    obtain_dep ⟨u,xu,uv⟩ := ((factor i l f entry hf).2 x v).mp ((cmp.2 x v).mpr ⟨t,xt,tv⟩)
    obtain_dep ⟨a,X,S,hc,m⟩ := tree.diagram.model_l Z (branch.subset i ((cone₁.domain i).mpr ⟨f,hf⟩))
    exact (cone₁.elementary i f a X S hf hc m).1.1.1.2 x u y xu xy ▸ uv
  · intro v
    constructor
    · intro hv
      obtain_dep ⟨i,f,a,hf,av⟩ := cone₂.cover v (t₂ A₂ aN v hv)
      obtain_dep ⟨_,X₀,A₀,π₀,z₀,W₀,α₀,here,_⟩ := hist.at_l Z (branch.subset i ((cone₂.domain i).mpr ⟨f,hf⟩))
      obtain_dep ⟨_,_,_,_,p,_,_,_,ma,cut,res,rp⟩ := stage here hf
      obtain_dep ⟨_,_,hz,row⟩ := hist.row_l Z here
      obtain_dep ⟨_,_,R,_,_,_,_,_,mW,_,_,_,_,_,_⟩ := row
      have j := cone₂.elementary i f z₀ W₀ R hf hz mW.1
      exact_pack ⟨i,f,a,hf,av,X₀,A₀,π₀,z₀,W₀,α₀,here,
        ((mW.2 a A₀).mp ((j.relation_l I Z hw mW.1 m₂.1 av cut).mpr
          ((m₂.2 v A₂).mpr ⟨t₂ A₂ aN v hv,aN,hv⟩))).2.2⟩
    · rintro ⟨i,f,a,hf,av,X₀,A₀,π₀,z₀,W₀,α₀,here,ha⟩
      obtain_dep ⟨_,_,_,_,p,_,_,_,_,_,res,rp⟩ := stage here hf
      exact rp.1.1.output_mem_of_pairMember ((res.2 a v).mpr ⟨ha,av⟩)
  · -- 吸收构造给出的指定极限沿同一根图因子化。
    intro d N V P f g cone hf hg
    obtain_dep ⟨p,_,_,_,_,_,comp⟩ := compose first hg
    have hp := (values o p).mpr ⟨hbo,X,A,π,z,W,α,g,first,hg,comp⟩
    obtain_dep ⟨j,hj⟩ := (cone₁.domain o).mp hbo
    have returned : It_return_at_d Z ω o T Q G a₂ A₂ p B :=
      ⟨L₁,D₁,p₁,H₁,V₁,q₁,d₁,N₁,R₁,P₁,σ,branch,sys₁,lim₁,m₁,cone₁,⟨K₁,ep₁⟩,mapσ,project,
        j,hj,factor o p j hp hj,ls₁,wf₁⟩
    obtain_dep ⟨k,map,law⟩ := returned.factor_l Z hw tree.diagram cone hf
    refine ⟨k,map,fun x y t v xy xt tv => ?_⟩
    obtain_dep ⟨u,xu,uv⟩ := (law.2 x v).mp ((comp.2 x v).mpr ⟨t,xt,tv⟩)
    have jf := cone.elementary o f c₀ X R hf hc mx
    exact jf.1.1.1.2 x u y xu xy ▸ uv

/-- 根秩层容纳全部坏枝的编号、逐点下降向量及其实际序数秩。 -/
structure Ic_rank_budget_d (ω P τ η W : M.Domain) : Prop where
  power : M.IsPowerSetOf P ω
  cardinal : M.IsCardinalOf I τ P
  rank : V_d I η W
  regular : M.IsRegularCardinal I η
  omega : M.mem ω η
  continuum_lt : M.mem τ η
  closed : Ec_closed_d τ W
  cover : ∃ κ Pκ μ, M.IsInfiniteCardinal I ω κ ∧ M.mem τ κ ∧ M.IsPowerSetOf Pκ κ ∧
    M.IsInfiniteCardinal I ω μ ∧ M.IsCardinalOf I μ Pκ ∧ M.IsHartogsNumber I η μ

theorem ic_rank_budget_l (CM : M.Models ZFC) {ω P τ D : M.Domain}
    (hw : M.IsOmega ω) (power : M.IsPowerSetOf P ω) (card : M.IsCardinalOf I τ P) (h : M.mem τ D) :
    ∃ η W, Ic_rank_budget_d Z ω P τ η W ∧ M.mem D W := by
  obtain_dep ⟨κ,Pκ,μ,η,W,kinf,τκ,powκ,minf,mc,har,reg,wη,rW,dW⟩ :=
    it_vector_rank_cover_l Z CM hw card.1.1 h
  have τW := v_transitive_l I rW D dW τ h
  have τη := ZF.v_ordinal_height_l Z rW card.1.1 τW
  have close := ec_closed_rank_l Z reg τη rW
  exact ⟨η,W,⟨power,card,rW,reg,wη,τη,close,κ,Pκ,μ,kinf,τκ,powκ,minf,mc,har⟩,dW⟩

/-- 固定复制历史上的序数下降检验、良基枝与同枝极限因子。 -/
noncomputable def Ic_rank_analysis_d (ω T Q G H Q' G' o A π α z W η : M.Domain) : Prop :=
    ∃ E' L',
      It_pnice_d Z ω z ω T Q' G' E' L' ∧ It_desc_table_d Z ω T Q' G' ∧
      (∃ P τ B θ U C, M.IsPowerSetOf P ω ∧ M.IsCardinalOf I τ P ∧ M.mem B W ∧
        It_desc_vectors_d Z ω T Q' G' B θ U C ∧
        (∀ i X A π z W α, M.mem i ω → Ic_at_d H i X A π z W α → Ec_closed_d τ W) ∧
        (∀ i u c X R, Rd_entry_d i u U → Rd_entry_d i c Q' → Smem_d I c X R →
          ∃ D f, KPair_d M u D f ∧ M.mem f X) ∧
        (∀ i j u v D E₀ f h g, M.mem i j → It_map_d G' i j g →
          Rd_entry_d i u U → Rd_entry_d j v U → KPair_d M u D f → KPair_d M v E₀ h →
          Rd_entry_d D D g ∧ M.MemberSubset E₀ D ∧
          ∃ f' A', Rd_entry_d f f' g ∧ Fn0_d D A' f' ∧
            ∀ b a, Rd_entry_d b a h → ∃ x, Rd_entry_d b x f' ∧ M.mem a x) ∧
        ∃ γ, M.mem γ η ∧ M.mem γ W ∧ M.IsOrdinal γ ∧
          ∀ i, M.mem i ω → ∃ g γ', It_map_d G' o i g ∧ Rd_entry_d γ γ' g ∧ M.IsOrdinal γ' ∧
            ∀ u A f b x, Rd_entry_d i u U → KPair_d M u A f → Rd_entry_d b x f → M.mem x γ') ∧
      (∀ i j f, It_map_d G' i j f → It_ord_cofinal_d Q' i j f) ∧
      (∃ b, It_wf_branch_d Z ω ω T Q' G' b) ∧
      ∀ b, It_wf_branch_d Z ω ω T Q' G' b → Ic_branch_limit_d Z ω T Q G H Q' G' o A π α b

/-- 从已有复制的各秩段读出坏枝的逐结点序数下降。只用根秩的正则性。 -/
theorem Ic_history_d.rank_descents_l (CM : M.Models ZFC)
    {ω c T Q G E L H Q' G' o X A π α z W η : M.Domain}
    (tree : It_tree_d Z ω c ω T Q G E)
    (hist : Ic_history_d Z ω T Q G E L ω H T Q' G')
    (first : Ic_at_d H o X A π z W α)
    (levels : ∀ i ρ, Rd_entry_d i ρ L ↔ ∃ p κ F, Rd_entry_d i p E ∧ It_payload_d p κ ρ F)
    (ho : ∀ x, ¬ M.mem x o) (reg : M.IsRegularCardinal I η) (wη : M.mem ω η)
    (rW : V_d I η W) :
    ∃ E' L', It_pnice_d Z ω z ω T Q' G' E' L' ∧ It_desc_table_d Z ω T Q' G' ∧
      (∀ i j f, It_map_d G' i j f → It_ord_cofinal_d Q' i j f) ∧
      ∀ i c, Rd_entry_d i c Q' → ∃ X R K, Smem_d I c X R ∧ Ic_model_d Z ω ω K X R ∧
        ∀ x, M.mem x X → ∃ a, M.mem a X ∧ It_rank_at_d X x a := by
  let J := kp_pair_l (ZF.modelsKP Z)
  obtain_dep ⟨E',L',nice,_⟩ := hist.nice_l Z tree levels ho first
  obtain_dep ⟨_,_,hz,root⟩ := hist.row_l Z first
  obtain_dep ⟨_,_,S₀,_,_,_,_,_,mW,_,_,_,_,_,_⟩ := root
  obtain_dep ⟨o₀,zero,ow⟩ := tree.omega.1.1
  have model i c (hc : Rd_entry_d i c Q') : ∃ X R K, Smem_d J c X R ∧ Ic_model_d Z ω ω K X R ∧
      (∀ x, M.mem x X → ∃ a, M.mem a X ∧ It_rank_at_d X x a) ∧
      ∀ a, M.mem a X → M.IsOrdinal a → ∃ U f, M.mem U X ∧ M.mem f X ∧ It_tail_run_d ω a o₀ U f := by
    have hi := (hist.diagram.model_domain i).mpr ⟨c,hc⟩
    obtain_dep ⟨_,_,_,_,u,U,_,_,_,hu,atᵢ⟩ := hist.at_l Z hi
    obtain_dep ⟨_,_,R,_,_,K,_,_,mU,_,full,_,_,_,_⟩ := atᵢ
    obtain_dep ⟨j,hj⟩ := hist.diagram.map_l Z (tree.diagram.order.root_l Z ho i hi)
    have em := hist.diagram.elementary o i j z W S₀ u U R hj hz hu mW.1 mU.1
    have tr := full.source.transitive
    have ranks := it_rank_cover_image_l Z tree.omega reg.isLimitOrdinal rW mW mU tr em
    have tails := it_tail_run_image_l Z tree.omega zero ow reg wη rW mW mU tr em
    exact_pack ⟨U,R,K,hist.diagram.model_function.2 i u c hu hc ▸ mU,full,ranks,tails⟩
  have bad := it_bad_branch_table_l CM tree.omega hist.diagram (fun i c hc => by
    obtain_dep ⟨X,R,_,m,_,_⟩ := model i c hc
    exact ⟨X,R,m⟩)
  have ordinals := bad.ordinal_l CM tree.omega hist.diagram (fun i c hc => by
    obtain_dep ⟨X,R,_,m,work,ranks,_⟩ := model i c hc
    exact_pack ⟨X,R,m,work.source.transitive,work.source.theory,ranks⟩)
  have cofinal := nice.tree.ordinal_cofinal_l Z (fun i c hc => by
    obtain_dep ⟨X,R,K,m,work,ranks,_⟩ := model i c hc
    exact_pack ⟨X,R,K,m,work,ranks⟩)
  have descents := ordinals.normalize_l CM tree.omega zero ow hist.diagram (fun i c hc => by
    obtain_dep ⟨X,R,_,m,work,_,tail⟩ := model i c hc
    exact_pack ⟨X,R,m,work.source.transitive,work.source.omega_mem,tail⟩) cofinal
  exact_pack ⟨E',L',nice,descents,cofinal,fun i c hc => by
    obtain_dep ⟨X,R,K,m,work,ranks,_⟩ := model i c hc
    exact ⟨X,R,K,m,work,ranks⟩⟩

/-- 直接在给定复制历史上排除所有共尾枝都坏的情形。整个论证在同一个根秩层内完成。 -/
theorem Ic_history_d.rank_analysis_l (CM : M.Models ZFC)
    {ω c T Q G E L H Q' G' o X A π α z W P τ η : M.Domain}
    (tree : It_tree_d Z ω c ω T Q G E)
    (hist : Ic_history_d Z ω T Q G E L ω H T Q' G')
    (first : Ic_at_d H o X A π z W α)
    (levels : ∀ i ρ, Rd_entry_d i ρ L ↔ ∃ p κ F, Rd_entry_d i p E ∧ It_payload_d p κ ρ F)
    (ho : ∀ x, ¬ M.mem x o) (budget : Ic_rank_budget_d Z ω P τ η W) :
    Ic_rank_analysis_d Z ω T Q G H Q' G' o A π α z W η := by
  let J := kp_pair_l (ZF.modelsKP Z)
  obtain_dep ⟨power,pc,rW,reg,wη,_,τclose,κ,Pκ,μ,kinf,τκ,powκ,minf,mc,har⟩ := budget
  have Peq := pc.2.symm Z J
  have size : M.CardinalLessOrEqual J P τ := Peq.elim fun f hf => ⟨f,hf.1⟩
  have ww := ZF.v_ordinal_mem_l J Z rW wη
  have tW := v_relation_mem_l J rW reg.isLimitOrdinal ww (F := T) (fun p hp => by
    obtain_dep ⟨i,j,ij⟩ := tree.diagram.order.relation p hp
    have h := tree.diagram.order.bound i j ⟨p,ij,hp⟩
    exact ⟨i,h.1,j,h.2,ij⟩)
  obtain_dep ⟨E',L',nice,descents,cofinal,model⟩ := hist.rank_descents_l Z CM tree first levels ho reg wη rW
  obtain_dep ⟨_,_,hz,root⟩ := hist.row_l Z first
  obtain_dep ⟨_,_,_,_,_,_,_,_,mW,_,workW,_,_,_,_⟩ := root
  obtain_dep ⟨B₀,θ,U,C,vectors⟩ := descents.vectors_l Z CM
  have closed i X A π z W α hi row :=
    (hist.continuum_l Z CM tree ho first τclose power pc i X A π z W α hi row).1
  have sub b (hb : M.mem b B₀) := ((vectors.bad b).mp hb).1.subset
  obtain_dep ⟨a,ai⟩ := ZF.exists_inclusionInjection Z J (fun b hb => (power b).mpr (sub b hb))
  obtain_dep ⟨b,bi⟩ := Peq
  have bW₀ := τclose.small_set_l Z tree.omega workW.source.omega_mem workW.source.transitive mW workW.source.theory
    (ZF.exists_compositionInjection Z J ai bi.1) (fun b hb => τclose.real_l Z workW.source mW power size (sub b hb))
  have node i c X R (ic : Rd_entry_d i c Q') (m : Smem_d J c X R) :
      ∃ K, Ep_source_d J ω ω K X R ∧ Ec_closed_d τ X := by
    have iw := (hist.diagram.model_domain i).mpr ⟨c,ic⟩
    obtain_dep ⟨_,X₀,A₀,π₀,z₀,W₀,α₀,here,_,iz,row⟩ := hist.at_l Z iw
    have zc := hist.diagram.model_function.2 i z₀ c iz ic
    subst z₀
    obtain_dep ⟨_,_,S₁,_,_,K,_,_,m₁,_,work,_,_,_,_⟩ := row
    obtain ⟨rfl,rfl⟩ := smdl_unique_l J m₁.1 m.1
    exact ⟨K,work.source,closed i X₀ A₀ π₀ c W₀ α₀ iw here⟩
  have capture i u c X R (iu : Rd_entry_d i u U) (ic : Rd_entry_d i c Q') (m : Smem_d J c X R) :
      ∃ D f, KPair_d M u D f ∧ M.mem f X := by
    obtain_dep ⟨_,src,cl⟩ := node i c X R ic m
    obtain_dep ⟨D,f,p,_,_,fX⟩ := vectors.capture_l Z CM hist.diagram ic m src cl power size iu
    exact ⟨D,f,p,fX⟩
  obtain_dep ⟨γ,γη,γW,oγ,bounds⟩ := vectors.bound_l Z CM hist.diagram tree.omega ho hz mW reg wη rW cofinal
    (fun i c ic => by
      obtain_dep ⟨X,R,_,m,s,ranks⟩ := model i c ic
      exact ⟨X,R,m,s.source.transitive,ranks⟩) capture
  refine_pack ⟨E',L',nice,
    descents,⟨P,τ,B₀,θ,U,C,power,pc,bW₀,vectors,closed,capture,?_,γ,γη,γW,oγ,bounds⟩,
    cofinal,?_,fun _ => hist.branch_limit_l Z tree ho first⟩
  · intro i j u v D₀ E₀ f h g ij hg iu jv pu pv
    have ib := (hist.diagram.map_bound_l Z hg)
    obtain_dep ⟨c,ic⟩ := (hist.diagram.model_domain i).mp (hist.diagram.order.bound i j ib).1
    obtain_dep ⟨d,jd⟩ := (hist.diagram.model_domain j).mp (hist.diagram.order.bound i j ib).2
    obtain_dep ⟨X,R,_,mx,_,_⟩ := model i c ic
    obtain_dep ⟨Y,S,_,my,ty,_⟩ := model j d jd
    obtain_dep ⟨_,src,cl⟩ := node i c X R ic mx
    obtain_dep ⟨D₁,f₁,pu₁,fX⟩ := capture i u c X R iu ic mx
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pu pu₁
    obtain_dep ⟨dd,sub,f',A',_,_,ff,fn,lt⟩ := vectors.transport_l Z hist.diagram ic jd mx my
      ty.source.transitive src cl power size ij hg iu jv pu pv fX
    exact_pack ⟨dd,sub,f',A',ff,fn,lt⟩
  · apply Classical.byContradiction
    intro no
    have branch b : M.mem b B₀ ↔ It_branch_d ω T b :=
      (vectors.bad b).trans ⟨And.left,fun h => ⟨h,fun good => no ⟨b,good⟩⟩⟩
    obtain_dep ⟨t,ti⟩ := ZF.exists_inclusionInjection Z J (kinf.1.1.transitive.memberSubset τκ)
    obtain_dep ⟨r,ri⟩ := ZF.exists_compositionInjection Z J ai bi.1
    obtain_dep ⟨V,R,θ,F,vW,hRW,θW,fW,cs,rs,ord,fn,strict⟩ :=
      it_vector_rank_mem_l Z CM tree.omega hist.diagram.order branch kinf powκ minf mc har
      reg rW workW.source.omega_mem bW₀ γη (ZF.exists_compositionInjection Z J ri ti)
    obtain ⟨M₀,drop⟩ := it_vector_descent_l Z CM vectors hist.diagram workW.source mW hz τclose power size
      tW bW₀ vW hRW θW fW ord fn cs rs strict
      (fun i c ic => by
        obtain_dep ⟨X,R,_,m,_,_⟩ := model i c ic
        obtain_dep ⟨K,s,cl⟩ := node i c X R ic m
        exact_pack ⟨X,R,K,m,s,cl⟩) bounds
    exact it_pnice_no_ordinal_descent_l Z CM nice ho workW.source mW rW
      (fun i c ic => by
        obtain_dep ⟨X,R,K,m,s,_⟩ := model i c ic
        exact ⟨X,R,K,m,s⟩) drop

/-- 可自由抬高根秩的实际复制。 -/
noncomputable def Ic_rank_copy_d (ω X A π α T Q G E o D : M.Domain) : Prop :=
    ∃ η W z L H Q' G', M.mem D W ∧ M.mem T W ∧ M.mem α η ∧ M.IsRegularCardinal I η ∧ V_d I η W ∧
      Ic_history_d Z ω T Q G E L ω H T Q' G' ∧ Ic_at_d H o X A π z W α ∧
      Ic_rank_analysis_d Z ω T Q G H Q' G' o A π α z W η

/-- 从原可复制树及指定秩层的根嵌入构造实际复制历史。
    工作高度可在任意指定地面对象以上选取。 -/
theorem It_copyable_d.rank_copy_l (CM : M.Models ZFC)
    {ω c X R o α A a S π T Q G E D : M.Domain}
    (tree : It_tree_d (ZFC.models_zf_l CM) ω c ω T Q G E)
    (copy : It_copyable_d (ZFC.models_zf_l CM) ω c T Q G E)
    (mx : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) c X R)
    (ma : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) a A S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω c a X A π)
    (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) α A)
    (lim : M.IsLimitOrdinal α) (ho : ∀ x, ¬ M.mem x o) :
    Ic_rank_copy_d (ZFC.models_zf_l CM) ω X A π α T Q G E o D := by
  let Z := ZFC.models_zf_l CM
  let J := kp_pair_l (ZF.modelsKP Z)
  obtain_dep ⟨P,power⟩ := ZF.exists_powerSet Z ω
  obtain ⟨τ,pc⟩ := ZFC.cardinal_rep_l J CM P
  obtain_dep ⟨B,_,members⟩ := ZF.finite_params_l J Z tree.omega (fun i : Fin 5 => [D,A,α,τ,T].get i)
  obtain_dep ⟨η,W,budget,bW⟩ := ic_rank_budget_l Z CM tree.omega power pc ((members τ).mpr ⟨3,rfl⟩)
  have reg := budget.regular
  have wη := budget.omega
  have rW := budget.rank
  have own (i : Fin 5) := v_transitive_l J rW B bW ([D,A,α,τ,T].get i) ((members _).mpr ⟨i,rfl⟩)
  have αη := ZF.v_ordinal_height_l Z rW lim.1 (own 2)
  obtain_dep ⟨B',F',bW',fW',read,_⟩ := vr_source_l Z rW reg.isLimitOrdinal αη rank
  have relative : Vr_d W α A := ⟨B',F',bW',fW',fun t _ => read t⟩
  obtain_dep ⟨z,row⟩ := ic_initial_row_l CM (tree.sources o c (tree.root o ho)) mx ma map wη reg rW (own 1) relative lim
  obtain_dep ⟨L,_,levels,build⟩ := copy
  obtain_dep ⟨H,Q',G',hist,first⟩ := build o X A π z W α ho row
  exact_pack ⟨η,W,z,L,H,Q',G',own 0,own 4,αη,reg,rW,hist,first,
    hist.rank_analysis_l Z CM tree first levels ho budget⟩

end YesMetaZFC.SetTheory.LargeCardinal
