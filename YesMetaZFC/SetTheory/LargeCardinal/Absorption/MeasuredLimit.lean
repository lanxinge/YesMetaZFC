import YesMetaZFC.SetTheory.LargeCardinal.Iteration.ReturnFactor
import YesMetaZFC.SetTheory.LargeCardinal.Absorption.MeasuredEdge

/-! # 成对返回列的秩段直接极限 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 两张返回图在同一目标中有相等的像时，两个传递载体由同一个塌缩识别。 -/
private theorem ab_rank_image_unique_l {ω c X R d U S e Y W b V T η τ B : M.Domain}
    (hw : M.IsOmega ω) (mx : Smem_d I c X R) (mu : Smem_d I d U S)
    (mv : Smem_d I e Y W) (my : Smem_d I b V T)
    (xt : M.TransitiveSet X) (bt : M.TransitiveSet B) (bU : M.MemberSubset B U)
    (low : Smap_d I ω c e X Y η) (high : Smap_d I ω d b U V τ)
    (same : ∀ y, (∃ x, Rd_entry_d x y η) ↔ ∃ x, M.mem x B ∧ Rd_entry_d x y τ) :
    B = X ∧ M.IsRestrictionOf I η τ X := by
  let kp := ZF.modelsKP Z
  let ρ : Env M 2 := ⟨Fin.cases τ (fun _ => η),fun _ => η⟩
  let φ : BinarySchema 2 := {code := closedₛ .existsE (.conj
    (rd_entry0_m (.bound 2) .newest (.bound 3)) (rd_entry0_m (.bound 1) .newest (.bound 4)))}
  have sat x y : φ.denote ρ x y ↔ ∃ z, Rd_entry_d x z τ ∧ Rd_entry_d y z η := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨f,hf,fs⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := B) (target := X)
    (fun x hx => by
      obtain_dep ⟨z,_,xz⟩ := high.1.1.2.2 x (bU x hx)
      obtain_dep ⟨y,yz⟩ := (same z).mpr ⟨x,hx,xz⟩
      exact ⟨y,(sat x y).mpr ⟨z,xz,yz⟩⟩)
    (fun x _ y y' hy hy' => by
      obtain_dep ⟨z,xz,yz⟩ := (sat x y).mp hy
      obtain_dep ⟨z',xz',yz'⟩ := (sat x y').mp hy'
      exact low.1.2 y y' z yz
        ((high.1.1.1.2 x z z' xz xz').symm ▸ yz'))
    (fun x y _ hy => ((sat x y).mp hy).elim fun _ h => low.1.1.input_mem_of_pairMember h.2)
  have read x y (xy : Rd_entry_d x y f) := (sat x y).mp ((fs x y).mp xy).2
  have inj x y z (xz : Rd_entry_d x z f) (yz : Rd_entry_d y z f) : x = y := by
    obtain_dep ⟨a,xa,za⟩ := read x z xz
    obtain_dep ⟨b,yb,zb⟩ := read y z yz
    exact high.1.2 x y a xa ((low.1.1.1.2 z a b za zb).symm ▸ yb)
  have onto y (hy : M.mem y X) : ∃ x, M.mem x B ∧ Rd_entry_d x y f := by
    obtain_dep ⟨v,_,yv⟩ := low.1.1.2.2 y hy
    obtain_dep ⟨x,hx,xv⟩ := (same v).mp ⟨y,yv⟩
    exact ⟨x,hx,(fs x y).mpr ⟨hx,(sat x y).mpr ⟨v,xv,yv⟩⟩⟩
  obtain_dep ⟨R₀,_,mB⟩ := wf_membership_l Z B
  have ef : Wc_iso_d B R₀ X f :=
    ⟨xt,fn0_of_function_l kp hf,onto,fun x _ y _ z _ => inj x y z,fun x hx y hy z hz w hw xz yw => by
      obtain_dep ⟨a,xa,za⟩ := read x z xz
      obtain_dep ⟨b,yb,wb⟩ := read y w yw
      exact (mB x y).trans ((and_iff_right hx).trans ((and_iff_right hy).trans
        ((high.member_l I Z ‹M.IsOmega ω› mu my xa yb).trans (low.member_l I Z ‹M.IsOmega ω› mx mv za wb).symm)))⟩
  obtain_dep ⟨g,gg,gs⟩ := fn0_identity_l kp B
  have eg : Wc_iso_d B R₀ B g := ⟨bt,gg,fun x hx => ⟨x,hx,(gs x x).mpr ⟨hx,rfl⟩⟩,
    fun x _ y _ z _ xz yz => ((gs x z).mp xz).2.trans ((gs y z).mp yz).2.symm,
    fun x hx y hy z _ w _ xz yw => by
      obtain rfl := ((gs x z).mp xz).2
      obtain rfl := ((gs y w).mp yw).2
      exact (mB x y).trans ((and_iff_right hx).trans (and_iff_right hy))⟩
  have eq := eg.unique_l Z ef
  subst B
  have fg := ef.graph_unique_l Z eg
  subst f
  have move x y (xy : Rd_entry_d x y η) : Rd_entry_d x y τ := by
    have hx := low.1.1.input_mem_of_pairMember xy
    obtain_dep ⟨z,xz,ez⟩ := read x x ((gs x x).mpr ⟨hx,rfl⟩)
    exact low.1.1.1.2 x z y ez xy ▸ xz
  refine ⟨rfl,low.1.1.1.1,fun x y => ⟨fun xy => ⟨low.1.1.input_mem_of_pairMember xy,move x y xy⟩,?_⟩⟩
  rintro ⟨hx,xy⟩
  obtain_dep ⟨z,_,xz⟩ := low.1.1.2.2 x hx
  exact high.1.1.1.2 x z y (move x z xz) xy ▸ xz

/-- 返回像唯一决定其传递载体和嵌入图。 -/
theorem nm_range_return_unique_l
    {ω H c X R d Y S e U T j k : M.Domain}
    (hw : M.IsOmega ω) (mx : Smem_d I c X R) (my : Smem_d I d Y S) (mu : Smem_d I e U T)
    (xt : M.TransitiveSet X) (yt : M.TransitiveSet Y)
    (left : Smap_d I ω c e X U j) (right : Smap_d I ω d e Y U k)
    (f : M.IsRangeOf I H j) (g : M.IsRangeOf I H k) :
    X = Y ∧ j = k := by
  have same z : (∃ x, Rd_entry_d x z j) ↔ ∃ x, M.mem x Y ∧ Rd_entry_d x z k :=
    (f z).symm.trans ((g z).trans (exists_congr fun x =>
      ⟨fun xz => ⟨right.1.1.input_mem_of_pairMember xz,xz⟩,And.right⟩))
  obtain_dep ⟨eq,cut⟩ := ab_rank_image_unique_l Z hw mx my mu mu xt yt (fun _ h => h) left right same
  subst Y
  exact ⟨rfl,left.1.1.1.1.eq_of_pairMember_iff Z.1 right.1.1.1.1
    (fun x z => (cut.2 x z).trans
      ⟨And.right,fun xz => ⟨right.1.1.input_mem_of_pairMember xz,xz⟩⟩)⟩

/-- 保留原关系树已经选出的低层直接极限。每行的原返回腿分解为
指定节点坍塌与高层返回腿；在极限处以两列代表的像识别同一个低秩段。 -/
theorem ab_paired_limit_l
    {ω α T Q G Q₀ G₀ B o b₀ e Y W e₀ V W₀ P₀ c X R L η : M.Domain}
    (hw : M.IsOmega ω) (tree₀ : It_diagram_d I ω α T Q₀ G₀)
    (branch : It_branch_d α T B) (ho : M.mem o B)
    (bb₀ : Rd_entry_d o b₀ Q₀) (src₀ : It_source_d Z ω b₀)
    (my : Smem_d I e Y W) (mv : Smem_d I e₀ V W₀)
    (mx : Smem_d I c X R) (xt : M.TransitiveSet X) (lc : It_cone_d I ω B Q G c X R L)
    (low : Smap_d I ω c e₀ X V η)
    (maps₀ : It_embedding_d I ω B Q₀ G₀ e Y W P₀)
    (rows : ∀ i, M.mem i B → ∃ A A' d U S l f g s,
      Rd_entry_d i d Q₀ ∧ Smem_d I d U S ∧ Rd_entry_d i l L ∧ Rd_entry_d i g P₀ ∧
      Rd_entry_d A' V g ∧ M.IsSetBijectionFromTo I s A A' ∧ It_comp_d l η f ∧ It_comp_d s g f)
    {X₀ U₀ S₀ : M.Domain}
    (m₀ : Smem_d I b₀ U₀ S₀) (t₀ : M.TransitiveSet U₀)
    (k u : (smdl_structure_l I (R := S₀) m₀.1.2.1).Domain)
    (rootRank : Vr_d U₀ k.val X₀) (measure : Nm_measure_d k u)
    {π₀ κ μ : M.Domain} (rootBack : Rd_entry_d o π₀ P₀) (rootCut : Rd_entry_d X₀ V π₀)
    (kk : Rd_entry_d k.val κ π₀) (uu : Rd_entry_d u.val μ π₀) :
    ∃ d U S τ, ∃ mu : Smem_d I d U S,
      M.TransitiveSet U ∧ M.mem X U ∧ Smap_d I ω d e U Y τ ∧
      M.IsRestrictionOf I η τ X ∧ Rd_entry_d X V τ ∧
    ∃ j, Smap_d I ω b₀ d U₀ U j ∧ It_comp_d j τ π₀ ∧
    ∃ k₁ u₁ : (smdl_structure_l I (R := S) mu.1.2.1).Domain,
      Rd_entry_d k₁.val κ τ ∧ Rd_entry_d u₁.val μ τ ∧ Vr_d U k₁.val X ∧ Nm_measure_d k₁ u₁ := by
  obtain_dep ⟨_,_,_,_,_,_,d,U,S,L₀,τ,_,_,mu,hc,⟨K₀,hS⟩,high,_,highLaw,_,_⟩ :=
    it_embedding_limit_l Z hw tree₀ branch ho bb₀ src₀ my maps₀
  have ut := hS.transitive
  obtain_dep ⟨l,ol⟩ := (hc.domain o).mp ho
  have el := hc.elementary o l b₀ U₀ S₀ ol bb₀ m₀.1
  obtain_dep ⟨K₁,kU,kl⟩ := el.1.1.2.2 k.val k.property
  obtain_dep ⟨U₁,uU,ul⟩ := el.1.1.2.2 u.val u.property
  have root := highLaw o π₀ l rootBack ol
  obtain_dep ⟨D,xl,dv⟩ := (root.2 X₀ V).mp rootCut
  have hD := el.1.1.output_mem_of_pairMember xl
  have rank := (el.hierarchy_l Z hw t₀ ut m₀ mu kl xl).mp rootRank
  have same y : (∃ x, Rd_entry_d x y η) ↔ ∃ x, M.mem x D ∧ Rd_entry_d x y τ := by
    constructor
    · rintro ⟨x,xy⟩
      obtain_dep ⟨i,s,z,is,zx⟩ := lc.cover x (low.1.1.input_mem_of_pairMember xy)
      have hi := (lc.domain i).mpr ⟨s,is⟩
      obtain_dep ⟨A,A',b,U₁,S₁,s₁,f,g,s₀,aq,mU,is₁,ig,av,bij,lowLaw,move⟩ := rows i hi
      have eq := lc.function.2 i s₁ s is₁ is
      subst s₁
      obtain_dep ⟨v,iv⟩ := (hc.domain i).mp hi
      have ev := hc.elementary i v b U₁ S₁ iv aq mU.1
      have zf := (lowLaw.2 z y).mpr ⟨x,zx,xy⟩
      obtain_dep ⟨z',zz,zg⟩ := (move.2 z y).mp zf
      obtain_dep ⟨u,zu,uy⟩ := ((highLaw i g v ig iv).2 z' y).mp zg
      obtain_dep ⟨w,Aw,wV⟩ := ((highLaw i g v ig iv).2 A' V).mp av
      have eq := high.1.2 w D V wV dv
      have zw := (ev.member_l I Z hw mU mu zu Aw).mp (bij.1.1.output_mem_of_pairMember zz)
      exact ⟨u,eq ▸ zw,uy⟩
    · rintro ⟨u,uD,uy⟩
      obtain_dep ⟨i,v,z,iv,zu⟩ := hc.cover u (ut D hD u uD)
      have hi := (hc.domain i).mpr ⟨v,iv⟩
      obtain_dep ⟨A,A',b,U₁,S₁,s,f,g,s₀,aq,mU,_,ig,av,bij,lowLaw,move⟩ := rows i hi
      have zg := ((highLaw i g v ig iv).2 z y).mpr ⟨u,zu,uy⟩
      have vy := (high.member_l I Z hw mu my uy dv).mp uD
      have zA := ((maps₀.elementary i g b U₁ S₁ ig aq mU.1).member_l I Z hw mU my zg av).mpr vy
      obtain_dep ⟨a,_,az⟩ := bij.2 z zA
      have af := (move.2 a y).mpr ⟨z,az,zg⟩
      obtain_dep ⟨x,_,xy⟩ := (lowLaw.2 a y).mp af
      exact ⟨x,xy⟩
  obtain_dep ⟨eq,cut⟩ := ab_rank_image_unique_l Z hw mx mu mv my xt (rank.transitive_l ut hD)
    (ut D hD) low high same
  subst D
  let k₁ : (smdl_structure_l I (R := S) mu.1.2.1).Domain := ⟨K₁,kU⟩
  let u₁ : (smdl_structure_l I (R := S) mu.1.2.1).Domain := ⟨U₁,uU⟩
  have nm := (nm_measure_map_l Z hw t₀ ut m₀ mu el (k' := k₁) (u' := u₁) kl ul).mp measure
  obtain_dep ⟨K,kK,Kκ⟩ := (root.2 _ _).mp kk
  obtain_dep ⟨U',uU',Uμ⟩ := (root.2 _ _).mp uu
  have ak : Rd_entry_d K₁ κ τ := el.1.1.1.2 _ _ _ kK kl ▸ Kκ
  have au : Rd_entry_d U₁ μ τ := el.1.1.1.2 _ _ _ uU' ul ▸ Uμ
  exact_pack ⟨d,U,S,τ,mu,ut,hD,high,cut,dv,l,el,root,k₁,u₁,ak,au,rank,nm⟩

end YesMetaZFC.SetTheory.LargeCardinal
