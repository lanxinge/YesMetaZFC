import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalSupportPrefixMap
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalSupportSeed

/-! # 原项给出的实际序数阶段及同一过渡图 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate Nm_stage_value_d / nm_stage_value_m (q j t x) in M :=
  ⟪∃ b, esp_entry(t,b,q) ∧ esp_entry(b,x,j)⟫

noncomputable def Nm_stage_d (ω ℓ U G D q j Y d K : M.Domain) : Prop :=
  ∃ A Q E C T c, (∀ t, M.mem t A ↔ Nm_term_d Z ω ℓ G t) ∧
    (∀ t u, Rd_entry_d t u Q ↔ M.mem t A ∧ M.mem u A ∧ ∃ H, M.mem H U ∧ Nm_edge_d Z H t u) ∧
    (∀ t u, Rd_entry_d t u E ↔ M.mem t A ∧ M.mem u A ∧ Nm_cmp_d Z U D t u) ∧
    Nm_quotient_d Z A Q E q C T ∧ Smdl_d I c C T ∧ Nm_finite_elem_d Z ω ℓ q C T ∧
    M.TransitiveSet Y ∧ Smem_d I d Y K ∧ M.IsSetBijectionFromTo I j C Y ∧ Smap_d I ω c d C Y j

/-- 从同一个原关系取前缀并坍塌，保留实际的项投影及有限分量图。 -/
theorem nm_stage_realize_l (hZFC : M.Models ZFC)
    {ω κ i ℓ U S G X c R D A Q E q C T : M.Domain}
    (hw : M.IsOmega ω) (hκ : M.IsOrdinal κ) (wκ : M.mem ω κ) (oi : M.IsOrdinal i) (le : M.MemberSubset i ℓ)
    (measure : Nm_measure_d κ U) (space : Fseq_space_d I ω κ S) (funs : M.IsFunctionSpace I G S X)
    (xt : M.TransitiveSet X) (source : Smem_d I c X R) (diag : ∀ x y, Rd_entry_d x y D ↔ M.mem x X ∧ x = y)
    (terms : ∀ t, M.mem t A ↔ Nm_term_d Z ω ℓ G t)
    (edge : ∀ t u, Rd_entry_d t u Q ↔ M.mem t A ∧ M.mem u A ∧ ∃ H, M.mem H U ∧ Nm_edge_d Z H t u)
    (quot : Nm_quotient_d Z A Q E q C T) : ∃ q j Y d K, Nm_stage_d Z ω i U G D q j Y d K := by
  obtain_dep ⟨A₀,Q₀,E₀,q₀,C₀,T₀,c₀,terms₀,edge₀,eqv₀,quot₀,model₀,finite⟩ :=
    nm_prefix_realize_l Z hZFC hw hκ wκ oi le measure space funs source diag terms edge quot
  obtain_dep ⟨Y,j,ty,bj,atom⟩ := nm_quotient_collapse_l hZFC hw hκ wκ oi measure space funs xt terms₀ edge₀ diag eqv₀ quot₀
  obtain_dep ⟨x,hx⟩ := model₀.2.1
  obtain_dep ⟨y,hy,_⟩ := bj.1.1.2.2 x hx
  obtain_dep ⟨d,K,mem⟩ := smdl_membership_l I Z ⟨y,hy⟩
  have element := smap_of_iso_l I Z hw model₀ mem.1 bj (fun a b x y ax by₀ =>
    (atom a b x y ax by₀).trans ⟨fun h => (mem.2 x y).mpr
      ⟨bj.1.1.output_mem_of_pairMember ax,bj.1.1.output_mem_of_pairMember by₀,h⟩,fun h => ((mem.2 x y).mp h).2.2⟩)
  exact_pack ⟨q₀,j,Y,d,K,A₀,Q₀,E₀,C₀,T₀,c₀,terms₀,edge₀,eqv₀,quot₀,model₀,finite,ty,mem,bj,element⟩

/-- 过渡把一个原项在早晚两个传递模型中的值对应起来。 -/
theorem nm_stage_map_l {ω i ℓ U G D q j Y d K p l Z₀ b R : M.Domain}
    (hw : M.IsOmega ω) (le : M.MemberSubset i ℓ)
    (old : Nm_stage_d Z ω i U G D q j Y d K) (new : Nm_stage_d Z ω ℓ U G D p l Z₀ b R) :
    ∃ k, Smap_d I ω d b Y Z₀ k ∧
      ∀ t x y, Nm_stage_value_d q j t x → Nm_stage_value_d p l t y → Rd_entry_d x y k := by
  obtain_dep ⟨A,Q,E,C,T,c,terms,edge,eqv,quot,model,fin,_,mem,bj,jj⟩ := old
  obtain_dep ⟨A',Q',E',C',T',c',terms',edge',eqv',quot',model',fin',_,mem',bl,jl⟩ := new
  obtain_dep ⟨g,eg,read⟩ := nm_prefix_elementary_l Z hw le terms terms' edge edge' eqv eqv' quot quot' model model' fin fin'
  obtain_dep ⟨j₀,bi,inv⟩ := ZF.exists_inverseBijectionWithPairs Z I bj
  have elem := smap_of_iso_l I Z hw mem.1 model bi (fun a b x y ax by₀ =>
    (jj.relation_l I Z hw model mem.1 ((inv a x).mp ax) ((inv b y).mp by₀)).symm)
  obtain_dep ⟨f,ef,cf⟩ := smap_comp_l I Z elem eg
  obtain_dep ⟨k,ek,ck⟩ := smap_comp_l I Z ef jl
  refine ⟨k,ek,fun t x y ⟨a,ta,ax⟩ ⟨b,tb,by₀⟩ => ?_⟩
  have hx := bj.1.1.output_mem_of_pairMember ax
  exact (ck x y).mpr ⟨hx,b,(cf x b).mpr ⟨hx,a,(inv x a).mpr ax,(read a b).mpr ⟨t,ta,tb⟩⟩,by₀⟩

/-- 指定有限支撑的约化幂沿原项取值直接进入真实的整个阶段。 -/
theorem nm_stage_chart_l {ω κ ℓ U S G X c R D q j Y d K A n e P W : M.Domain}
    (hw : M.IsOmega ω) (hκ : M.IsOrdinal κ) (wκ : M.mem ω κ) (hℓ : M.IsOrdinal ℓ)
    (measure : Nm_measure_d κ U) (space : Fseq_space_d I ω κ S) (funs : M.IsFunctionSpace I G S X)
    (source : Smem_d I c X R) (diag : ∀ x y, Rd_entry_d x y D ↔ M.mem x X ∧ x = y)
    (stage : Nm_stage_d Z ω ℓ U G D q j Y d K) (hn : M.mem n ω)
    (be : M.IsSetBijectionFromTo I e n A) (inc : M.IsIncreasingOrdinalSequence I e n) (aℓ : M.MemberSubset A ℓ)
    (full : ∀ z, M.mem z P ↔ Fn0_d n κ z) (pow : Nm_power_d Z n P U W) :
    ∃ F c₀ p C T k, M.IsFunctionSpace I F P X ∧ Rp_model_d I P X W R c₀ F p C T ∧ Smap_d I ω c₀ d C Y k ∧
      (∀ t f b y, Nm_term_d Z ω ℓ G t → Nm_supported_d A t → Rd_entry_d f b p →
        (∀ z x, Rd_entry_d z x f ↔ M.mem z P ∧ Nm_component_d κ A e t z x) →
        (Rd_entry_d b y k ↔ Nm_stage_value_d q j t y)) ∧
      ∀ y, (∃ b, Rd_entry_d b y k) ↔ ∃ t, Nm_stage_value_d q j t y ∧ Nm_supported_d A t := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨A₀,Q,E,C₀,T₀,c',terms,edge,eqv,quot,model,finite,_,_,bj,jj⟩ := stage
  obtain_dep ⟨x,hx⟩ := source.1.2.1
  obtain_dep ⟨F,ff⟩ := ZF.exists_functionSpace Z I P X
  obtain_dep ⟨f,fg,_⟩ := ZF.exists_constantFunction Z I (source := P) hx
  have ultra := nm_power_ultra_l Z hw hκ wκ measure hn full pow
  obtain_dep ⟨c₀,p,C,T,localModel⟩ := rp_model_exists_l I Z ultra.1.base_l
    (fun f hf => fn0_of_function_l kp ((ff f).mp hf)) ⟨f,(ff f).mpr fg⟩ R
  obtain_dep ⟨l,el,read,range⟩ := nm_component_cone_l Z hw hκ wκ hℓ measure space funs source hn be inc aℓ full pow ff
    localModel terms edge diag eqv quot model finite
  obtain_dep ⟨k,ek,ck⟩ := smap_comp_l I Z el jj
  refine_pack ⟨F,c₀,p,C,T,k,ff,localModel,ek,?_,?_⟩
  · intro t f b y tt ht fb rep
    constructor
    · intro by₀
      obtain_dep ⟨_,a,ba,ay⟩ := (ck b y).mp by₀
      obtain_dep ⟨a',_,ta⟩ := quot.projection.function.2.1 t ((terms t).mpr tt)
      have ba' := (read b a').mpr ⟨f,t,fb,ta,ht,rep⟩
      exact ⟨a,el.1.1.1.2 b a' a ba' ba ▸ ta,ay⟩
    · rintro ⟨a,ta,ay⟩
      exact (ck b y).mpr ⟨localModel.map.projection.output_mem_of_pairMember fb,a,
        (read b a).mpr ⟨f,t,fb,ta,ht,rep⟩,ay⟩
  · intro y
    constructor
    · rintro ⟨b,by₀⟩
      obtain_dep ⟨_,a,ba,ay⟩ := (ck b y).mp by₀
      obtain_dep ⟨t,ta,ht⟩ := (range a).mp ⟨b,ba⟩
      exact ⟨t,⟨a,ta,ay⟩,ht⟩
    · rintro ⟨t,⟨a,ta,ay⟩,ht⟩
      obtain_dep ⟨b,ba⟩ := (range a).mpr ⟨t,ta,ht⟩
      exact ⟨b,(ck b y).mpr ⟨el.1.1.input_mem_of_pairMember ba,a,ba,ay⟩⟩

/-- 空支撑的常值嵌入进入整个实际阶段，任意空支撑代表都给出同一取值。 -/
theorem nm_stage_ground_l (hZFC : M.Models ZFC)
    {ω κ ℓ U S G X c R D q j Y d K : M.Domain}
    (hw : M.IsOmega ω) (hκ : M.IsOrdinal κ) (wκ : M.mem ω κ) (hℓ : M.IsOrdinal ℓ)
    (measure : Nm_measure_d κ U) (space : Fseq_space_d I ω κ S) (funs : M.IsFunctionSpace I G S X)
    (source : Smem_d I c X R) (diag : ∀ x y, Rd_entry_d x y D ↔ M.mem x X ∧ x = y)
    (stage : Nm_stage_d Z ω ℓ U G D q j Y d K) :
    ∃ a, Smap_d I ω c d X Y a ∧ ∀ x t y, M.mem x X → Nm_term_d Z ω ℓ G t → Nm_ground_term_d S x t →
      (Rd_entry_d x y a ↔ Nm_stage_value_d q j t y) := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨o,empty,ho⟩ := hw.1.1
  obtain_dep ⟨e,be⟩ := ZF.exists_identityBijection Z I o
  have inc : M.IsIncreasingOrdinalSequence I e o := ⟨⟨⟨Structure.IsOrdinal.of_no_members empty,be.1.1.1,be.1.1.2.1⟩,
    fun i hi => (empty i hi).elim⟩,fun i hi => (empty i hi).elim⟩
  obtain_dep ⟨P,hP⟩ := ZF.exists_functionSpace Z I o κ
  have full v := (hP v).trans ⟨fn0_of_function_l kp,fn0_function_l kp⟩
  obtain_dep ⟨V,pow⟩ := nm_power_exists_l Z (n := o) (D := P) (U := U)
  obtain_dep ⟨G₀,c₀,p,C,T,k,ff,model,elem,read,_⟩ := nm_stage_chart_l Z hw hκ wκ hℓ measure space funs source diag
    stage ho be inc (fun x hx => (empty x hx).elim) full pow
  obtain_dep ⟨b,eb,cb⟩ := rp_full_diagonal_l hZFC hw (nm_power_ultra_l Z hw hκ wκ measure ho full pow) source.1 model ff
  obtain_dep ⟨a,ea,ca⟩ := smap_comp_l I Z eb elem
  refine ⟨a,ea,fun x t y hx ht gt => ?_⟩
  obtain_dep ⟨f,hf,cf,tf⟩ := nm_component_ground_rep_l Z space funs ht be full gt
  obtain_dep ⟨F,hF,fF⟩ := model.map.projection.2.2 f ((ff f).mpr hf)
  have xb := (cb x F).mpr ⟨hx,f,(ff f).mpr hf,cf,fF⟩
  refine (ca x y).trans ⟨?_,?_⟩
  · rintro ⟨_,E,xE,Ey⟩
    have eq := eb.1.1.1.2 x E F xE xb
    exact (read t f F y ht gt.supports_l fF tf).mp (eq ▸ Ey)
  · intro ty
    exact ⟨hx,F,xb,(read t f F y ht gt.supports_l fF tf).mpr ty⟩

end YesMetaZFC.SetTheory.LargeCardinal
