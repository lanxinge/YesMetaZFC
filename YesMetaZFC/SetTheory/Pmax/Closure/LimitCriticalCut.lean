import YesMetaZFC.SetTheory.Pmax.Closure.InitialGlue
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.BranchTail
import YesMetaZFC.SetTheory.Card.CountableUnion
import YesMetaZFC.SetTheory.Card.OrdinalImage

/-! # 同时迭代的原始极限中，临界初段是先前高度的精确上确界 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

private set_predicate Cl_limit_ord_value_d / cl_limit_ord_value_m (P H x t) in M using (Extensional M) :=
  ⟪∃ i f k, rd_entry0_sat_l(i,f,P) ∧ rd_entry0_sat_l(i,k,H) ∧ t ∈ k ∧ rd_entry0_sat_l(t,x,f)⟫

/-- 线性阶段图的整个指标集是实际分支。 -/
theorem cl_linear_branch_l {α T : M.Domain} (ext : Extensional M) (order : It_order_d α T)
    (lin : ∀ i j, M.mem j α → M.mem i j → Rd_entry_d i j T) : It_branch_d α T α := by
  refine ⟨fun _ h => h,?_,fun i j ij _ => (order.bound i j ij).1,fun i hi => ⟨i,hi,.inl rfl⟩⟩
  intro i j hi hj
  rcases order.ordinal.wellOrder.linear.compare i hi j hj with eq | lt | gt
  · have ee := ext.eq_of_same_members i j eq
    exact .inl (ee.symm ▸ order.refl j hj)
  · exact .inl (lin i j hj lt)
  · exact .inr (lin j i hi gt)

/-- 在实际原始极限锥中，临界初段的每个点来自某行临界点以下固定的序数。
    共同后继上的函数性和初等性给出实际坍塌图，尚未使用整行的良基性。 -/
theorem cl_limit_critical_cut_l {ω α T Q G H d X R P : M.Domain}
    (hw : M.IsOmega ω) (ne : ∃ i, M.mem i α)
    (diag : It_diagram_d I ω α T Q G)
    (lin : ∀ i j, M.mem j α → M.mem i j → Rd_entry_d i j T)
    (src : ∀ i c, Rd_entry_d i c Q → ∃ W S, M.TransitiveSet W ∧ Smem_d I c W S)
    (cone : It_cone_d I ω α Q G d X R P) (dom : M.IsDomainOf I α H)
    (height : ∀ i k c W S, Rd_entry_d i k H → Rd_entry_d i c Q → Smem_d I c W S →
      M.IsOrdinal k ∧ M.mem k W)
    (move : ∀ i l g k h, It_map_d G i l g → Rd_entry_d i k H → Rd_entry_d l h H → Rd_entry_d k h g)
    (fix : ∀ i l g k, It_map_d G i l g → Rd_entry_d i k H →
      ∀ x, M.mem x k → Rd_entry_d x x g) :
    ∃ m B Θ e, M.mem m X ∧
      (∀ i k f, Rd_entry_d i k H → Rd_entry_d i f P → Rd_entry_d k m f) ∧
      (∀ x, M.mem x B ↔ M.mem x X ∧ Rd_entry_d x m R) ∧ Cl_initial_d B X R ∧
      (∀ t, M.mem t Θ ↔ ∃ i k, Rd_entry_d i k H ∧ M.mem t k) ∧ M.IsOrdinal Θ ∧
      Wc_iso_d B R Θ e ∧
      ∀ x t, Rd_entry_d x t e ↔
        ∃ i f k, Rd_entry_d i f P ∧ Rd_entry_d i k H ∧ M.mem t k ∧ Rd_entry_d t x f := by
  have row i (hi : M.mem i α) : ∃ c W S, Rd_entry_d i c Q ∧ M.TransitiveSet W ∧ Smem_d I c W S := by
    obtain_dep ⟨c,ic⟩ := (diag.model_domain i).mp hi
    obtain_dep ⟨W,S,tr,sm⟩ := src i c ic
    exact_pack ⟨c,W,S,ic,tr,sm⟩
  have later i l (hi : M.mem i α) (hl : M.mem l α) :
      ∃ h, M.mem h α ∧ Rd_entry_d i h T ∧ Rd_entry_d l h T := by
    rcases diag.order.ordinal.wellOrder.linear.compare i hi l hl with eq | il | li
    · have eq := Z.1.eq_of_same_members i l eq
      exact ⟨l,hl,eq.symm ▸ diag.order.refl l hl,diag.order.refl l hl⟩
    · exact ⟨l,hl,lin i l hl il,diag.order.refl l hl⟩
    · exact ⟨i,hi,diag.order.refl i hi,lin l i hi li⟩
  have leg {i f} (if₀ : Rd_entry_d i f P) :
      ∃ c W S, Rd_entry_d i c Q ∧ M.TransitiveSet W ∧ ∃ sm : Smem_d I c W S, Smap_d I ω c d W X f := by
    obtain_dep ⟨c,W,S,ic,tr,sm⟩ := row i ((cone.domain i).mpr ⟨f,if₀⟩)
    exact_pack ⟨c,W,S,ic,tr,sm,cone.elementary i f c W S if₀ ic sm.1⟩
  have forward {i l f g k x y} (il : Rd_entry_d i l T) (if₀ : Rd_entry_d i f P)
      (lg : Rd_entry_d l g P) (ik : Rd_entry_d i k H) (xk : M.mem x k) (xy : Rd_entry_d x y f) :
      Rd_entry_d x y g := by
    obtain_dep ⟨h,ih⟩ := diag.map_l Z il
    obtain_dep ⟨c,W,S,ic,tr,sm,emb⟩ := leg lg
    obtain_dep ⟨d,V,Q',id,tv,mt,_⟩ := leg if₀
    have map := diag.elementary i l h d V Q' c W S ih id ic mt.1 sm.1
    have xx := fix i l h k ih ik x xk
    obtain_dep ⟨z,_,xz⟩ := emb.1.1.2.2 x (map.1.1.output_mem_of_pairMember xx)
    have eq := (cone.elementary i f d V Q' if₀ id mt.1).1.1.1.2 x z y
      (cone.commute i l h f g ih if₀ lg x x z xx xz) xy
    exact eq ▸ xz
  obtain ⟨i₀,hi₀⟩ := ne
  obtain ⟨k₀,ik₀⟩ := (dom i₀).mp hi₀
  obtain ⟨f₀,if₀⟩ := (cone.domain i₀).mp hi₀
  obtain_dep ⟨c₀,W₀,S₀,ic₀,tr₀,sm₀,em₀⟩ := leg if₀
  obtain ⟨ord₀,kW₀⟩ := height i₀ k₀ c₀ W₀ S₀ ik₀ ic₀ sm₀
  obtain_dep ⟨m,mx,km⟩ := em₀.1.1.2.2 k₀ kW₀
  have mark i k f (ik : Rd_entry_d i k H) (if₁ : Rd_entry_d i f P) : Rd_entry_d k m f := by
    obtain_dep ⟨l,hl,il₀,il⟩ := later i₀ i hi₀ ((dom i).mpr ⟨k,ik⟩)
    obtain_dep ⟨h,lh⟩ := (dom l).mp hl
    obtain_dep ⟨g,lg⟩ := (cone.domain l).mp hl
    obtain_dep ⟨u,iu⟩ := diag.map_l Z il₀
    obtain_dep ⟨v,iv⟩ := diag.map_l Z il
    obtain_dep ⟨c,W,S,lc,_,sm,emb⟩ := leg lg
    have kh := move i₀ l u k₀ h iu ik₀ lh
    obtain_dep ⟨m',_,hm'⟩ := emb.1.1.2.2 h (height l h c W S lh lc sm).2
    have eq := em₀.1.1.1.2 k₀ m' m (cone.commute i₀ l u f₀ g iu if₀ lg k₀ h m' kh hm') km
    exact cone.commute i l v f g iv if₁ lg k h m (move i l v k h iv ik lh) (eq ▸ hm')
  let ψ : UnarySchema 2 := {code := closedₛ rd_entry0_m .newest (.bound 1) (.bound 2)}
  obtain_dep ⟨B,cut⟩ := ZF.separation_exists_d Z ψ ⟨Fin.cases m (fun _ => R),fun _ => m⟩ X
  have below x : M.mem x B ↔ M.mem x X ∧ Rd_entry_d x m R :=
    (cut x).trans (and_congr_right fun _ => readₛ rd_entry0_sat_l Z.1 ..)
  let L := smdl_structure_l I (R := S₀) sm₀.1.2.1
  let N := smdl_structure_l I (R := R) cone.model.2.1
  let a : L.Domain := ⟨k₀,kW₀⟩
  let b : N.Domain := ⟨m,mx⟩
  let ρ₀ : Env L 1 := ⟨fun _ => a,fun _ => a⟩
  let η₀ : Env N 1 := ⟨fun _ => b,fun _ => b⟩
  have tr : L.TransitiveSet a := fun x xa y yx =>
    (smem_member_l I sm₀.1 sm₀.2 y a).mpr (ord₀.transitive x.val
      ((smem_member_l I sm₀.1 sm₀.2 x a).mp xa) y.val ((smem_member_l I sm₀.1 sm₀.2 y x).mp yx))
  have out : N.TransitiveSet b := (Formula.satisfies_isTransitive_iff η₀ .newest).mp
    ((smap_source_l I Z hw sm₀.1 cone.model em₀ (Formula.isTransitive .newest)
      (Formula.isTransitive_freeClosed _ rfl) ρ₀ η₀ (fun _ => km)).mp
      ((Formula.satisfies_isTransitive_iff ρ₀ .newest).mpr tr))
  have init : Cl_initial_d B X R := ⟨fun x xb => ((below x).mp xb).1,fun x xb y yx rel =>
    (below y).mpr ⟨yx,out ⟨x,((below x).mp xb).1⟩ ((below x).mp xb).2 ⟨y,yx⟩ rel⟩⟩
  obtain_dep ⟨W,range⟩ := rd_fun_exists_l K .range H H H
  obtain ⟨Θ,union⟩ := KP.exists_union K W
  have bound t : M.mem t Θ ↔ ∃ i k, Rd_entry_d i k H ∧ M.mem t k := by
    refine (union t).trans ⟨?_,?_⟩
    · rintro ⟨k,kw,tk⟩
      obtain_dep ⟨i,ik⟩ := (range k).mp kw
      exact ⟨i,k,ik,tk⟩
    · rintro ⟨i,k,ik,tk⟩
      exact ⟨k,(range k).mpr ⟨i,ik⟩,tk⟩
  have ord {i k} (ik : Rd_entry_d i k H) : M.IsOrdinal k := by
    obtain_dep ⟨c,W,S,ic,_,sm⟩ := row i ((dom i).mpr ⟨k,ik⟩)
    exact (height i k c W S ik ic sm).1
  have oΘ : M.IsOrdinal Θ := KP.ordinal_of_transitive_l K
    (fun t ht x xt => by
      obtain_dep ⟨i,k,ik,tk⟩ := (bound t).mp ht
      exact (bound x).mpr ⟨i,k,ik,(ord ik).transitive t tk x xt⟩)
    (fun t ht => by obtain_dep ⟨i,k,ik,tk⟩ := (bound t).mp ht; exact (ord ik).mem tk)
  have comp {i f h x y} (if₀ : Rd_entry_d i f P) (hx : Rd_entry_d h x f) (hy : Rd_entry_d h y f) :
      x = y := by
    obtain_dep ⟨_,_,_,_,_,_,em⟩ := leg if₀
    exact em.1.1.1.2 h x y hx hy
  have point {i f s t x y} (if₀ : Rd_entry_d i f P) (sx : Rd_entry_d s x f) (ty : Rd_entry_d t y f) :
      (x = y ↔ s = t) ∧ (Rd_entry_d x y R ↔ M.mem s t) := by
    obtain_dep ⟨c,W,S,_,_,sm,em⟩ := leg if₀
    refine ⟨⟨fun eq => em.1.2 s t y (eq ▸ sx) ty,fun eq => comp if₀ (eq ▸ sx) ty⟩,?_⟩
    exact (em.relation_l I Z hw sm.1 cone.model sx ty).symm.trans
      ((sm.2 s t).trans (and_iff_right (em.1.1.input_mem_of_pairMember sx) |>.trans
        (and_iff_right (em.1.1.input_mem_of_pairMember ty))))
  have names x : M.mem x B ↔ ∃ t, Cl_limit_ord_value_d P H x t := by
    constructor
    · intro xb
      obtain_dep ⟨xx,xm⟩ := (below x).mp xb
      obtain_dep ⟨i,f,t,if₀,tx⟩ := cone.cover x xx
      obtain_dep ⟨k,ik⟩ := (dom i).mp ((cone.domain i).mpr ⟨f,if₀⟩)
      exact_pack ⟨t,i,f,k,if₀,ik,(point if₀ tx (mark i k f ik if₀)).2.mp xm,tx⟩
    · rintro ⟨t,i,f,k,if₀,ik,tk,tx⟩
      obtain_dep ⟨_,_,_,_,_,_,em⟩ := leg if₀
      exact (below x).mpr ⟨em.1.1.output_mem_of_pairMember tx,(point if₀ tx (mark i k f ik if₀)).2.mpr tk⟩
  have compare {x y s t} (xs : Cl_limit_ord_value_d P H x s) (yt : Cl_limit_ord_value_d P H y t) :
      (x = y ↔ s = t) ∧ (Rd_entry_d x y R ↔ M.mem s t) := by
    obtain_dep ⟨i,f,k,if₀,ik,sk,sx⟩ := xs
    obtain_dep ⟨j,g,h,jg,jh,th,ty⟩ := yt
    obtain_dep ⟨l,hl,il,jl⟩ := later i j ((dom i).mpr ⟨k,ik⟩) ((dom j).mpr ⟨h,jh⟩)
    obtain_dep ⟨b,lb⟩ := (cone.domain l).mp hl
    exact point lb (forward il if₀ lb ik sk sx) (forward jl jg lb jh th ty)
  let φ : BinarySchema 2 := {code := closedₛ cl_limit_ord_value_m (.bound 2) (.bound 3) (.bound 1) .newest}
  let ρ : Env M 2 := ⟨Fin.cases P (fun _ => H),fun _ => P⟩
  have sat x t : φ.denote ρ x t ↔ Cl_limit_ord_value_d P H x t := readₛ cl_limit_ord_value_sat_l Z.1 ..
  obtain_dep ⟨e,ef,read⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := B) (target := Θ)
    (fun x xb => by obtain_dep ⟨t,xt⟩ := (names x).mp xb; exact ⟨t,(sat x t).mpr xt⟩)
    (fun x _ s t xs xt => (compare ((sat x s).mp xs) ((sat x t).mp xt)).1.mp rfl)
    (fun x t _ xt => by
      obtain_dep ⟨i,f,k,_,ik,tk,_⟩ := (sat x t).mp xt
      exact (bound t).mpr ⟨i,k,ik,tk⟩)
  have read' x t : Rd_entry_d x t e ↔ Cl_limit_ord_value_d P H x t :=
    (read x t).trans ((and_congr_right fun _ => sat x t).trans
      (and_iff_right_of_imp fun h => (names x).mpr ⟨t,h⟩))
  refine_pack ⟨m,B,Θ,e,mx,mark,below,init,bound,oΘ,⟨oΘ.transitive,fn0_of_function_l K ef,?_,?_,?_⟩,read'⟩
  · intro t ht
    obtain_dep ⟨i,k,ik,tk⟩ := (bound t).mp ht
    obtain ⟨f,if₀⟩ := (cone.domain i).mp ((dom i).mpr ⟨k,ik⟩)
    obtain_dep ⟨c,W,S,ic,tr,sm,em⟩ := leg if₀
    have kw := (height i k c W S ik ic sm).2
    obtain_dep ⟨x,_,tx⟩ := em.1.1.2.2 t (tr k kw t tk)
    have xt : Cl_limit_ord_value_d P H x t := ⟨i,f,k,if₀,ik,tk,tx⟩
    exact ⟨x,(names x).mpr ⟨t,xt⟩,(read' x t).mpr xt⟩
  · intro x _ y _ t _ xt yt
    exact (compare ((read' x t).mp xt) ((read' y t).mp yt)).1.mpr rfl
  · intro x _ y _ s _ t _ xs yt
    exact (compare ((read' x s).mp xs) ((read' y t).mp yt)).2

/-- 从整个实际阶段图构造原始直极限和其中的临界初段。
    结点图直接限制原商投影，由同一次商计算得到精确的 (5.2)。 -/
theorem cl_simultaneous_limit_cut_l {ω α T Q G H : M.Domain}
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal α)
    (diag : It_diagram_d I ω α T Q G)
    (lin : ∀ i j, M.mem j α → M.mem i j → Rd_entry_d i j T)
    (src : ∀ i c, Rd_entry_d i c Q → ∃ W S, M.TransitiveSet W ∧ Smem_d I c W S)
    (dom : M.IsDomainOf I α H)
    (height : ∀ i k c W S, Rd_entry_d i k H → Rd_entry_d i c Q → Smem_d I c W S →
      M.IsOrdinal k ∧ M.mem k W)
    (move : ∀ i l g k h, It_map_d G i l g → Rd_entry_d i k H → Rd_entry_d l h H → Rd_entry_d k h g)
    (fix : ∀ i l g k, It_map_d G i l g → Rd_entry_d i k H →
      ∀ x, M.mem x k → Rd_entry_d x x g) :
    ∃ L A p S U q c X R P m B Θ e,
      It_system_d α L Q G A p S U ∧ Di_limit_d A p S U q X R ∧
      It_cone_d I ω α Q G c X R P ∧
      (∀ i f, Rd_entry_d i f P ↔ M.mem i α ∧ It_project_d q i f) ∧
      M.mem m X ∧ (∀ i k f, Rd_entry_d i k H → Rd_entry_d i f P → Rd_entry_d k m f) ∧
      (∀ x, M.mem x B ↔ M.mem x X ∧ Rd_entry_d x m R) ∧ Cl_initial_d B X R ∧
      (∀ t, M.mem t Θ ↔ ∃ i k, Rd_entry_d i k H ∧ M.mem t k) ∧ M.IsOrdinal Θ ∧
      Wc_iso_d B R Θ e ∧ ∀ x t, Rd_entry_d x t e ↔
        ∃ i f k, Rd_entry_d i f P ∧ Rd_entry_d i k H ∧ M.mem t k ∧ Rd_entry_d t x f := by
  have branch := cl_linear_branch_l Z.1 diag.order lin
  obtain_dep ⟨L,A,p,S,U,q,c,X,R,_,sys,elem,raw,mdl⟩ := it_branch_data_l Z hw diag branch lim.2.1
  obtain_dep ⟨f,ident,values⟩ := smap_identity_l I Z (X := X) (c := c) hw
  obtain_dep ⟨P,r,cone,fn,comp,read⟩ := it_limit_cone_l Z hw diag branch.subset sys elem raw mdl mdl ident
    (fun x xx => ⟨x,xx,(values x x).mpr ⟨xx,rfl⟩⟩)
  have rq a y : Rd_entry_d a y r ↔ Rd_entry_d a y q := (comp a y).trans ⟨fun ⟨_,t,at₀,ty⟩ =>
    ((values t y).mp ty).2 ▸ at₀,fun h =>
      let b := raw.projection.bound_l h
      ⟨b.1,y,h,(values y y).mpr ⟨b.2,rfl⟩⟩⟩
  have eq := fn.ext_l Z.1 raw.projection (fun a aa => by
    obtain_dep ⟨y,_,ay⟩ := fn.2.1 a aa
    exact ⟨y,ay,(rq a y).mp ay⟩)
  obtain_dep ⟨m,B,Θ,e,mx,mark,below,init,bound,ord,iso,readCut⟩ :=
    cl_limit_critical_cut_l Z hw lim.2.1 diag lin src cone dom height move fix
  exact_pack ⟨L,A,p,S,U,q,c,X,R,P,m,B,Θ,e,sys,raw,cone,eq ▸ read,mx,mark,below,init,bound,ord,iso,readCut⟩

variable (CM : M.Models ZFC)
local_alias "Z₀" => ZFC.models_zf_l CM
local_alias "K₀" => ZF.modelsKP Z₀
local_alias "I₀" => kp_pair_l K₀

/-- 可数阶段的临界并仍可数；在背景第一不可数序数处，实际严格递增的高度图迫使并等于背景高度。 -/
theorem cl_limit_height_bounds_l {ω Ω α H Θ : M.Domain}
    (hw : M.IsOmega ω) (hΩ : M.IsHartogsNumber I₀ Ω ω) (lim : M.IsLimitOrdinal α)
    (fn : M.IsSetFunction I₀ H) (dom : M.IsDomainOf I₀ α H)
    (small : ∀ i k, Rd_entry_d i k H → M.mem k Ω)
    (strict : ∀ i l k h, M.mem i l → Rd_entry_d i k H → Rd_entry_d l h H → M.mem k h)
    (ord : M.IsOrdinal Θ) (read : ∀ t, M.mem t Θ ↔ ∃ i k, Rd_entry_d i k H ∧ M.mem t k) :
    (M.mem α Ω → M.mem Θ Ω) ∧ (α = Ω → Θ = Ω) := by
  refine ⟨fun aΩ => ?_,fun hα => ?_⟩
  · obtain_dep ⟨W,range⟩ := rd_fun_exists_l K₀ .range H H H
    have onto : M.IsSetSurjectiveOnto I₀ H α W := by
      intro k kw
      obtain_dep ⟨i,ik⟩ := (range k).mp kw
      exact ⟨i,(dom i).mpr ⟨k,ik⟩,ik⟩
    have hf : M.IsSetFunctionFromTo I₀ H α W := ⟨fn,dom,fun i hi => by
      obtain_dep ⟨k,ik⟩ := (dom i).mp hi
      exact ⟨k,(range k).mpr ⟨i,ik⟩,ik⟩⟩
    have count := ZF.ordinal_image_bound_l I₀ Z₀ (hw.isOrdinal K₀) ((hΩ.2 α lim.1).mp aΩ) hf onto
    have union : M.IsUnionOf Θ W := fun t => (read t).trans ⟨fun ⟨i,k,ik,tk⟩ =>
      ⟨k,(range k).mpr ⟨i,ik⟩,tk⟩,fun ⟨k,kw,tk⟩ => by
        obtain_dep ⟨i,ik⟩ := (range k).mp kw
        exact ⟨i,k,ik,tk⟩⟩
    exact (hΩ.2 Θ ord).mpr (ZFC.countable_union_l I₀ CM hw count union (fun k kw => by
      obtain_dep ⟨i,ik⟩ := (range k).mp kw
      exact (hΩ.2 k (hΩ.1.mem (small i k ik))).mp (small i k ik)))
  · have into : M.MemberSubset Θ Ω := fun t ht => by
      obtain_dep ⟨i,k,ik,tk⟩ := (read t).mp ht
      exact hΩ.1.transitive k (small i k ik) t tk
    have inj : M.IsSetInjectionFromTo I₀ H α Θ := by
      refine ⟨⟨fn,dom,fun i hi => ?_⟩,fun i l k ik lk => ?_⟩
      · obtain_dep ⟨l,hl,il⟩ := lim.2.2 i hi
        obtain_dep ⟨k,ik⟩ := (dom i).mp hi
        obtain_dep ⟨h,lh⟩ := (dom l).mp hl
        exact ⟨k,(read k).mpr ⟨l,h,lh,strict i l k h il ik lh⟩,ik⟩
      · rcases lim.1.wellOrder.linear.compare i ((dom i).mpr ⟨k,ik⟩) l ((dom l).mpr ⟨k,lk⟩) with eq | il | li
        · exact Z₀.1.eq_of_same_members i l eq
        · exact (KP.mem_irrefl_d K₀ k (strict i l k k il ik lk)).elim
        · exact (KP.mem_irrefl_d K₀ k (strict l i k k li lk ik)).elim
    rcases ord.trichotomy Z₀.1 hΩ.1 (KP.difference_exists_d K₀) (KP.intersection_exists_d K₀ Θ Ω) with eq | lt | gt
    · exact Z₀.1.eq_of_same_members Θ Ω eq
    · obtain_dep ⟨f,ff⟩ := (hΩ.2 Θ ord).mp lt
      exact (hΩ.not_cardinalLessOrEqual K₀ (hα ▸ ZF.exists_compositionInjection Z₀ I₀ inj ff)).elim
    · exact (KP.mem_irrefl_d K₀ Ω (into Ω gt)).elim

end YesMetaZFC.SetTheory.Pmax
