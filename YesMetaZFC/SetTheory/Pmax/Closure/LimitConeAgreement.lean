import YesMetaZFC.SetTheory.Pmax.Closure.LimitPairRows
import YesMetaZFC.SetTheory.Pmax.Closure.LimitCriticalCut

/-! # 传递极限之间的成员关系和逐阶段图一致性 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 在两份已经传递的极限之间，原成员截面的比较图逐点为恒等。
    因而大行的极限腿将旧小载体送到实际小极限，并在旧小行上等于小极限腿。 -/
theorem cl_transitive_pair_limit_l
    {ω α T N G N' G' A F c X R P d Y S P' : M.Domain}
    (hw : M.IsOmega ω) (ne : ∃ i, M.mem i α)
    (small : It_diagram_d I ω α T N G) (large : It_diagram_d I ω α T N' G')
    (branch : It_branch_d α T α) (pair : Il_pair_rows_d I α N G N' G' A F)
    (names : ∀ i c X R, Rd_entry_d i c N → Smdl_d I c X R → Rd_entry_d i X A)
    (idGraph : ∀ i X f x y, Rd_entry_d i X A → Rd_entry_d i f F →
      (Rd_entry_d x y f ↔ M.mem x X ∧ y = x))
    (rows : ∀ i c X R d Y S, Rd_entry_d i c N → Rd_entry_d i d N' →
      Smdl_d I c X R → Smdl_d I d Y S → M.TransitiveSet X ∧ M.TransitiveSet Y ∧ Smem_d I d Y S)
    (cone : It_cone_d I ω α N G c X R P) (cone' : It_cone_d I ω α N' G' d Y S P')
    (sx : Smem_d I c X R) (sy : Smem_d I d Y S) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y) :
    M.mem X Y ∧
      (∀ i C g, Rd_entry_d i C A → Rd_entry_d i g P' → Rd_entry_d C X g) ∧
      ∀ i f g x y, Rd_entry_d i f P → Rd_entry_d i g P' → Rd_entry_d x y f → Rd_entry_d x y g := by
  obtain_dep ⟨m,D,b,V,r,my,marks,cut,sub,bij,cmp,read⟩ :=
    il_pair_cones_l Z hw small large branch pair cone cone'
  have Dm : D = m := Z.1.eq_of_same_members D m (fun x => (cut x).trans
    ((sy.2 x m).trans ⟨fun h => h.2.2,fun h => ⟨ty m my x h,my,h⟩⟩))
  have trD : M.TransitiveSet D := by
    obtain_dep ⟨i,hi⟩ := ne
    obtain_dep ⟨j,A₀,R₀,ij,sm⟩ := small.model_l Z hi
    obtain_dep ⟨l,B₀,S₀,il,sm'⟩ := large.model_l Z hi
    obtain_dep ⟨g,ig⟩ := (cone'.domain i).mp hi
    obtain_dep ⟨ta,tb,sb⟩ := rows i j A₀ R₀ l B₀ S₀ ij il sm sm'
    have em := cone'.elementary i g l B₀ S₀ ig il sm'
    have move := smap_delta_l I Z hw tb ty sb sy em (n := 1)
      (Formula.forallMem .newest (Formula.subset .newest (.bound 1)))
      (by simp -implicitDefEqProofs) (.forallMem _ (.atom ..))
      ⟨fun _ => A₀,fun _ => A₀⟩ ⟨fun _ => m,fun _ => m⟩ (fun _ => marks i A₀ g (names i j A₀ R₀ ij sm) ig)
    simp only [Formula.satisfies_forallMem_iff,Formula.satisfies_subset_iff] at move
    exact Dm.symm ▸ move.mp ta
  have rel x y u v (xu : Rd_entry_d x u r) (yv : Rd_entry_d y v r) :
      M.mem x y ↔ M.mem u v := by
    have xx := bij.1.1.input_mem_of_pairMember xu
    have ud := bij.1.1.output_mem_of_pairMember xu
    have yx := bij.1.1.input_mem_of_pairMember yv
    have vd := bij.1.1.output_mem_of_pairMember yv
    have source := (sx.2 x y).trans ((and_iff_right xx).trans (and_iff_right yx))
    have target := (sub.relation u v).trans ((and_iff_right ud).trans ((and_iff_right vd).trans
      ((sy.2 u v).trans ((and_iff_right (sub.subset u ud)).trans (and_iff_right (sub.subset v vd))))))
    exact source.symm.trans ((cmp.relation_l I Z hw cone.model sub.target xu yv).trans target)
  obtain_dep ⟨into,fix⟩ := mem_embedding_fixed_l Z tx bij.1 rel trD (fun x hx =>
    (bij.2 x hx).imp fun _ h => h.2)
  have DX : D = X := Z.1.eq_of_same_members D X (fun x => ⟨into x,fun xx => by
    obtain_dep ⟨y,yd,xy⟩ := bij.1.1.2.2 x xx
    exact (bij.1.2 x y y xy (fix y yd)).symm ▸ yd⟩)
  have mX := Dm.symm.trans DX
  refine ⟨mX ▸ my,fun i C g ic ig => mX ▸ marks i C g ic ig,?_⟩
  intro i f g x y if₀ ig xy
  have hi := (cone.domain i).mpr ⟨f,if₀⟩
  obtain_dep ⟨j,A₀,R₀,ij,sm⟩ := small.model_l Z hi
  obtain_dep ⟨l,B₀,S₀,il,sm'⟩ := large.model_l Z hi
  obtain_dep ⟨u,iu⟩ := (pair.factor_domain i).mp hi
  have mk := names i j A₀ R₀ ij sm
  have xA := (cone.elementary i f j A₀ R₀ if₀ ij sm).1.1.input_mem_of_pairMember xy
  have xx := (idGraph i A₀ u x x mk iu).mpr ⟨xA,rfl⟩
  have embeds := (pair.row i A₀ u j A₀ R₀ l B₀ S₀ mk iu ij il sm sm').2.1
  obtain_dep ⟨b,_,xb⟩ := (cone'.elementary i g l B₀ S₀ ig il sm').1.1.2.2 x
    (embeds.1.output_mem_of_pairMember xx)
  have yb := (read y b).mpr ⟨i,f,g,u,x,x,if₀,ig,iu,xy,xx,xb⟩
  have bd := bij.1.1.output_mem_of_pairMember yb
  exact (bij.1.2 y b b yb (fix b bd)).symm ▸ xb

/-- 在传递的同时极限中，临界初段的序型就是临界集合本身。 -/
theorem cl_transitive_limit_height_l {ω α T Q G H c X R P : M.Domain}
    (hw : M.IsOmega ω) (ne : ∃ i, M.mem i α)
    (diag : It_diagram_d I ω α T Q G) (lin : ∀ i j, M.mem j α → M.mem i j → Rd_entry_d i j T)
    (src : ∀ i c, Rd_entry_d i c Q → ∃ W S, M.TransitiveSet W ∧ Smem_d I c W S)
    (cone : It_cone_d I ω α Q G c X R P) (dom : M.IsDomainOf I α H)
    (height : ∀ i k c W S, Rd_entry_d i k H → Rd_entry_d i c Q → Smem_d I c W S →
      M.IsOrdinal k ∧ M.mem k W)
    (move : ∀ i l g k h, It_map_d G i l g → Rd_entry_d i k H → Rd_entry_d l h H → Rd_entry_d k h g)
    (fix : ∀ i l g k, It_map_d G i l g → Rd_entry_d i k H → ∀ x, M.mem x k → Rd_entry_d x x g)
    (sm : Smem_d I c X R) (tr : M.TransitiveSet X) :
    ∃ β, M.IsOrdinal β ∧
      (∀ t, M.mem t β ↔ ∃ i k, Rd_entry_d i k H ∧ M.mem t k) ∧
      (∀ i k f, Rd_entry_d i k H → Rd_entry_d i f P → Rd_entry_d k β f) ∧
      ∀ i k f x, Rd_entry_d i k H → Rd_entry_d i f P → M.mem x k → Rd_entry_d x x f := by
  obtain_dep ⟨m,B,β,e,mX,marked,below,init,bound,ord,iso,read⟩ :=
    cl_limit_critical_cut_l Z hw ne diag lin src cone dom height move fix
  have Bm : B = m := Z.1.eq_of_same_members B m (fun t => (below t).trans
    ((and_congr_right fun tX => (sm.2 t m).trans
      ((and_iff_right tX).trans (and_iff_right mX))).trans (and_iff_right_of_imp (tr m mX t))))
  have rel x y u v (xu : Rd_entry_d x u e) (yv : Rd_entry_d y v e) : M.mem x y ↔ M.mem u v := by
    obtain_dep ⟨xb,ub⟩ := iso.function.bound_l xu
    obtain_dep ⟨yb,vb⟩ := iso.function.bound_l yv
    exact ((sm.2 x y).trans ((and_iff_right (init.1 x xb)).trans
      (and_iff_right (init.1 y yb)))).symm.trans (iso.member x xb y yb u ub v vb xu yv)
  have trB : M.TransitiveSet B := by
    intro x hx y yx
    have xx := init.1 x hx
    have yX := tr x xx y yx
    exact init.2 x hx y yX ((sm.2 y x).mpr ⟨yX,xx,yx⟩)
  obtain_dep ⟨into,point⟩ := mem_embedding_fixed_l Z trB (iso.bijection_l K).1 rel iso.transitive
    (fun x hx => (iso.onto x hx).imp fun _ h => h.2)
  have eq : B = β := Z.1.eq_of_same_members B β fun x => ⟨fun xb => by
    obtain_dep ⟨y,yβ,xy⟩ := iso.function.2.1 x xb
    exact ((iso.bijection_l K).1.2 x y y xy (point y yβ)) ▸ yβ,into x⟩
  refine ⟨β,ord,bound,fun i k f ik if₀ => (Bm.symm.trans eq) ▸ marked i k f ik if₀,?_⟩
  intro i k f x ik if₀ xk
  obtain_dep ⟨c',W,S,ic,sm'⟩ := diag.model_l Z ((dom i).mpr ⟨k,ik⟩)
  obtain_dep ⟨W',S',tr',src'⟩ := src i c' ic
  obtain_dep ⟨eqW,eqS⟩ := smdl_unique_l I src'.1 sm'
  subst W' S'
  have w := (height i k c' W S ik ic src').2
  obtain_dep ⟨y,_,xy⟩ := (cone.elementary i f c' W S if₀ ic src'.1).1.1.2.2 x (tr' k w x xk)
  have xβ := (bound x).mpr ⟨i,k,ik,xk⟩
  have ye := (read y x).mpr ⟨i,f,k,if₀,ik,xk,xy⟩
  exact ((iso.bijection_l K).1.2 y x x ye (point x xβ)) ▸ xy

end YesMetaZFC.SetTheory.Pmax
