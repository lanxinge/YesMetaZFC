import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalSupportCollapse
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalSupportDirected
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Branch
import YesMetaZFC.Model.SetTheory.DirectedSystem.Relative
import YesMetaZFC.Model.SetTheory.DirectedSystem.Isomorphism

section _merged_0_NormalSupportHeight
/-! # 原支撑秩图在传递坍塌中的实际序数高度 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 每次递增赋值都取序数的项，在同一商的传递坍塌中也取实际序数。 -/
theorem nm_ordinal_image_l {ω κ ℓ U S G X A R Y f t y : M.Domain} (hw : M.IsOmega ω)
    (hκ : M.IsOrdinal κ) (wκ : M.mem ω κ) (hℓ : M.IsOrdinal ℓ) (measure : Nm_measure_d κ U)
    (space : Fseq_space_d I ω κ S) (funs : M.IsFunctionSpace I G S X)
    (terms : ∀ t, M.mem t A ↔ Nm_term_d Z ω ℓ G t)
    (edge : ∀ t u, Rd_entry_d t u R ↔ M.mem t A ∧ M.mem u A ∧ ∃ H, M.mem H U ∧ Nm_edge_d Z H t u)
    (yt : M.TransitiveSet Y) (fn : M.IsSetFunctionFromTo I f A Y) (onto : M.IsSetSurjectiveOnto I f A Y)
    (mem : ∀ a b u v, Rd_entry_d a u f → Rd_entry_d b v f → (Rd_entry_d a b R ↔ M.mem u v))
    (ty : Rd_entry_d t y f) (ord : ∀ p x, Nm_eval_d p t x → M.IsOrdinal x) : M.IsOrdinal y := by
  let kp := ZF.modelsKP Z
  have hy := fn.output_mem_of_pairMember ty
  have read {k} (r x : Fin k → M.Domain) (graph : ∀ i, Rd_entry_d (r i) (x i) f) :
      ∃ p, ∃ v : Fin k → M.Domain, (∀ i, Nm_eval_d p (r i) (v i)) ∧
        ∀ i j, M.mem (x i) (x j) ↔ M.mem (v i) (v j) := by
    obtain_dep ⟨p,_,_,v,eval,raw⟩ := nm_diagram_eval_l Z hw hκ wκ hℓ measure space funs terms edge
      measure.ultra.1.2.1 r (fun i => fn.input_mem_of_pairMember (graph i))
    exact ⟨p,v,fun i => (eval i).2,fun i j => (mem _ _ _ _ (graph i) (graph j)).symm.trans (raw i j)⟩
  have tr : M.TransitiveSet y := by
    intro a ay b ba
    obtain_dep ⟨s,_,sa⟩ := onto a (yt y hy a ay)
    obtain_dep ⟨r,_,rb⟩ := onto b (yt a (yt y hy a ay) b ba)
    obtain_dep ⟨p,v,ev,rel⟩ := read (fun i : Fin 3 => [r,s,t].get i) (fun i => [b,a,y].get i)
      (Fin.cases rb (Fin.cases sa (Fin.cases ty (fun i => i.elim0))))
    exact (rel 0 2).mpr ((ord p (v 2) (ev 2)).transitive (v 1) ((rel 1 2).mp ay) (v 0) ((rel 0 1).mp ba))
  have sub a (ay : M.mem a y) : M.TransitiveSet a := by
    intro b ba c cb
    have ha := yt y hy a ay
    have hb := yt a ha b ba
    obtain_dep ⟨s,_,sa⟩ := onto a ha
    obtain_dep ⟨r,_,rb⟩ := onto b hb
    obtain_dep ⟨u,_,uc⟩ := onto c (yt b hb c cb)
    obtain_dep ⟨p,v,ev,rel⟩ := read (fun i : Fin 4 => [u,r,s,t].get i) (fun i => [c,b,a,y].get i)
      (Fin.cases uc (Fin.cases rb (Fin.cases sa (Fin.cases ty (fun i => i.elim0)))))
    have va := (ord p (v 3) (ev 3)).mem ((rel 2 3).mp ay)
    exact (rel 0 2).mpr (va.transitive (v 1) ((rel 1 2).mp ba) (v 0) ((rel 0 1).mp cb))
  apply KP.ordinal_of_transitive_l kp tr
  intro a ay
  apply Classical.byContradiction
  intro no
  let φ : UnarySchema 0 := {code := closedₛ .neg (KP.ord0_m .newest)}
  obtain_dep ⟨A,sep⟩ := ZF.separation_exists_d Z φ ⟨Fin.elim0,fun _ => y⟩ y
  have mark b : M.mem b A ↔ M.mem b y ∧ ¬ M.IsOrdinal b := by
    refine (sep b).trans (and_congr_right fun _ => ?_)
    simp only [φ,schema_eval,Formula.satisfies_neg_iff,KP.ord0_sat_l kp]
    rfl
  obtain_dep ⟨b,hb,min⟩ := KP.mem_minimal_exists_d kp ⟨a,(mark a).mpr ⟨ay,no⟩⟩
  obtain ⟨by₀,nb⟩ := (mark b).mp hb
  exact nb (KP.ordinal_of_transitive_l kp (sub b by₀) (fun c cb => Classical.byContradiction
    fun nc => min c ((mark c).mpr ⟨tr b by₀ c cb,nc⟩) cb))

/-- 越界的不是外加秩函数的值域，而是同一有限支撑商传递坍塌后
载体中实际存在的序数。 -/
theorem nm_support_collapse_height_l {ω κ ℓ U X : M.Domain} (hw : M.IsOmega ω)
    (hκ : M.IsOrdinal κ) (wκ : M.mem ω κ) (hℓ : M.IsOrdinal ℓ) (measure : Nm_measure_d κ U)
    (xt : M.TransitiveSet X) (height : Nm_support_height_d hZFC ω κ ℓ U X) :
    ∃ S G A R D E q C T Y f,
      Fseq_space_d I ω κ S ∧ M.IsFunctionSpace I G S X ∧
      (∀ t, M.mem t A ↔ Nm_term_d Z ω ℓ G t) ∧
      (∀ t u, Rd_entry_d t u R ↔ M.mem t A ∧ M.mem u A ∧ ∃ H, M.mem H U ∧ Nm_edge_d Z H t u) ∧
      (∀ x y, Rd_entry_d x y D ↔ M.mem x X ∧ x = y) ∧
      (∀ s t, Rd_entry_d s t E ↔ M.mem s A ∧ M.mem t A ∧ Nm_cmp_d Z U D s t) ∧
      Nm_quotient_d Z A R E q C T ∧ M.TransitiveSet Y ∧ M.IsSetBijectionFromTo I f C Y ∧
      (∀ a b x y, Rd_entry_d a x f → Rd_entry_d b y f → (Rd_entry_d a b T ↔ M.mem x y)) ∧
      M.MemberSubset ℓ Y := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨S,G,A,R,e,_,_,space,funs,terms,edge,wf,ef,_,_,_,inc,ord,_⟩ := height
  obtain_dep ⟨D,E,q,C,T,diag,eqv,quot⟩ := nm_quotient_l Z hw hκ wκ hℓ measure space funs terms edge wf
  obtain_dep ⟨Y,f,yt,bj,atom⟩ := nm_quotient_collapse_l hZFC hw hκ wκ hℓ measure space funs xt terms edge diag eqv quot
  obtain_dep ⟨g,fg,graph⟩ := ZF.exists_compositionFunction Z I (fn0_function_l kp quot.projection.function) bj.1.1
  have onto : M.IsSetSurjectiveOnto I g A Y := by
    intro y hy
    obtain_dep ⟨c,hc,cy⟩ := bj.2 y hy
    obtain_dep ⟨t,tc⟩ := (quot.projection.range c).mp hc
    have ht := (quot.projection.function.bound_l tc).1
    exact ⟨t,ht,(graph t y).mpr ⟨ht,c,tc,cy⟩⟩
  have mem t u x y (tx : Rd_entry_d t x g) (uy : Rd_entry_d u y g) : Rd_entry_d t u R ↔ M.mem x y := by
    obtain_dep ⟨_,a,ta,ax⟩ := (graph t x).mp tx
    obtain_dep ⟨_,b,ub,by₀⟩ := (graph u y).mp uy
    exact (quot.membership t u a b ta ub).symm.trans (atom a b x y ax by₀)
  obtain_dep ⟨d,df,rows⟩ := ZF.exists_compositionFunction Z I ef fg
  have bound := nm_no_drop_l I Z hℓ df (fun i j x y ij ix jy => by
    obtain_dep ⟨_,t,it,tx⟩ := (rows i x).mp ix
    obtain_dep ⟨_,u,ju,uy⟩ := (rows j y).mp jy
    exact (mem t u x y tx uy).mp (inc i j t u ij it ju))
  refine_pack ⟨S,G,A,R,D,E,q,C,T,Y,f,space,funs,terms,edge,diag,eqv,quot,yt,bj,atom,fun a ha => ?_⟩
  obtain_dep ⟨x,hx,ax⟩ := df.2.2 a ha
  obtain_dep ⟨_,t,at₀,tx⟩ := (rows a x).mp ax
  have ox := nm_ordinal_image_l hZFC hw hκ wκ hℓ measure space funs terms edge yt fg onto mem tx (fun p x => ord a t p x at₀)
  rcases (hℓ.mem ha).trichotomy Z.1 ox (KP.difference_exists_d kp) (KP.intersection_exists_d kp a x) with eq | lt | gt
  · exact (Z.1.eq_of_same_members a x eq).symm ▸ hx
  · exact yt x hx a lt
  · exact (bound a x ax gt).elim

end YesMetaZFC.SetTheory.LargeCardinal
end _merged_0_NormalSupportHeight

section _merged_1_NormalSupportLimit
/-! # 原有限支撑商的序数前缀与直接极限 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

theorem nm_term_mono_l {ω i j G t : M.Domain} (term : Nm_term_d Z ω i G t)
    (sub : M.MemberSubset i j) : Nm_term_d Z ω j G t := by
  obtain_dep ⟨f,s,n,ts,hf,hn,fs,inc⟩ := term
  exact_pack ⟨f,s,n,ts,hf,hn,fs.mono_target_l sub,inc⟩

/-- 在非零极限处，每个原项的全部支撑已落在某个真前缀。 -/
theorem nm_term_bound_l {ω ℓ G t : M.Domain} (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal ℓ)
    (term : Nm_term_d Z ω ℓ G t) : ∃ i, M.mem i ℓ ∧ Nm_term_d Z ω i G t := by
  have ⟨f,s,n,ts,hf,hn,fs,inc⟩ := term
  obtain_dep ⟨D,fd,dℓ,ran⟩ := nm_term_support_l Z hw term ts
  have union : M.IsUnionOf ℓ ℓ := fun x => ⟨fun hx => (lim.2.2 x hx).imp fun _ h => h,
    fun ⟨i,hi,xi⟩ => lim.1.transitive i hi x xi⟩
  obtain_dep ⟨i,hi,di⟩ := ZF.finite_union_bound_l I Z hw lim.1 union lim.2.1 fd dℓ
  exact_pack ⟨i,hi,f,s,n,ts,hf,hn,fs.retarget_l (fun _ a ia => di a ((ran a).mpr ⟨_,ia⟩)),inc⟩

set_predicate Nm_prefix_d / nm_prefix_m (ω G q i x) in M using Z :=
  ⟪∃ t, Nm_term_d(ω,i,G,t) ∧ esp_entry(t,x,q)⟫

private set_predicate Nm_tag_d / nm_tag_m (ω G q ℓ C a) in M using Z :=
  ⟪∃ i ∈ ℓ, ∃ x ∈ C, kpair0_sat_l(a,i,x) ∧ Nm_prefix_d(ω,G,q,i,x)⟫

/-- 原项直接给出前缀商到后续商的单射。同一项在中间阶段与在末阶段
的代表一致，且图的像恰为末阶段的对应前缀。 -/
theorem nm_prefix_transport_l {ω i j G U D A R E q C T A' R' E' q' C' T' : M.Domain}
    (le : M.MemberSubset i j)
    (terms : ∀ t, M.mem t A ↔ Nm_term_d Z ω i G t)
    (terms' : ∀ t, M.mem t A' ↔ Nm_term_d Z ω j G t)
    (edge : ∀ s t, Rd_entry_d s t R ↔ M.mem s A ∧ M.mem t A ∧ ∃ H, M.mem H U ∧ Nm_edge_d Z H s t)
    (edge' : ∀ s t, Rd_entry_d s t R' ↔ M.mem s A' ∧ M.mem t A' ∧ ∃ H, M.mem H U ∧ Nm_edge_d Z H s t)
    (eqv : ∀ s t, Rd_entry_d s t E ↔ M.mem s A ∧ M.mem t A ∧ Nm_cmp_d Z U D s t)
    (eqv' : ∀ s t, Rd_entry_d s t E' ↔ M.mem s A' ∧ M.mem t A' ∧ Nm_cmp_d Z U D s t)
    (h : Nm_quotient_d Z A R E q C T) (h' : Nm_quotient_d Z A' R' E' q' C' T') :
    ∃ f, M.IsSetInjectionFromTo I f C C' ∧
      (∀ t x y, Rd_entry_d t x q → Rd_entry_d t y q' → Rd_entry_d x y f) ∧
      (∀ x y, Rd_entry_d x y f ↔ ∃ t, Rd_entry_d t x q ∧ Rd_entry_d t y q') ∧
      (∀ x y, Rd_entry_d x y T → ∀ a b, Rd_entry_d x a f → Rd_entry_d y b f → Rd_entry_d a b T') ∧
      (∀ x y a b, Rd_entry_d x a f → Rd_entry_d y b f → Rd_entry_d a b T' → Rd_entry_d x y T) ∧
      ∀ y, (∃ x, Rd_entry_d x y f) ↔ Nm_prefix_d Z ω G q' i y := by
  let kp := ZF.modelsKP Z
  have sub : M.MemberSubset A A' := fun t ht => (terms' t).mpr (nm_term_mono_l Z ((terms t).mp ht) le)
  have same s t (hs : M.mem s A) (ht : M.mem t A) : Rd_entry_d s t E ↔ Rd_entry_d s t E' :=
    (eqv s t).trans ⟨fun h => (eqv' s t).mpr ⟨sub s hs,sub t ht,h.2.2⟩,
      fun h => ⟨hs,ht,((eqv' s t).mp h).2.2⟩⟩
  have mem s t (hs : M.mem s A) (ht : M.mem t A) : Rd_entry_d s t R ↔ Rd_entry_d s t R' :=
    (edge s t).trans ⟨fun h => (edge' s t).mpr ⟨sub s hs,sub t ht,h.2.2⟩,
      fun h => ⟨hs,ht,((edge' s t).mp h).2.2⟩⟩
  obtain_dep ⟨g,cut⟩ := ZF.exists_restriction Z I q' A
  have fg := cut.isSetFunctionFromTo (fn0_function_l kp h'.projection.function) sub
  obtain_dep ⟨f,fn,commute,_⟩ := qt_descend_l Z h.projection.function (fun x hx => (h.projection.range x).mp hx)
    (fn0_of_function_l kp fg) (by
    intro s t x a b sx tx sa tb
    have hs := (h.projection.function.bound_l sx).1
    have ht := (h.projection.function.bound_l tx).1
    exact (h'.projection.kernel_l Z.1 h'.equal ((cut.2 s a).mp sa).2 ((cut.2 t b).mp tb).2).mpr
      ((same s t hs ht).mp ((h.projection.kernel_l Z.1 h.equal sx tx).mp rfl)))
  have move t x y (tx : Rd_entry_d t x q) (ty : Rd_entry_d t y q') : Rd_entry_d x y f :=
    commute t x y tx ((cut.2 t y).mpr ⟨(h.projection.function.bound_l tx).1,ty⟩)
  have graph x y : Rd_entry_d x y f ↔ ∃ t, Rd_entry_d t x q ∧ Rd_entry_d t y q' := by
    refine ⟨?_,fun ⟨t,tx,ty⟩ => move t x y tx ty⟩
    intro xy
    obtain_dep ⟨t,tx⟩ := (h.projection.range x).mp (fn.bound_l xy).1
    obtain_dep ⟨z,_,tz⟩ := h'.projection.function.2.1 t (sub t (h.projection.function.bound_l tx).1)
    exact ⟨t,tx,(fn0_function_l kp fn).1.2 x z y (move t x z tx tz) xy ▸ tz⟩
  have atoms {x y a b} (xa : Rd_entry_d x a f) (yb : Rd_entry_d y b f) : Rd_entry_d x y T ↔ Rd_entry_d a b T' := by
    obtain_dep ⟨s,sx,sa⟩ := (graph x a).mp xa
    obtain_dep ⟨t,ty,tb⟩ := (graph y b).mp yb
    exact (h.membership s t x y sx ty).trans ((mem s t (h.projection.function.bound_l sx).1
      (h.projection.function.bound_l ty).1).trans (h'.membership s t a b sa tb).symm)
  refine_pack ⟨f,⟨fn0_function_l kp fn,?_⟩,move,graph,fun _ _ xy _ _ xa yb => (atoms xa yb).mp xy,
    fun _ _ _ _ xa yb ab => (atoms xa yb).mpr ab,fun y => ?_⟩
  · intro x x' y xy x'y
    obtain_dep ⟨s,sx,sy⟩ := (graph x y).mp xy
    obtain_dep ⟨t,tx,ty⟩ := (graph x' y).mp x'y
    exact (h.projection.kernel_l Z.1 h.equal sx tx).mpr
      ((same s t (h.projection.function.bound_l sx).1 (h.projection.function.bound_l tx).1).mpr
        ((h'.projection.kernel_l Z.1 h'.equal sy ty).mp rfl))
  · refine ⟨?_,?_⟩
    · rintro ⟨x,xy⟩
      obtain_dep ⟨t,tx,ty⟩ := (graph x y).mp xy
      exact ⟨t,(terms t).mp (h.projection.function.bound_l tx).1,ty⟩
    · rintro ⟨t,ht,ty⟩
      obtain_dep ⟨x,_,tx⟩ := h.projection.function.2.1 t ((terms t).mpr ht)
      exact ⟨x,move t x y tx ty⟩

/-- 极限商本身就是此前缀图的直接极限。各阶段用同一个原商投影的像
表示，序数标签和所有过渡箭头都保留在集合图中。 -/
theorem nm_support_limit_l {ω ℓ G A R E q C T : M.Domain} (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal ℓ)
    (terms : ∀ t, M.mem t A ↔ Nm_term_d Z ω ℓ G t) (quot : Nm_quotient_d Z A R E q C T) :
    ∃ L D p F V e,
      Di_system_d ℓ L D p F V ∧ Di_limit_d D p F V e C T ∧
      (∀ i j, Rd_entry_d i j L ↔ M.mem i ℓ ∧ M.mem j ℓ ∧ (i = j ∨ M.mem i j)) ∧
      (∀ i x, (∃ a, Rd_entry_d a i p ∧ Rd_entry_d a x e) ↔
        M.mem i ℓ ∧ Nm_prefix_d Z ω G q i x) ∧
      (∀ a b i j x y, Rd_entry_d a i p → Rd_entry_d b j p → Rd_entry_d a x e → Rd_entry_d b y e →
        (Rd_entry_d a b F ↔ Rd_entry_d i j L ∧ x = y)) := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨L,ord,order,_⟩ := it_linear_order_l kp lim.1
  have ho : Di_order_d ℓ L := ⟨ord.refl,ord.trans,ord.bound,fun i j hi hj => by
    rcases lim.1.wellOrder.linear.compare i hi j hj with eq | lt | gt
    · have eq := Z.1.eq_of_same_members i j eq
      exact ⟨j,hj,eq.symm ▸ ord.refl j hj,ord.refl j hj⟩
    · exact ⟨j,hj,(order i j).mpr ⟨hi,hj,Or.inr lt⟩,ord.refl j hj⟩
    · exact ⟨i,hi,ord.refl i hi,(order j i).mpr ⟨hj,hi,Or.inr gt⟩⟩⟩
  obtain_dep ⟨U,prod⟩ := ZF.exists_cartesianProduct Z I ℓ C
  let ρ : Env M 5 := ⟨fun k => [ω,G,q,ℓ,C].get k,fun _ => ℓ⟩
  let φ : UnarySchema 5 := {code := closedₛ (nm_tag_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest)}
  obtain_dep ⟨D,sep⟩ := ZF.separation_exists_d Z φ ρ U
  have codes a : M.mem a D ↔ Nm_tag_d Z ω G q ℓ C a := by
    have sat : φ.denote ρ a ↔ Nm_tag_d Z ω G q ℓ C a := readₛ nm_tag_sat_l Z Z.1 ..
    refine (sep a).trans ⟨fun h => sat.mp h.2,fun h => ⟨?_,sat.mpr h⟩⟩
    obtain_dep ⟨i,hi,x,hx,ax,_⟩ := h
    exact (prod a).mpr ⟨i,hi,x,hx,ax⟩
  let first : BinarySchema 0 := {code := closedₛ .existsE (kpair0_m (.bound 2) (.bound 1) .newest)}
  let second : BinarySchema 0 := {code := closedₛ .existsE (kpair0_m (.bound 2) .newest (.bound 1))}
  let ξ : Env M 0 := ⟨Fin.elim0,fun _ => ℓ⟩
  have sat₁ a i : first.denote ξ a i ↔ ∃ x, KPair_d M a i x := by
    simp only [first,schema_eval,Formula.satisfies_exists_iff,kpair0_sat_l Z.1]; rfl
  have sat₂ a x : second.denote ξ a x ↔ ∃ i, KPair_d M a i x := by
    simp only [second,schema_eval,Formula.satisfies_exists_iff,kpair0_sat_l Z.1]; rfl
  obtain_dep ⟨p,fp,graph⟩ := ZF.exists_setFunctionFromTo_of_denote Z I first ξ (source := D) (target := ℓ) (by
    intro a ha
    obtain_dep ⟨i,_,x,_,ax,_⟩ := (codes a).mp ha
    exact ⟨i,(sat₁ a i).mpr ⟨x,ax⟩⟩) (by
    intro a _ i j hi hj
    exact (kpair_injective_l M ((sat₁ a i).mp hi).choose_spec ((sat₁ a j).mp hj).choose_spec).1) (by
    intro a i ha hi
    obtain_dep ⟨j,hj,x,hx,ax,_⟩ := (codes a).mp ha
    exact (kpair_injective_l M ax ((sat₁ a i).mp hi).choose_spec).1 ▸ hj)
  obtain_dep ⟨e,fe,graph'⟩ := ZF.exists_setFunctionFromTo_of_denote Z I second ξ (source := D) (target := C) (by
    intro a ha
    obtain_dep ⟨i,_,x,_,ax,_⟩ := (codes a).mp ha
    exact ⟨x,(sat₂ a x).mpr ⟨i,ax⟩⟩) (by
    intro a _ x y hx hy
    exact (kpair_injective_l M ((sat₂ a x).mp hx).choose_spec ((sat₂ a y).mp hy).choose_spec).2) (by
    intro a x ha hx
    obtain_dep ⟨i,_,y,hy,ay,_⟩ := (codes a).mp ha
    exact (kpair_injective_l M ay ((sat₂ a x).mp hx).choose_spec).2 ▸ hy)
  have read {a i x : M.Domain} (ai : Rd_entry_d a i p) (ax : Rd_entry_d a x e) : KPair_d M a i x := by
    obtain_dep ⟨y,ay⟩ := (sat₁ a i).mp ((graph a i).mp ai).2
    obtain_dep ⟨j,ax⟩ := (sat₂ a x).mp ((graph' a x).mp ax).2
    exact (kpair_injective_l M ay ax).2 ▸ ay
  have stage i x : (∃ a, Rd_entry_d a i p ∧ Rd_entry_d a x e) ↔ M.mem i ℓ ∧ Nm_prefix_d Z ω G q i x := by
    constructor
    · rintro ⟨a,ai,ax⟩
      obtain_dep ⟨j,hj,y,hy,ay,w⟩ := (codes a).mp (fp.input_mem_of_pairMember ai)
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M ay (read ai ax)
      exact ⟨hj,w⟩
    · rintro ⟨hi,t,ht,tx⟩
      obtain_dep ⟨a,ax⟩ := (I).total i x
      have ha := (codes a).mpr ⟨i,hi,x,(quot.projection.function.bound_l tx).2,ax,t,ht,tx⟩
      exact ⟨a,(graph a i).mpr ⟨ha,(sat₁ a i).mpr ⟨x,ax⟩⟩,(graph' a x).mpr ⟨ha,(sat₂ a x).mpr ⟨i,ax⟩⟩⟩
  obtain_dep ⟨F,V,sys,move,rel⟩ := di_cone_system_l (V := T) Z ho (fn0_of_function_l kp fp) (fn0_of_function_l kp fe)
    (fun a b i x ai bi ax bx => kpair_unique_l M Z.1 (read ai ax) (read bi bx)) (by
      intro a i j x ai ij ax
      obtain_dep ⟨_,t,ht,tx⟩ := (stage i x).mp ⟨a,ai,ax⟩
      obtain_dep ⟨_,hj,le⟩ := (order i j).mp ij
      have sub : M.MemberSubset i j := le.elim (fun eq _ h => eq ▸ h) ((lim.1.mem hj).transitive i)
      exact (stage j x).mpr ⟨hj,t,nm_term_mono_l Z ht sub,tx⟩)
  have range x : M.mem x C ↔ ∃ a, Rd_entry_d a x e := by
    refine ⟨?_,fun ⟨a,ax⟩ => fe.output_mem_of_pairMember ax⟩
    intro hx
    obtain_dep ⟨t,tx⟩ := (quot.projection.range x).mp hx
    obtain_dep ⟨i,hi,ht⟩ := nm_term_bound_l Z hw lim ((terms t).mp (quot.projection.function.bound_l tx).1)
    obtain_dep ⟨a,_,ax⟩ := (stage i x).mpr ⟨hi,t,ht,tx⟩
    exact ⟨a,ax⟩
  exact_pack ⟨L,D,p,F,V,e,sys,di_cone_limit_l sys (fn0_of_function_l kp fe) range move rel
    quot.relation.2 quot.relation.1,order,stage,move⟩

noncomputable def Nm_limit_frame_d (ω κ ℓ U X L B p F V g Y K : M.Domain) : Prop :=
    ∃ S G A R D E q C T f e,
      Fseq_space_d I ω κ S ∧ M.IsFunctionSpace I G S X ∧
      (∀ t, M.mem t A ↔ Nm_term_d Z ω ℓ G t) ∧
      (∀ t u, Rd_entry_d t u R ↔ M.mem t A ∧ M.mem u A ∧ ∃ H, M.mem H U ∧ Nm_edge_d Z H t u) ∧
      (∀ x y, Rd_entry_d x y D ↔ M.mem x X ∧ x = y) ∧
      (∀ s t, Rd_entry_d s t E ↔ M.mem s A ∧ M.mem t A ∧ Nm_cmp_d Z U D s t) ∧
      Nm_quotient_d Z A R E q C T ∧ M.TransitiveSet Y ∧ M.IsSetBijectionFromTo I f C Y ∧ M.MemberSubset ℓ Y ∧
      (∀ a b x y, Rd_entry_d a x f → Rd_entry_d b y f → (Rd_entry_d a b T ↔ M.mem x y)) ∧
      Di_system_d ℓ L B p F V ∧ Di_limit_d B p F V e C T ∧ Di_limit_d B p F V g Y K ∧
      (∀ x y, Rd_entry_d x y K ↔ M.mem x Y ∧ M.mem y Y ∧ M.mem x y) ∧
      (∀ i j, Rd_entry_d i j L ↔ M.mem i ℓ ∧ M.mem j ℓ ∧ (i = j ∨ M.mem i j)) ∧
      (∀ i x, (∃ a, Rd_entry_d a i p ∧ Rd_entry_d a x e) ↔ M.mem i ℓ ∧ Nm_prefix_d Z ω G q i x) ∧
      (∀ a b i j x y, Rd_entry_d a i p → Rd_entry_d b j p → Rd_entry_d a x e → Rd_entry_d b y e →
        (Rd_entry_d a b F ↔ Rd_entry_d i j L ∧ x = y)) ∧
      (∀ a x, Rd_entry_d a x g ↔ M.mem a B ∧ ∃ y, Rd_entry_d a y e ∧ Rd_entry_d y x f) ∧
      Nm_finite_elem_d Z ω ℓ q C T

noncomputable def Nm_trans_limit_d (ω κ ℓ U X : M.Domain) : Prop :=
  ∃ L B p F V g Y K, Nm_limit_frame_d Z ω κ ℓ U X L B p F V g Y K

/-- 同一带序数标签的前缀图既以原商为极限，也以其传递坍塌为极限。
坍塌载体实际包含给定长度以下的全部序数。 -/
theorem nm_support_trans_limit_l (hZFC : M.Models ZFC) {ω κ ℓ U X c R₀ : M.Domain}
    (hw : M.IsOmega ω) (hκ : M.IsOrdinal κ) (wκ : M.mem ω κ) (lim : M.IsLimitOrdinal ℓ)
    (measure : Nm_measure_d κ U) (xt : M.TransitiveSet X)
    (source : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) c X R₀)
    (height : Nm_support_height_d hZFC ω κ ℓ U X) : Nm_trans_limit_d (ZFC.models_zf_l hZFC) ω κ ℓ U X := by
  let Z₀ := ZFC.models_zf_l hZFC
  let kp := ZF.modelsKP Z₀
  let J := kp_pair_l kp
  obtain_dep ⟨S,G,A,R,D,E,q,C,T,Y,f,space,funs,terms,edge,diag,eqv,quot,yt,bij,atom,high⟩ :=
    nm_support_collapse_height_l hZFC hw hκ wκ lim.1 measure xt height
  obtain_dep ⟨L,B,p,F,V,e,sys,limit,ord,stage,step⟩ := nm_support_limit_l Z₀ hw lim terms quot
  let φ : BinarySchema 0 := {code := .mem 1 0}
  obtain_dep ⟨K,rel,mem⟩ := ZF.exists_setRelationOn_of_denote Z₀ J φ ⟨Fin.elim0,fun _ => Y⟩ Y
  have mem' x y : Rd_entry_d x y K ↔ M.mem x Y ∧ M.mem y Y ∧ M.mem x y := mem x y
  obtain_dep ⟨g,fn,graph⟩ := ZF.exists_compositionFunction Z₀ J (fn0_function_l kp limit.projection) bij.1.1
  have lim' := di_limit_iso_l kp limit bij (fn0_of_function_l kp fn) graph rel (fun a b x y ax by₀ =>
    (atom a b x y ax by₀).trans ⟨fun xy => (mem' x y).mpr ⟨bij.1.1.output_mem_of_pairMember ax,
      bij.1.1.output_mem_of_pairMember by₀,xy⟩,fun h => ((mem' x y).mp h).2.2⟩)
  obtain_dep ⟨J₀,L₀,A₀,p₀,F₀,V₀,e₀,finite⟩ := nm_support_finite_limit_l Z₀ hw terms quot
  have ⟨system,terminal,carriers,order,row,move,_⟩ := finite
  obtain_dep ⟨b,hb⟩ := source.1.2.1
  have elementary := nm_support_finite_elementary_l Z₀ hZFC hw hκ wκ lim.1 measure space funs source hb
    terms edge diag eqv quot system terminal carriers order row move
  exact_pack ⟨L,B,p,F,V,g,Y,K,S,G,A,R,D,E,q,C,T,f,e,space,funs,terms,edge,diag,eqv,quot,yt,bij,high,atom,
    sys,limit,lim',mem',ord,stage,step,graph,⟨J₀,L₀,A₀,p₀,F₀,V₀,e₀,finite,elementary⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal
end _merged_1_NormalSupportLimit
