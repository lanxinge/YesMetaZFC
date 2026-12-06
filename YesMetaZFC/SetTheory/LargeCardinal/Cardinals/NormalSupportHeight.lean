import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalSupportCollapse

/-! # 原支撑秩图在传递坍塌中的实际序数高度 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l hZFC
local notation "I" => kp_pair_l (ZF.modelsKP Z)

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
    obtain ⟨p,_,_,v,eval,raw⟩ := nm_diagram_eval_l Z hw hκ wκ hℓ measure space funs terms edge
      measure.ultra.1.2.1 r (fun i => fn.input_mem_of_pairMember (graph i))
    exact ⟨p,v,fun i => (eval i).2,fun i j => (mem _ _ _ _ (graph i) (graph j)).symm.trans (raw i j)⟩
  have tr : M.TransitiveSet y := by
    intro a ay b ba
    obtain ⟨s,_,sa⟩ := onto a (yt y hy a ay)
    obtain ⟨r,_,rb⟩ := onto b (yt a (yt y hy a ay) b ba)
    obtain ⟨p,v,ev,rel⟩ := read (fun i : Fin 3 => [r,s,t].get i) (fun i => [b,a,y].get i)
      (Fin.cases rb (Fin.cases sa (Fin.cases ty (fun i => i.elim0))))
    exact (rel 0 2).mpr ((ord p (v 2) (ev 2)).transitive (v 1) ((rel 1 2).mp ay) (v 0) ((rel 0 1).mp ba))
  have sub a (ay : M.mem a y) : M.TransitiveSet a := by
    intro b ba c cb
    have ha := yt y hy a ay
    have hb := yt a ha b ba
    obtain ⟨s,_,sa⟩ := onto a ha
    obtain ⟨r,_,rb⟩ := onto b hb
    obtain ⟨u,_,uc⟩ := onto c (yt b hb c cb)
    obtain ⟨p,v,ev,rel⟩ := read (fun i : Fin 4 => [u,r,s,t].get i) (fun i => [c,b,a,y].get i)
      (Fin.cases uc (Fin.cases rb (Fin.cases sa (Fin.cases ty (fun i => i.elim0)))))
    have va := (ord p (v 3) (ev 3)).mem ((rel 2 3).mp ay)
    exact (rel 0 2).mpr (va.transitive (v 1) ((rel 1 2).mp ba) (v 0) ((rel 0 1).mp cb))
  apply KP.ordinal_of_transitive_l kp tr
  intro a ay
  apply Classical.byContradiction
  intro no
  let φ : UnarySchema 0 := {code := closedₛ .neg (KP.ord0_m .newest)}
  obtain ⟨A,sep⟩ := ZF.separation_exists_d Z φ ⟨Fin.elim0,fun _ => y⟩ y
  have mark b : M.mem b A ↔ M.mem b y ∧ ¬ M.IsOrdinal b := by
    refine (sep b).trans (and_congr_right fun _ => ?_)
    simp only [φ,schema_eval,Formula.satisfies_neg_iff,KP.ord0_sat_l kp]
    rfl
  obtain ⟨b,hb,min⟩ := KP.mem_minimal_exists_d kp ⟨a,(mark a).mpr ⟨ay,no⟩⟩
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
  obtain ⟨S,G,A,R,e,_,_,space,funs,terms,edge,wf,ef,_,_,_,inc,ord,_⟩ := height
  obtain ⟨D,E,q,C,T,diag,eqv,quot⟩ := nm_quotient_l Z hw hκ wκ hℓ measure space funs terms edge wf
  obtain ⟨Y,f,yt,bj,atom⟩ := nm_quotient_collapse_l hZFC hw hκ wκ hℓ measure space funs xt terms edge diag eqv quot
  obtain ⟨g,fg,graph⟩ := ZF.exists_compositionFunction Z I (fn0_function_l kp quot.projection.function) bj.1.1
  have onto : M.IsSetSurjectiveOnto I g A Y := by
    intro y hy
    obtain ⟨c,hc,cy⟩ := bj.2 y hy
    obtain ⟨t,tc⟩ := (quot.projection.range c).mp hc
    have ht := (quot.projection.function.bound_l tc).1
    exact ⟨t,ht,(graph t y).mpr ⟨ht,c,tc,cy⟩⟩
  have mem t u x y (tx : Rd_entry_d t x g) (uy : Rd_entry_d u y g) : Rd_entry_d t u R ↔ M.mem x y := by
    obtain ⟨_,a,ta,ax⟩ := (graph t x).mp tx
    obtain ⟨_,b,ub,by₀⟩ := (graph u y).mp uy
    exact (quot.membership t u a b ta ub).symm.trans (atom a b x y ax by₀)
  obtain ⟨d,df,rows⟩ := ZF.exists_compositionFunction Z I ef fg
  have bound := nm_no_drop_l I Z hℓ df (fun i j x y ij ix jy => by
    obtain ⟨_,t,it,tx⟩ := (rows i x).mp ix
    obtain ⟨_,u,ju,uy⟩ := (rows j y).mp jy
    exact (mem t u x y tx uy).mp (inc i j t u ij it ju))
  refine ⟨S,G,A,R,D,E,q,C,T,Y,f,space,funs,terms,edge,diag,eqv,quot,yt,bj,atom,fun a ha => ?_⟩
  obtain ⟨x,hx,ax⟩ := df.2.2 a ha
  obtain ⟨_,t,at₀,tx⟩ := (rows a x).mp ax
  have ox := nm_ordinal_image_l hZFC hw hκ wκ hℓ measure space funs terms edge yt fg onto mem tx (fun p x => ord a t p x at₀)
  rcases (hℓ.mem ha).trichotomy Z.1 ox (KP.difference_exists_d kp) (KP.intersection_exists_d kp a x) with eq | lt | gt
  · exact (Z.1.eq_of_same_members a x eq).symm ▸ hx
  · exact yt x hx a lt
  · exact (bound a x ax gt).elim

end YesMetaZFC.SetTheory.LargeCardinal
