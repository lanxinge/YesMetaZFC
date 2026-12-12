import YesMetaZFC.SetTheory.Topology.OmegaStar
import YesMetaZFC.SetTheory.Combinatorics.Splitting

/-! # 自由超滤在自然数索引集上的限制和有限交 -/

namespace YesMetaZFC.SetTheory.Topology
open Combinatorics Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

theorem os_complement_l (K : M.Models KP) {ω P p A B} (power : M.IsPowerSetOf P ω)
    (p' : Os_free_d I ω p) (sub : M.MemberSubset A ω)
    (comp : ∀ x, M.mem x B ↔ M.mem x ω ∧ ¬ M.mem x A) :
    M.mem B p ↔ ¬ M.mem A p := by
  constructor
  · intro bp ap
    obtain ⟨C,cp,ca,cb⟩ := p'.1.1.2.2.2 A B ap bp
    obtain ⟨x,hx⟩ := p'.1.2.1 C cp
    exact ((comp x).mp (cb x hx)).2 (ca x hx)
  · exact fun no => (FilterZF.maximal_decides_d K power p'.1 sub comp).resolve_left no

set_predicate Os_preimage_d / os_preimage_m (ω f A V) in M using I :=
  ⟪∀ x, x ∈ V ↔ x ∈ ω ∧ ∃ y ∈ A, Formula.satisfies_orderedPairMem_iff(x,y,f)⟫

theorem os_preimage_l (Z : M.Models ZF) (ω f A : M.Domain) :
    ∃ V, Os_preimage_d I ω f A V := by
  let φ : UnarySchema 2 := {code := closedₛ (.existsE (.conj (.mem .newest (.bound 2))
    (Formula.orderedPairMem 𝒞 (.bound 1) .newest (.bound 3))))}
  let ρ : Env M 2 := (⟨fun _ => f,fun _ => f⟩ : Env M 1).push A
  have read x : φ.denote ρ x ↔ ∃ y, M.mem y A ∧ M.PairMember I x y f := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      Formula.satisfies_mem_iff,Formula.satisfies_orderedPairMem_iff I]
    rfl
  obtain ⟨V,v⟩ := ZF.separation_exists_d Z φ ρ ω
  exact ⟨V,fun x => (v x).trans (and_congr_right fun _ => read x)⟩

private set_predicate Os_image_filter_d / os_image_filter_m (ω f p A) in M using I :=
  ⟪∃ V ∈ p, Os_preimage_d(ω,f,A,V)⟫

/-- 用单射推进自由超滤，给定的值域子集属于所得超滤。 -/
theorem os_transport_l (Z : M.Models ZF) {ω P p f A} (power : M.IsPowerSetOf P ω)
    (old : Os_free_d I ω p) (aw : M.MemberSubset A ω) (fn : M.IsSetInjectionFromTo I f ω A) :
    ∃ q, Os_free_d I ω q ∧ M.mem A q := by
  let kp := ZF.modelsKP Z
  let φ : UnarySchema 3 := {code := closedₛ (os_image_filter_m (𝒞 := 𝒞) (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ρ : Env M 3 := (⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push f |>.push p
  have sat A : φ.denote ρ A ↔ Os_image_filter_d I ω f p A := readₛ os_image_filter_sat_l I ..
  obtain ⟨q,hq⟩ := ZF.separation_exists_d Z φ ρ P
  have read B : M.mem B q ↔ M.MemberSubset B ω ∧ Os_image_filter_d I ω f p B :=
    (hq B).trans (and_congr (power B) (sat B))
  have large {B} (bw : M.MemberSubset B ω) (all : M.MemberSubset A B) : M.mem B q := by
    exact (read B).mpr ⟨bw,ω,old.1.1.2.1,fun x => ⟨fun hx =>
      ⟨hx,(fn.1.2.2 x hx).imp fun y hy => ⟨all y hy.1,hy.2⟩⟩,And.left⟩⟩
  have filter' : FilterZF.IsFilter_d ω q := by
    refine ⟨fun B h => ((read B).mp h).1,large (fun _ => id) aw,?_,?_⟩
    · intro B D bq bd dw
      obtain ⟨_,V,vp,v⟩ := (read B).mp bq
      obtain ⟨W,w⟩ := os_preimage_l I Z ω f D
      refine (read D).mpr ⟨dw,W,old.1.1.2.2.1 V W vp ?_ (fun x hx => ((w x).mp hx).1),w⟩
      intro x hx
      obtain ⟨xw,y,yB,xy⟩ := (v x).mp hx
      exact (w x).mpr ⟨xw,y,bd y yB,xy⟩
    · intro B D bq dq
      obtain ⟨_,V,vp,v⟩ := (read B).mp bq
      obtain ⟨_,W,wp,w⟩ := (read D).mp dq
      obtain ⟨R,r⟩ := KP.intersection_exists_d kp V W
      obtain ⟨C,c⟩ := KP.intersection_exists_d kp B D
      refine ⟨C,(read C).mpr ⟨fun x hx => ((read B).mp bq).1 x ((c x).mp hx).1,
        R,FilterZF.inter_mem_d old.1.1 vp wp r,?_⟩,
        fun x hx => ((c x).mp hx).1,fun x hx => ((c x).mp hx).2⟩
      intro x
      refine ⟨fun hx => ?_,?_⟩
      · obtain ⟨hv,hw⟩ := (r x).mp hx
        obtain ⟨xw,b,hb,xb⟩ := (v x).mp hv
        obtain ⟨_,d,hd,xd⟩ := (w x).mp hw
        have eq := fn.1.1.2 x b d xb xd
        exact ⟨xw,b,(c b).mpr ⟨hb,eq.symm ▸ hd⟩,xb⟩
      · rintro ⟨xw,y,yc,xy⟩
        exact (r x).mpr ⟨(v x).mpr ⟨xw,y,((c y).mp yc).1,xy⟩,(w x).mpr ⟨xw,y,((c y).mp yc).2,xy⟩⟩
  have prop : FilterZF.Proper_d q := by
    intro B bq
    obtain ⟨_,V,vp,v⟩ := (read B).mp bq
    obtain ⟨x,hx⟩ := old.1.2.1 V vp
    obtain ⟨_,y,yb,_⟩ := (v x).mp hx
    exact ⟨y,yb⟩
  refine ⟨q,⟨FilterZF.maximal_of_decides_d kp filter' prop ?_,?_⟩,large aw (fun _ => id)⟩
  · intro B D bw comp
    obtain ⟨V,v⟩ := os_preimage_l I Z ω f B
    obtain ⟨W,w⟩ := os_preimage_l I Z ω f D
    have dis x : M.mem x W ↔ M.mem x ω ∧ ¬ M.mem x V := by
      refine ⟨fun h => ?_,?_⟩
      · obtain ⟨xw,y,yd,xy⟩ := (w x).mp h
        refine ⟨xw,fun xv => ?_⟩
        obtain ⟨_,b,bb,xb⟩ := (v x).mp xv
        exact ((comp y).mp yd).2 (fn.1.1.2 x b y xb xy ▸ bb)
      · rintro ⟨xw,no⟩
        obtain ⟨y,ya,xy⟩ := fn.1.2.2 x xw
        exact (w x).mpr ⟨xw,y,(comp y).mpr ⟨aw y ya,fun yb => no ((v x).mpr ⟨xw,y,yb,xy⟩)⟩,xy⟩
    exact (FilterZF.maximal_decides_d kp power old.1 (fun x hx => ((v x).mp hx).1) dis).imp
      (fun vp => (read B).mpr ⟨bw,V,vp,v⟩)
      (fun wp => (read D).mpr ⟨fun x hx => ((comp x).mp hx).1,W,wp,w⟩)
  · intro B bq fin
    obtain ⟨_,V,vp,v⟩ := (read B).mp bq
    obtain ⟨F,r⟩ := ZF.exists_restriction Z I f V
    have vl x hx := (v x).mp hx
    have hF : M.IsSetInjectionFromTo I F V B := by
      have ff := r.isSetFunctionFromTo fn.1 (fun x hx => (vl x hx).1)
      refine ⟨⟨ff.1,ff.2.1,?_⟩,fun x y a xa ya => fn.2 x y a ((r.2 x a).mp xa).2 ((r.2 y a).mp ya).2⟩
      intro x xv
      obtain ⟨_,y,yb,xy⟩ := vl x xv
      exact ⟨y,yb,(r.2 x y).mpr ⟨xv,xy⟩⟩
    obtain ⟨n,nw,j,hj⟩ := fin
    exact old.2 V vp ⟨n,nw,ZF.exists_compositionInjection Z I hF hj⟩

/-- 由 Novák 界得到一个自由超滤，再把它推进到任一无限子集。 -/
theorem os_star_nonempty_l (h : M.Models ZF) {ω P S τ θ A} (hω : M.IsOmega ω)
    (space : Os_space_d I ω P S τ) (nv : Os_novak_gt_d I θ P S τ)
    (aw : M.MemberSubset A ω) (inf : ¬ Finite_d I ω A) :
    ∃ p, M.mem p S ∧ M.mem A p := by
  obtain ⟨e,he⟩ := KP.exists_empty (ZF.modelsKP h)
  obtain ⟨p,ps,_⟩ := nv e (ZF.exists_inclusionInjection h I (fun x hx => (he x hx).elim))
    (fun x hx => (he x hx).elim)
  obtain ⟨f,fn⟩ := sp_infinite_omega_l I h hω aw inf
  obtain ⟨q,qf,aq⟩ := os_transport_l I h space.power ((space.points p).mp ps) aw fn.1
  exact ⟨q,(space.points q).mpr qf,aq⟩

private set_predicate Os_finite_refine_d / os_finite_refine_m (p F) in M :=
  ⟪F ⊆ p → ∃ B ∈ p, ∀ A ∈ F, B ⊆ A⟫

/-- 对内部有限族取滤子中的共同细化，允许任意现有配对约定。 -/
theorem os_finite_refine_l (Z : M.Models ZF) {ω p F} (hω : M.IsOmega ω)
    (f : FilterZF.IsFilter_d ω p) (finite : Finite_d I ω F) (sub : M.MemberSubset F p) :
    ∃ B, M.mem B p ∧ ∀ A, M.mem A F → M.MemberSubset B A := by
  let φ : UnarySchema 1 := {code := closedₛ os_finite_refine_m (.bound 1) .newest}
  let ρ : Env M 1 := ⟨fun _ => p,fun _ => p⟩
  have sat F : φ.denote ρ F ↔ Os_finite_refine_d p F := readₛ os_finite_refine_sat_l ..
  apply (sat F).mp (ZF.finite_ind_l I Z hω φ ρ ?_ ?_ F finite) sub
  · intro e emp
    exact (sat e).mpr (fun _ => ⟨ω,f.2.1,fun A h => (emp A h).elim⟩)
  · intro E a G _ ih ins
    refine (sat G).mpr (fun sub => ?_)
    obtain ⟨D,dp,d⟩ := (sat E).mp ih (fun A ha => sub A ((ins A).mpr (Or.inl ha)))
    obtain ⟨B,bp,bd,ba⟩ := f.2.2.2 D a dp (sub a ((ins a).mpr (Or.inr rfl)))
    exact ⟨B,bp,fun A h x hx => ((ins A).mp h).elim (fun ae => d A ae x (bd x hx)) (fun e => e.symm ▸ ba x hx)⟩

end YesMetaZFC.SetTheory.Topology