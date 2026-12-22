import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.Segment

/-! # 用两个新标记补全传递初段的部分图

把落在初段之外与根本不在该枝的名字分开标记。
补全只需要两个后继集合和 KP 的有界分离。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d d' γ γ' f f' g g' P P' i x y a b r δ : M.Domain}
variable {A V n z t h H D D' F F' q p u v w : M.Domain}
variable {α β η χ μ u' v' w' E E' B B' C J L Q s T c' r : M.Domain}
variable {U W G N ξ ζ Q' Y' T' X' V' W' H' U' A' a' b' x' y' i' m' n' k' : M.Domain}
variable {ρ σ τ γ₀ Y₀ S₀ W₀ D₀ U₀ A₀ X₀ V₀ H₀ d₀ b₀ j₀ : M.Domain}
variable {N₀ R₀ B₀ B₁ L₁ π₀ F₀ σ₀ L₀ D₁ j₁ σ₁ J' r' ζ' π κ ν θ τ' h' L' N' ι G' T₀ α' δ' C' R' p' q' : M.Domain}
variable {E₀ q₀ r₀ t₀ t₁ y₀ y₁ z₀ z₁ x₀ x₁ p₀ p₁ q₁ C₀ C₁ r₁ e₀ e₁ G₀ G₁ J₀ J₁ : M.Domain}

open Descriptive
variable {Φ : List Lr_formula}

private set_predicate Itb_fill_d / itb_fill_m (X D g Y V x a) in M :=
  ⟪(a ∈ V ↔ x ∈ X) ∧ (a ∈ Y ↔ x ∈ D) ∧ (x ∈ D → rd_entry0_sat_l(x,a,g))⟫

private theoremₛ itb_fill_delta_l {n} (X D g Y V x a : Term n) :
    (itb_fill_m X D g Y V x a).IsDelta0 :=
  .conj (.iff (.mem ..) (.mem ..)) (.conj (.iff (.mem ..) (.mem ..)) (.imp (.mem ..) (rd_entry0_delta_l ..)))

variable (k : M.Models KP) (trace : Itb_trace_d α T A p B X) (part : Itb_part_d A X E R Y P Q L H D g)
    (ys : ∀ a, M.mem a V ↔ M.mem a Y ∨ a = Y) (vs : ∀ a, M.mem a W ↔ M.mem a V ∨ a = V)
include k trace part ys vs

private theoremₛ Itb_part_d.fill_l :
    ∃ f, Fn0_d A W f ∧ (∀ ⦃x a⦄, Rd_entry_d x a g → Rd_entry_d x a f) ∧
      ∀ ⦃x a⦄, Rd_entry_d x a f → Itb_fill_d X D g Y V x a := by
  have yv : M.MemberSubset Y V := fun a h => (ys a).mpr (.inl h)
  have vw : M.MemberSubset V W := fun a h => (vs a).mpr (.inl h)
  have inV := (ys Y).mpr (.inr rfl)
  have inW := (vs V).mpr (.inr rfl)
  obtainₛ U,prod := ⟪A ×ₖ W⟫
  obtainₛ f,read := ⟪s ∈ U | ∃ x ∈ A, ∃ a ∈ W, kpair0_sat_l(s,x,a) ∧ Itb_fill_d(X,D,g,Y,V,x,a)⟫ via₀ k
  have intro' {x a} (xa : M.mem x A) (aw : M.mem a W) (test : Itb_fill_d X D g Y V x a) :
      Rd_entry_d x a f := by
    obtain_dep ⟨s,tag⟩ := (kp_pair_l k).total x a
    exact ⟨s,tag,(read _).mpr ⟨(prod _).mpr ⟨x,xa,a,aw,tag⟩,x,xa,a,aw,tag,test⟩⟩
  have fill {x a} (xa : Rd_entry_d x a f) : Itb_fill_d X D g Y V x a := by
    obtain_dep ⟨s,key,sf⟩ := xa
    obtain_dep ⟨_,u,_,v,_,tag,ok⟩ := (read s).mp sf
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M key tag
    exact ok
  have inc {x a} (xa : Rd_entry_d x a g) : Rd_entry_d x a f := by
    obtain ⟨xd,ay⟩ := part.values.bound_l xa
    exact intro' (trace.names _ (part.sub _ xd)) (vw _ (yv _ ay))
      ⟨iff_of_true (yv _ ay) (part.sub _ xd),iff_of_true ay xd,fun _ => xa⟩
  refine ⟨f,⟨fun s sf => (prod s).mp ((read s).mp sf).1,?_,?_⟩,fun {_ _} => inc,fun {_ _} => fill⟩
  · intro x xa
    by_cases xd : M.mem x D
    · obtain_dep ⟨a,ay,e⟩ := part.values.2.1 _ xd
      exact ⟨a,vw _ (yv _ ay),inc e⟩
    by_cases xx : M.mem x X
    · exact ⟨Y,vw _ inV,intro' xa (vw _ inV) ⟨iff_of_true inV xx,iff_of_false
        (KP.mem_irrefl_d k Y) xd,fun h => (xd h).elim⟩⟩
    · exact ⟨V,inW,intro' xa inW ⟨iff_of_false (KP.mem_irrefl_d k V) xx,
        iff_of_false (fun h => KP.mem_irrefl_d k V (yv V h)) xd,fun h => (xd h).elim⟩⟩
  · intro x _ a aw b bw xa xb
    have ha := fill xa
    have hb := fill xb
    by_cases xd : M.mem x D
    · exact (fn0_function_l k part.values).1.2 _ _ _ (ha.2.2 xd) (hb.2.2 xd)
    by_cases xx : M.mem x X
    · have label a (h : Itb_fill_d X D g Y V x a) :=
        ((ys a).mp (h.1.mpr xx)).resolve_left (mt h.2.1.mp xd)
      exact (label _ ha).trans (label _ hb).symm
    exact (((vs a).mp aw).resolve_left (mt ha.1.mp xx)).trans
      (((vs b).mp bw).resolve_left (mt hb.1.mp xx)).symm

omit part ys vs in
theoremₛ Itb_trace_d.above_l (tree : It_order_d α T) (ib : M.mem i B) :
    ∃ x j, M.mem x X ∧ Rd_entry_d x j p ∧ Rd_entry_d i j T := by
  obtain_dep ⟨x,j,xx,xj,le⟩ := trace.cofinal i (trace.branch.subset _ ib)
  have jb := (trace.active xj).mp xx
  refine ⟨x,j,xx,xj,?_⟩
  rcases trace.branch.chain _ _ ib jb with ij | ji
  · exact ij
  rcases tree.forward _ _ ji with rfl | ji'
  · exact ji
  have oi := tree.ordinal.mem (trace.branch.subset _ ib)
  exact (KP.mem_irrefl_d k i (le.elim (fun e => e.symm ▸ ji') (fun ij => oi.transitive _ ji' _ ij))).elim

theoremₛ Itb_part_d.marks_l (tree : It_order_d α T) (proj : Fn0_d A α p) (ty : M.TransitiveSet Y) :
    ∃ f, Itb_marks_d α T A p E R Y P Q L H V W f ∧ ∀ i, M.mem i B ↔ Itb_on_d A V α p T f i := by
  obtain_dep ⟨f,fn,inc,fill⟩ := part.fill_l k trace ys vs
  have unique := (fn0_function_l k fn).1.2
  have value {x a} (xa : Rd_entry_d x a f) (ay : M.mem a Y) :=
    (fill xa).2.2 ((fill xa).2.1.mp ay)
  refine ⟨f,⟨fn,fun b by' => (part.onto b by').imp fun _ e => inc e,?_,?_⟩,?_⟩
  · intro i ia
    obtain_dep ⟨x,j,xx,xj,le⟩ := trace.cofinal i ia
    obtain_dep ⟨a,_,xa⟩ := fn.2.1 x (trace.names _ xx)
    exact ⟨x,a,j,xa,(fill xa).1.mpr xx,xj,le⟩
  · intro x a y b xa yb
    have atX := (fill xa).1.mp
    refine ⟨fun eq => unique _ _ _ xa (eq.symm ▸ yb),⟨?_,?_,?_⟩,?_,?_⟩
    · intro c cy xc
      exact unique _ _ _ xa (inc (part.mark (fn.bound_l xa).1 cy xc))
    · exact fun av xl => (fill xa).2.1.mpr (part.cover (atX av) xl)
    · exact fun ay => part.predicate (value xa ay)
    · intro i _ j _ xi yj bv
      have jb := (trace.active yj).mp ((fill yb).1.mp bv)
      exact ⟨fun ij => (fill xa).1.mpr ((trace.active xi).mpr (trace.branch.down _ _ ij jb)),
        fun av => trace.branch.chain _ _ ((trace.active xi).mp (atX av)) jb⟩
    · intro av by'
      have g' := value yb by'
      have eq := part.equal (atX av) g'
      have rel := part.below (atX av) g'
      have low (xy : Rd_entry_d x y R) : M.mem a b := by
        obtain_dep ⟨c,xc,cb⟩ := rel.mp xy
        exact unique _ _ _ (inc xc) xa ▸ cb
      have ay (ab : M.mem a b) := ty _ by' _ ab
      exact ⟨eq.trans ⟨fun xb => unique _ _ _ xa (inc xb),fun e => value (e ▸ xa) by'⟩,
        ⟨low,fun ab => rel.mpr ⟨a,value xa (ay ab),ab⟩⟩,fun xy => ay (low xy)⟩
  · intro i
    constructor
    · intro ib
      obtain_dep ⟨x,j,xx,xj,ij⟩ := trace.above_l k tree ib
      obtain_dep ⟨a,_,xa⟩ := fn.2.1 _ (trace.names _ xx)
      exact ⟨x,trace.names _ xx,a,(fill xa).1.mpr xx,j,(proj.bound_l xj).2,xa,xj,ij⟩
    · rintro ⟨x,_,a,av,j,_,xa,xj,ij⟩
      exact trace.branch.down _ _ ij ((trace.active xj).mp ((fill xa).1.mp av))

end YesMetaZFC.SetTheory.LargeCardinal
