import YesMetaZFC.Model.SetTheory.DependentChoice
import YesMetaZFC.Model.SetTheory.Internal.Quotient
import YesMetaZFC.SetTheory.KP.Natural
import YesMetaZFC.SetTheory.Collapse.RelationExistence

/-! # 编码行的有界下降列 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

variable (hE : Extensional M) in
set_predicate Il_descent0_d / il_descent0_m (ω X R b f) in M using hE :=
  ⟪Fn0_d(ω,X,f) ∧
    (∀ i ∈ ω, ∀ x ∈ X, rd_entry0_sat_l(i,x,f) → rd_entry0_sat_l(x,b,R)) ∧
    ∀ i ∈ ω, ∀ j ∈ ω, KP.succ0_sat_l(j,i) → ∀ x ∈ X, ∀ y ∈ X,
      rd_entry0_sat_l(i,x,f) → rd_entry0_sat_l(j,y,f) → rd_entry0_sat_l(y,x,R)⟫

theorem il_descent0_delta_l {n} (ω X R b f : Term n) : (il_descent0_m ω X R b f).IsDelta0 :=
  .conj (fn0_delta_l ..) (.conj (.forallMem _ (.forallMem _
    (.imp (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))))
    (.forallMem _ (.forallMem _ (.imp (KP.succ0_delta_l ..) (.forallMem _ (.forallMem _
      (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))))))))

variable (Z : M.Models ZF)
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

include Z in
/-- 取原下降图的第零个值，并实际删除首项。若原窗口的边传递，余下的整张
    下降图都在第零个值以下。 -/
theorem il_descent0_drop_l {ω X R b f z : M.Domain} (hw : M.IsOmega ω)
    (hz : ∀ x, ¬ M.mem x z) (zw : M.mem z ω)
    (d : Il_descent0_d ω X R b f)
    (trans : ∀ a c e, M.mem a X → M.mem c X → M.mem e X →
      Rd_entry_d a b R → Rd_entry_d c b R → Rd_entry_d e b R →
      Rd_entry_d a c R → Rd_entry_d c e R → Rd_entry_d a e R) :
    ∃ y g, M.mem y X ∧ Rd_entry_d z y f ∧ Rd_entry_d y b R ∧ Il_descent0_d ω X R y g := by
  obtain_dep ⟨y,yX,zy⟩ := d.1.2.1 z zw
  have yb := d.2.1 z zw y yX zy
  let ρ : Env M 4 := ⟨fun i => [ω,X,f,R].get i,fun _ => y⟩
  let η := ρ.push y
  let φ : UnarySchema 5 := {
    code := closedₛ Formula.forallMem (.bound 2) <|
      .imp (KP.succ0_m .newest (.bound 1)) <|
        Formula.forallMem (.bound 4) <|
          .imp (rd_entry0_m (.bound 1) .newest (.bound 6)) (rd_entry0_m .newest (.bound 3) (.bound 7)) }
  have holds n : φ.denote η n ↔
      ∀ m, M.mem m ω → M.SuccessorOf m n → ∀ x, M.mem x X → Rd_entry_d m x f → Rd_entry_d x y R := by
    simp only [φ,schema_eval,Formula.satisfies_forallMem_iff,Formula.satisfies_imp_iff,
      KP.succ0_sat_l kp.1,rd_entry0_sat_l Z.1]
    rfl
  have below : ∀ n, M.mem n ω → ∀ m, M.mem m ω → M.SuccessorOf m n →
      ∀ x, M.mem x X → Rd_entry_d m x f → Rd_entry_d x y R := by
    intro n nw
    apply (holds n).mp
    refine hw.induction (fun n => φ.denote η n) (ZF.separation_exists_d Z φ η ω) ?_ ?_ n nw
    · intro e he
      have eq := Z.1.eq_of_same_members e z (fun p => iff_of_false (he p) (hz p))
      subst e
      exact (holds z).mpr fun m mw s x hx mx => d.2.2 z zw m mw s y yX x hx zy mx
    · intro n nw ih m mn
      apply (holds m).mpr
      intro l lw lm x hx lx
      have mw := hw.transitive kp l lw m lm.predecessor_mem
      obtain_dep ⟨c,cX,mc⟩ := d.1.2.1 m mw
      exact trans x c y hx cX yX (d.2.1 l lw x hx lx) (d.2.1 m mw c cX mc) yb
        (d.2.2 m mw l lw lm c cX x hx mc lx) ((holds n).mp ih m mw mn c cX mc)
  let ξ : Env M 2 := ⟨Fin.cases ω (fun _ => f),fun _ => z⟩
  let ψ : BinarySchema 2 := {
    code := closedₛ Formula.existsMem (.bound 2) <|
      .conj (KP.succ0_m .newest (.bound 2)) (rd_entry0_m .newest (.bound 1) (.bound 4)) }
  have spec n x : ψ.denote ξ n x ↔ ∃ s, M.mem s ω ∧ M.SuccessorOf s n ∧ Rd_entry_d s x f := by
    simp only [ψ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      KP.succ0_sat_l kp.1,rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨g,fn,read⟩ := ZF.exists_setFunctionFromTo_of_denote Z I ψ ξ (source := ω) (target := X)
    (fun n nw => by
      obtain_dep ⟨s,ns,sw⟩ := hw.1.2 n nw
      obtain_dep ⟨x,_,sx⟩ := d.1.2.1 s sw
      exact ⟨x,(spec n x).mpr ⟨s,sw,ns,sx⟩⟩)
    (fun n _ x c hx hc => by
      obtain_dep ⟨s,sw,sn,sx⟩ := (spec n x).mp hx
      obtain_dep ⟨t,tw,tn,tc⟩ := (spec n c).mp hc
      exact d.1.2.2 s sw x (d.1.bound_l sx).2 c (d.1.bound_l tc).2 sx
        ((Structure.SuccessorOf.eq Z.1 sn tn).symm ▸ tc))
    (fun n x _ nx => ((spec n x).mp nx).elim fun _ h => (d.1.bound_l h.2.2).2)
  refine_pack ⟨y,g,yX,zy,yb,fn0_of_function_l kp fn,?_,?_⟩
  · intro n nw x hx nx
    obtain_dep ⟨m,mw,mn,mx⟩ := (spec n x).mp ((read n x).mp nx).2
    exact below n nw m mw mn x hx mx
  · intro n _ m _ mn x hx c hc nx mc
    obtain_dep ⟨s,sw,sn,sx⟩ := (spec n x).mp ((read n x).mp nx).2
    obtain_dep ⟨t,tw,tm,tc⟩ := (spec m c).mp ((read m c).mp mc).2
    have eq := Structure.SuccessorOf.eq Z.1 mn sn
    exact d.2.2 s sw t tw (eq ▸ tm) x hx c hc sx tc

/-- 实际函数记录一段关系上的整条下降列。 -/
noncomputable def Il_descent_d (ω X R f : M.Domain) : Prop :=
  Fn0_d ω X f ∧ ∀ i, M.mem i ω → ∀ j, M.mem j ω → M.SuccessorOf j i →
    ∀ x, M.mem x X → ∀ y, M.mem y X → Rd_entry_d i x f → Rd_entry_d j y f → Rd_entry_d y x R

/-- 从实际无极小元子集构造下降列，反向取同一列的实际值域。 -/
theorem il_relation_descent_l {ω X R : M.Domain} (hw : M.IsOmega ω) (dc : Dc_d I ω) :
    ¬ Wf_rel_d X R ↔ ∃ f, Il_descent_d ω X R f := by
  classical
  constructor
  · intro bad
    obtain_dep ⟨S,SX,⟨a,as⟩,down⟩ : ∃ S, M.MemberSubset S X ∧ (∃ a, M.mem a S) ∧
        ∀ x, M.mem x S → ∃ y, M.mem y S ∧ Rd_entry_d y x R := by
      apply Classical.byContradiction
      intro h
      apply bad
      intro S SA ne
      apply Classical.byContradiction
      intro no
      exact h ⟨S,SA,ne,fun x xs => by
        apply Classical.byContradiction
        intro hn
        exact no ⟨x,xs,fun y ys yx => hn ⟨y,ys,yx⟩⟩⟩
    let η : Env M 1 := ⟨fun _ => R,fun _ => R⟩
    let ψ : BinarySchema 1 := {code := closedₛ rd_entry0_m .newest (.bound 1) (.bound 2)}
    obtain_dep ⟨T,_,edge⟩ := ZF.exists_setRelationOn_of_denote Z I ψ η S
    have spec x y : Rd_entry_d x y T ↔ M.mem x S ∧ M.mem y S ∧ Rd_entry_d y x R :=
      (edge x y).trans (and_congr_right fun _ => and_congr_right fun _ => readₛ rd_entry0_sat_l Z.1 ..)
    obtain_dep ⟨f,fn,_,step⟩ := dc S T a as (fun x xs => (down x xs).imp fun y h => ⟨h.1,(spec x y).mpr ⟨xs,h⟩⟩)
    exact ⟨f,(fn0_of_function_l kp fn).mono_target_l SX,
      fun i _ j _ ij x _ y _ ix jy => ((spec x y).mp (step i j x y ij ix jy)).2.2⟩
  · rintro ⟨f,fn,step⟩ wf
    let ff := fn0_function_l kp fn
    obtain_dep ⟨S,spec⟩ := ZF.exists_range_of_setFunction Z I ff.1 ff.2.1
    have SX x (xs : M.mem x S) : M.mem x X := ((spec x).mp xs).elim fun _ ix => (fn.bound_l ix).2
    obtain_dep ⟨o,_,ow⟩ := hw.1.1
    obtain_dep ⟨x,_,ox⟩ := fn.2.1 o ow
    obtain_dep ⟨y,ys,min⟩ := wf S SX ⟨x,(spec x).mpr ⟨o,ox⟩⟩
    obtain_dep ⟨i,iy⟩ := (spec y).mp ys
    have h := fn.bound_l iy
    obtain_dep ⟨j,ij,jw⟩ := hw.1.2 i h.1
    obtain_dep ⟨z,zX,jz⟩ := fn.2.1 j jw
    exact min z ((spec z).mpr ⟨j,jz⟩) (step i h.1 j jw ij y h.2 z zX iy jz)

/-- 限定一个实际窗口时，下降函数仍用原坐标，值域正好落在该窗口内。 -/
theorem il_window_descent0_l {ω X R b : M.Domain} (hw : M.IsOmega ω) (dc : Dc_d I ω) :
    ∃ A, (∀ x, M.mem x A ↔ M.mem x X ∧ Rd_entry_d x b R) ∧
      (¬ Wf_rel_d A R ↔ ∃ f, Il_descent0_d ω X R b f) := by
  let ρ : Env M 2 := ⟨Fin.cases b (fun _ => R),fun _ => b⟩
  let φ : UnarySchema 2 := {code := closedₛ rd_entry0_m .newest (.bound 1) (.bound 2)}
  obtain_dep ⟨A,read⟩ := ZF.separation_exists_d Z φ ρ X
  have cut x : M.mem x A ↔ M.mem x X ∧ Rd_entry_d x b R :=
    (read x).trans (and_congr_right fun _ => readₛ rd_entry0_sat_l Z.1 (ρ.push x) ..)
  refine ⟨A,cut,(il_relation_descent_l Z hw dc).trans (exists_congr fun f => ⟨?_,?_⟩)⟩
  · rintro ⟨fn,step⟩
    exact ⟨fn.mono_target_l (fun x hx => ((cut x).mp hx).1),fun _ _ x _ ix => ((cut x).mp (fn.bound_l ix).2).2,
      fun i iw j jw ij x _ y _ ix jy => step i iw j jw ij x (fn.bound_l ix).2 y (fn.bound_l jy).2 ix jy⟩
  · rintro ⟨fn,low,step⟩
    exact ⟨fn.retarget_l (fun i x ix => (cut x).mpr ⟨(fn.bound_l ix).2,low i (fn.bound_l ix).1 x (fn.bound_l ix).2 ix⟩),
      fun i iw j jw ij x xA y yA ix jy => step i iw j jw ij x ((cut x).mp xA).1 y ((cut y).mp yA).1 ix jy⟩

include Z in
/-- 实际全域坍塌图把原关系的可达性还原为背景成员关系的可达性。 -/
theorem il_relation_external_wf_l {X R : M.Domain} (wf : WellFounded M.mem) (well : Wf_rel_d X R) :
    WellFounded (fun x y : {x // M.mem x X} => Rd_entry_d x.val y.val R) := by
  obtain_dep ⟨T,F,fn,collapse,_,_⟩ := wc_collapse_l kp (ZF.separates_l Z) well
  let D := {x // M.mem x X}
  let r : D → D → Prop := fun x y => Rd_entry_d x.val y.val R
  have move (v : M.Domain) (acc : Acc M.mem v) :
      ∀ a : D, Rd_entry_d a.val v F → Acc r a := by
    induction acc with
    | intro v _ ih =>
      intro a av
      refine .intro a fun c ca => ?_
      obtain_dep ⟨u,_,cu⟩ := fn.2.1 c.val c.property
      have uv := ((collapse.2 a.val v av).2.2 u).mpr ⟨c.val,c.property,ca,cu⟩
      exact ih u uv c cu
  refine ⟨fun a => ?_⟩
  obtain_dep ⟨v,_,av⟩ := fn.2.1 a.val a.property
  exact move v (wf.apply v) a av

/-- 整个关系行外部失败时，下降函数属于实际母背景。 -/
theorem il_external_relation_descent_l {ω X R : M.Domain} (hw : M.IsOmega ω) (dc : Dc_d I ω)
    (wf : WellFounded M.mem) (bad : ¬ WellFounded (fun x y : {x // M.mem x X} => Rd_entry_d x.val y.val R)) :
    ∃ f, Il_descent_d ω X R f :=
  (il_relation_descent_l Z hw dc).mp (fun well => bad (il_relation_external_wf_l Z wf well))

/-- 外部坏窗口产生背景里的实际下降图，可作为坏历史档案的见证。 -/
theorem il_external_window_descent_l {ω X R b : M.Domain} (hw : M.IsOmega ω) (dc : Dc_d I ω)
    (wf : WellFounded M.mem)
    (bad : ¬ WellFounded (fun x y : {x // M.mem x X ∧ Rd_entry_d x b R} => Rd_entry_d x.val y.val R)) :
    ∃ f, Il_descent0_d ω X R b f := by
  obtain_dep ⟨A,cut,check⟩ := il_window_descent0_l Z hw dc (X := X) (R := R) (b := b)
  apply check.mp
  intro well
  let f (x : {x // M.mem x X ∧ Rd_entry_d x b R}) : {x // M.mem x A} := ⟨x.val,(cut x.val).mpr x.property⟩
  exact bad (InvImage.wf f (il_relation_external_wf_l Z wf well))

/-- 一条实际下降函数已排除整个关系行的外部良基性。 -/
theorem il_descent_not_wf_l {ω c X R f : M.Domain} (hw : M.IsOmega ω) (src : Smdl_d I c X R)
    (down : Il_descent_d ω X R f) : ¬ WellFounded (smdl_structure_l I (R := R) src.2.1).mem := by
  intro wf
  let L := smdl_structure_l I (R := R) src.2.1
  have none (x : L.Domain) (acc : Acc L.mem x) : ¬ (∃ i, Rd_entry_d i x.val f) := by
    induction acc with
    | intro x _ ih =>
      rintro ⟨i,ix⟩
      have iw := (down.1.bound_l ix).1
      obtain_dep ⟨j,ij,jw⟩ := hw.1.2 i iw
      obtain_dep ⟨y,yX,jy⟩ := down.1.2.1 j jw
      exact ih ⟨y,yX⟩ (down.2 i iw j jw ij x.val x.property y yX ix jy) ⟨j,jy⟩
  obtain_dep ⟨z,_,zw⟩ := hw.1.1
  obtain_dep ⟨x,xX,zx⟩ := down.1.2.1 z zw
  exact none ⟨x,xX⟩ (wf.apply ⟨x,xX⟩) ⟨z,zx⟩

theorem il_descent0_not_wf_l {ω c X R b f : M.Domain} (hw : M.IsOmega ω) (src : Smdl_d I c X R)
    (down : Il_descent0_d ω X R b f) : ¬ WellFounded (smdl_structure_l I (R := R) src.2.1).mem :=
  il_descent_not_wf_l Z hw src ⟨down.1,down.2.2⟩

end YesMetaZFC.SetTheory.Pmax
