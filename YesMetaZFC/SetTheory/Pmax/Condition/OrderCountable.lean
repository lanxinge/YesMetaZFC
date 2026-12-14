import YesMetaZFC.SetTheory.InnerModel.Recursion.Injection
import YesMetaZFC.SetTheory.Pmax.Condition.ConditionUniform
import YesMetaZFC.SetTheory.Pmax.Hull.TransitiveKP

/-! # 弱条件模型中的可数满像 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

/-- 将计数图限制到一个给定子集，仍由同一个 KP 模型构造。 -/
theoremₛ co_injection_restrict_l (K : M.Models KP) {X Y W f}
    (sub : M.MemberSubset X Y) (inj : M.IsSetInjectionFromTo (kp_pair_l K) f Y W) :
    M.CardinalLessOrEqual (kp_pair_l K) X W := by
  let φ : Delta0BinarySchema 1 := {code := closedₛ rd_entry0_m (.bound 1) .newest (.bound 2),delta0 := deltaₛ rd_entry0_delta_l ..}
  let ρ : Env M 1 := ⟨fun _ => f,fun _ => f⟩
  have read x y : φ.toBinarySchema.denote ρ x y ↔ Rd_entry_d x y f := readₛ rd_entry0_sat_l K.1 ..
  obtain_dep ⟨g,fn,rows⟩ := co_bounded_graph_l K φ ρ (A := X) (B := W) (by
    intro x xx
    exact (inj.1.2.2 x (sub x xx)).imp fun y h => ⟨h.1,(read x y).mpr h.2⟩)
    (fun x _ a b xa xb => inj.1.1.2 x a b ((read x a).mp xa) ((read x b).mp xb))
  exact ⟨g,fn0_function_l K fn,fun x y n xn yn => inj.2 x y n
    ((read x n).mp ((rows x n).mp xn).2) ((read y n).mp ((rows y n).mp yn).2)⟩

private set_predicate Co_range_index0_d / co_range_index0_m (X F R y n) in M :=
  ⟪∃ x ∈ X, rd_entry0_sat_l(x,n,F) ∧ rd_entry0_sat_l(x,y,R)⟫

private theoremₛ co_range_index0_delta_l {d} (X F R y n : Term d) :
    (co_range_index0_m X F R y n).IsDelta0 :=
  .existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))

/-- 单值关系的值域继承源集的序数大小界。对每个值取最小的原像编号；
    有界分离和收集足够，关系可只在源集的一部分上有值。 -/
theoremₛ co_relation_image_bound_l (K) {W X Y R}
    (ord : M.IsOrdinal W) (size : M.CardinalLessOrEqual (kp_pair_l K) X W)
    (onto : ∀ y, M.mem y Y → ∃ x, M.mem x X ∧ Rd_entry_d x y R)
    (single : ∀ x y z, M.mem x X → M.mem y Y → M.mem z Y → Rd_entry_d x y R → Rd_entry_d x z R → y = z) :
    M.CardinalLessOrEqual (kp_pair_l K) Y W := by
  obtain_dep ⟨F,inj⟩ := size
  let φ : Delta0BinarySchema 4 := {
    code := closedₛ .conj (.mem .newest (.bound 5)) (.conj (co_range_index0_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest)
      (Formula.forallMem .newest (.neg (co_range_index0_m (.bound 3) (.bound 4) (.bound 5) (.bound 2) .newest))))
    delta0 := deltaₛ .conj (.mem ..) (.conj (co_range_index0_delta_l ..) (.forallMem _ (.neg (co_range_index0_delta_l ..)))) }
  let ρ : Env M 4 := ⟨fun i => [X,F,R,W].get i,fun _ => W⟩
  have read y n : φ.toBinarySchema.denote ρ y n ↔ M.mem n W ∧ Co_range_index0_d X F R y n ∧
      ∀ m, M.mem m n → ¬ Co_range_index0_d X F R y m := by
    simp only [φ,schema_eval,Formula.satisfies_mem_iff,Formula.satisfies_conj_iff,
      Formula.satisfies_neg_iff,Formula.satisfies_forallMem_iff,co_range_index0_sat_l K.1]
    rfl
  obtain_dep ⟨g,fn,rows⟩ := co_bounded_graph_l K φ ρ (A := Y) (B := W) (by
    intro y yY
    obtainₛ U, test := ⟪n ∈ W | Co_range_index0_d(X, F, R, y, n)⟫ via₀ K
    obtain_dep ⟨x,xX,xy⟩ := onto y yY
    obtain_dep ⟨n,nW,xn⟩ := inj.1.2.2 x xX
    obtain_dep ⟨m,mU,min⟩ := ord.wellOrder.least U (fun i iU => ((test i).mp iU).1)
      ⟨n,(test n).mpr ⟨nW,x,xX,xn,xy⟩⟩
    obtain_dep ⟨mW,fiber⟩ := (test m).mp mU
    exact ⟨m,mW,(read y m).mpr ⟨mW,fiber,fun t tm ty => by
      rcases min t ((test t).mpr ⟨ord.transitive m mW t tm,ty⟩) with eq | mt
      · exact KP.mem_irrefl_d K m ((K.1.eq_of_same_members m t eq).symm ▸ tm)
      · exact KP.mem_irrefl_d K m (ord.wellOrder.linear.trans m mW t (ord.transitive m mW t tm) m mW mt tm)⟩⟩) (by
    intro y _ n m hn hm
    obtain_dep ⟨nW,ny,nmin⟩ := (read y n).mp hn
    obtain_dep ⟨mW,my,mmin⟩ := (read y m).mp hm
    rcases ord.wellOrder.linear.compare n nW m mW with eq | nm | mn
    · exact K.1.eq_of_same_members n m eq
    · exact (mmin n nm ny).elim
    · exact (nmin m mn my).elim)
  refine ⟨g,fn0_function_l K fn,fun y z n yn zn => ?_⟩
  obtain_dep ⟨yY,hy⟩ := (rows y n).mp yn
  obtain_dep ⟨zY,hz⟩ := (rows z n).mp zn
  obtain_dep ⟨x,xX,xn,xy⟩ := ((read y n).mp hy).2.1
  obtain_dep ⟨v,_,vn,vz⟩ := ((read z n).mp hz).2.1
  exact single x y z xX yY zY xy (inj.2 x v n xn vn ▸ vz)

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

/-- 单射的实际图在传递 KP 内外满足同一判据。 -/
theoremₛ co_injection_inside_l {c E L X Y f}
    (src : Smem_d I c E L) (tr : M.TransitiveSet E)
    (K : (smdl_structure_l I (R := L) src.1.2.1).Models KP)
    (xE : M.mem X E) (yE : M.mem Y E) (fE : M.mem f E) :
    let N := smdl_structure_l I (R := L) src.1.2.1
    N.IsSetInjectionFromTo (kp_pair_l K) ⟨f,fE⟩ ⟨X,xE⟩ ⟨Y,yE⟩ ↔ M.IsSetInjectionFromTo I f X Y := by
  let N := smdl_structure_l I (R := L) src.1.2.1
  let ρ : Env N 3 := ⟨fun i => [⟨X,xE⟩,⟨Y,yE⟩,⟨f,fE⟩].get i,fun _ => ⟨X,xE⟩⟩
  exact (co_inj0_iff_l K).symm.trans ((co_inj0_sat_l K.1 ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans
    ((smem_delta_image_l I src tr (co_inj0_delta_l ..) ρ).trans
      ((co_inj0_sat_l Z.1 (image_env_l Subtype.val ρ) (.bound 0) (.bound 1) (.bound 2)).trans (co_inj0_iff_l k))))

/-- 在同一个传递模型内给单值关系的满像计数，输出原集合图。 -/
theoremₛ co_relation_image_inside_l {c E L W X Y R f}
    (src tr)
    (K : (smdl_structure_l I (R := L) src.1.2.1).Models KP)
    (wE : M.mem W E) (xE yE) (rE : M.mem R E) (fE ord) (size : M.IsSetInjectionFromTo I f X W)
    (onto single) :
    ∃ g, M.mem g E ∧ M.IsSetInjectionFromTo I g Y W := by
  let N := smdl_structure_l I (R := L) src.1.2.1
  let w : N.Domain := ⟨W,wE⟩
  let a : N.Domain := ⟨X,xE⟩
  let b : N.Domain := ⟨Y,yE⟩
  let r : N.Domain := ⟨R,rE⟩
  let ρ : Env N 1 := ⟨fun _ => w,fun _ => w⟩
  let e : N.Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have mem x y := smem_member_l I src.1 src.2 x y
  have entry (x y r : N.Domain) : Rd_entry_d x y r ↔ Rd_entry_d x.val y.val r.val := by
    let η : Env N 3 := ⟨fun i => [x,y,r].get i,fun _ => x⟩
    exact (rd_entry0_sat_l K.1 η (.bound 0) (.bound 1) (.bound 2)).symm.trans
      ((smem_delta_image_l I src tr (rd_entry0_delta_l ..) η).trans (rd_entry0_sat_l Z.1 ..))
  have ow : N.IsOrdinal w := (KP.ord0_sat_l K ρ .newest).mp
    ((smem_delta_image_l I src tr (KP.ord0_delta_l _) ρ).mpr
      ((KP.ord0_sat_l k (image_env_l e ρ) .newest).mpr ord))
  obtain_dep ⟨g,gi⟩ := co_relation_image_bound_l K (X := a) (Y := b) (R := r) ow
    ⟨⟨f,fE⟩,by balance [Iff.mpr, co_injection_inside_l]⟩ (fun y yb => by
      obtain_dep ⟨x,h,xy⟩ := onto y.val ((mem y b).mp yb)
      let x₀ : N.Domain := ⟨x,tr X xE x h⟩
      exact ⟨x₀,(mem x₀ a).mpr h,(entry x₀ y r).mpr xy⟩)
    (fun x y z xa yb zb xy xz => ei (single x.val y.val z.val ((mem x a).mp xa) ((mem y b).mp yb)
      ((mem z b).mp zb) ((entry x y r).mp xy) ((entry x z r).mp xz)))
  exact ⟨g.val,g.property,by balance [Iff.mp, co_injection_inside_l, g.property]⟩

end YesMetaZFC.SetTheory.Pmax
