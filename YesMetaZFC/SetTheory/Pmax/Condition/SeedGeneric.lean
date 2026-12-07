import YesMetaZFC.SetTheory.Pmax.Iteration.GenericIdeal
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationGenericSyntax
import YesMetaZFC.Model.Forcing.Order.GenericTreeGround

/-! # 单个可数条件模型的实际带种子商泛型 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

noncomputable def Co_normal_d (D κ U : M.Domain) : Prop :=
  ∀ A r, M.mem A U → M.mem r D → Fn0_d A κ r →
    (∀ a b, M.mem a A → Rd_entry_d a b r → M.mem b a) →
    ∃ b B, M.mem b κ ∧ M.mem B U ∧ M.MemberSubset B A ∧ ∀ a, M.mem a B → Rd_entry_d a b r

/-- 传递模型中，原偏序的载体、顺序和排除元逐项保持。 -/
theorem co_cond_order_native_l {D c R Q T z : M.Domain}
    (tr : M.TransitiveSet D) (src : Smem_d I c D R)
    (kD : (smdl_structure_l I (R := R) src.1.2.1).Models KP)
    (qD : M.mem Q D) (tD : M.mem T D) (zD : M.mem z D) (O : Cond_order_d M Q T z) :
    Cond_order_d (smdl_structure_l I (R := R) src.1.2.1) ⟨Q,qD⟩ ⟨T,tD⟩ ⟨z,zD⟩ := by
  let L := smdl_structure_l I (R := R) src.1.2.1
  let e : L.Domain → M.Domain := Subtype.val
  let q : L.Domain := ⟨Q,qD⟩
  let t : L.Domain := ⟨T,tD⟩
  let s : L.Domain := ⟨z,zD⟩
  have full := smem_full_l I src tr
  have inj : Function.Injective e := fun _ _ h => Subtype.ext h
  have mem := smem_member_l I src.1 src.2
  have ent := image_entry_iff_l e inj full (KP.exists_pair kD) Z.1
  exact ⟨fun a aq => (ent a a t).mpr (O.refl a.val ((mem a q).mp aq)),
    fun a b c aq bq cq ab bc => (ent a c t).mpr (O.trans a.val b.val c.val
      ((mem a q).mp aq) ((mem b q).mp bq) ((mem c q).mp cq) ((ent a b t).mp ab) ((ent b c t).mp bc)),
    fun a aq as => Subtype.ext (O.zero a.val ((mem a q).mp aq) ((ent a s t).mp as))⟩

/-- 枚举模型本身，逐项命中其中的全局稠密集，得到包含实际种子的滤子。
    模型只需 KP 即可把其局部稠密集转成全局要求。 -/
theorem co_seed_generic_l {ω D c R Q T p : M.Domain} (hw : M.IsOmega ω) (dc : Dc_d I ω)
    (tr : M.TransitiveSet D) (src : Smem_d I c D R)
    (kD : (smdl_structure_l I (R := R) src.1.2.1).Models KP)
    (count : M.CardinalLessOrEqual I D ω) (qD : M.mem Q D) (tD : M.mem T D)
    (order : Cond_order_d M Q T Q) (pq : M.mem p Q) :
    ∃ U, M.mem p U ∧ Gset_d Q T Q D U ∧
      Generic_d (smdl_structure_l I (R := R) src.1.2.1) ⟨Q,qD⟩ ⟨T,tD⟩ ⟨Q,qD⟩ (fun x => M.mem x.val U) := by
  obtain_dep ⟨h,hi⟩ := count
  obtain_dep ⟨e,ef,retract⟩ := ZF.injection_retract_l I Z hi (fun _ h => h) (tr Q qD p pq)
  obtain_dep ⟨f,u,ff,fu,run,zero⟩ := gn_run_exists_l Z hw dc order ef pq
  obtain_dep ⟨N,E,U,range,reads,entries,g,_⟩ := gn_run_filter_l Z hw order (fn0_of_function_l kp ef) ff fu run
  have old x : M.mem x N ↔ M.mem x D := ⟨fun xN => ((range x).mp xN).elim fun _ h => ef.output_mem_of_pairMember h,
    fun xd => by
      obtain_dep ⟨i,_,xi⟩ := hi.1.2.2 x xd
      exact (range x).mpr ⟨i,retract x i xi⟩⟩
  obtain_dep ⟨z,hz,_⟩ := hw.1.1
  have pu := (entries p).mpr ⟨pq,z,p,zero z hz,order.refl p pq⟩
  let L := smdl_structure_l I (R := R) src.1.2.1
  let j : L.Domain → M.Domain := Subtype.val
  have mem := smem_member_l I src.1 src.2
  have inj : Function.Injective j := fun _ _ h => Subtype.ext h
  have full := smem_full_l I src tr
  have localOrder := co_cond_order_native_l Z tr src kD qD tD qD order
  have native := Gset_d.ground_global_kp_l Z.1 j inj full kD localOrder
    (fun A dense => (reads A.val).mpr ⟨(old _).mpr A.property,image_global_dense_kp_l Z.1 j inj full kD dense⟩) g
  refine ⟨U,pu,⟨g.proper,g.inhabited,g.upward,g.directed,?_⟩,native⟩
  intro a au A ad dense
  let v : L.Domain := ⟨a,tr Q qD a (g.proper a au).1⟩
  let B : L.Domain := ⟨A,ad⟩
  obtain_dep ⟨s,su,sB⟩ := native.meets v au B ((image_dense_set_kp_l Z.1 j inj full kD).mp dense)
  exact ⟨s.val,su,(mem s B).mp sB⟩

private theorem co_native_subset_l {D c R : M.Domain} (tr : M.TransitiveSet D) (src : Smem_d I c D R)
    (a b : (smdl_structure_l I (R := R) src.1.2.1).Domain) :
    (smdl_structure_l I (R := R) src.1.2.1).MemberSubset a b ↔ M.MemberSubset a.val b.val := by
  have mem := smem_member_l I src.1 src.2
  exact ⟨fun h x xa => (mem ⟨x,tr a.val a.property x xa⟩ b).mp
    (h _ ((mem ⟨x,tr a.val a.property x xa⟩ a).mpr xa)),
    fun h x xa => (mem x b).mpr (h x.val ((mem x a).mp xa))⟩

private theorem co_pos_order_l {D c R Q T : M.Domain} (tr : M.TransitiveSet D) (src : Smem_d I c D R)
    (kD : (smdl_structure_l I (R := R) src.1.2.1).Models KP)
    (qD : M.mem Q D) (tD : M.mem T D)
    (ord : ∀ a b, Entry_d M a b T ↔ M.mem a Q ∧ M.mem b Q ∧ M.MemberSubset a b) :
    let L := smdl_structure_l I (R := R) src.1.2.1
    ∀ a b : L.Domain, Entry_d L a b ⟨T,tD⟩ ↔ L.mem a ⟨Q,qD⟩ ∧ L.mem b ⟨Q,qD⟩ ∧ L.MemberSubset a b := by
  intro L a b
  have mem := smem_member_l I src.1 src.2
  have ent := image_entry_iff_l (Subtype.val : L.Domain → M.Domain) (fun _ _ h => Subtype.ext h)
    (smem_full_l I src tr) (KP.exists_pair kD) Z.1
  exact (ent a b ⟨T,tD⟩).trans ((ord a.val b.val).trans (and_congr (mem a ⟨Q,qD⟩).symm
    (and_congr (mem b ⟨Q,qD⟩).symm (co_native_subset_l Z tr src a b).symm)))

/-- 任意实际后继的正集泛型在源幂集上是超滤，且对源内的回归函数正规。 -/
theorem co_pos_generic_props_l {κ D c R P J q H : M.Domain}
    (tr : M.TransitiveSet D) (src : Smem_d I c D R)
    (kD : (smdl_structure_l I (R := R) src.1.2.1).Models KP)
    (κD : M.mem κ D) (pD : M.mem P D) (jD : M.mem J D)
    (power : FilterZF.Source_d D κ P)
    (ideal : Id_ideal_d (M := smdl_structure_l I (R := R) src.1.2.1) ⟨κ,κD⟩ ⟨J,jD⟩)
    (normal : Id_normal_d (M := smdl_structure_l I (R := R) src.1.2.1) ⟨κ,κD⟩ ⟨J,jD⟩)
    (raw : Il_pos_generic_d D R κ J q H) :
    FilterZF.Rel_ultra_d (ℳ := M) κ P H ∧ Co_normal_d D κ H ∧ ∀ A, M.mem A H → ¬ M.mem A J := by
  obtain_dep ⟨Q,T,qD,tD,_,pos,ord,_,ultra⟩ := il_ideal_generic_l Z tr src kD κD pD jD power ideal
  let L := smdl_structure_l I (R := R) src.1.2.1
  let e : L.Domain → M.Domain := Subtype.val
  let k : L.Domain := ⟨κ,κD⟩
  let j : L.Domain := ⟨J,jD⟩
  have mem := smem_member_l I src.1 src.2
  have inj : Function.Injective e := fun _ _ h => Subtype.ext h
  have full := smem_full_l I src tr
  have ent := image_entry_iff_l e inj full (KP.exists_pair kD) Z.1
  have same : q = Q := Z.1.eq_of_same_members q Q fun a => by
    have positive (aD : M.mem a D) : M.mem a q ↔ M.mem a Q := by
      let v : L.Domain := ⟨a,aD⟩
      have sub : Il_raw_subset_d D R a κ ↔ M.MemberSubset a κ :=
        (show Il_raw_subset_d D R a κ ↔ L.MemberSubset v k from
          ⟨fun h x hx => h x.val x.property hx,fun h x xD hx => h ⟨x,xD⟩ hx⟩).trans
          (co_native_subset_l Z tr src v k)
      exact (show M.mem a q ↔ Rd_entry_d a q R from ⟨fun h => (src.2 a q).mpr ⟨aD,raw.1,h⟩,fun h => ((src.2 a q).mp h).2.2⟩).trans
        ((raw.2.2.1 a aD).trans ((and_congr sub (not_congr (mem v j))).trans
          ((and_congr (show M.MemberSubset a κ ↔ M.mem a P from
            ⟨fun h => (power a).mpr ⟨aD,h⟩,fun h => ((power a).mp h).2⟩) Iff.rfl).trans (pos a).symm)))
    exact ⟨fun h => (positive (tr q raw.1 a h)).mp h,fun h => (positive (tr Q qD a h)).mpr h⟩
  subst q
  let q : L.Domain := ⟨Q,qD⟩
  let t : L.Domain := ⟨T,tD⟩
  have order₀ := co_pos_order_l Z tr src kD qD tD ord
  obtain_dep ⟨hD,positive,native⟩ := (il_pos_generic_iff_l Z src.1 k j q t order₀).mp raw
  let v (p : M.Domain) (ph : M.mem p H) : L.Domain := ⟨p,hD p ph⟩
  have proper p (ph : M.mem p H) : M.mem p Q ∧ p ≠ Q :=
    ⟨(mem (v p ph) q).mp (native.proper (v p ph) ph).1,
      fun eq => (native.proper (v p ph) ph).2 (Subtype.ext eq)⟩
  have g : Gset_d Q T Q D H := by
    refine ⟨proper,?_,?_,?_,?_⟩
    · obtain_dep ⟨a,ha⟩ := native.inhabited
      exact ⟨a.val,ha⟩
    · intro a b ah bQ ab
      let w : L.Domain := ⟨b,tr Q qD b bQ⟩
      exact native.upward (v a ah) w ah ((mem w q).mpr bQ) ((ent (v a ah) w t).mpr ab)
    · intro a b ah bh
      obtain_dep ⟨w,wh,wa,wb⟩ := native.directed (v a ah) (v b bh) ah bh
      exact ⟨w.val,wh,(ent w (v a ah) t).mp wa,(ent w (v b bh) t).mp wb⟩
    · intro a ah A aD dense
      let w : L.Domain := ⟨A,aD⟩
      obtain_dep ⟨s,sh,sA⟩ := native.meets (v a ah) ah w ((image_dense_set_kp_l Z.1 e inj full kD).mp dense)
      exact ⟨s.val,sh,(mem s w).mp sA⟩
  refine ⟨ultra H g,?_,fun A ah => ((pos A).mp (proper A ah).1).2⟩
  intro A r ah rD rf reg
  let a := v A ah
  let s : L.Domain := ⟨r,rD⟩
  let ρ : Env L 3 := ⟨fun i => [a,k,s].get i,fun _ => a⟩
  have f₀ : Fn0_d a k s := (fn0_sat_l kD.1 ρ (.bound 0) (.bound 1) (.bound 2)).mp
    ((smem_delta_image_l I src tr (fn0_delta_l ..) ρ).mpr ((fn0_sat_l Z.1 (image_env_l e ρ) ..).mpr rf))
  obtain_dep ⟨b,B,bk,bh,ba,br⟩ := id_generic_normal_kp_l kD normal positive order₀ native (show M.mem a.val H from ah) f₀
    (fun x y xa xy => (mem y x).mpr (reg x.val y.val ((mem x a).mp xa) ((ent x y s).mp xy)))
  exact_pack ⟨b.val,B.val,(mem b k).mp bk,bh,(co_native_subset_l Z tr src B a).mp ba,
    fun x xB => (ent ⟨x,tr B.val B.property x xB⟩ b s).mp
      (br ⟨x,tr B.val B.property x xB⟩ ((mem ⟨x,tr B.val B.property x xB⟩ B).mpr xB))⟩

/-- 从种子构造实际泛型，随后使用与给定历史相同的超滤及正规性定理。 -/
theorem co_seed_ideal_l {ω κ D c R P J p : M.Domain} (hw : M.IsOmega ω) (dc : Dc_d I ω)
    (tr : M.TransitiveSet D) (src : Smem_d I c D R)
    (kD : (smdl_structure_l I (R := R) src.1.2.1).Models KP)
    (count : M.CardinalLessOrEqual I D ω) (κD : M.mem κ D) (pD : M.mem P D) (jD : M.mem J D)
    (power : FilterZF.Source_d D κ P)
    (ideal : Id_ideal_d (M := smdl_structure_l I (R := R) src.1.2.1) ⟨κ,κD⟩ ⟨J,jD⟩)
    (normal : Id_normal_d (M := smdl_structure_l I (R := R) src.1.2.1) ⟨κ,κD⟩ ⟨J,jD⟩)
    (pp : M.mem p P) (pj : ¬ M.mem p J) :
    ∃ Q U, M.mem p U ∧ Il_pos_generic_d D R κ J Q U ∧ FilterZF.Rel_ultra_d (ℳ := M) κ P U ∧
      Co_normal_d D κ U ∧ ∀ A, M.mem A U → ¬ M.mem A J := by
  obtain_dep ⟨Q,T,qD,tD,_,pos,ord,order,_⟩ := il_ideal_generic_l Z tr src kD κD pD jD power ideal
  obtain_dep ⟨U,pu,g,native⟩ := co_seed_generic_l Z hw dc tr src kD count qD tD order ((pos p).mpr ⟨pp,pj⟩)
  let L := smdl_structure_l I (R := R) src.1.2.1
  let k : L.Domain := ⟨κ,κD⟩
  let j : L.Domain := ⟨J,jD⟩
  let q : L.Domain := ⟨Q,qD⟩
  have mem := smem_member_l I src.1 src.2
  have positive : Id_pos_carrier_d k j q := fun a => (mem a q).trans ((pos a.val).trans
    (and_congr ((power a.val).trans ((and_iff_right a.property).trans (co_native_subset_l Z tr src a k).symm))
      (not_congr (mem a j).symm)))
  have raw := (il_pos_generic_iff_l Z src.1 k j q ⟨T,tD⟩ (co_pos_order_l Z tr src kD qD tD ord)).mpr
    ⟨fun x xu => tr Q qD x (g.proper x xu).1,positive,native⟩
  exact ⟨Q,U,pu,raw,co_pos_generic_props_l Z tr src kD κD pD jD power ideal normal raw⟩

end YesMetaZFC.SetTheory.Pmax
