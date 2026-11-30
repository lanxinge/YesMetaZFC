import YesMetaZFC.SetTheory.LargeCardinal.Iteration.BranchOrdinalDescent
import YesMetaZFC.SetTheory.Card.Cofinality.OmegaAddition

/-! # 内部有限序数尾的实际递归和初等运输 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate It_tail_run_d / it_tail_run_m (ω a z U f) in M using Z.1 :=
  ⟪Fn0_d(ω,U,f) ∧ rd_entry0_sat_l(z,a,f) ∧
    ∀ n ∈ ω, ∀ m ∈ ω, ∀ x ∈ U, ∀ y ∈ U, KP.succ0_sat_l(m,n) →
      rd_entry0_sat_l(n,x,f) → rd_entry0_sat_l(m,y,f) → KP.succ0_sat_l(y,x)⟫

private theorem it_tail_run_delta_l {n} (ω a z U f : Term n) : (it_tail_run_m ω a z U f).IsDelta0 := by
  unfold it_tail_run_m
  repeat first
    | exact fn0_delta_l .. | exact rd_entry0_delta_l .. | exact KP.succ0_delta_l ..
    | apply Formula.IsDelta0.conj | apply Formula.IsDelta0.forallMem | apply Formula.IsDelta0.imp

/-- 有界后继递归的实际值是地面序数加法，归纳覆盖全部内部自然数。 -/
theorem It_tail_run_d.read_l {ω a z U f : M.Domain} (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (run : It_tail_run_d ω a z U f) : ∀ n x, Rd_entry_d n x f → M.IsOrdinalAddition I x a n := by
  let ff := fn0_function_l (ZF.modelsKP Z) run.1
  let ρ : Env M 2 := ⟨Fin.cases f (fun _ => a),fun _ => a⟩
  let φ : UnarySchema 2 := {code := closedₛ .forallE (.imp (rd_entry0_m (.bound 1) .newest (.bound 2))
    (Formula.isOrdinalAddition kpair_convention_l .newest (.bound 3) (.bound 1)))}
  have sat n : φ.denote ρ n ↔ ∀ x, Rd_entry_d n x f → M.IsOrdinalAddition I x a n := by
    simp only [φ,schema_eval,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,
      rd_entry0_sat_l Z.1,Formula.satisfies_isOrdinalAddition_iff I Z.1]
    rfl
  have all : ∀ n, M.mem n ω → φ.denote ρ n := by
    apply hw.induction _ (ZF.separation_exists_d Z φ ρ ω)
    · intro e empty
      have eq := Z.1.eq_of_same_members e z (fun x => iff_of_false (empty x) (zero x))
      subst e
      exact (sat z).mpr fun x zx => (ZF.ordinalAddition_zero_iff Z I zero).mpr (ff.1.2 z x a zx run.2.1)
    · intro n hn ih m su
      apply (sat m).mpr
      intro y my
      obtain ⟨x,hx,nx⟩ := ff.2.2 n hn
      have add := (sat n).mp ih x nx
      exact (ZF.ordinalAddition_successor_iff Z I (hw.members_areOrdinals (ZF.modelsKP Z) n hn) su).mpr
        ⟨x,add,run.2.2 n hn m (ff.input_mem_of_pairMember my) x hx y (ff.output_mem_of_pairMember my) su nx my⟩
  exact fun n x nx => (sat n).mp (all n (ff.input_mem_of_pairMember nx)) x nx

/-- 根秩层中有整张 ω 后继递归图，图的值域由同一个较早极限层界住。 -/
private theorem it_tail_run_rank_l {ω η W z a : M.Domain} (hw : M.IsOmega ω)
    (reg : M.IsRegularCardinal I η) (wη : M.mem ω η) (rank : V_d I η W)
    (zero : ∀ x, ¬ M.mem x z) (zw : M.mem z ω) (oa : M.IsOrdinal a) (aW : M.mem a W) :
    ∃ U f, M.mem U W ∧ M.mem f W ∧ It_tail_run_d ω a z U f := by
  have aη := ZF.v_ordinal_height_l Z rank oa aW
  obtain ⟨U,_,lim,au,uη,_⟩ := ZF.oa_omega_bound_l Z I hw reg.isLimitOrdinal reg wη aη
  let ρ : Env M 1 := ⟨fun _ => a,fun _ => a⟩
  let φ : BinarySchema 1 := {code := closedₛ Formula.isOrdinalAddition kpair_convention_l .newest (.bound 2) (.bound 1)}
  have sat n x : φ.denote ρ n x ↔ M.IsOrdinalAddition I x a n := readₛ Formula.satisfies_isOrdinalAddition_iff I Z.1 ..
  have exists_add n (hn : M.mem n ω) := ZF.ordinalAddition_existsUnique Z I a (hw.members_areOrdinals (ZF.modelsKP Z) n hn)
  obtain ⟨f,ff,fs⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := ω) (target := U)
    (fun n hn => (exists_add n hn).imp fun x hx => (sat n x).mpr hx.1)
    (fun n hn x y hx hy => by
      obtain ⟨_,_,unique⟩ := exists_add n hn
      exact (unique x ((sat n x).mp hx)).trans (unique y ((sat n y).mp hy)).symm)
    (fun n x hn h => ZF.oa_finite_bound_l Z I hw lim au hn ((sat n x).mp h))
  have uW := ZF.v_ordinal_mem_l I Z rank uη
  have wW := ZF.v_ordinal_mem_l I Z rank wη
  obtain ⟨D,dW,wD,uD⟩ := v_joint_bound_l I rank wW uW
  have fW := v_relation_mem_l I rank reg.isLimitOrdinal dW (fun p hp => by
    obtain ⟨n,x,hp'⟩ := ff.1.1 p hp
    exact ⟨n,wD _ (ff.input_mem_of_pairMember ⟨p,hp',hp⟩),x,uD _ (ff.output_mem_of_pairMember ⟨p,hp',hp⟩),hp'⟩)
  refine ⟨U,f,uW,fW,fn0_of_function_l (ZF.modelsKP Z) ff,
    (fs z a).mpr ⟨zw,(sat z a).mpr ((ZF.ordinalAddition_zero_iff Z I zero).mpr rfl)⟩,?_⟩
  intro n hn m _ x _ y _ su nx my
  have add₁ := (sat n x).mp ((fs n x).mp nx).2
  have add₂ := (sat m y).mp ((fs m y).mp my).2
  obtain ⟨p,pAdd,yp⟩ := (ZF.ordinalAddition_successor_iff Z I (hw.members_areOrdinals (ZF.modelsKP Z) n hn) su).mp add₂
  obtain ⟨_,_,uniq⟩ := exists_add n hn
  exact ((uniq p pAdd).trans (uniq x add₁).symm) ▸ yp

private def it_tail_total_m : Formula 1 2 :=
  .forallE (.imp (KP.ord0_m .newest) (.existsE (.existsE
    (it_tail_run_m (.bound 4) (.bound 2) (.bound 3) (.bound 1) .newest))))

private theorem it_tail_total_closed_l : it_tail_total_m.FreeClosed :=
  ⟨by simp -implicitDefEqProofs, it_tail_run_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl⟩

/-- 实际秩复制的后继递归覆盖由正则根的同一句子传来。 -/
theorem it_tail_run_image_l {ω z η W c R X S d j : M.Domain}
    (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z) (zw : M.mem z ω)
    (reg : M.IsRegularCardinal I η) (wη : M.mem ω η) (rank : V_d I η W)
    (m : Smem_d I c W R) (n : Smem_d I d X S) (tr : M.TransitiveSet X)
    (map : Smap_d I ω c d W X j) :
    ∀ a, M.mem a X → M.IsOrdinal a → ∃ U f, M.mem U X ∧ M.mem f X ∧ It_tail_run_d ω a z U f := by
  have tr₀ := v_transitive_l I rank
  have wW := ZF.v_ordinal_mem_l I Z rank wη
  have zW := tr₀ ω wW z zw
  have root : Rr_truth_d I W R it_tail_total_m (Fin.cases z (fun _ : Fin 1 => ω)) := by
    let ρ : Env (smdl_structure_l I (R := R) m.1.2.1) 2 :=
      ⟨fun i => ⟨Fin.cases z (fun _ => ω) i,Fin.cases zW (fun _ => wW) i⟩,fun _ => ⟨z,zW⟩⟩
    refine ⟨Fin.cases zW (fun _ => wW),?_⟩
    change Formula.satisfies ρ it_tail_total_m
    simp only [it_tail_total_m,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,Formula.satisfies_exists_iff]
    intro a ord
    have oa := (KP.ord0_sat_l (ZF.modelsKP Z) ..).mp
      ((smem_delta_image_l I m tr₀ (KP.ord0_delta_l .newest) (ρ.push a)).mp ord)
    obtain ⟨U,f,hU,hf,run⟩ := it_tail_run_rank_l Z hw reg wη rank zero zw oa a.property
    exact ⟨⟨U,hU⟩,⟨f,hf⟩,(smem_delta_image_l I m tr₀ (it_tail_run_delta_l ..) (((ρ.push a).push ⟨U,hU⟩).push ⟨f,hf⟩)).mpr
      ((it_tail_run_sat_l Z ..).mpr run)⟩
  have zz := map.natural_l Z hw tr₀ tr m n wW z zw
  have ww := map.omega_l I Z hw tr₀ tr m n wW
  obtain ⟨h,sat⟩ := root.map_l I Z hw m.1 n.1 map it_tail_total_closed_l
    (w := Fin.cases z (fun _ : Fin 1 => ω)) (Fin.cases zz (fun _ => ww))
  let ρ : Env (smdl_structure_l I (R := S) n.1.2.1) 2 :=
    ⟨fun i => ⟨Fin.cases z (fun _ => ω) i,h i⟩,fun _ => ⟨z,h 0⟩⟩
  change Formula.satisfies ρ it_tail_total_m at sat
  simp only [it_tail_total_m,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,Formula.satisfies_exists_iff] at sat
  intro a ha oa
  let a₀ : (smdl_structure_l I (R := S) n.1.2.1).Domain := ⟨a,ha⟩
  have ord := (smem_delta_image_l I n tr (KP.ord0_delta_l .newest) (ρ.push a₀)).mpr ((KP.ord0_sat_l (ZF.modelsKP Z) ..).mpr oa)
  obtain ⟨U,f,run⟩ := sat a₀ ord
  exact ⟨U.val,f.val,U.property,f.property,(it_tail_run_sat_l Z ..).mp
    ((smem_delta_image_l I n tr (it_tail_run_delta_l ..) (((ρ.push a₀).push U).push f)).mp run)⟩

/-- 原图固定内部自然数编号，有限尾的实际值沿同一初等图保持。 -/
theorem It_tail_run_d.add_image_l {ω z a b U f c X R d Y S g : M.Domain}
    (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z) (zw : M.mem z ω)
    (m : Smem_d I c X R) (n : Smem_d I d Y S) (tr : M.TransitiveSet X) (tr' : M.TransitiveSet Y)
    (map : Smap_d I ω c d X Y g) (wX : M.mem ω X) (uX : M.mem U X) (fX : M.mem f X)
    (ab : Rd_entry_d a b g) (run : It_tail_run_d ω a z U f) {k x : M.Domain}
    (kw : M.mem k ω) (sum : M.IsOrdinalAddition I x a k) :
    ∃ y, Rd_entry_d x y g ∧ M.IsOrdinalAddition I y b k := by
  let ff := fn0_function_l (ZF.modelsKP Z) run.1
  obtain ⟨x₀,xU,kx₀⟩ := ff.2.2 k kw
  obtain ⟨_,_,unique⟩ := ZF.ordinalAddition_existsUnique Z I a (hw.members_areOrdinals (ZF.modelsKP Z) k kw)
  have eq := (unique x sum).trans (unique x₀ (run.read_l Z hw zero k x₀ kx₀)).symm
  subst x₀
  obtain ⟨V,_,UV⟩ := map.1.1.2.2 U uX
  obtain ⟨h,_,fh⟩ := map.1.1.2.2 f fX
  obtain ⟨y,_,xy⟩ := map.1.1.2.2 x (tr U uX x xU)
  have ww := map.omega_l I Z hw tr tr' m n wX
  have zz := map.natural_l Z hw tr tr' m n wX z zw
  let ρ : Env M 5 := ⟨fun i => [f,U,z,a,ω].get i,fun _ => ω⟩
  let τ : Env M 5 := ⟨fun i => [h,V,z,b,ω].get i,fun _ => ω⟩
  let φ := it_tail_run_m (.bound (4 : Fin 5)) (.bound 3) (.bound 2) (.bound 1) .newest
  have moved := (smap_delta_l I Z hw tr tr' m n map φ (it_tail_run_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl)
    (it_tail_run_delta_l ..) ρ τ (Fin.cases fh (Fin.cases UV (Fin.cases zz (Fin.cases ab
      (Fin.cases ww (fun i => Fin.elim0 i))))))).mp
    ((it_tail_run_sat_l Z ρ ..).mpr run)
  have hRun : It_tail_run_d ω b z V h := (it_tail_run_sat_l Z τ ..).mp moved
  have ky := (map.entry_l Z hw tr tr' m n (map.natural_l Z hw tr tr' m n wX k kw) xy fh).mp kx₀
  exact ⟨y,xy,hRun.read_l Z hw zero k y ky⟩

end YesMetaZFC.SetTheory.LargeCardinal
