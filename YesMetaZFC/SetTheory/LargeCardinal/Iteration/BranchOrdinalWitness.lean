import YesMetaZFC.SetTheory.LargeCardinal.Iteration.BranchOrdinalDescent
import YesMetaZFC.SetTheory.Card.Cofinality.OmegaAddition
import YesMetaZFC.SetTheory.Ord.NaturalPrime

section _merged_0_BranchOrdinalTail
/-! # 内部有限序数尾的实际递归和初等运输 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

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
      obtain_dep ⟨x,hx,nx⟩ := ff.2.2 n hn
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
  obtain_dep ⟨U,_,lim,au,uη,_⟩ := ZF.oa_omega_bound_l Z I hw reg.isLimitOrdinal reg wη aη
  let ρ : Env M 1 := ⟨fun _ => a,fun _ => a⟩
  let φ : BinarySchema 1 := {code := closedₛ Formula.isOrdinalAddition kpair_convention_l .newest (.bound 2) (.bound 1)}
  have sat n x : φ.denote ρ n x ↔ M.IsOrdinalAddition I x a n := readₛ Formula.satisfies_isOrdinalAddition_iff I Z.1 ..
  have exists_add n (hn : M.mem n ω) := ZF.ordinalAddition_existsUnique Z I a (hw.members_areOrdinals (ZF.modelsKP Z) n hn)
  obtain_dep ⟨f,ff,fs⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := ω) (target := U)
    (fun n hn => (exists_add n hn).imp fun x hx => (sat n x).mpr hx.1)
    (fun n hn x y hx hy => by
      obtain_dep ⟨_,_,unique⟩ := exists_add n hn
      exact (unique x ((sat n x).mp hx)).trans (unique y ((sat n y).mp hy)).symm)
    (fun n x hn h => ZF.oa_finite_bound_l Z I hw lim au hn ((sat n x).mp h))
  have uW := ZF.v_ordinal_mem_l I Z rank uη
  have wW := ZF.v_ordinal_mem_l I Z rank wη
  obtain_dep ⟨D,dW,wD,uD⟩ := v_joint_bound_l I rank wW uW
  have fW := v_relation_mem_l I rank reg.isLimitOrdinal dW (fun p hp => by
    obtain_dep ⟨n,x,hp'⟩ := ff.1.1 p hp
    exact ⟨n,wD _ (ff.input_mem_of_pairMember ⟨p,hp',hp⟩),x,uD _ (ff.output_mem_of_pairMember ⟨p,hp',hp⟩),hp'⟩)
  refine_pack ⟨U,f,uW,fW,fn0_of_function_l (ZF.modelsKP Z) ff,
    (fs z a).mpr ⟨zw,(sat z a).mpr ((ZF.ordinalAddition_zero_iff Z I zero).mpr rfl)⟩,?_⟩
  intro n hn m _ x _ y _ su nx my
  have add₁ := (sat n x).mp ((fs n x).mp nx).2
  have add₂ := (sat m y).mp ((fs m y).mp my).2
  obtain_dep ⟨p,pAdd,yp⟩ := (ZF.ordinalAddition_successor_iff Z I (hw.members_areOrdinals (ZF.modelsKP Z) n hn) su).mp add₂
  obtain_dep ⟨_,_,uniq⟩ := exists_add n hn
  exact ((uniq p pAdd).trans (uniq x add₁).symm) ▸ yp

private noncomputable def it_tail_total_m : Formula 1 2 :=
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
    obtain_dep ⟨U,f,hU,hf,run⟩ := it_tail_run_rank_l Z hw reg wη rank zero zw oa a.property
    exact ⟨⟨U,hU⟩,⟨f,hf⟩,(smem_delta_image_l I m tr₀ (it_tail_run_delta_l ..) (((ρ.push a).push ⟨U,hU⟩).push ⟨f,hf⟩)).mpr
      ((it_tail_run_sat_l Z ..).mpr run)⟩
  have zz := map.natural_l Z hw tr₀ tr m n wW z zw
  have ww := map.omega_l I Z hw tr₀ tr m n wW
  obtain_dep ⟨h,sat⟩ := root.map_l I Z hw m.1 n.1 map it_tail_total_closed_l
    (w := Fin.cases z (fun _ : Fin 1 => ω)) (Fin.cases zz (fun _ => ww))
  let ρ : Env (smdl_structure_l I (R := S) n.1.2.1) 2 :=
    ⟨fun i => ⟨Fin.cases z (fun _ => ω) i,h i⟩,fun _ => ⟨z,h 0⟩⟩
  change Formula.satisfies ρ it_tail_total_m at sat
  simp only [it_tail_total_m,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,Formula.satisfies_exists_iff] at sat
  intro a ha oa
  let a₀ : (smdl_structure_l I (R := S) n.1.2.1).Domain := ⟨a,ha⟩
  have ord := (smem_delta_image_l I n tr (KP.ord0_delta_l .newest) (ρ.push a₀)).mpr ((KP.ord0_sat_l (ZF.modelsKP Z) ..).mpr oa)
  obtain_dep ⟨U,f,run⟩ := sat a₀ ord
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
  obtain_dep ⟨x₀,xU,kx₀⟩ := ff.2.2 k kw
  obtain_dep ⟨_,_,unique⟩ := ZF.ordinalAddition_existsUnique Z I a (hw.members_areOrdinals (ZF.modelsKP Z) k kw)
  have eq := (unique x sum).trans (unique x₀ (run.read_l Z hw zero k x₀ kx₀)).symm
  subst x₀
  obtain_dep ⟨V,_,UV⟩ := map.1.1.2.2 U uX
  obtain_dep ⟨h,_,fh⟩ := map.1.1.2.2 f fX
  obtain_dep ⟨y,_,xy⟩ := map.1.1.2.2 x (tr U uX x xU)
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
end _merged_0_BranchOrdinalTail

section _merged_1_BranchOrdinalWitness
/-! # 在原坏枝的每个结点给出严格下降序数 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

private set_predicate It_od_value_d / it_od_value_m (ω F N i x) in M using I,Z.1 :=
  ⟪∃ a j n, rd_entry0_sat_l(i,a,F) ∧ rd_entry0_sat_l(i,j,N) ∧ n ∈ ω ∧
    Formula.satisfies_isOrdinalAddition_iff(j,i,n) ∧ Formula.satisfies_isOrdinalAddition_iff(x,a,n)⟫

/-- 下降图的定义域是整个原枝，值属于原结点并沿严格原边下降。 -/
set_predicate It_ordinal_desc_d / it_ordinal_desc_m (B Q G f) in M using Z.1 :=
  ⟪(∃ A, Fn0_d(B,A,f)) ∧
    (∀ i x, rd_entry0_sat_l(i,x,f) → Formula.satisfies_isOrdinal_iff(x) ∧ ep_at_sat_l(Q,i,x)) ∧
    ∀ i j g x y, i ∈ j → it_map_sat_l(G,i,j,g) → rd_entry0_sat_l(i,x,f) → rd_entry0_sat_l(j,y,f) →
      ∃ t, rd_entry0_sat_l(x,t,g) ∧ y ∈ t⟫

/-- 固定同一终点时，较晚的起点有严格较短的内部自然数余长。 -/
private theorem it_tail_shorter_l {ω i j k m n : M.Domain} (hw : M.IsOmega ω)
    (iw : M.mem i ω) (jw : M.mem j ω) (mw : M.mem m ω) (nw : M.mem n ω) (ij : M.mem i j)
    (im : M.IsOrdinalAddition I k i m) (jn : M.IsOrdinalAddition I k j n) : M.mem n m := by
  have ord := hw.members_areOrdinals (ZF.modelsKP Z)
  obtain_dep ⟨a,ia,_⟩ := ZF.ordinalAddition_existsUnique Z I i (ord n nw)
  obtain_dep ⟨b,ni,_⟩ := ZF.ordinalAddition_existsUnique Z I n (ord i iw)
  obtain_dep ⟨c,nj,_⟩ := ZF.ordinalAddition_existsUnique Z I n (ord j jw)
  have ab := Structure.natural_add_comm Z I hw iw nw ia ni
  have kc := Structure.natural_add_comm Z I hw jw nw jn nj
  have ak : M.mem a k := by
    rw [ab,kc]
    exact (ZF.ordinalAddition_isNormalOrdinalFunction Z I (ord n nw)).2.1 i j (ord i iw) (ord j jw) ij b c ni nj
  rcases (ord n nw).trichotomy Z.1 (ord m mw) (KP.difference_exists_d (ZF.modelsKP Z))
    (KP.intersection_exists_d (ZF.modelsKP Z) n m) with eq | lt | gt
  · have e := Z.1.eq_of_same_members n m eq
    obtain_dep ⟨_,_,unique⟩ := ZF.ordinalAddition_existsUnique Z I i (ord m mw)
    have same := (unique a (e ▸ ia)).trans (unique k im).symm
    exact (KP.mem_irrefl_d (ZF.modelsKP Z) a (same.symm ▸ ak)).elim
  · exact lt
  · have ka := (ZF.ordinalAddition_isNormalOrdinalFunction Z I (ord i iw)).2.1 m n (ord m mw) (ord n nw) gt k a im ia
    have oa := ZF.ordinalAddition_isOrdinal Z I (ord i iw) (ord n nw) ia
    exact (KP.mem_irrefl_d (ZF.modelsKP Z) a (oa.transitive k ka a ak)).elim

/-- 给每个最小坏极限序数加上到下一次下降的有限余长，得到逐结点的实际见证。 -/
theorem It_bad_progress_d.descending_l {ω z B T Q G q D F N : M.Domain}
    (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z) (zw : M.mem z ω)
    (diagram : It_diagram_d I ω ω T Q G) (branch : It_branch_d ω T B)
    (models : ∀ i c, Rd_entry_d i c Q → ∃ X R, Smem_d I c X R ∧ M.TransitiveSet X ∧ M.mem ω X ∧
      ∀ a, M.mem a X → M.IsOrdinal a → ∃ U f, M.mem U X ∧ M.mem f X ∧ It_tail_run_d ω a z U f)
    (progress : It_bad_progress_d Z B Q G q D F N) : ∃ f, It_ordinal_desc_d B Q G f := by
  obtain_dep ⟨_,ff⟩ := progress.minima
  let nf := progress.next
  let ρ : Env M 3 := ⟨fun i => [N,F,ω].get i,fun _ => ω⟩
  let φ : BinarySchema 3 := {code := closedₛ it_od_value_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  have sat i x : φ.denote ρ i x ↔ It_od_value_d Z ω F N i x := readₛ it_od_value_sat_l Z ((ρ.push i).push x) ..
  have ord {i} (hi : M.mem i ω) := hw.members_areOrdinals (ZF.modelsKP Z) i hi
  have total i (hi : M.mem i B) : ∃ x, φ.denote ρ i x := by
    obtain_dep ⟨a,_,ia⟩ := ff.2.2 i hi
    obtain_dep ⟨j,hj,ij⟩ := nf.2.2 i hi
    have iw := branch.subset i hi
    have jw := branch.subset j hj
    have lt := ((progress.next_first i j).mp ij).2.1.1
    obtain_dep ⟨n,add,_⟩ := ZF.ordinalAddition_existsUnique_rightRemainder Z I (ord iw) (ord jw) lt
    have on : M.IsOrdinal n := add.elim fun _ h => h.1.1.1
    have nw := (ZF.ordinalAddition_right_eq_or_mem Z I (ord iw) on add).elim (fun e => e.symm ▸ jw)
      (fun nj => (hw.isOrdinal (ZF.modelsKP Z)).transitive j jw n nj)
    obtain_dep ⟨x,sum,_⟩ := ZF.ordinalAddition_existsUnique Z I a on
    exact ⟨x,(sat i x).mpr ⟨a,j,n,ia,ij,nw,add,sum⟩⟩
  have unique i x y (hx : φ.denote ρ i x) (hy : φ.denote ρ i y) : x = y := by
    obtain_dep ⟨a,j,m,ia,ij,mw,ad,su⟩ := (sat i x).mp hx
    obtain_dep ⟨b,k,n,ib,ik,nw,bd,sv⟩ := (sat i y).mp hy
    have ea := ff.1.2 i a b ia ib
    have ej := nf.1.2 i j k ij ik
    subst b k
    have mn := ZF.ordinalAddition_right_injective Z I (ord (branch.subset i (ff.input_mem_of_pairMember ia)))
      (ord mw) (ord nw) ad bd
    subst n
    obtain_dep ⟨_,_,h⟩ := ZF.ordinalAddition_existsUnique Z I a (ord mw)
    exact (h x su).trans (h y sv).symm
  obtain_dep ⟨A,range⟩ := ZF.exists_functionalImage Z φ ρ B total unique
  obtain_dep ⟨f,gf,gs⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ total (fun i _ => unique i)
    (fun i x hi hx => (range x).mpr ⟨i,hi,hx⟩)
  have read {i x} (ix : Rd_entry_d i x f) := (sat i x).mp ((gs i x).mp ix).2
  have model {i a} (ia : Rd_entry_d i a F) : ∃ c X R U h, Rd_entry_d i c Q ∧ Smem_d I c X R ∧
      M.TransitiveSet X ∧ M.mem ω X ∧ M.mem a X ∧ M.mem U X ∧ M.mem h X ∧ It_tail_run_d ω a z U h := by
    obtain_dep ⟨_,⟨u,_,av⟩,_⟩ := (progress.first i a).mp ia
    obtain_dep ⟨c,X,R,hc,cp,ax⟩ := av.2.2.1
    obtain_dep ⟨Y,S,ms,tr,wY,run⟩ := models i c hc
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M ms.1.1 cp
    obtain_dep ⟨U,h,uY,hY,run⟩ := run a ax av.2.1
    exact_pack ⟨c,Y,S,U,h,hc,ms,tr,wY,ax,uY,hY,run⟩
  refine ⟨f,⟨A,fn0_of_function_l (ZF.modelsKP Z) gf⟩,?_,?_⟩
  · intro i x ix
    obtain_dep ⟨a,_,n,ia,_,nw,_,sum⟩ := read ix
    obtain_dep ⟨c,X,R,U,h,hc,m,tr,_,_,uX,_,run⟩ := model ia
    obtain_dep ⟨y,yu,ny⟩ := (fn0_function_l (ZF.modelsKP Z) run.1).2.2 n nw
    obtain_dep ⟨_,_,u⟩ := ZF.ordinalAddition_existsUnique Z I a (ord nw)
    have eq := (u y (run.read_l Z hw zero n y ny)).trans (u x sum).symm
    exact_pack ⟨ZF.ordinalAddition_isOrdinal Z I (progress.limit i a ia).1 (ord nw) sum,
      c,X,R,hc,m.1.1,eq ▸ tr U uX y yu⟩
  · intro i j g x y ij hg ix jy
    obtain_dep ⟨a,k,m,ia,ik,mw,im,su⟩ := read ix
    obtain_dep ⟨b,l,n,jb,jl,nw,jn,sv⟩ := read jy
    obtain_dep ⟨c,X,R,U,h,hc,mc,tr,wX,aX,uX,hX,run⟩ := model ia
    obtain_dep ⟨d,Y,S,_,_,hd,md,tr',_⟩ := model jb
    have map := diagram.elementary i j g c X R d Y S hg hc hd mc.1 md.1
    obtain_dep ⟨v,_,av⟩ := map.1.1.2.2 a aX
    obtain_dep ⟨t,xt,st⟩ := run.add_image_l Z hw zero zw mc md tr tr' map wX uX hX av mw su
    have lim := (map.limit_l Z hw tr tr' mc md av).mp (progress.limit i a ia)
    refine ⟨t,xt,?_⟩
    rcases progress.monotone i j g a b v ia jb hg av with eq | lt
    · subst v
      have e := progress.stable i j a b g k l ij ia jb hg av ik jl
      subst l
      have nm := it_tail_shorter_l Z hw (branch.subset i (ff.input_mem_of_pairMember ia))
        (branch.subset j (ff.input_mem_of_pairMember jb)) mw nw ij im jn
      exact (ZF.ordinalAddition_isNormalOrdinalFunction Z I lim.1).2.1 n m (ord nw) (ord mw) nm y t sv st
    · have yv := ZF.oa_finite_bound_l Z I hw lim lt nw sv
      exact (ZF.ordinalAddition_left_eq_or_mem Z I (ord mw) st).elim (fun e => e ▸ yv)
        (fun vt => (ZF.ordinalAddition_isOrdinal Z I lim.1 (ord mw) st).transitive v vt y yv)

/-- 同一个实际函数保存所有坏枝的逐结点下降图及其共同序数上界。 -/
noncomputable def It_desc_table_d (ω T Q G : M.Domain) : Prop :=
  ∃ B A F θ, (∀ b, M.mem b B ↔ It_branch_d ω T b ∧ ¬ It_wf_branch_d Z ω ω T Q G b) ∧
    M.IsSetFunctionFromTo I F B A ∧ M.IsOrdinal θ ∧
    ∀ b f, Rd_entry_d b f F → It_ordinal_desc_d b Q G f ∧ ∀ i a, Rd_entry_d i a f → M.mem a θ

theorem It_ordinal_table_d.normalize_l (CM : M.Models ZFC) {ω z T Q G : M.Domain}
    (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z) (zw : M.mem z ω)
    (diagram : It_diagram_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω ω T Q G)
    (models : ∀ i c, Rd_entry_d i c Q → ∃ X R, Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) c X R ∧
      M.TransitiveSet X ∧ M.mem ω X ∧
      ∀ a, M.mem a X → M.IsOrdinal a → ∃ U f, M.mem U X ∧ M.mem f X ∧ It_tail_run_d ω a z U f)
    (cofinal : ∀ i j f, It_map_d G i j f → It_ord_cofinal_d Q i j f)
    (table : It_ordinal_table_d (ZFC.models_zf_l CM) ω T Q G) :
    It_desc_table_d (ZFC.models_zf_l CM) ω T Q G := by
  let Z := ZFC.models_zf_l CM
  let J := kp_pair_l (ZF.modelsKP Z)
  obtain_dep ⟨B,_,F,_,bad,ff,_,witness⟩ := table
  let ρ : Env M 2 := ⟨Fin.cases G (fun _ => Q),fun _ => ω⟩
  let φ : BinarySchema 2 := {code := closedₛ it_ordinal_desc_m (.bound 1) (.bound 3) (.bound 2) .newest}
  have sat b f : φ.denote ρ b f ↔ It_ordinal_desc_d b Q G f := readₛ it_ordinal_desc_sat_l Z ((ρ.push b).push f) ..
  have members i c (hc : Rd_entry_d i c Q) : ∃ X R, Smem_d J c X R ∧ M.TransitiveSet X := by
    obtain_dep ⟨X,R,m,tr,_⟩ := models i c hc
    exact ⟨X,R,m,tr⟩
  have total b (hb : M.mem b B) : ∃ f, φ.denote ρ b f := by
    have br := ((bad b).mp hb).1
    obtain_dep ⟨g,_,bg⟩ := ff.2.2 b hb
    have trace := (witness b g bg).1
    obtain_dep ⟨q,O,V,lim⟩ := it_ordinal_limit_l Z hw diagram br members cofinal
    obtain_dep ⟨W,D,cut⟩ := trace.cut_l Z hw lim
    obtain_dep ⟨f,N,pr⟩ := cut.progress_l Z hw diagram br members lim
    exact (pr.descending_l Z hw zero zw diagram br models).imp fun f hf => (sat b f).mpr hf
  obtain_dep ⟨A,F',fn,read⟩ := ZFC.collect_choice_l J CM φ ρ B total
  obtain_dep ⟨θ,V,rank,hA⟩ := ZF.v_cover_l J Z A
  have tr := v_transitive_l J rank
  refine_pack ⟨B,A,F',θ,bad,fn,v_ordinal_l J rank,fun b f bf => ?_⟩
  have hf := (sat b f).mp (read b f bf)
  refine ⟨hf,fun i a ia => ?_⟩
  have fV := tr A hA f (fn.output_mem_of_pairMember bf)
  exact ZF.v_ordinal_height_l Z rank (hf.2.1 i a ia).1 (rd_entry_transitive_l tr fV ia).2

end YesMetaZFC.SetTheory.LargeCardinal
end _merged_1_BranchOrdinalWitness
