import YesMetaZFC.SetTheory.LargeCardinal.Iteration.BranchOrdinalTail
import YesMetaZFC.SetTheory.Ord.NaturalPrime

/-! # 在原坏枝的每个结点给出严格下降序数 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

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
  obtain ⟨a,ia,_⟩ := ZF.ordinalAddition_existsUnique Z I i (ord n nw)
  obtain ⟨b,ni,_⟩ := ZF.ordinalAddition_existsUnique Z I n (ord i iw)
  obtain ⟨c,nj,_⟩ := ZF.ordinalAddition_existsUnique Z I n (ord j jw)
  have ab := Structure.natural_add_comm Z I hw iw nw ia ni
  have kc := Structure.natural_add_comm Z I hw jw nw jn nj
  have ak : M.mem a k := by
    rw [ab,kc]
    exact (ZF.ordinalAddition_isNormalOrdinalFunction Z I (ord n nw)).2.1 i j (ord i iw) (ord j jw) ij b c ni nj
  rcases (ord n nw).trichotomy Z.1 (ord m mw) (KP.difference_exists_d (ZF.modelsKP Z))
    (KP.intersection_exists_d (ZF.modelsKP Z) n m) with eq | lt | gt
  · have e := Z.1.eq_of_same_members n m eq
    obtain ⟨_,_,unique⟩ := ZF.ordinalAddition_existsUnique Z I i (ord m mw)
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
  obtain ⟨_,ff⟩ := progress.minima
  let nf := progress.next
  let ρ : Env M 3 := ⟨fun i => [N,F,ω].get i,fun _ => ω⟩
  let φ : BinarySchema 3 := {code := closedₛ it_od_value_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  have sat i x : φ.denote ρ i x ↔ It_od_value_d Z ω F N i x := readₛ it_od_value_sat_l Z ((ρ.push i).push x) ..
  have ord {i} (hi : M.mem i ω) := hw.members_areOrdinals (ZF.modelsKP Z) i hi
  have total i (hi : M.mem i B) : ∃ x, φ.denote ρ i x := by
    obtain ⟨a,_,ia⟩ := ff.2.2 i hi
    obtain ⟨j,hj,ij⟩ := nf.2.2 i hi
    have iw := branch.subset i hi
    have jw := branch.subset j hj
    have lt := ((progress.next_first i j).mp ij).2.1.1
    obtain ⟨n,add,_⟩ := ZF.ordinalAddition_existsUnique_rightRemainder Z I (ord iw) (ord jw) lt
    have on : M.IsOrdinal n := add.elim fun _ h => h.1.1.1
    have nw := (ZF.ordinalAddition_right_eq_or_mem Z I (ord iw) on add).elim (fun e => e.symm ▸ jw)
      (fun nj => (hw.isOrdinal (ZF.modelsKP Z)).transitive j jw n nj)
    obtain ⟨x,sum,_⟩ := ZF.ordinalAddition_existsUnique Z I a on
    exact ⟨x,(sat i x).mpr ⟨a,j,n,ia,ij,nw,add,sum⟩⟩
  have unique i x y (hx : φ.denote ρ i x) (hy : φ.denote ρ i y) : x = y := by
    obtain ⟨a,j,m,ia,ij,mw,ad,su⟩ := (sat i x).mp hx
    obtain ⟨b,k,n,ib,ik,nw,bd,sv⟩ := (sat i y).mp hy
    have ea := ff.1.2 i a b ia ib
    have ej := nf.1.2 i j k ij ik
    subst b k
    have mn := ZF.ordinalAddition_right_injective Z I (ord (branch.subset i (ff.input_mem_of_pairMember ia)))
      (ord mw) (ord nw) ad bd
    subst n
    obtain ⟨_,_,h⟩ := ZF.ordinalAddition_existsUnique Z I a (ord mw)
    exact (h x su).trans (h y sv).symm
  obtain ⟨A,range⟩ := ZF.exists_functionalImage Z φ ρ B total unique
  obtain ⟨f,gf,gs⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ total (fun i _ => unique i)
    (fun i x hi hx => (range x).mpr ⟨i,hi,hx⟩)
  have read {i x} (ix : Rd_entry_d i x f) := (sat i x).mp ((gs i x).mp ix).2
  have model {i a} (ia : Rd_entry_d i a F) : ∃ c X R U h, Rd_entry_d i c Q ∧ Smem_d I c X R ∧
      M.TransitiveSet X ∧ M.mem ω X ∧ M.mem a X ∧ M.mem U X ∧ M.mem h X ∧ It_tail_run_d ω a z U h := by
    obtain ⟨_,⟨u,_,av⟩,_⟩ := (progress.first i a).mp ia
    obtain ⟨c,X,R,hc,cp,ax⟩ := av.2.2.1
    obtain ⟨Y,S,ms,tr,wY,run⟩ := models i c hc
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M ms.1.1 cp
    obtain ⟨U,h,uY,hY,run⟩ := run a ax av.2.1
    exact ⟨c,Y,S,U,h,hc,ms,tr,wY,ax,uY,hY,run⟩
  refine ⟨f,⟨A,fn0_of_function_l (ZF.modelsKP Z) gf⟩,?_,?_⟩
  · intro i x ix
    obtain ⟨a,_,n,ia,_,nw,_,sum⟩ := read ix
    obtain ⟨c,X,R,U,h,hc,m,tr,_,_,uX,_,run⟩ := model ia
    obtain ⟨y,yu,ny⟩ := (fn0_function_l (ZF.modelsKP Z) run.1).2.2 n nw
    obtain ⟨_,_,u⟩ := ZF.ordinalAddition_existsUnique Z I a (ord nw)
    have eq := (u y (run.read_l Z hw zero n y ny)).trans (u x sum).symm
    exact ⟨ZF.ordinalAddition_isOrdinal Z I (progress.limit i a ia).1 (ord nw) sum,
      c,X,R,hc,m.1.1,eq ▸ tr U uX y yu⟩
  · intro i j g x y ij hg ix jy
    obtain ⟨a,k,m,ia,ik,mw,im,su⟩ := read ix
    obtain ⟨b,l,n,jb,jl,nw,jn,sv⟩ := read jy
    obtain ⟨c,X,R,U,h,hc,mc,tr,wX,aX,uX,hX,run⟩ := model ia
    obtain ⟨d,Y,S,_,_,hd,md,tr',_⟩ := model jb
    have map := diagram.elementary i j g c X R d Y S hg hc hd mc.1 md.1
    obtain ⟨v,_,av⟩ := map.1.1.2.2 a aX
    obtain ⟨t,xt,st⟩ := run.add_image_l Z hw zero zw mc md tr tr' map wX uX hX av mw su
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
def It_desc_table_d (ω T Q G : M.Domain) : Prop :=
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
  obtain ⟨B,_,F,_,bad,ff,_,witness⟩ := table
  let ρ : Env M 2 := ⟨Fin.cases G (fun _ => Q),fun _ => ω⟩
  let φ : BinarySchema 2 := {code := closedₛ it_ordinal_desc_m (.bound 1) (.bound 3) (.bound 2) .newest}
  have sat b f : φ.denote ρ b f ↔ It_ordinal_desc_d b Q G f := readₛ it_ordinal_desc_sat_l Z ((ρ.push b).push f) ..
  have members i c (hc : Rd_entry_d i c Q) : ∃ X R, Smem_d J c X R ∧ M.TransitiveSet X := by
    obtain ⟨X,R,m,tr,_⟩ := models i c hc
    exact ⟨X,R,m,tr⟩
  have total b (hb : M.mem b B) : ∃ f, φ.denote ρ b f := by
    have br := ((bad b).mp hb).1
    obtain ⟨g,_,bg⟩ := ff.2.2 b hb
    have trace := (witness b g bg).1
    obtain ⟨q,O,V,lim⟩ := it_ordinal_limit_l Z hw diagram br members cofinal
    obtain ⟨W,D,cut⟩ := trace.cut_l Z hw lim
    obtain ⟨f,N,pr⟩ := cut.progress_l Z hw diagram br members lim
    exact (pr.descending_l Z hw zero zw diagram br models).imp fun f hf => (sat b f).mpr hf
  obtain ⟨A,F',fn,read⟩ := ZFC.collect_choice_l J CM φ ρ B total
  obtain ⟨θ,V,rank,hA⟩ := ZF.v_cover_l J Z A
  have tr := v_transitive_l J rank
  refine ⟨B,A,F',θ,bad,fn,v_ordinal_l J rank,fun b f bf => ?_⟩
  have hf := (sat b f).mp (read b f bf)
  refine ⟨hf,fun i a ia => ?_⟩
  have fV := tr A hA f (fn.output_mem_of_pairMember bf)
  exact ZF.v_ordinal_height_l Z rank (hf.2.1 i a ia).1 (rd_entry_transitive_l tr fV ia).2

end YesMetaZFC.SetTheory.LargeCardinal
