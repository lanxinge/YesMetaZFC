import YesMetaZFC.SetTheory.Pmax.Parameter.HCRealValidity
import YesMetaZFC.SetTheory.Pmax.Parameter.TemplateSequence

/-! # 实数码在遗传片段中的实际坍塌证书 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Descriptive Relative
universe u
variable {M : Structure.{u}}

/-- 有界证书很小。实际载体、图和值都由工作模型自身给出。 -/
set_predicate Kc_iso_d / kc_iso_m (ω z f g b D Y F x) in M :=
  ⟪D ⊆ ω ∧ (∀ i ∈ ω, i ∈ D ↔ Kc_bit_d(f,g,b,i,i)) ∧ z ∈ D ∧
    (∀ a ∈ Y, ∀ c ∈ a, c ∈ Y) ∧ Fn0_d(D,Y,F) ∧
    (∀ a ∈ Y, ∃ i ∈ D, rd_entry0_sat_l(i,a,F)) ∧
    (∀ i ∈ D, ∀ j ∈ D, ∀ a ∈ Y, rd_entry0_sat_l(i,a,F) → rd_entry0_sat_l(j,a,F) →
      Formula.satisfies_extensionalEq_iff_eq(i,j)) ∧ rd_entry0_sat_l(z,x,F) ∧
    ∀ i ∈ D, ∀ j ∈ D, ∀ a ∈ Y, ∀ c ∈ Y, rd_entry0_sat_l(i,a,F) → rd_entry0_sat_l(j,c,F) →
      (Kc_edge_d(f,g,b,i,j) ↔ a ∈ c)⟫

theorem kc_iso_delta_l {n} (ω z f g b D Y F x : Term n) : (kc_iso_m ω z f g b D Y F x).IsDelta0 := by
  refine .conj (.atom _ _ _) (.conj (.forallMem _ (.iff (.mem _ _) (kc_bit_delta_l ..)))
    (.conj (.mem _ _) (.conj (.forallMem _ (.forallMem _ (.mem _ _))) (.conj (fn0_delta_l ..)
      (.conj (.forallMem _ (.existsMem _ (rd_entry0_delta_l ..))) (.conj ?_ (.conj (rd_entry0_delta_l ..) ?_)))))))
  · exact .forallMem _ (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..)
      (.imp (rd_entry0_delta_l ..) (.atom _ _ _)))))
  · exact .forallMem _ (.forallMem _ (.forallMem _ (.forallMem _
      (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (.iff (kc_edge_delta_l ..) (.mem _ _)))))))

noncomputable def Kc_check_d (X ω z f g : M.Domain) : Prop :=
  ∀ b, M.mem b X → Fn0_d ω ω b →
    Formula.satisfies (⟨fun i => [f,g,b].get i,fun _ => ω⟩ : Env M 3)
      (kc_shape_m (.bound 0) (.bound 1) (.bound 2)) →
    (∃ c, M.mem c X ∧ Fn0_d ω ω c ∧
      Formula.satisfies (⟨Fin.cases c (fun i => [f,g,b].get i),fun _ => ω⟩ : Env M 4)
        (kc_desc_m (.bound 1) (.bound 2) (.bound 3) (.bound 0))) ∨
    ∃ D, M.mem D X ∧ ∃ Y, M.mem Y X ∧ ∃ F, M.mem F X ∧ ∃ x, M.mem x X ∧ Kc_iso_d ω z f g b D Y F x

variable (Z : M.Models ZF)
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

/-- Hθ 的全部实数满足同一句检查命题；只用 ω＜θ 和 θ 的极限性界住输出。 -/
theorem kc_check_hmem_l {ω θ X z f g : M.Domain} (hw : M.IsOmega ω) (dc : Dc_d I ω)
    (lim : M.IsLimitOrdinal θ) (wθ : M.mem ω θ) (hX : H_d I θ X)
    (hz : ∀ x, ¬ M.mem x z) (zw : M.mem z ω) (index : Kc_index_d I ω f g) :
    Kc_check_d X ω z f g := by
  intro b _ real shape
  have wX := ZF.h_ordinal_l I Z lim hX wθ
  rcases kc_collapse_alternative_l Z hw dc hz zw index real shape with ⟨c,cf,d⟩ |
    ⟨D,R,Y,F,x,sub,read,root,trans,bij,zx,edges⟩
  · exact .inl ⟨c,kq_function_hmem_l Z hw lim wθ hX wX wX (fn0_function_l kp cf),cf,d⟩
  · have dX := ZF.h_subsets_l I Z lim hX wX D sub
    obtain_dep ⟨e,inv,_⟩ := ZF.exists_inverseBijectionWithPairs Z I bij
    obtain_dep ⟨i,inc⟩ := ZF.exists_inclusionInjection Z I sub
    have yX := (hX Y).mpr (ZF.hmem_of_subset_l I Z lim trans (fun _ h => h) wθ
      (ZF.exists_compositionInjection Z I inv.1 inc))
    have fX := kq_function_hmem_l Z hw lim wθ hX dX yX bij.1.1
    have xX := ZF.h_transitive_l I Z hX Y yX x (bij.1.1.output_mem_of_pairMember zx)
    exact .inr ⟨D,dX,Y,yX,F,fX,x,xX,sub,fun i _ => read.carrier i,root,trans,
      fn0_of_function_l kp bij.1.1,bij.2,fun i _ j _ a _ => bij.1.2 i j a,zx,
      fun i _ j _ a _ c _ => edges i j a c⟩

private noncomputable def kc_check_shape_m : Formula 1 5 :=
  (kc_shape_m (.bound (0 : Fin 3)) (.bound 1) (.bound 2)).bind
    (fun i => [(.bound 3 : Term 5),.bound 4,.newest].get i)

private noncomputable def kc_check_desc_m : Formula 1 6 :=
  (kc_desc_m (.bound (1 : Fin 4)) (.bound 2) (.bound 3) (.bound 0)).bind
    (fun i => [(.newest : Term 6),.bound 4,.bound 5,.bound 1].get i)

private noncomputable def kc_check_m : Formula 1 4 :=
  .forallE (.imp (fn0_m (.bound 1) (.bound 1) .newest)
    (.imp kc_check_shape_m (.disj (.existsE (.conj (fn0_m (.bound 2) (.bound 2) .newest) kc_check_desc_m))
      (.existsE (.existsE (.existsE (.existsE
        (kc_iso_m (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest))))))))

private theorem kc_check_closed_l : kc_check_m.FreeClosed := by
  have sh : kc_check_shape_m.FreeClosed :=
    (Definitional.Formula.freeClosed_bind_iff_of_closed _ (fun i => Fin.cases rfl
      (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))) i) _).mpr (kc_shape_closed_l _ _ _ rfl rfl rfl)
  have ds : kc_check_desc_m.FreeClosed :=
    (Definitional.Formula.freeClosed_bind_iff_of_closed _ (fun i => Fin.cases rfl
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i)))) i) _).mpr
        (kc_desc_closed_l _ _ _ _ rfl rfl rfl rfl)
  simp -implicitDefEqProofs [kc_check_m,Definitional.Formula.FreeClosed,sh,ds,kc_iso_m]

private theorem kc_check_model_l {X a R : M.Domain} (src : Smem_d I a X R) (tr : M.TransitiveSet X)
    (ρ : Env (smdl_structure_l I (R := R) src.1.2.1) 4) :
    Formula.satisfies ρ kc_check_m ↔ Kc_check_d X (ρ.bound 0).val (ρ.bound 1).val (ρ.bound 2).val (ρ.bound 3).val := by
  let N := smdl_structure_l I (R := R) src.1.2.1
  let e : N.Domain → M.Domain := Subtype.val
  let ω := (ρ.bound 0).val
  let z := (ρ.bound 1).val
  let f := (ρ.bound 2).val
  let g := (ρ.bound 3).val
  have real {n} (η : Env N n) (w b : Term n) :
      Formula.satisfies η (fn0_m w w b) ↔ Fn0_d (w.eval η).val (w.eval η).val (b.eval η).val := by
    refine (smem_delta_image_l I src tr (fn0_delta_l ..) η).trans ?_
    simpa only [@eval_image_env_l N M e] using fn0_sat_l Z.1 (image_env_l e η) w w b
  have shape (b : N.Domain) : Formula.satisfies (ρ.push b) kc_check_shape_m ↔
      Formula.satisfies (⟨fun i => [f,g,b.val].get i,fun _ => ω⟩ : Env M 3)
        (kc_shape_m (.bound 0) (.bound 1) (.bound 2)) := by
    have delta : kc_check_shape_m.IsDelta0 := (kc_shape_delta_l ..).bind_l _
    refine (smem_delta_image_l I src tr delta (ρ.push b)).trans ?_
    rw [kc_check_shape_m,Formula.satisfies_bind]
    apply Formula.closed_env_l _ (kc_shape_closed_l _ _ _ rfl rfl rfl)
    funext i
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))) i
  have desc (b c : N.Domain) : Formula.satisfies ((ρ.push b).push c) kc_check_desc_m ↔
      Formula.satisfies (⟨Fin.cases c.val (fun i => [f,g,b.val].get i),fun _ => ω⟩ : Env M 4)
        (kc_desc_m (.bound 1) (.bound 2) (.bound 3) (.bound 0)) := by
    have delta : kc_check_desc_m.IsDelta0 := (kc_desc_delta_l ..).bind_l _
    refine (smem_delta_image_l I src tr delta ((ρ.push b).push c)).trans ?_
    rw [kc_check_desc_m,Formula.satisfies_bind]
    apply Formula.closed_env_l _ (kc_desc_closed_l _ _ _ _ rfl rfl rfl rfl)
    funext i
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i)))) i
  have iso (b D Y F x : N.Domain) : Formula.satisfies (((((ρ.push b).push D).push Y).push F).push x)
      (kc_iso_m (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest) ↔
      Kc_iso_d ω z f g b.val D.val Y.val F.val x.val := by
    let η := (((((ρ.push b).push D).push Y).push F).push x)
    exact (smem_delta_image_l I src tr (kc_iso_delta_l ..) η).trans (kc_iso_sat_l Z.1 ..)
  simp only [kc_check_m,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,Formula.satisfies_disj_iff,
    Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,real,shape,desc,iso,Kc_check_d]
  constructor
  · intro h b bX bf sh
    rcases h ⟨b,bX⟩ bf sh with ⟨c,cf,d⟩ | ⟨D,Y,F,x,cert⟩
    · exact .inl ⟨c.val,c.property,cf,d⟩
    · exact .inr ⟨D.val,D.property,Y.val,Y.property,F.val,F.property,x.val,x.property,cert⟩
  · intro h b bf sh
    rcases h b.val b.property bf sh with ⟨c,cX,cf,d⟩ | ⟨D,dX,Y,yX,F,fX,x,xX,cert⟩
    · exact .inl ⟨⟨c,cX⟩,cf,d⟩
    · exact .inr ⟨⟨D,dX⟩,⟨Y,yX⟩,⟨F,fX⟩,⟨x,xX⟩,cert⟩

/-- 坍塌检查是完整初等图所保持的一条原隶属句。 -/
theorem kc_check_move_l {ω X a R Y d S j : M.Domain} (hw : M.IsOmega ω)
    (trX : M.TransitiveSet X) (trY : M.TransitiveSet Y)
    (src : Smem_d I a X R) (dst : Smem_d I d Y S) (map : Smap_d I ω a d X Y j)
    {v w : Fin 4 → M.Domain} (points : ∀ i, Rd_entry_d (v i) (w i) j) :
    Kc_check_d X (v 0) (v 1) (v 2) (v 3) ↔ Kc_check_d Y (w 0) (w 1) (w 2) (w 3) := by
  let L := smdl_structure_l I (R := R) src.1.2.1
  let N := smdl_structure_l I (R := S) dst.1.2.1
  let f := map.1.1
  let ρ : Env L 4 := ⟨fun i => ⟨v i,f.input_mem_of_pairMember (points i)⟩,
    fun _ => ⟨v 0,f.input_mem_of_pairMember (points 0)⟩⟩
  let σ : Env N 4 := ⟨fun i => ⟨w i,f.output_mem_of_pairMember (points i)⟩,
    fun _ => ⟨w 0,f.output_mem_of_pairMember (points 0)⟩⟩
  exact (kc_check_model_l Z src trX ρ).symm.trans
    ((smap_source_l I Z hw src.1 dst.1 map kc_check_m kc_check_closed_l ρ σ points).trans
      (kc_check_model_l Z dst trY σ))

/-- 只要目标满足从壳运输来的检查句，背景合法码的坍塌便真实属于目标。 -/
theorem kc_check_recover_l {ω z f g b X A B : M.Domain} (check : Kc_check_d X ω z f g)
    (Breal : ∀ r, M.mem r B ↔ Fn0_d ω ω r) (bX : M.mem b X) (bf : Fn0_d ω ω b)
    (valid : Rt_truth_d A B kc_valid_t (fun i => [f,g,b].get i)) :
    ∃ D, M.mem D X ∧ ∃ Y, M.mem Y X ∧ ∃ F, M.mem F X ∧ ∃ x, M.mem x X ∧ Kc_iso_d ω z f g b D Y F x := by
  let v : Fin 3 → M.Domain := fun i => [f,g,b].get i
  change (Formula.satisfies (⟨v,fun _ => A⟩ : Env M 3) (kc_shape_m (.bound 0) (.bound 1) (.bound 2)) ∧
    ¬ ∃ c, M.mem c B ∧ Formula.satisfies (⟨Fin.cases c v,fun _ => A⟩ : Env M 4)
      (kc_desc_m (.bound 1) (.bound 2) (.bound 3) (.bound 0))) at valid
  have sh := (Formula.closed_env_l _ (kc_shape_closed_l _ _ _ rfl rfl rfl)
    (show (⟨v,fun _ => A⟩ : Env M 3).bound = (⟨v,fun _ => ω⟩ : Env M 3).bound from rfl)).mp valid.1
  rcases check b bX bf sh with ⟨c,_,cf,d⟩ | cert
  · exact (valid.2 ⟨c,(Breal c).mpr cf,
      (Formula.closed_env_l _ (kc_desc_closed_l _ _ _ _ rfl rfl rfl rfl)
        (show (⟨Fin.cases c v,fun _ => ω⟩ : Env M 4).bound =
          (⟨Fin.cases c v,fun _ => A⟩ : Env M 4).bound from rfl)).mp d⟩).elim
  · exact cert

/-- 同一个源壳和迭代图搬运检查句。两个配对坐标实数和根由图逐点固定。 -/
theorem kc_stage_collapse_l {ω θ K d S X a R Y e U l j A B f g b : M.Domain}
    (hw : M.IsOmega ω) (dc : Dc_d I ω) (lim : M.IsLimitOrdinal θ) (wθ : M.mem ω θ) (hK : H_d I θ K)
    (trX : M.TransitiveSet X) (trY : M.TransitiveSet Y)
    (top : Smem_d I d K S) (src : Smem_d I a X R) (dst : Smem_d I e Y U)
    (inverse : Smap_d I ω a d X K l) (iterate : Smap_d I ω a e X Y j)
    (wX : M.mem ω X) (fX : M.mem f X) (gX : M.mem g X) (index : Kc_index_d I ω f g)
    (Breal : ∀ r, M.mem r B ↔ Fn0_d ω ω r) (bY : M.mem b Y) (bf : Fn0_d ω ω b)
    (valid : Rt_truth_d A B kc_valid_t (fun i => [f,g,b].get i)) :
    ∃ z, (∀ x, ¬ M.mem x z) ∧ ∃ D, M.mem D Y ∧ ∃ T, M.mem T Y ∧ ∃ F, M.mem F Y ∧
      ∃ x, M.mem x Y ∧ Kc_iso_d ω z f g b D T F x := by
  obtain_dep ⟨z,hz,zw⟩ := hw.1.1
  have trK := ZF.h_transitive_l I Z hK
  have wl := inverse.omega_l I Z hw trX trK src top wX
  have wj := iterate.omega_l I Z hw trX trY src dst wX
  have nl := inverse.natural_l Z hw trX trK src top wX
  have nj := iterate.natural_l Z hw trX trY src dst wX
  have fixed {Y' d' S' j'} (tr : M.TransitiveSet Y') (tgt : Smem_d I d' Y' S')
      (map : Smap_d I ω a d' X Y' j') (ww : Rd_entry_d ω ω j')
      (nat : ∀ x, M.mem x ω → Rd_entry_d x x j') {r} (rX : M.mem r X) (rf : Fn0_d ω ω r) :
      Rd_entry_d r r j' := map.fixed_function_l Z hw trX tr src tgt ww nat wX rX rf
        (fun _ y xy => nat y (rf.bound_l xy).2)
  let v : Fin 4 → M.Domain := fun i => [ω,z,f,g].get i
  have points {j'} (ww : Rd_entry_d ω ω j') (zz : Rd_entry_d z z j')
      (ff : Rd_entry_d f f j') (gg : Rd_entry_d g g j') : ∀ i, Rd_entry_d (v i) (v i) j' :=
    Fin.cases ww (Fin.cases zz (Fin.cases ff (Fin.cases gg (fun i => Fin.elim0 i))))
  have source := (kc_check_move_l Z hw trX trK src top inverse
    (points wl (nl z zw) (fixed trK top inverse wl nl fX index.fst) (fixed trK top inverse wl nl gX index.snd))).mpr
      (kc_check_hmem_l Z hw dc lim wθ hK hz zw index)
  have target := (kc_check_move_l Z hw trX trY src dst iterate
    (points wj (nj z zw) (fixed trY dst iterate wj nj fX index.fst) (fixed trY dst iterate wj nj gX index.snd))).mp source
  exact ⟨z,hz,kc_check_recover_l target Breal bY bf valid⟩

end YesMetaZFC.SetTheory.Pmax
