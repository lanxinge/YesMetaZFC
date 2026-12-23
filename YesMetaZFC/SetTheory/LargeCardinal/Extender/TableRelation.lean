import YesMetaZFC.SetTheory.LargeCardinal.Extender.TableSection
import YesMetaZFC.SetTheory.LargeCardinal.Extender.NameRecognition
open scoped YesMetaZFC.Tactic.Slim

/-! # 截断表直接传递共同的有限元关系
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R j d d' γ x y a b A V n t H D D' μ E B : M.Domain}
variable {C s U W G K K' : M.Domain}

/-- 直接保留 A 中以 d 为字母表的有限列。不同元数可同时记录不同关系。 -/
set_predicate Ek_restrict_d / ek_restrict_m (ω d A X) in M :=
  ⟪∀ t, t ∈ X ↔ Eg_tuple_d(ω,d,t) ∧ t ∈ A⟫

set_predicate Ek_relation_d / ek_relation_m (ω A d d' E) in M :=
  ⟪∃ X Y, rd_entry0_sat_l(X,Y,E) ∧ Ek_restrict_d(ω,d,A,X) ∧ Ek_restrict_d(ω,d',A,Y)⟫

theoremₛ Ek_relation_d.comp_l (ext : Extensional M) (comp : Ek_comp_d E H G)
    (left : Ek_relation_d ω A d d' E) (right : Ek_relation_d ω A d' μ H) :
    Ek_relation_d ω A d μ G := by
  haveₛ⟨X,B,xb,x,b⟩ := left
  haveₛ⟨C,Y,cy,c,y⟩ := right
  obtain rfl := ext.eq_of_same_members B C fun t => (b t).trans (c t).symm
  exact ⟨X,Y,(comp _ _).mpr ⟨B,xb,cy⟩,x,y⟩

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

theoremₛ Ek_restrict_d.cut_l (space : Fseq_space_d I ω d K) :
    Ek_restrict_d ω d A X ↔ Ra_cut_d A K X := by
  rw [ra_cut_iff_l]
  have read t : Eg_tuple_d ω d t ↔ M.mem t K := by
    refine Iff.trans ?_ (space t).symm
    exact exists_congr fun n => and_congr_right fun _ => ⟨fn0_function_l k,fn0_of_function_l k⟩
  exact forall_congr' fun t => iff_congr Iff.rfl (and_congr (read _) Iff.rfl)

/-- 若 a 的像在 d' 上的所有有限列处读对 A，临界点以下的固定性便给出
源中的准确截面。按每种元数传递一次相等式，得到同一张表上的输出。 -/
theoremₛ Ex_derived_d.relation_l (src : Ep_source_d I ω d K V R)
    (space : Fseq_space_d I ω d' K') (map : Ra_delta_map_d k V W j)
    (crit : Wd_crit_d I V j d γ) (low : M.MemberSubset d' γ) (inc : M.MemberSubset d d')
    (ab : Rd_entry_d a b j) (read : ∀ n, M.mem n ω → ∀ t, Fn0_d n d' t → (M.mem t b ↔ M.mem t A))
    (table : Ek_table_d ω d d' V U E) (image : Ex_derived_d j K' E) :
    Ek_relation_d ω A d d' E := by
  have av := map.inject.1.input_mem_of_pairMember ab
  have ds := src.generated_source_l Z
  haveₛ⟨X,cap⟩ := ra_cut_exists_l k a K
  have xv := (ds.closed.with_pred_l k av).2 _ src.finite.mem_l _ cap
  have x := (Ek_test_d.word_l k (src.finite_l k)).mpr ⟨xv,fun _ tx => (cap.1 _ tx).1⟩
  haveₛ⟨Y,xy⟩ := table.total_l x
  haveₛ⟨H,xh,hy⟩ := image X Y xy
  refine ⟨X,Y,xy,(Ek_restrict_d.cut_l Z (src.finite_l k)).mpr ?_,
    (Ek_restrict_d.cut_l Z space).mpr ?_⟩
  · apply ra_cut_iff_l.mpr
    intro t
    refine (ra_cut_iff_l.mp cap _).trans (and_congr_right fun tk => ?_)
    haveₛ⟨n,nw,fn⟩ := (src.finite_l k _).mp tk
    have fd := fn0_of_function_l k fn
    have tuple : Eg_tuple_d ω d t := ⟨n,nw,fd⟩
    have eq := tuple.fixed_l Z map src.omega crit (src.transitive _ src.finite.mem_l _ tk) av
    exact eq.symm.trans ((Eg_test_d.image_l Z map ab).trans (read n nw t (fd.mono_target_l inc)))
  apply ra_cut_iff_l.mpr
  intro t
  refine (hy _).trans (and_congr_right fun tk => ?_)
  haveₛ⟨n,nw,fn⟩ := (space _).mp tk
  have fd := fn0_of_function_l k fn
  haveₛ⟨D,D',_,sp,dd,sp'⟩ := ds.spaces_l Z src.omega map crit.image nw
  have eq : Eg_same_d D X a := fun s sd => (ra_cut_iff_l.mp cap s).trans
    (and_iff_right ((src.finite_l k _).mpr ⟨n,nw,fn0_function_l k ((sp _).mp sd)⟩))
  have high : Eg_same_d D' H b := by
    transferₛ from eq via map.delta using [dd,xh,ab,eg_same_delta_l] reading eg_same_sat_l
  exact (high t ((sp' _).mpr (fd.mono_target_l low))).trans (read n nw t fd)

end YesMetaZFC.SetTheory.LargeCardinal
