import YesMetaZFC.SetTheory.Pmax.Condition.ArchiveCollect
import YesMetaZFC.Model.SetTheory.Embedding.RankFixed

/-! # 坍塌固定的根数据与公共内部代码表 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "kp" => ZF.modelsKP Z
local notation "I" => kp_pair_l kp

/-- 每个程序是自然数上实际有限赋值的一行，完整查询码表遗传可数。 -/
theorem co_code_hchi_l {ω χ K P L C : M.Domain}
    (hw : M.IsOmega ω) (reg : M.IsRegularCardinal I χ) (wχ : M.mem ω χ) (layer : H_d I χ K)
    (prod : M.IsCartesianProduct I P ω ω) (ops : M.IsCartesianProduct I L ω P)
    (codes : Scode_d I ω C) : M.mem P K ∧ M.mem L K ∧ M.mem C K := by
  have tr := ZF.h_transitive_l I Z layer
  have wK := ZF.h_ordinal_l I Z reg.isLimitOrdinal layer wχ
  have pK := ZFC.h_product_l CM hw reg wχ layer wK wK prod
  have lK := ZFC.h_product_l CM hw reg wχ layer wK pK ops
  obtain ⟨J,jK,space⟩ := ZFC.h_fseq_l CM hw reg wχ layer lK
  refine ⟨pK,lK,ZFC.h_small_closed_l I CM hw reg wχ layer ?_ wχ (scode_countable_l I Z hw codes)⟩
  intro a aC
  obtain ⟨n,F,k,pair,program,kn⟩ := (codes a).mp aC
  have nw := program.1
  have kω := hw.transitive kp n nw k kn
  have seq : M.IsSetFunctionFromTo I F n L := ⟨program.2.1.2.1,program.2.1.2.2,fun r rn => by
    obtain ⟨c,rc⟩ := (program.2.1.2.2 r).mp rn
    exact ⟨c,sfm_node_mem_l I Z hw prod ops (hw.transitive kp n nw r rn) (program.2.2 r c rc),rc⟩⟩
  exact ZFC.h_kpair_l CM hw reg wχ layer pair (tr J jK F ((space F).mpr ⟨n,nw,seq⟩)) (tr ω wK k kω)

/-- 可数传递根与实际有限程序表共用一个可数传递容器。 -/
theorem co_fixed_root_support_l {ω Ω P L C z c X R κ J a : M.Domain}
    (hw : M.IsOmega ω) (hΩ : M.IsHartogsNumber I Ω ω) (empty : ∀ x, ¬ M.mem x z)
    (model : Smem_d I c X R) (trX : M.TransitiveSet X) (count : M.CardinalLessOrEqual I X ω)
    (κX : M.mem κ X) (JX : M.mem J X) (aX : M.mem a X)
    (prod : M.IsCartesianProduct I P ω ω) (ops : M.IsCartesianProduct I L ω P) (codes : Scode_d I ω C) :
    ∃ B u, M.TransitiveSet B ∧ M.IsSetInjectionFromTo I u B ω ∧
      (∀ i : Fin 9, M.mem ([ω,P,L,C,z,c,κ,J,a].get i) B) ∧
      ∃ p, M.mem p B ∧ Rt_tuple_d (fun i : Fin 3 => [X,J,a].get i) p := by
  obtain ⟨id,ei⟩ := ZF.exists_identityBijection Z I ω
  have wΩ := (hΩ.2 ω (hw.isOrdinal kp)).mpr ⟨id,ei.1⟩
  have reg := ZFC.hartogs_regular_l I CM hw ⟨ZF.omega_cardinal_l I Z hw,id,ei.1⟩ hΩ
  obtain ⟨K,layer⟩ := ZF.h_exists_l I Z reg.isCardinal
  let tr := ZF.h_transitive_l I Z layer
  obtain ⟨pK,lK,codesK⟩ := co_code_hchi_l CM hw reg wΩ layer prod ops codes
  have xK := (layer X).mpr (ZF.hmem_of_subset_l I Z reg.isLimitOrdinal trX (fun _ h => h) wΩ count)
  have rK := ZFC.h_relation_l CM hw reg wΩ layer xK xK (R := R) (fun p hp => by
    obtain ⟨x,y,pair⟩ := model.1.2.2.1 p hp
    obtain ⟨xX,yX,_⟩ := (model.2 x y).mp ⟨p,pair,hp⟩
    exact ⟨x,xX,y,yX,pair⟩)
  have cK := ZFC.h_kpair_l CM hw reg wΩ layer model.1.1 xK rK
  have wK := ZF.h_ordinal_l I Z reg.isLimitOrdinal layer wΩ
  obtain ⟨e,he,ew⟩ := hw.1.1
  have ze := Z.1.eq_of_same_members z e fun x => iff_of_false (empty x) (he x)
  have zK : M.mem z K := ze.symm ▸ tr ω wK e ew
  let row : Fin 3 → M.Domain := fun i => [X,J,a].get i
  obtain ⟨p₀,rootCode⟩ := rt_tuple_exists_l kp row
  have p₀K := co_hchi_tuple_l CM hw reg wΩ layer rootCode
    (Fin.cases xK (Fin.cases (tr X xK J JX) (Fin.cases (tr X xK a aX) fun i => Fin.elim0 i)))
  let v : Fin 10 → M.Domain := fun i => [ω,P,L,C,z,c,κ,J,a,p₀].get i
  obtain ⟨p,pair⟩ := rt_tuple_exists_l kp v
  have pK := co_hchi_tuple_l CM hw reg wΩ layer pair (Fin.cases wK (Fin.cases pK (Fin.cases lK
    (Fin.cases codesK (Fin.cases zK (Fin.cases cK (Fin.cases (tr X xK κ κX)
    (Fin.cases (tr X xK J JX) (Fin.cases (tr X xK a aX) (Fin.cases p₀K fun i => Fin.elim0 i))))))))))
  obtain ⟨B,μ,tc,μΩ,small⟩ := (layer p).mp pK
  obtain ⟨f,fi⟩ := small
  obtain ⟨g,gi⟩ := (hΩ.2 μ (hΩ.1.mem μΩ)).mp μΩ
  obtain ⟨u,ui⟩ := ZF.exists_compositionInjection Z I fi gi
  have all := Rt_tuple_d.members_l (k := 9) (v := v) pair tc.1 tc.2.1
  have slots : ∀ i : Fin 9, [ω,P,L,C,z,c,κ,J,a].get i = v i.castSucc := by
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun i => Fin.elim0 i))))))))
  exact ⟨B,u,tc.1,ui,fun i => (slots i).symm ▸ all i.castSucc,p₀,all 9,rootCode⟩

end YesMetaZFC.SetTheory.Pmax

namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- 目标内可数的传递容器有原像时，原像就是该容器，并逐点固定其成员。 -/
theorem co_countable_transitive_preimage_l {ω c d X R Y S f A B u : M.Domain}
    (hw : M.IsOmega ω) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (src : Smem_d I c X R) (dst : Smem_d I d Y S) (map : Smap_d I ω c d X Y f)
    (wX : M.mem ω X) (ab : Rd_entry_d A B f) (bt : M.TransitiveSet B)
    (uY : M.mem u Y) (inj : M.IsSetInjectionFromTo I u B ω) :
    A = B ∧ (∀ x, M.mem x B → Rd_entry_d x x f) ∧
      ∃ v, M.mem v X ∧ M.IsSetInjectionFromTo I v A ω := by
  let φ : Formula 1 1 := Formula.isTransitive .newest
  let ρ (a : M.Domain) : Env M 1 := ⟨fun _ => a,fun _ => a⟩
  have ta : M.TransitiveSet A := (Formula.satisfies_isTransitive_iff (ρ A) .newest).mp
    ((smap_delta_l I Z hw tx ty src dst map φ (Formula.isTransitive_freeClosed .newest rfl) (Formula.isTransitive_delta0 _) (ρ A) (ρ B)
      (fun _ => ab)).mpr ((Formula.satisfies_isTransitive_iff (ρ B) .newest).mpr bt))
  obtain ⟨v,vX,vi,_⟩ := map.countable_preimage_l Z hw tx ty src dst wX ab uY inj
  obtain ⟨aa,fix,_⟩ := map.countable_fixed_l Z hw tx ty src dst wX (map.1.1.input_mem_of_pairMember ab) ta vX vi
  have eq := map.1.1.1.2 A A B aa ab
  exact ⟨eq,eq ▸ fix,v,vX,vi⟩

end YesMetaZFC.SetTheory.Pmax
