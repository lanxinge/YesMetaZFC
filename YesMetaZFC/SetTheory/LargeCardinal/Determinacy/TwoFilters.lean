import YesMetaZFC.Model.Forcing.Collapse.ProductTopTruth
import YesMetaZFC.Model.Forcing.Names.BairePredicate
import YesMetaZFC.SetTheory.IndexedChoice
open scoped YesMetaZFC.Tactic.Slim

/-! # 同时服从一张稠密表的两个坍缩滤子

在每一步先满足一个长度要求，再满足原稠密要求和经自同构搬运的要求。
所得条件列生成的滤子和它的逆像都是地面中的实际集合。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {ω δ P R : M.Domain} (hw : M.IsOmega ω) (space : Fseq_space_d I ω δ P)
    (order : ∀ p q, Entry_d M p q R ↔ M.mem p P ∧ M.mem q P ∧ M.MemberSubset q p)

private set_predicate Mf_next_d / mf_next_m (P R D A i p q) in M :=
  ⟪Rd_entry_d(q,p,R) ∧ (∃ v, Rd_entry_d(i,v,q)) ∧
    (∃ r ∈ P, Rd_entry_d(q,r,R) ∧ Rd_entry_d(i,r,D)) ∧
    (∃ t ∈ P, Rd_entry_d(t,q,A) ∧ Rd_entry_d(i,t,D))⟫

variable {D A : M.Domain} (aut : Aut_d M P R P A) (dense : Ul_dense_d ω P R D)
include hw space order aut dense in
private theoremₛ mf_extend_l (ne : ∃ x, M.mem x δ) {i p} (hi : M.mem i ω) (hp : M.mem p P) :
    ∃ q, M.mem q P ∧ Mf_next_d P R D A i p q := by
  obtain ⟨v,hv,x,ix⟩ := fseq_input_extend_l Z hw space order ne hi hp
  obtain ⟨r,hr,rv,ir⟩ := dense _ hi _ hv.1
  obtain ⟨u,ur⟩ := aut.onto _ hr
  obtain ⟨t,ht,tu,it⟩ := dense _ hi _ (aut.domain _ _ ur).1
  obtain ⟨q,tq⟩ := aut.total _ ht
  have hq := (aut.domain _ _ tq).2
  have qr := (aut.order _ _ _ _ tq ur).mp tu
  have vq : M.MemberSubset v q := fun z h => ((order _ _).mp qr).2.2 z (((order _ _).mp rv).2.2 z h)
  exact ⟨q,hq,(order _ _).mpr ⟨hq,hp,fun z h => vq z (((order _ _).mp hv.2.2).2.2 z h)⟩,
    ⟨x,ix.elim fun w h => ⟨w,h.1,vq _ h.2⟩⟩,⟨r,hr,qr,ir⟩,t,ht,tq,it⟩

include hw order in
private theoremₛ mf_chain_l {G} (fg : M.IsSetFunctionFromTo I G ω P)
    (step : ∀ i j p q, M.SuccessorOf j i → Rd_entry_d i p G → Rd_entry_d j q G → Rd_entry_d q p R) :
    ∃ H, Ul_filter_d P R H ∧ ∀ v, M.mem v H ↔ ∃ i p, Rd_entry_d i p G ∧ Rd_entry_d p v R := by
  have mono : ∀ j, M.mem j ω → ∀ i p q, M.mem i j → Rd_entry_d i p G → Rd_entry_d j q G → Rd_entry_d q p R := by
    apply hw.induction
    · letₛ A₀ := ⟪j ∈ ω | ∀ i p q, i ∈ j → Rd_entry_d(i,p,G) → Rd_entry_d(j,q,G) → Rd_entry_d(q,p,R)⟫
      exact ⟨A₀,hA₀⟩
    · exact fun _ h i _ _ hi => (h i hi).elim
    intro j hj ih m sm i p q im ip mq
    obtain ⟨r,hr,jr⟩ := fg.2.2 _ hj
    have qr := step _ _ _ _ sm jr mq
    rcases (sm i).mp im with ij | eq
    · obtain ⟨_,hp,pr⟩ := (order _ _).mp (ih _ _ _ ij ip jr)
      obtain ⟨hq,_,rq⟩ := (order _ _).mp qr
      exact (order _ _).mpr ⟨hq,hp,fun z h => rq _ (pr _ h)⟩
    · have eq' := Z.1.eq_of_same_members i j eq
      subst i
      exact fg.1.2 j r p jr ip ▸ qr
  obtainₛ H,read := ⟪v ∈ P | ∃ i p, Rd_entry_d(i,p,G) ∧ Rd_entry_d(p,v,R)⟫
  have law v : M.mem v H ↔ ∃ i p, Rd_entry_d i p G ∧ Rd_entry_d p v R :=
    (read _).trans ⟨And.right,fun h => ⟨h.elim fun _ g => g.elim fun _ u => ((order _ _).mp u.2).2.1,h⟩⟩
  have self i p (ip : Rd_entry_d i p G) := (law p).mpr ⟨i,p,ip,(order _ _).mpr
    ⟨fg.output_mem_of_pairMember ip,fg.output_mem_of_pairMember ip,fun _ h => h⟩⟩
  refine ⟨H,⟨fun _ h => ((read _).mp h).1,?_,?_,?_⟩,law⟩
  · obtain ⟨o,_,ow⟩ := hw.1.1
    obtain ⟨p,_,op⟩ := fg.2.2 _ ow
    exact ⟨p,self o p op,id⟩
  · intro a ha b hb ab
    obtain ⟨i,p,ip,pa⟩ := (law _).mp ha
    exact (law _).mpr ⟨i,p,ip,(order _ _).mpr ⟨fg.output_mem_of_pairMember ip,hb,fun z h =>
      ((order _ _).mp pa).2.2 _ (((order _ _).mp ab).2.2 _ h)⟩⟩
  · intro a ha b hb
    obtain ⟨i,p,ip,pa⟩ := (law _).mp ha
    obtain ⟨j,q,jq,qb⟩ := (law _).mp hb
    have iw := fg.input_mem_of_pairMember ip
    have jw := fg.input_mem_of_pairMember jq
    rcases (hw.isOrdinal (ZF.modelsKP Z)).compare_eq_l Z.1 iw jw with eq | ij | ji
    · subst j
      exact ⟨p,self _ _ ip,pa,fg.1.2 _ _ _ jq ip ▸ qb⟩
    · have qp := mono j jw _ _ _ ij ip jq
      exact ⟨q,self _ _ jq,(order _ _).mpr ⟨fg.output_mem_of_pairMember jq,((read _).mp ha).1,fun z h =>
        ((order _ _).mp qp).2.2 z (((order _ _).mp pa).2.2 z h)⟩,qb⟩
    · have pq := mono i iw _ _ _ ji jq ip
      exact ⟨p,self _ _ ip,pa,(order _ _).mpr ⟨fg.output_mem_of_pairMember ip,((read _).mp hb).1,fun z h =>
        ((order _ _).mp pq).2.2 z (((order _ _).mp qb).2.2 z h)⟩⟩

include hw space order aut dense in
theoremₛ mf_filters_l (ne : ∃ x, M.mem x δ) {p} (hp : M.mem p P) :
    ∃ H K, Ul_filter_d P R H ∧ Ul_filter_d P R K ∧ M.mem p H ∧ Ul_meets_d ω H D ∧ Ul_meets_d ω K D ∧
      (∀ i, M.mem i ω → ∃ q, M.mem q H ∧ ∃ a, Rd_entry_d i a q) ∧
      ∀ q, M.mem q K ↔ ∃ r, M.mem r H ∧ Rd_entry_d q r A := by
  let ρ : Env M 4 := ⟨[P,R,D,A].get,fun _ => p⟩
  let φ : UnarySchema 6 := { code := closedₛ set! (q p i P R D A) ⟪⌜mf_next_m⌝ₚ(P,R,D,A,i,p,q)⟫ }
  have spec i p q : φ.denote ((ρ.push i).push p) q ↔ Mf_next_d P R D A i p q :=
    readₛ mf_next_sat_l Z.1 ..
  obtain ⟨G,fg,init,step⟩ := ZFC.indexed_choice_l I CM φ ρ hw hp (fun i v hi hv => by
    obtain ⟨q,hq,g⟩ := mf_extend_l CM hw space order aut dense ne hi hv
    exact ⟨q,hq,(spec _ _ _).mpr g⟩)
  obtain ⟨H,filter,read⟩ := mf_chain_l CM hw order fg (fun i j p q s ip jq =>
    ((spec _ _ _).mp (step _ _ _ _ s ip jq)).1)
  have self i q (iq : Rd_entry_d i q G) := (read q).mpr ⟨i,q,iq,(order _ _).mpr
    ⟨fg.output_mem_of_pairMember iq,fg.output_mem_of_pairMember iq,fun _ h => h⟩⟩
  obtain ⟨K,filter',keep⟩ := ul_filter_pull_l Z aut filter
  have meet i (hi : M.mem i ω) : (∃ r, M.mem r H ∧ Rd_entry_d i r D) ∧
      (∃ t, M.mem t K ∧ Rd_entry_d i t D) ∧ ∃ q, M.mem q H ∧ ∃ a, Rd_entry_d i a q := by
    obtain ⟨j,sj,hj⟩ := hw.1.2 _ hi
    obtain ⟨u,_,iu⟩ := fg.2.2 _ hi
    obtain ⟨q,_,jq⟩ := fg.2.2 _ hj
    obtain ⟨_,hit,⟨r,_,qr,ir⟩,t,_,tq,it⟩ := (spec _ _ _).mp (step _ _ _ _ sj iu jq)
    exact ⟨⟨r,(read _).mpr ⟨_,_,jq,qr⟩,ir⟩,⟨t,(keep _).mpr ⟨q,self _ _ jq,tq⟩,it⟩,q,self _ _ jq,hit⟩
  obtain ⟨o,ho,_⟩ := hw.1.1
  exact ⟨H,K,filter,filter',self o p (init _ ho),fun i hi => (meet i hi).1,fun i hi => (meet i hi).2.1,
    fun i hi => (meet i hi).2.2,keep⟩

end YesMetaZFC.SetTheory.LargeCardinal
