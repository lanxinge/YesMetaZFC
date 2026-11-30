import YesMetaZFC.SetTheory.LargeCardinal.Demand.MarkedFiberProjection
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MarkedTagThread

/-! # 正负纤维积的有限截面及标签测度的集中性 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

private theorem td_zip_associated_l {n P f x t w a b v q : M.Domain}
    (law : ∀ p q, Rd_entry_d p q f ↔ M.mem p P ∧ ∃ x t a l r,
      KPair_d M l x t ∧ KPair_d M p l a ∧ KPair_d M r t a ∧ KPair_d M q x r)
    (fb : Fn0_d n P b) (wx : Td_zip_d x t w) (bw : Td_zip_d w a b)
    (vt : Td_zip_d t a v) (bq : Fseq_recode_d I f b q) : Td_zip_d x v q := by
  intro i z
  constructor
  · intro iz
    obtain ⟨p,ip,pz⟩ := (bq.2 i z).mp iz
    obtain ⟨_,x,t,a,l,r,xt,la,ta,xr⟩ := (law p z).mp pz
    obtain ⟨l',a',il',ia',la'⟩ := (bw i p).mp ip
    obtain ⟨el,ea⟩ := kpair_injective_l M la' la
    subst l' a'
    obtain ⟨x',t',ix,it,xt'⟩ := (wx i l).mp il'
    obtain ⟨ex,et⟩ := kpair_injective_l M xt' xt
    subst x' t'
    exact ⟨x,r,ix,(vt i r).mpr ⟨t,a,it,ia',ta⟩,xr⟩
  · rintro ⟨x,r,ix,ir,xr⟩
    obtain ⟨t,a,it,ia,ta⟩ := (vt i r).mp ir
    obtain ⟨l,xt⟩ := (I).total x t
    have il := (wx i l).mpr ⟨x,t,ix,it,xt⟩
    obtain ⟨p,la⟩ := (I).total l a
    have ip := (bw i p).mpr ⟨l,a,il,ia,la⟩
    exact (bq.2 i z).mpr ⟨p,ip,(law p z).mpr ⟨(fb.bound_l ip).2,x,t,a,l,r,xt,la,ta,xr⟩⟩

set_predicate Td_tag_section_d / td_tag_section_m (n Q X D x E) in M :=
  ⟪∀ v, v ∈ E ↔ v ∈ X ∧ ∃ q ∈ D, Fn0_d(n,Q,q) ∧ Td_zip_d(x,v,q)⟫

/-- 合法同步词的重括号截面含有该标记和标签所选的实际测度一集。 -/
theorem Td_fiber_product_d.tag_section_l
    {ω χ o L A B V P Q H J γ T F₀ Gₘ U₀ Uₚ S L' C G P_f F_f T_f W D g K G_t U_t n w x t s k U R : M.Domain}
    (product : Td_fiber_product_d Z ω o L V B H F₀ T G Gₘ U₀ P_f F_f T_f)
    (fiber : Td_fiber_table_d Z o L J B H γ W Gₘ U₀ C G)
    (old : Td_measure_pool_d Z ω χ o L' L J B γ S Gₘ U₀ Uₚ)
    (tags : Td_tag_measure_pool_d Z ω o L A B P W Gₘ U₀ K G_t U_t)
    (pair : M.IsCartesianProduct I P_f V B)
    (map : M.IsSetFunctionFromTo I g P_f Q)
    (law : ∀ p q, Rd_entry_d p q g ↔ M.mem p P_f ∧ ∃ x t a l r,
      KPair_d M l x t ∧ KPair_d M p l a ∧ KPair_d M r t a ∧ KPair_d M q x r)
    (pull : Tr_pull_d I g F_f D T_f)
    (empty : ∀ y, ¬ M.mem y o) (nw : M.mem n ω) (fw : Fn0_d n V w) (wt : M.mem w T)
    (xt : Td_zip_d x t w) (idx : Td_tag_index_d n L A k s t)
    (read : ∀ i u, Rd_entry_d i u s ↔ ∃ a j, Td_sync_at_d w i a u j)
    (sR : Rd_entry_d s R G) (kU : Rd_entry_d k U G_t) :
    ∃ X E, M.IsFunctionSpace I X n P ∧ M.mem E U ∧ Td_tag_section_d n Q X D x E := by
  let kp := ZF.modelsKP Z
  obtain ⟨n',s',t',Y,X,U',f,ix,yspace,xspace,src,tag,push,ultra,_,_,_⟩ := (tags.row k U kU).measure_l Z old
  obtain ⟨es,et⟩ := kpair_injective_l M ix.1 idx.1
  subst s' t'
  have e := (fn0_function_l kp ix.2.1).2.1.eq Z.1 (fn0_function_l kp idx.2.1).2.1
  subst n'
  obtain ⟨m,C₀,K₀,fs,sec,hit⟩ := fiber.section_at s R sR
  have e := (fn0_function_l kp fs).2.1.eq Z.1 (fn0_function_l kp idx.2.1).2.1
  subst m
  have zero (e : n = o) : M.mem R U' := by
    subst n
    have whole := Z.1.eq_of_same_members R Y fun a => by
      rw [sec.members a,yspace a]
      refine ⟨fun h => fn0_function_l kp h.1,fun h => ⟨fn0_of_function_l kp h,?_,?_⟩⟩
      · intro i hi
        exact (empty i hi).elim
      · intro i hi
        exact (empty i hi).elim
    exact whole.symm ▸ ultra.1.2.1
  have rU : M.mem R U' := by
    rcases hit with ⟨e,r₀⟩ | ⟨V,sv,rv⟩
    · exact zero e
    · rcases src with ⟨e,_⟩ | su
      · exact zero e
      · exact (old.function.1.2 s V U' sv su) ▸ rv
  let ρ : Env M 4 := ⟨fun i => [x,D,n,Q].get i,fun _ => x⟩
  let φ : UnarySchema 4 := {code := closedₛ (Formula.existsMem (.bound 2)
    (.conj (fn0_m (.bound 4) (.bound 5) .newest) (td_zip_m (.bound 2) (.bound 1) .newest)))}
  obtain ⟨E,sep⟩ := ZF.separation_exists_d Z φ ρ X
  have value : Td_tag_section_d n Q X D x E := by
    intro v
    apply (sep v).trans
    simp only [schema_read, φ,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,fn0_sat_l Z.1,td_zip_sat_l Z.1]
    rfl
  obtain ⟨R',inverse⟩ := ed_pull_l Z Y f E
  have sub : M.MemberSubset R R' := by
    intro a aR
    have fa := ((sec.members a).mp aR).1
    have aY := (yspace a).mpr (fn0_function_l kp fa)
    obtain ⟨v,vX,av⟩ := tag.2.2.1 a aY
    obtain ⟨_,fv,vt⟩ := (tag.1 a v).mp av
    obtain ⟨b,fb,bw⟩ := td_zip_exists_l Z pair fw fa
    have bT := (product.fiber n b w a s R nw fb fw fa bw wt idx.2.1 read sR).mpr aR
    obtain ⟨q,fq,bq⟩ := ZF.fseq_compose_l I Z map (fn0_function_l kp fb)
    obtain ⟨_,q',q'D,bq'⟩ := (pull b).mp bT
    have qD := bq'.unique_l I Z.1 bq ▸ q'D
    exact (inverse a).mpr ⟨aY,v,(value v).mpr ⟨vX,q,qD,fn0_of_function_l kp fq,td_zip_associated_l Z law fb xt bw vt bq⟩,av⟩
  exact ⟨X,E,xspace,(push.member_l Z.1 (fun v h => ((value v).mp h).1) inverse).mpr
    (ultra.1.2.2.1 R R' rU sub (fun a h => ((inverse a).mp h).1)),value⟩

end YesMetaZFC.SetTheory.LargeCardinal
