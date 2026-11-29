import YesMetaZFC.SetTheory.Pmax.Parameter.TemplateNumberGraph
import YesMetaZFC.SetTheory.Card.FiniteParameters

/-! # 实际编号边的有限读数判据 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l K

set_predicate Kq_sample_d / kq_sample_m (ω V H o a k) in M using (Extensional M) :=
  ⟪(∃ b ∈ ω, Kq_address_d(V,H,a,k,b)) ∨
    (Formula.satisfies_extensionalEq_iff_eq(k,o) ∧ ∀ i ∈ ω, ∀ b ∈ ω, ¬ Kq_address_d(V,H,a,i,b))⟫

set_predicate Kq_expected_d / kq_expected_m (ω V H G F a b d) in M :=
  ⟪Kq_old_link_d(V,H,a,b) ∨ ∃ p ∈ G, ∃ f ∈ F, ∃ i ∈ ω, ∃ v ∈ ω,
    kpair0_sat_l(p,b,f) ∧ Kq_address_d(V,H,a,i,v) ∧ rd_entry0_sat_l(d,v,f)⟫

theorem kq_sample_delta_l {n} (ω V H o a k : Term n) : (kq_sample_m ω V H o a k).IsDelta0 :=
  .disj (.existsMem _ (kq_address_delta_l ..))
    (.conj (.atom ..) (.forallMem _ (.forallMem _ (.neg (kq_address_delta_l ..)))))

theorem kq_expected_delta_l {n} (ω V H G F a b d : Term n) : (kq_expected_m ω V H G F a b d).IsDelta0 :=
  .disj (kq_old_link_delta_l ..) (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
    (.conj (kpair0_delta_l ..) (.conj (kq_address_delta_l ..) (rd_entry0_delta_l ..)))))))

omit Z in
theorem kq_sample_exists_l {ω V H o a : M.Domain} (ow : M.mem o ω) :
    ∃ k, M.mem k ω ∧ Kq_sample_d ω V H o a k := by
  rcases Classical.em (∃ i, M.mem i ω ∧ ∃ b, M.mem b ω ∧ Kq_address_d V H a i b) with
    ⟨i,iw,h⟩ | h
  · exact ⟨i,iw,.inl h⟩
  · exact ⟨o,ow,.inr ⟨rfl,fun i iw b bw bad => h ⟨i,iw,b,bw,bad⟩⟩⟩

theorem kq_sample_eq_l {ω V H o a k i b : M.Domain}
    (fn : M.IsSetFunction I H) (sample : Kq_sample_d ω V H o a k)
    (iw : M.mem i ω) (bw : M.mem b ω) (h : Kq_address_d V H a i b) : k = i := by
  rcases sample with ⟨d,dw,p,pV,ap,pd⟩ | ⟨_,no⟩
  · obtain ⟨q,qV,aq,qb⟩ := h
    exact (kpair_injective_l M (fn.2 a p q ap aq ▸ pd) qb).1
  · exact (no i iw b bw h).elim

/-- 槽图的有限列表作为实际集合，给每个参数编号绑定同一张逐项读图。 -/
theorem kq_query_tables_l {ω N : M.Domain} (hw : M.IsOmega ω) (digits : Npair_d I ω N)
    {n : Nat} (t : Fin n → M.Domain) :
    ∃ G F, ∀ (E : Structure.{v}) (ZE : E.Models ZF) (e : M.Domain → E.Domain), Function.Injective e →
      (∀ a x, E.mem x (e a) ↔ ∃ b, M.mem b a ∧ e b = x) →
      ∃ f : Fin n → E.Domain, (∀ i, E.mem (f i) (e F)) ∧
        (∀ b g, (∃ p, E.mem p (e G) ∧ KPair_d E p b g) ↔ ∃ i, b = e (t i) ∧ g = f i) ∧
        ∀ (w : Fin n → E.Domain) x, Kq_raw_d (kp_pair_l (ZF.modelsKP ZE)) (e ω) (e N) w x →
          ∀ i, Fseq_recode_d (kp_pair_l (ZF.modelsKP ZE)) (f i) x (w i) := by
  have maps (i : Fin n) : ∃ f, ∀ (E : Structure.{v}) (ZE : E.Models ZF) (e : M.Domain → E.Domain),
      Function.Injective e → (∀ a x, E.mem x (e a) ↔ ∃ b, M.mem b a ∧ e b = x) →
      ∀ (w : Fin n → E.Domain) x, Kq_raw_d (kp_pair_l (ZF.modelsKP ZE)) (e ω) (e N) w x →
        Fseq_recode_d (kp_pair_l (ZF.modelsKP ZE)) (e f) x (w i) := by
    obtain ⟨f,_,read⟩ := kq_slot_l Z digits i
    exact ⟨f,read⟩
  obtain ⟨l,read⟩ := Classical.axiomOfChoice maps
  obtain ⟨q,code⟩ := Classical.axiomOfChoice (fun i : Fin n => (I).total (t i) (l i))
  obtain ⟨G,_,g⟩ := ZF.finite_params_l I Z hw q
  obtain ⟨F,_,f⟩ := ZF.finite_params_l I Z hw l
  refine ⟨G,F,fun E ZE e ei ef => ⟨e ∘ l,fun i =>
    (image_member_l e ei ef).mpr ((f _).mpr ⟨i,rfl⟩),?_,fun w x raw i => read i E ZE e ei ef w x raw⟩⟩
  intro b k
  constructor
  · rintro ⟨p,hp,bk⟩
    obtain ⟨p₀,pG,rfl⟩ := (ef G p).mp hp
    obtain ⟨i,eq⟩ := (g p₀).mp pG
    subst p₀
    obtain ⟨eb,ek⟩ := kpair_injective_l E bk (image_kpair_l e ef (code i))
    exact ⟨i,eb,ek⟩
  · rintro ⟨i,rfl,rfl⟩
    exact ⟨e (q i),(image_member_l e ei ef).mpr ((g _).mpr ⟨i,rfl⟩),image_kpair_l e ef (code i)⟩

/-- 每条边统一读取指定位置。旧边不依赖该字母，槽边从两张实际表读取。 -/
theorem kq_expected_read_l {ω V H G F x a b k d o : M.Domain} {n : Nat}
    {t r f : Fin n → M.Domain}
    (fn : M.IsSetFunction I H) (fx : Fn0_d ω ω x) (fr : ∀ i, Fn0_d ω ω (r i))
    (frc : ∀ i, Fseq_recode_d I (f i) x (r i))
    (fin : ∀ i, M.mem (f i) F)
    (chart : ∀ b g, (∃ p, M.mem p G ∧ KPair_d M p b g) ↔ ∃ i, b = t i ∧ g = f i)
    (sample : Kq_sample_d ω V H o a k) (kd : Rd_entry_d k d x) :
    Kq_expected_d ω V H G F a b d ↔
      Kq_old_link_d V H a b ∨ ∃ i, b = t i ∧ Kq_slot_link_d V H (r i) a := by
  refine or_congr Iff.rfl ⟨?_,?_⟩
  · rintro ⟨p,pG,g,gF,j,jw,y,yw,pbg,aj,dy⟩
    obtain ⟨i,bi,rfl⟩ := (chart b g).mp ⟨p,pG,pbg⟩
    have eq := kq_sample_eq_l Z fn sample jw yw aj
    subst j
    exact ⟨i,bi,(kq_slot_link_read_l Z (fr i) fx (frc i)).mpr
      ⟨k,y,d,jw,yw,(fx.bound_l kd).2,aj,kd,dy⟩⟩
  · rintro ⟨i,bi,h⟩
    obtain ⟨p,pG,pf⟩ := (chart b (f i)).mpr ⟨i,bi,rfl⟩
    obtain ⟨j,y,u,jw,yw,_,aj,ju,uy⟩ := (kq_slot_link_read_l Z (fr i) fx (frc i)).mp h
    have eq := kq_sample_eq_l Z fn sample jw yw aj
    subst j
    have eq := (fn0_function_l K fx).1.2 k u d ju kd
    exact ⟨p,pG,f i,fin i,k,jw,y,yw,pf,aj,eq ▸ uy⟩

end YesMetaZFC.SetTheory.Pmax
