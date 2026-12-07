import YesMetaZFC.SetTheory.Pmax.Condition.PreparationWoodinClub

/-! # 主条件下两个实际名称池的精确序数迹 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Prep LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

private set_predicate Co_trace_choice_d / co_trace_choice_m (B R z b κ s p β) in M using (Extensional M) :=
  ⟪β ∈ κ ∧ ∃ t, check_sat_l(b,β,t) ∧ eq_force_sat_l(B,R,z,p,s,t)⟫

private set_predicate Co_trace_decides_d / co_trace_decides_m (B R z b κ k s p) in M using (Extensional M) :=
  ⟪(∃ β, Co_trace_choice_d(B,R,z,b,κ,s,p,β)) ∨
    ∀ q, below_sat_l(B,R,z,q,p) → ¬ mem_force_sat_l(B,R,z,q,s,k)⟫

private set_predicate Co_trace_dense_d / co_trace_dense_m (B R z b κ k s D) in M using (Extensional M) :=
  ⟪∀ p, p ∈ D ↔ p ∈ B ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(p,z) ∧
    Co_trace_decides_d(B,R,z,b,κ,k,s,p)⟫

private theorem co_trace_dense_l (Z : M.Models ZF) {B R z b κ k s D : M.Domain}
    (O : Cond_order_d M B R z) (ck : Check_d M b κ k)
    (read : Co_trace_dense_d B R z b κ k s D) : Dense_set_d M B R z D := by
  classical
  refine ⟨fun p hp => ⟨((read p).mp hp).1,((read p).mp hp).2.1⟩,fun p pB pn => ?_⟩
  by_cases h : Mem_force_d M B R z p s k
  · obtain_dep ⟨q,t,v,qp,tk,_,eq⟩ := h.2 p (below_refl_l O pB pn)
    obtain_dep ⟨_,β,βκ,ct⟩ := (check_entry_l M Z.1 (check_ind_l M Z) (KP.exists_pair (ZF.modelsKP Z))
      ck t v).mp tk
    exact ⟨q,qp,(read q).mpr ⟨qp.1,qp.2.1,.inl ⟨β,βκ,t,ct,eq⟩⟩⟩
  · obtain_dep ⟨q,qp,neg⟩ := regular_neg_witness_l (regular_mem_l O s k) pB pn h
    exact ⟨q,qp,(read q).mpr ⟨qp.1,qp.2.1,.inr neg⟩⟩

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 所选地面壳对检查名及原主条件下的序数判定封闭。 -/
noncomputable def Co_trace_shell_d (ZM : M.Models ZF) (X κ B R z b : M.Domain) : Prop :=
  (∀ β, M.mem β X → M.mem β κ → ∃ t, M.mem t X ∧ Check_d M b β t) ∧
  ∀ p, Mstr_d M B R z X p → ∀ {G : M.Domain → Prop},
    Generic_d M B R z G → G p →
    let E := extension_l M ZM B R z G
    ∀ (e : M.Domain → E.Domain), Function.Injective e →
      (∀ a y, E.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y) →
      (∀ a t, Check_d M b a t → Qval_d M B R z G t (e a)) →
      ∀ β s, M.mem β κ → M.mem s X → Qval_d M B R z G s (e β) → M.mem β X

/-- 一个地面俱乐部同时对序数检查名、名称的判定稠密集及被决定的序数闭合。
    因此外层主条件在每个接受它的泛型中都把名称池的旧序数值压回原壳。 -/
theorem co_trace_club_l {ω κ B R z b k K C : M.Domain}
    (hw : M.IsOmega ω) (O : Cond_order_d M B R z) (bB : M.mem b B) (ck : Check_d M b κ k)
    (κK : M.MemberSubset κ K) (sets : ∀ D, M.MemberSubset D B → M.mem D K)
    (checkK : ∀ β t, M.mem β κ → Check_d M b β t → M.mem t K)
    (club : Cc_club_d I ω K C) :
    ∃ C', Cc_club_d I ω K C' ∧ ∀ X, M.mem X C' → M.mem X C ∧
      Co_trace_shell_d Z X κ B R z b := by
  let ρ : Env M 6 := ⟨fun i => [B,R,z,b,κ,k].get i,fun _ => b⟩
  let φ : UnarySchema 8 := {
    code := closedₛ co_trace_dense_m (.bound 3) (.bound 4) (.bound 5)
      (.bound 6) (.bound 7) (.bound 8) (.bound 2) .newest }
  have read s D : φ.denote ((ρ.push s).push s) D ↔ Co_trace_dense_d B R z b κ k s D :=
    readₛ co_trace_dense_sat_l Z.1 _ (.bound 3) (.bound 4) (.bound 5) (.bound 6)
      (.bound 7) (.bound 8) (.bound 2) .newest
  let σ : Env M 5 := ⟨fun i => [B,R,z,b,κ].get i,fun _ => b⟩
  let ψ : UnarySchema 7 := {
    code := closedₛ co_trace_choice_m (.bound 3) (.bound 4) (.bound 5)
      (.bound 6) (.bound 7) (.bound 2) (.bound 1) .newest }
  have choose s p β : ψ.denote ((σ.push s).push p) β ↔ Co_trace_choice_d B R z b κ s p β :=
    readₛ co_trace_choice_sat_l Z.1 _ (.bound 3) (.bound 4) (.bound 5) (.bound 6)
      (.bound 7) (.bound 2) (.bound 1) .newest
  let χ : Env M 1 := ⟨fun _ => b,fun _ => b⟩
  let ζ : UnarySchema 3 := {code := closedₛ check_m (.bound 3) (.bound 2) .newest}
  have check β t : ζ.denote ((χ.push β).push β) t ↔ Check_d M b β t :=
    readₛ check_sat_l M Z.1 _ (.bound 3) (.bound 2) .newest
  obtain_dep ⟨C₁,c₁,h₁⟩ := ZFC.bw_club_l I CM hw club φ ρ
  obtain_dep ⟨C₂,c₂,h₂⟩ := ZFC.bw_club_l I CM hw c₁ ψ σ
  obtain_dep ⟨C₃,c₃,h₃⟩ := ZFC.bw_club_l I CM hw c₂ ζ χ
  refine ⟨C₃,c₃,fun X XC => ?_⟩
  have x₂ := (h₃ X XC).1
  have x₁ := (h₂ X x₂).1
  refine ⟨(h₁ X x₁).1,?_,?_⟩
  · intro β βX βκ
    obtain_dep ⟨t,bt,_,_⟩ := zf_check_l M Z bB β
    obtain_dep ⟨u,uX,bu⟩ := (h₃ X XC).2 β β βX βX ⟨t,checkK β t βκ bt,(check β t).mpr bt⟩
    exact ⟨u,uX,(check β u).mp bu⟩
  · intro p master G g pg E e ei ef ev β s βκ sX vs
    let σ₀ := ρ.push s
    let φ₀ : UnarySchema 7 :=
      {code := closedₛ .conj (.neg (Formula.extensionalEq .newest (.bound 4)))
        (co_trace_decides_m (.bound 2) (.bound 3) (.bound 4) (.bound 5)
          (.bound 6) (.bound 7) (.bound 1) .newest)}
    obtain_dep ⟨D,d⟩ := ZF.separation_exists_d Z φ₀ σ₀ B
    have cert : Co_trace_dense_d B R z b κ k s D := fun a => (d a).trans
      (and_congr_right fun _ => by
        apply (UnarySchema.read_open _ _ σ₀ a).trans
        exact (Formula.satisfies_conj_iff (σ₀.push a) (.neg (Formula.extensionalEq .newest (.bound 4))) _).trans
          (and_congr ((Formula.satisfies_neg_iff ..).trans
            (not_congr (Formula.satisfies_extensionalEq_iff_eq Z.1 ..)))
            (co_trace_decides_sat_l Z.1 _ (.bound 2) (.bound 3) (.bound 4) (.bound 5)
              (.bound 6) (.bound 7) (.bound 1) .newest)))
    obtain_dep ⟨U,uX,u⟩ := (h₁ X x₁).2 s s sX sX
      ⟨D,sets D (fun a aD => ((cert a).mp aD).1),(read s D).mpr cert⟩
    obtain_dep ⟨q,qX,qU,qg⟩ := mstr_generic_l Z g pg master uX
      (co_trace_dense_l Z O ck ((read s U).mp u))
    rcases (((read s U).mp u q).mp qU).2.2 with yes | no
    · obtain ⟨γ,hγ⟩ := yes
      obtain_dep ⟨η,ηX,eq⟩ := (h₂ X x₂).2 s q sX qX
        ⟨γ,κK γ hγ.1,(choose s q γ).mpr hγ⟩
      obtain_dep ⟨_,t,ct,qeq⟩ := (choose s q η).mp eq
      exact (ei ((qval_eq_l O Z g vs (ev η t ct)).mp ⟨q,qg,qeq⟩)).symm ▸ ηX
    · have vk := ev κ k ck
      have mem : E.mem (e β) (e κ) := (image_member_l e ei ef).mpr βκ
      obtain_dep ⟨r,rg,rm⟩ := (qval_mem_forcing_l O Z g vs vk).mpr mem
      obtain_dep ⟨u,ug,uq,ur⟩ := g.directed q r qg rg
      have hu := g.proper u ug
      exact (no u ⟨hu.1,hu.2,uq⟩ ((regular_mem_l O s k).1 r u (g.proper r rg).1 ⟨hu.1,hu.2,ur⟩ rm)).elim

/-- 同一目标泛型中的两份实际名称池具有同一精确迹。下界使用固定的低秩检查名，
    上界通过名称商的成员满嵌入回到原主条件。 -/
theorem co_woodin_trace_value_l
    {ω δ η L A R B V N S F i δ' W H X X₀ : M.Domain}
    (hw : M.IsOmega ω)
    (rank : V_d I η A) (lim : M.IsLimitOrdinal η)
    (rankL : V_d I L V) (limL : M.IsLimitOrdinal L) (δL : M.mem δ L)
    (rδ : M.IsRegularCardinal I δ)
    (rankδ : V_d I δ W) (WH : M.MemberSubset W H)
    (strong : Wd_closed_strength_d Z ω δ L A R B V N S F i δ')
    (ny : Nonempty {x // M.mem x N}) (ZE : (rt_model_l N ny).Models ZF)
    {C U t k a X' Y : (rt_model_l N ny).Domain}
    (empty : ∀ x, ¬ M.mem x t.val)
    (κδ : M.mem k.val δ) (aκ : M.mem a.val k.val)
    (image : Rd_entry_d X₀ X'.val i) (sub : (rt_model_l N ny).MemberSubset X' Y)
    (old : ∀ x, M.mem x X₀ ↔ M.mem x X ∧ M.mem x H)
    (new : ∀ s, (rt_model_l N ny).mem s Y → M.mem s.val X)
    (trace : ∀ β, M.mem β k.val → (M.mem β X ↔ M.mem β a.val))
    (checks : ∀ β, M.mem β X → M.mem β k.val → ∃ s, M.mem s X ∧ Check_d M t.val β s)
    (O : Cond_order_d M C.val U.val C.val)
    {G : M.Domain → Prop} (g : Generic_d M C.val U.val C.val G) (tg : G t.val)
    (upper :
      let D := extension_l M Z C.val U.val C.val G
      ∀ e : M.Domain → D.Domain, Function.Injective e →
        (∀ x y, D.mem y (e x) ↔ ∃ z, M.mem z x ∧ e z = y) →
        (∀ x s, Check_d M t.val x s → Qval_d M C.val U.val C.val G s (e x)) →
        ∀ β s, M.mem β k.val → M.mem s X → Qval_d M C.val U.val C.val G s (e β) → M.mem β X) :
    let E := rt_model_l N ny
    let G₀ : E.Domain → Prop := fun x => G x.val
    let D := extension_l E ZE C U C G₀
    ∀ (e : E.Domain → D.Domain),
      (∀ x y, D.mem y (e x) ↔ ∃ z, E.mem z x ∧ e z = y) →
      (∀ x s, Check_d E t x s → Qval_d E C U C G₀ s (e x)) →
      ∀ X₁ Y₁ : D.Domain,
        (∀ z, D.mem z X₁ ↔ Ng_mem_d E C U C G₀ X' z) →
        (∀ z, D.mem z Y₁ ↔ Ng_mem_d E C U C G₀ Y z) →
        D.MemberSubset X₁ Y₁ ∧
        (∀ z, D.mem z (e a) ↔ D.mem z Y₁ ∧ D.mem z (e k)) ∧
        ∀ z, D.mem z (e k) → (D.mem z Y₁ ↔ D.mem z X₁) := by
  intro E G₀ D e ef ev X₁ Y₁ xread yread
  let K₀ := ZF.modelsKP Z
  let I₀ := kp_pair_l K₀
  have tr := strong.transitive
  obtain_dep ⟨O₀,g₀,j,_,_,_,_,matchVal,vals⟩ := rt_extension_embed_l Z O g tr ny ZE
    C.property U.property C.property
  obtain_dep ⟨a₀,hv,hf,hi⟩ := check_map_l O Z g tg
  have bg := (g₀.proper t tg).1
  have ground (x : E.Domain) : j (e x) = a₀ x.val := by
    obtain_dep ⟨s,cs,_,_⟩ := zf_check_l E ZE bg x
    exact matchVal s (e x) (a₀ x.val) (ev x s cs) (hv x.val s.val
      ((rt_check_iff_l Z tr ny ZE (b := t) (x := x) (t := s)).mpr cs))
  have aSub : M.MemberSubset a.val k.val :=
    (rδ.isCardinal.1.mem κδ).transitive.memberSubset aκ
  have incl : D.MemberSubset X₁ Y₁ := fun z hz => by
    obtain_dep ⟨s,sX,vs⟩ := (xread z).mp hz
    exact (yread z).mpr ⟨s,sub s sX,vs⟩
  have lower (z : D.Domain) (za : D.mem z (e a)) : D.mem z X₁ ∧ D.mem z (e k) := by
    obtain ⟨β,βα,rfl⟩ := (ef a z).mp za
    have βκ := aSub β.val βα
    have βX := (trace β.val βκ).mpr βα
    obtain_dep ⟨s,sX,cs⟩ := checks β.val βX βκ
    have sW := lcoll_check_v_mem_l CM rδ rankδ empty β.val s
      (rδ.isCardinal.1.transitive _ κδ _ βκ) cs
    have fixed := strong.low_fixed_l Z hw rank lim rankL limL δL rankδ s sW
    obtain_dep ⟨_,_,src,dst,map,_,_⟩ := strong.models
    let s₀ : E.Domain := ⟨s,map.1.1.output_mem_of_pairMember fixed⟩
    have sx' := (map.member_l I₀ Z hw src dst fixed image).mp ((old s).mpr ⟨sX,WH s sW⟩)
    have check₀ := (rt_check_iff_l Z tr ny ZE (b := t) (x := β) (t := s₀)).mp cs
    exact ⟨(xread (e β)).mpr ⟨s₀,sx',ev β s₀ check₀⟩,(ef k (e β)).mpr ⟨β,βκ,rfl⟩⟩
  have upper₀ (z : D.Domain) (zk : D.mem z (e k)) (zY : D.mem z Y₁) : D.mem z (e a) := by
    obtain ⟨β,βκ,rfl⟩ := (ef k z).mp zk
    obtain_dep ⟨s,sY,vs⟩ := (yread (e β)).mp zY
    have n : Name_d M C.val s.val := (rt_name_iff_l Z tr ny ZE (B := C) (t := s)).mpr (qval_name_l vs)
    have v : Qval_d M C.val U.val C.val G s.val (a₀ β.val) :=
      ground β ▸ vals s n _ vs
    have βX := upper a₀ hi hf hv β.val s.val βκ (new s sY) v
    exact (ef a (e β)).mpr ⟨β,(trace β.val βκ).mp βX,rfl⟩
  exact ⟨incl,fun z => ⟨fun h => ⟨incl z (lower z h).1,(lower z h).2⟩,fun h => upper₀ z h.2 h.1⟩,
    fun z zk => ⟨fun h => (lower z (upper₀ z zk h)).1,incl z⟩⟩

end YesMetaZFC.SetTheory.Pmax
