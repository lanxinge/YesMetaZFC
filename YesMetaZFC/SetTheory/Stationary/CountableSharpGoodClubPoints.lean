import YesMetaZFC.SetTheory.Stationary.CountableSharpGoodClubReflection
import YesMetaZFC.Model.SetTheory.Embedding.ElementaryTrace

/-! # 由地面好壳函数得到实际可数点俱乐部 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))

/-- 对实际有限元函数闭合的可数初等壳组成一个实际俱乐部，
    每个点固定同一组参数并避开原 sharp 坏壳族。 -/
theorem Cr_good_club_d.points_l {ω χ α₀ X α c R : M.Domain}
    (hw : M.IsOmega ω) (src : Smem_d I c X R)
    (params : M.mem ω X ∧ M.mem χ X ∧ M.mem α₀ X)
    (h : Cr_good_club_d Z ω χ α₀ X α) :
    ∃ A D T f C, Descriptive.Baire_d I ω A ∧ Cr_sharp_club_d Z ω A α D ∧
      Fseq_space_d I ω X T ∧ M.IsSetFunctionFromTo I f T X ∧ Cc_club_d I ω X C ∧
      (∀ Y, Fs_closed_d I ω f Y → ¬ Cr_bad_shell_d I ω χ α₀ X D Y) ∧
      ∀ Y, M.mem Y C → Bh_elem_d I ω X Y ∧ M.mem ω Y ∧ M.mem χ Y ∧ M.mem α₀ Y ∧
        Fs_closed_d I ω f Y ∧ ¬ Cr_bad_shell_d I ω χ α₀ X D Y := by
  obtain ⟨A,D,T,f,ba,sharp,space,fn,good⟩ := h
  obtain ⟨o,empty,oω⟩ := hw.1.1
  obtain ⟨B,ins₀⟩ := KP.exists_insert (ZF.modelsKP Z) o ω
  obtain ⟨B',ins₁⟩ := KP.exists_insert (ZF.modelsKP Z) B χ
  obtain ⟨K,ins₂⟩ := KP.exists_insert (ZF.modelsKP Z) B' α₀
  have hK : M.MemberSubset K X := fun a ha =>
    ((ins₂ a).mp ha).elim (fun ha => ((ins₁ a).mp ha).elim
      (fun ha => ((ins₀ a).mp ha).elim (fun ha => (empty a ha).elim) (fun e => e.symm ▸ params.1))
      (fun e => e.symm ▸ params.2.1)) (fun e => e.symm ▸ params.2.2)
  have small := ZF.countable_insert_l I Z hw (ZF.countable_insert_l I Z hw
    (ZF.countable_insert_l I Z hw (ZF.exists_inclusionInjection Z I (fun a ha => (empty a ha).elim)) ins₀) ins₁) ins₂
  obtain ⟨C,club,read⟩ := selem_trace_club_l I CM hw src.1 hK small (fun _ h => h)
  obtain ⟨O,sing⟩ := KP.exists_singleton (ZF.modelsKP Z) o
  have osmall : M.CardinalLessOrEqual I O ω := ZF.exists_inclusionInjection Z I (fun a ha =>
    ((sing a).mp ha).symm ▸ oω)
  obtain ⟨P,pair⟩ := ZF.exists_cartesianProduct Z I O T
  let ρ : Env M 2 := ⟨Fin.cases o (fun _ => f),fun _ => f⟩
  let φ : BinarySchema 2 := {code := closedₛ .existsE (.conj
    (kpair0_m (.bound 2) (.bound 3) .newest) (rd_entry0_m .newest (.bound 1) (.bound 4))) }
  have sat p x : φ.denote ρ p x ↔ ∃ s, KPair_d M p o s ∧ Rd_entry_d s x f := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      kpair0_sat_l Z.1,rd_entry0_sat_l Z.1]
    rfl
  have row {p x : M.Domain} (hx : φ.denote ρ p x) : M.mem x X := by
    obtain ⟨s,_,sx⟩ := (sat p x).mp hx
    exact fn.output_mem_of_pairMember sx
  obtain ⟨F,ff,graph⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ
    (source := P) (target := X) (by
      intro p hp
      obtain ⟨a,ao,s,st,pr⟩ := (pair p).mp hp
      have pr₀ : KPair_d M p o s := (sing a).mp ao ▸ pr
      obtain ⟨x,_,sx⟩ := fn.2.2 s st
      exact ⟨x,(sat p x).mpr ⟨s,pr₀,sx⟩⟩)
    (fun p _ x y hx hy => by
      obtain ⟨s,ps,sx⟩ := (sat p x).mp hx
      obtain ⟨t,pt,ty⟩ := (sat p y).mp hy
      have eq := (kpair_injective_l M ps pt).2
      exact fn.1.2 s x y sx (eq.symm ▸ ty))
    (fun _ _ _ h => row h)
  obtain ⟨C',club',read'⟩ := ZFC.fc_club_refine_l I CM hw space pair ff osmall club
  refine ⟨A,D,T,f,C',ba,sharp,space,fn,club',good,fun Y hY => ?_⟩
  obtain ⟨inC,closed⟩ := (read' Y).mp hY
  obtain ⟨N,d,S,sub,elem,base,_,trace⟩ := read Y inC
  have eq : Y = N := Z.1.eq_of_same_members _ _ fun a =>
    (trace a).trans ⟨And.left,fun h => ⟨h,sub.subset a h⟩⟩
  subst N
  have fs : Fs_closed_d I ω f Y := by
    intro n s x hn sy sx
    have st := (space s).mpr ⟨n,hn,sy.mono_target_l I sub.subset⟩
    obtain ⟨p,pr⟩ := (I).total o s
    have pP := (pair p).mpr ⟨o,(sing o).mpr rfl,s,st,pr⟩
    exact closed x ⟨n,s,o,p,hn,sy,(sing o).mpr rfl,pr,
      (graph p x).mpr ⟨pP,(sat p x).mpr ⟨s,pr,sx⟩⟩⟩
  exact ⟨⟨c,R,d,S,src,sub,elem⟩,
    base ω ((ins₂ ω).mpr (.inl ((ins₁ ω).mpr (.inl ((ins₀ ω).mpr (.inr rfl)))))),
    base χ ((ins₂ χ).mpr (.inl ((ins₁ χ).mpr (.inr rfl)))),base α₀ ((ins₂ α₀).mpr (.inr rfl)),fs,good Y fs⟩

set_option maxHeartbeats 400000 in
/-- 好壳上被实际滤子接受的正负根，分别给出同一地面蓝图的成员与非成员。 -/
theorem cr_good_shell_sign_l {ω χ α₀ X D Y N F w κ α U q t b τ p H S x : M.Domain}
    (good : ¬ Cr_bad_shell_d I ω χ α₀ X D Y)
    (elem : Bh_elem_d I ω X Y) (count : M.CardinalLessOrEqual I Y ω)
    (wy : M.mem ω Y) (χy : M.mem χ Y) (ay : M.mem α₀ Y)
    (tr : M.TransitiveSet N) (iso : Mc_iso_d Y N F)
    (ww : Rd_entry_d ω w F) (kk : Rd_entry_d χ κ F) (aa : Rd_entry_d α₀ α F)
    (rank : V_d I κ U) (qu : M.mem q U) (tu : M.mem t U)
    (qn : M.mem q N) (tn : M.mem t N) (bn : M.mem b N) (τn : M.mem τ N)
    (pn : M.mem p N) (wn : M.mem w N) (an : M.mem α N) (sn : M.mem S N)
    (O : Cond_order_d M q t q) (g : Gset_d q t q N H) (bh : M.mem b H) (ph : M.mem p H)
    (supp : Supp_d M q S) (value : Nv_value_d H S τ x) (s : Bool)
    (root : Lr_env_d N (fun _ => N) (cr_query_force_m s)
      (Fin.cases q (Fin.cases t (Fin.cases w (Fin.cases α (Fin.cases b
        (Fin.cases τ (fun _ => p)))))))) :
    if s then M.mem x D else ¬ M.mem x D := by
  have reject (h : Cr_bad_witness_d N U w α D) : False :=
    good ⟨elem,count,wy,χy,ay,N,F,w,κ,α,U,⟨tr,iso⟩,ww,kk,aa,rank,h⟩
  let a : Fin 7 → M.Domain := Fin.cases q (Fin.cases t (Fin.cases w (Fin.cases α
    (Fin.cases b (Fin.cases τ (fun _ => p))))))
  have lift {v : Fin 7 → M.Domain} (eq : ∀ i, a i = v i) :
      Lr_env_d N (fun _ => N) (cr_query_force_m s) v :=
    (funext eq) ▸ (show Lr_env_d N (fun _ => N) (cr_query_force_m s) a from root)
  cases s with
  | true =>
    apply Classical.byContradiction
    intro missing
    refine reject ⟨q,t,b,τ,p,H,S,x,qu,tu,qn,tn,bn,τn,pn,wn,an,sn,O,g,bh,ph,supp,value,Or.inl ⟨?_,missing⟩⟩
    exact lift (fun j => Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j))))))) j)
  | false =>
    intro member
    refine reject ⟨q,t,b,τ,p,H,S,x,qu,tu,qn,tn,bn,τn,pn,wn,an,sn,O,g,bh,ph,supp,value,Or.inr ⟨?_,member⟩⟩
    exact lift (fun j => Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j))))))) j)

end YesMetaZFC.SetTheory.Stationary
