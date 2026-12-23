import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.AllSupports

/-! # 被动测度查询的有界公式
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X S d γ P x a b n t h q p u m L Q s T ξ : M.Domain}

/-- 在 S 中检验位置映射的逆像。额外的包含条件排除界外元素。 -/
private set_predicate Eg_inverse_cut_d / eg_inverse_cut_m (S m n d q x T) in M using (Extensional M) :=
  ⟪T ⊆ S ∧ ∀ s ∈ S, s ∈ T ↔ Fn0_d(n,d,s) ∧ ∃ t ∈ x, Cp0_d(m,n,d,q,s,t)⟫

private theoremₛ eg_inverse_cut_delta_l {l} (S m n d q x T : Term l) :
    (eg_inverse_cut_m S m n d q x T).IsDelta0 :=
  .conj (.atom ..) (.forallMem _ (.iff (.mem ..) (.conj (fn0_delta_l ..)
    (.existsMem _ (cp0_delta_l ..)))))

/-- 被动查询只需行号层 X、该行的谓词迹 Q 及全部有限支撑 S。 -/
set_predicate Eg_bounded_d / eg_bounded_m (ω Q L X d S a x) in M using (Extensional M) :=
  ⟪x ∈ X ∧ ∃ m ∈ ω, Fn0_d(m,L,a) ∧ Eg_arity_d(d,m,x) ∧
    ∃ n ∈ ω, ∃ b ∈ S, ∃ q ∈ S, ∃ T ∈ X, Co_inj0_d(n,L,b) ∧ Fn0_d(m,n,q) ∧
      Cp0_d(m,n,L,q,b,a) ∧ Eg_inverse_cut_d(S,m,n,d,q,x,T) ∧
      ∃ t ∈ X, rd_entry0_sat_l(L,t,Q) ∧ ∃ ξ ∈ X, ∃ γ ∈ X, ∃ p ∈ X,
        kpair0_sat_l(p,b,T) ∧ rd_triple0_sat_l(t,ξ,γ,p)⟫

theoremₛ eg_bounded_delta_l {l} (ω Q L X d S a x : Term l) :
    (eg_bounded_m ω Q L X d S a x).IsDelta0 :=
  .conj (.mem ..) <| .existsMem _ <| .conj (fn0_delta_l ..) <| .conj (.forallMem _ (fn0_delta_l ..)) <|
    .existsMem _ <| .existsMem _ <| .existsMem _ <| .existsMem _ <|
    .conj (co_inj0_delta_l ..) <| .conj (fn0_delta_l ..) <| .conj (cp0_delta_l ..) <|
    .conj (eg_inverse_cut_delta_l ..) <| .existsMem _ <| .conj (rd_entry0_delta_l ..) <|
    .existsMem _ <| .existsMem _ <| .existsMem _ <| .conj (kpair0_delta_l ..) (rd_triple0_delta_l ..)

variable (k : M.Models KP)
local_alias "I" => kp_pair_l k

/-- 所有逆像、自变量和位置映射都在同一有限列空间中。
答案的其余三个见证由四元组的传递性给出。 -/
theoremₛ eg_bounded_iff_l (hw : M.IsOmega ω) (wl : M.MemberSubset ω L)
    (dl : M.MemberSubset d L) (tr : M.TransitiveSet X) (seq : Fseq_space_d I ω L S)
    (cut : ∀ t, M.mem t X → (Rd_entry_d L t P ↔ Rd_entry_d L t Q)) :
    Eg_bounded_d ω Q L X d S a x ↔ Eg_query_d ω P L X d a x := by
  have inc {n s} (nw : M.mem n ω) (fn : Fn0_d n d s) :=
    (seq s).mpr ⟨n,nw,fn0_function_l k (fn.mono_target_l dl)⟩
  constructor
  · rintro ⟨xx,m,mw,fa,ar,n,nw,b,_,q,_,T,_,inj,fq,comp,⟨ts,inv⟩,t,tx,lt,ξ,_,γ,_,p,_,bt,pack⟩
    refine ⟨xx,m,mw,fa,ar,n,nw,b,q,T,inj,fq,comp,fun s => ?_,t,tx,(cut _ tx).mpr lt,ξ,γ,p,bt,pack⟩
    exact ⟨fun h => (inv s (ts s h)).mp h,fun h => (inv s (inc nw h.1)).mpr h⟩
  rintro ⟨xx,m,mw,fa,ar,n,nw,b,q,T,inj,fq,comp,pull,t,tx,lt,ξ,γ,p,bt,u,gu,tag⟩
  have bs := (seq _).mpr ⟨n,nw,fn0_function_l k inj.1⟩
  have qs := (seq _).mpr ⟨m,mw,fn0_function_l k (fq.mono_target_l
    (fun _ h => wl _ ((hw.isOrdinal k).transitive _ nw _ h)))⟩
  haveₛ⟨ix,ux⟩ := tag.mem_l M tr tx
  haveₛ⟨gx,px⟩ := gu.mem_l M tr ux
  exact ⟨xx,m,mw,fa,ar,n,nw,b,bs,q,qs,T,(bt.mem_l M tr px).2,inj,fq,comp,
    ⟨fun s h => inc nw ((pull s).mp h).1,fun s _ => pull s⟩,
    t,tx,(cut _ tx).mp lt,ξ,ix,γ,gx,p,px,bt,u,gu,tag⟩

end YesMetaZFC.SetTheory.LargeCardinal
