import YesMetaZFC.SetTheory.LargeCardinal.Absorption.MeasuredTailRun

/-! # 从源侧终极模型读出整条临界序列的秩高 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 旧返回像拥有定义域为临界点的恒等函数，所以在下一步的返回像中出现该步种子。 -/
private theorem nm_tail_seed_mem_l {ω d W T X c R r P H D K a : M.Domain}
    (hw : M.IsOmega ω) (tx : M.TransitiveSet X) (tw : M.TransitiveSet W)
    (src : Smem_d I c X R) (dst : Smem_d I d W T) (map : Smap_d I ω c d X W r)
    (theory : Sc_theory_d I ω X R) (ran : M.IsRangeOf I P r) (dk : Rd_entry_d D K r)
    (ak : M.mem a K) (eval : Nm_tail_eval_d W K a P H) : M.mem a H := by
  obtain_dep ⟨f,hf,fn,read⟩ := sc_identity_l Z hw tx src theory (map.1.1.input_mem_of_pairMember dk)
  obtain_dep ⟨g,_,fg⟩ := map.1.1.2.2 f hf
  have gg := (map.function_l Z hw tx tw src dst dk dk fg).mp fn
  let φ : Formula 1 2 := Formula.forallMem (.bound 1) (rd_entry0_m .newest .newest (.bound 1))
  have tr := smap_delta_l I Z hw tx tw src dst map φ (by simp -implicitDefEqProofs [φ])
    (.forallMem _ (rd_entry0_delta_l ..)) ⟨Fin.cases f (fun _ => D),fun _ => D⟩
    ⟨Fin.cases g (fun _ => K),fun _ => K⟩ (Fin.cases fg (fun _ => dk))
  simp only [φ,Formula.satisfies_forallMem_iff,rd_entry0_sat_l Z.1] at tr
  have kW := map.1.1.output_mem_of_pairMember dk
  exact (eval a).mpr ⟨tw K kW a ak,g,(ran g).mpr ⟨f,fg⟩,⟨K,kW,gg⟩,
    tr.mp (fun x hx => (read x x).mpr ⟨hx,rfl⟩) a ak⟩

/-- 源迭代的末临界点之下有同一序数图的整条种子列。零号返回腿由
实际吸收的高层返回图给出，所有中间返回像仍保留在同一个递归表中。 -/
theorem nm_tail_end_l
    {ω κ ℓ U c Y R d₀ X R₀ τ D μ L B p G V g W T A d J : M.Domain}
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal ℓ) (oκ : M.IsOrdinal κ)
    (src : Smem_d I c Y R) (ty : M.TransitiveSet Y)
    (mx : Smem_d I d₀ X R₀) (tx : M.TransitiveSet X)
    (ret : Smap_d I ω d₀ c X Y τ) (dκ : Rd_entry_d D κ τ) (μU : Rd_entry_d μ U τ)
    (th : Sc_theory_d I ω Y R) (cl : Sc_collection_d I ω Y R)
    (target : Nm_tail_frame_d Z ω κ ℓ U c Y L B p G V g W T A d J) :
    ∃ β F H₀ H K U₀ root b N S i r D' μ' e,
      M.SuccessorOf β ℓ ∧ M.IsSequenceOfLength I F β ∧ Rd_entry_d ℓ H F ∧
      Rd_entry_d κ K J ∧ Rd_entry_d U U₀ J ∧ Smap_d I ω d₀ d X W root ∧ M.IsRangeOf I H₀ root ∧
      (∀ x z, Rd_entry_d x z root ↔ M.mem x X ∧ ∃ y, Rd_entry_d x y τ ∧ Rd_entry_d y z J) ∧
      (∀ o H, (∀ x, ¬ M.mem x o) → Rd_entry_d o H F → H = H₀) ∧
      (∀ i j a P H, M.SuccessorOf j i → Rd_entry_d i a A → Rd_entry_d i P F → Rd_entry_d j H F →
        Nm_tail_eval_d W K a P H) ∧
      (∀ α H, M.IsLimitOrdinal α → Rd_entry_d α H F →
        ∀ y, M.mem y H ↔ ∃ i P, M.mem i α ∧ Rd_entry_d i P F ∧ M.mem y P) ∧
      (∀ a P, Rd_entry_d a P F → Nm_tail_valid_d I ω ℓ d W p g F K U₀ a P) ∧
      Smem_d I b N S ∧ M.TransitiveSet N ∧ Smap_d I ω b d N W r ∧ M.IsRangeOf I H r ∧ Smap_d I ω d₀ b X N i ∧
      (∀ x y z, Rd_entry_d x y i → Rd_entry_d y z r → Rd_entry_d x z root) ∧
      Rd_entry_d D D' i ∧ Rd_entry_d μ μ' i ∧ Rd_entry_d D' K r ∧ Rd_entry_d μ' U₀ r ∧
      M.IsOrdinal D' ∧ M.MemberSubset ℓ D' ∧ M.IsSetFunctionFromTo I e ℓ D' ∧
      (∀ a x, Rd_entry_d a x e ↔ M.mem a ℓ ∧ ∃ y, Rd_entry_d a y A ∧ Rd_entry_d x y r) ∧
      ∀ a b x y, M.mem a b → Rd_entry_d a x e → Rd_entry_d b y e → M.mem x y := by
  let kp := ZF.modelsKP Z
  have ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,tw,_,_,_,_,_,_,_,_,_,_,_,_⟩ := target.frame
  obtain_dep ⟨β,F,H₀,K,U₀,root,succ,seq,kJ,uJ,er,hr,rs,base,next,atLimit,good⟩ :=
    nm_tail_run_l Z hw lim oκ src ty mx tx ret dκ μU th cl target
  have ll := succ.predecessor_mem
  obtain_dep ⟨H,lh⟩ := (seq.2.2 ℓ).mp ll
  have h := good ℓ H lh
  obtain_dep ⟨b,N,S,r,mn,nt,ret',rr⟩ := h.1
  obtain_dep ⟨D',dK⟩ := (rr K).mp h.2.1
  obtain ⟨μ',uU⟩ := (rr U₀).mp h.2.2.1
  obtain_dep ⟨o,empty,ho,zero⟩ := target.zero
  obtain_dep ⟨P,oP⟩ := (seq.2.2 o).mp (seq.1.transitive ℓ ll o ho)
  have p₀ := base o P empty oP
  have sub : M.MemberSubset H₀ H := p₀ ▸ h.2.2.2.2 o ho P oP
  obtain_dep ⟨i,ei,comm,_⟩ := nm_range_factor_l Z er ret' hr (fun z hz => (rr z).mp (sub z hz))
  have ki : Rd_entry_d D D' i := by
    obtain_dep ⟨x,_,dx⟩ := ei.1.1.2.2 D (ret.1.1.input_mem_of_pairMember dκ)
    obtain_dep ⟨v,_,xv⟩ := ret'.1.1.2.2 x (ei.1.1.output_mem_of_pairMember dx)
    have dk := (rs D K).mpr ⟨ret.1.1.input_mem_of_pairMember dκ,κ,dκ,kJ⟩
    have eq := er.1.1.1.2 D v K (comm D x v dx xv) dk
    exact ret'.1.2 x D' K (eq ▸ xv) dK ▸ dx
  have ui : Rd_entry_d μ μ' i := by
    obtain_dep ⟨x,_,ux⟩ := ei.1.1.2.2 μ (ret.1.1.input_mem_of_pairMember μU)
    obtain_dep ⟨v,_,xv⟩ := ret'.1.1.2.2 x (ei.1.1.output_mem_of_pairMember ux)
    have uu := (rs μ U₀).mpr ⟨ret.1.1.input_mem_of_pairMember μU,U,μU,uJ⟩
    have eq := er.1.1.1.2 μ v U₀ (comm μ x v ux xv) uu
    exact ret'.1.2 x μ' U₀ (eq ▸ xv) uU ▸ ux
  have oK := target.origin.ordinal_l Z hw ty tw src target.terminal kJ oκ
  have oD : M.IsOrdinal D' := by
    let φ : Formula 1 1 := KP.ord0_m .newest
    let ρ : Env M 1 := ⟨fun _ => D',fun _ => D'⟩
    let η : Env M 1 := ⟨fun _ => K,fun _ => K⟩
    have tr := smap_delta_l I Z hw nt tw mn target.terminal ret' φ (by simp -implicitDefEqProofs [φ])
      (KP.ord0_delta_l ..) ρ η (fun _ => dK)
    exact (KP.ord0_sat_l kp ρ _).mp (tr.mpr ((KP.ord0_sat_l kp η _).mpr oK))
  have thW := th.map_l I Z hw src.1 target.terminal.1 target.origin
  have seed a v (av : Rd_entry_d a v A) : M.mem v H ∧ M.mem v K := by
    have ha := target.seeds.input_mem_of_pairMember av
    obtain_dep ⟨j,js⟩ := KP.exists_successor kp a
    obtain_dep ⟨m,hm,am⟩ := lim.2.2 a ha
    have hj : M.mem j ℓ := ordinal_down_l kp (KP.successor_isOrdinal kp (lim.1.mem ha) js) lim.1
      (fun x hx => ((js x).mp hx).elim (fun h => (lim.1.mem hm).transitive a am x h)
        (fun e => (Z.1.eq_of_same_members x a e).symm ▸ am)) hm
    obtain_dep ⟨P,aP⟩ := (seq.2.2 a).mp (seq.1.transitive ℓ ll a ha)
    obtain_dep ⟨Q,jQ⟩ := (seq.2.2 j).mp (seq.1.transitive ℓ ll j hj)
    obtain_dep ⟨c₀,Y₀,R₁,c₁,Y₁,R₂,k,l₀,l₁,D₀,U₁,a₀,m₀,t₀,m₁,t₁,ek,el₀,el₁,oD₀,dK₀,uU₁,av₀,normal,move,_,_,_⟩ :=
      nm_target_edge_l Z hw lim.1 oκ (ret.1.1.output_mem_of_pairMember dκ) src ty target ha hj js kJ uJ av
    obtain_dep ⟨tr,E,de,ae,_⟩ := normal
    obtain_dep ⟨w,_,ew⟩ := el₁.1.1.2.2 E (ek.1.1.output_mem_of_pairMember de)
    have eq := el₀.1.1.1.2 D₀ w K (move D₀ E w de ew) dK₀
    have vk := (el₁.member_l I Z hw m₁ target.terminal av₀ (eq ▸ ew)).mp ae
    obtain_dep ⟨c₀,X₀,R₀,r₀,mX,tX,er₀,rr₀⟩ := (good a P aP).1
    obtain ⟨κ₀,kK⟩ := (rr₀ K).mp (good a P aP).2.1
    have thX := thW.pull_l I Z hw mX.1 target.terminal.1 er₀
    have vQ := nm_tail_seed_mem_l Z hw tX tw mX target.terminal er₀ thX rr₀ kK vk (next a j v P Q js av aP jQ)
    exact ⟨h.2.2.2.2 j hj Q jQ v vQ,vk⟩
  let ρ : Env M 2 := ⟨Fin.cases A (fun _ => r),fun _ => A⟩
  let φ : BinarySchema 2 := {code := closedₛ .existsE (.conj
    (rd_entry0_m (.bound 2) .newest (.bound 3)) (rd_entry0_m (.bound 1) .newest (.bound 4)))}
  have sat a x : φ.denote ρ a x ↔ ∃ v, Rd_entry_d a v A ∧ Rd_entry_d x v r := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨e,fe,es⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := ℓ) (target := D') (by
    intro a ha
    obtain_dep ⟨v,_,av⟩ := target.seeds.2.2 a ha
    obtain_dep ⟨x,xv⟩ := (rr v).mp (seed a v av).1
    exact ⟨x,(sat a x).mpr ⟨v,av,xv⟩⟩)
    (fun a _ x y ax ay => by
      obtain_dep ⟨v,av,xv⟩ := (sat a x).mp ax
      obtain_dep ⟨w,aw,yw⟩ := (sat a y).mp ay
      exact ret'.1.2 x y v xv ((target.seeds.1.2 a v w av aw).symm ▸ yw))
    (fun a x _ ax => by
      obtain_dep ⟨v,av,xv⟩ := (sat a x).mp ax
      exact (ret'.member_l I Z hw mn target.terminal xv dK).mpr (seed a v av).2)
  have graph a x := (es a x).trans (and_congr_right fun _ => sat a x)
  have inc a b x y (ab : M.mem a b) (ax : Rd_entry_d a x e) (by₀ : Rd_entry_d b y e) : M.mem x y := by
    obtain_dep ⟨_,v,av,xv⟩ := (graph a x).mp ax
    obtain_dep ⟨_,w,bw,yw⟩ := (graph b y).mp by₀
    exact (ret'.member_l I Z hw mn target.terminal xv yw).mpr (target.increasing a b v w ab av bw)
  have lower := nm_no_drop_l I Z lim.1 fe inc
  have tall : M.MemberSubset ℓ D' := fun a ha => by
    obtain_dep ⟨x,hx,ax⟩ := fe.2.2 a ha
    rcases (lim.1.mem ha).trichotomy Z.1 (oD.mem hx) (KP.difference_exists_d kp) (KP.intersection_exists_d kp a x) with eq | lt | gt
    · exact (Z.1.eq_of_same_members a x eq).symm ▸ hx
    · exact oD.transitive x hx a lt
    · exact (lower a x ax gt).elim
  exact_pack ⟨β,F,H₀,H,K,U₀,root,b,N,S,i,r,D',μ',e,succ,seq,lh,kJ,uJ,er,hr,rs,base,next,atLimit,good,mn,nt,ret',rr,ei,comm,
    ki,ui,dK,uU,oD,tall,fe,graph,inc⟩

end YesMetaZFC.SetTheory.LargeCardinal
