import YesMetaZFC.SetTheory.LargeCardinal.Absorption.MeasuredTailTargetEdge
import YesMetaZFC.SetTheory.InnerModel.Order.HistoryLocal

/-! # 原吸收模型沿正规测度图的全长源侧运行 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

variable (J : kpair_convention_l.Interpretation M) in
set_predicate Nm_tail_valid_d / nm_tail_valid_m (ω ℓ d W p g F K U i H) in M using J :=
  ⟪Nm_return_range_d(ω,d,W,H) ∧ K ∈ H ∧ U ∈ H ∧
    (esp_eq(i,ℓ) ∨ ∀ x ∈ H, ∃ b, esp_entry(b,i,p) ∧ esp_entry(b,x,g)) ∧
    ∀ j ∈ i, ∀ P, esp_entry(j,P,F) → P ⊆ H⟫

variable (J : kpair_convention_l.Interpretation M) in
private set_predicate Nm_tail_good_d / nm_tail_good_m (ω ℓ d W p g F K U i) in M using J :=
  ⟪∀ H, esp_entry(i,H,F) → Nm_tail_valid_d(ω,ℓ,d,W,p,g,F,K,U,i,H)⟫

/-- 从原高层返回图启动。每个后继的返回像是该步实际正规超幂的返回像，
每个极限的返回像由同一终点中的此前像之并坍塌得到。 -/
theorem nm_tail_run_l
    {ω κ ℓ U c Y R d₀ X R₀ τ D μ L B p G V g W T A d J : M.Domain}
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal ℓ) (oκ : M.IsOrdinal κ)
    (src : Smem_d I c Y R) (ty : M.TransitiveSet Y)
    (mx : Smem_d I d₀ X R₀) (tx : M.TransitiveSet X)
    (ret : Smap_d I ω d₀ c X Y τ) (dκ : Rd_entry_d D κ τ) (μU : Rd_entry_d μ U τ)
    (th : Sc_theory_d I ω Y R) (cl : Sc_collection_d I ω Y R)
    (target : Nm_tail_frame_d Z ω κ ℓ U c Y L B p G V g W T A d J) :
    ∃ β F H₀ K U₀ root, M.SuccessorOf β ℓ ∧ M.IsSequenceOfLength I F β ∧
      Rd_entry_d κ K J ∧ Rd_entry_d U U₀ J ∧ Smap_d I ω d₀ d X W root ∧ M.IsRangeOf I H₀ root ∧
      (∀ x z, Rd_entry_d x z root ↔ M.mem x X ∧ ∃ y, Rd_entry_d x y τ ∧ Rd_entry_d y z J) ∧
      (∀ o H, (∀ x, ¬ M.mem x o) → Rd_entry_d o H F → H = H₀) ∧
      (∀ i j a P H, M.SuccessorOf j i → Rd_entry_d i a A → Rd_entry_d i P F → Rd_entry_d j H F →
        Nm_tail_eval_d W K a P H) ∧
      (∀ α H, M.IsLimitOrdinal α → Rd_entry_d α H F →
        ∀ y, M.mem y H ↔ ∃ i P, M.mem i α ∧ Rd_entry_d i P F ∧ M.mem y P) ∧
      ∀ i H, Rd_entry_d i H F → Nm_tail_valid_d I ω ℓ d W p g F K U₀ i H := by
  let kp := ZF.modelsKP Z
  have ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,tw,_,_,_,sys,_,limit,_,order,_,_,_,_⟩ := target.frame
  have κY := ret.1.1.output_mem_of_pairMember dκ
  obtain_dep ⟨K,_,kJ⟩ := target.origin.1.1.2.2 κ κY
  obtain_dep ⟨U₀,_,uJ⟩ := target.origin.1.1.2.2 U (ret.1.1.output_mem_of_pairMember μU)
  obtain_dep ⟨root,er,rs⟩ := smap_comp_l I Z ret target.origin
  obtain ⟨H₀,hr⟩ := ZF.exists_range_of_setFunction Z I er.1.1.1 er.1.1.2.1
  obtain_dep ⟨o,empty,ho,spec⟩ := target.zero
  have kH : M.mem K H₀ := (hr K).mpr ⟨D,(rs D K).mpr ⟨ret.1.1.input_mem_of_pairMember dκ,κ,dκ,kJ⟩⟩
  have uH : M.mem U₀ H₀ := (hr U₀).mpr ⟨μ,(rs μ U₀).mpr ⟨ret.1.1.input_mem_of_pairMember μU,U,μU,uJ⟩⟩
  have thW := th.map_l I Z hw src.1 target.terminal.1 target.origin
  have clW := Sc_collection_d.map_l I Z hw cl src.1 target.terminal.1 (smem_ext_l I src.1 src.2 ty Z.1)
    (smem_ext_l I target.terminal.1 target.terminal.2 tw Z.1) target.origin
  obtain_dep ⟨β,F,succ,seq,base,next,atLimit⟩ := nm_tail_ranges_l Z (K := K) (H₀ := H₀) target.seeds lim.1
  let P i := Nm_tail_good_d I ω ℓ d W p g F K U₀ i
  let ρ : Env M 9 := ⟨fun i => [ω,ℓ,d,W,p,g,F,K,U₀].get i,fun _ => ℓ⟩
  let φ : UnarySchema 9 := {code := closedₛ (nm_tail_good_m (.bound 1) (.bound 2)
    (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9) .newest)}
  have sat i : φ.denote ρ i ↔ P i := readₛ nm_tail_good_sat_l I Z.1 ..
  have atIndex {i} (hi : M.mem i β) : M.mem i ℓ ∨ i = ℓ :=
    ((succ i).mp hi).elim Or.inl (fun e => Or.inr (Z.1.eq_of_same_members i ℓ e))
  have all : ∀ i, M.mem i β → P i := by
    intro b hb
    suffices M.mem b β → P b from this hb
    apply Structure.IsOrdinal.induction (seq.1.mem hb) (fun i => M.mem i β → P i)
    · obtain_dep ⟨C,sep⟩ := ZF.separation_exists_d Z φ.neg ρ b
      exact ⟨C,fun i => (sep i).trans (and_congr_right fun _ =>
        (UnarySchema.denote_neg φ ρ i).trans ((not_congr (sat i)).trans
          ⟨fun hn h => hn (h (seq.1.transitive b hb i ‹M.mem i b›)),fun hn h => hn (fun _ => h)⟩))⟩
    · intro α oa ih αβ H αH
      have ih i hi := ih i hi (seq.1.transitive α αβ i hi)
      rcases js_ordinal_cases_l Z.1 oa with e | ⟨i,hi,hs⟩ | la
      · have eq := base α H e αH
        have eo := Z.1.eq_of_same_members α o (fun x => iff_of_false (e x) (empty x))
        subst H α
        refine ⟨⟨d₀,X,R₀,root,mx,tx,er,hr⟩,kH,uH,Or.inr (fun z hz => ?_),fun j hj => (empty j hj).elim⟩
        obtain_dep ⟨x,xz⟩ := (hr z).mp hz
        obtain_dep ⟨_,y,_,yz⟩ := (rs x z).mp xz
        exact (spec z).mp ⟨y,yz⟩
      · have hα : M.mem α ℓ := (atIndex αβ).elim id (fun e =>
          (it_successor_not_limit_l Z.1 (oa.mem hi) (e ▸ hs) lim).elim)
        have iℓ := lim.1.transitive α hα i hi
        obtain_dep ⟨P,iP⟩ := (seq.2.2 i).mp (seq.1.transitive α αβ i hi)
        obtain_dep ⟨d',X',S',r,m',t',er',hr'⟩ := (ih i hi P iP).1
        obtain_dep ⟨v,_,iv⟩ := target.seeds.2.2 i iℓ
        obtain_dep ⟨c₀,Y₀,R₁,c₁,Y₁,R₂,j,l₀,l₁,D₀,U₁,a,m₀,t₀,m₁,t₁,ej,el₀,el₁,oD,dK,uM,av,normal,
          commute,rg₀,rg₁,_⟩ := nm_target_edge_l Z hw lim.1 oκ κY src ty target iℓ hα hs kJ uJ iv
        have sub z (zP : M.mem z P) : ∃ y, Rd_entry_d y z l₀ :=
          (rg₀ z).mpr (((ih i hi P iP).2.2.2.1).elim (fun e => (KP.mem_irrefl_d kp ℓ (e ▸ iℓ)).elim)
            (fun h => h z zP))
        obtain_dep ⟨π,eπ,_,comp⟩ := nm_range_factor_l Z er' el₀ hr' sub
        obtain_dep ⟨x,k,xk,kK⟩ := (comp K).mp (ih i hi P iP).2.1
        obtain_dep ⟨u,w,uw,wU⟩ := (comp U₀).mp (ih i hi P iP).2.2.1
        have xd : Rd_entry_d x D₀ π := el₀.1.2 k D₀ K kK dK ▸ xk
        have uu : Rd_entry_d u U₁ π := el₀.1.2 w U₁ U₀ wU uM ▸ uw
        have th' := thW.pull_l I Z hw m'.1 target.terminal.1 er'
        have cl' := Sc_collection_d.pull_l I Z hw clW m'.1 target.terminal.1 (smem_ext_l I m'.1 m'.2 t' Z.1)
          (smem_ext_l I target.terminal.1 target.terminal.2 tw Z.1) er'
        obtain_dep ⟨b,N,R',f,ν,h,model,nt,ef,eν,eh,rh,square,read,up⟩ :=
          nm_tail_copy_eval_l Z hw t' t₀ t₁ tw m' m₀ m₁ target.terminal eπ ej el₀ el₁ commute xd uu dK av
            oD th' cl' normal comp (next i α v P H hs iv iP αH)
        refine ⟨⟨b,N,R',h,model,nt,eh,rh⟩,up K (ih i hi P iP).2.1,up U₀ (ih i hi P iP).2.2.1,
          Or.inr (fun z hz => ?_),?_⟩
        · obtain_dep ⟨y,yz⟩ := (rh z).mp hz
          obtain_dep ⟨_,v,_,vz⟩ := (read y z).mp yz
          exact (rg₁ z).mp ⟨v,vz⟩
        · intro j hj Q jQ z hz
          rcases (hs j).mp hj with h | h
          · exact up z ((ih i hi P iP).2.2.2.2 j h Q jQ z hz)
          · have eq := Z.1.eq_of_same_members j i h
            exact up z (seq.2.1.2 i Q P (eq ▸ jQ) iP ▸ hz)
      · obtain ⟨F₀,cut⟩ := ZF.exists_restriction Z I F α
        have dom : M.IsDomainOf I α F₀ := by
          intro i
          exact ⟨fun hi => ((seq.2.2 i).mp (seq.1.transitive α αβ i hi)).imp
            fun H iH => (cut.2 i H).mpr ⟨hi,iH⟩,fun ⟨H,iH⟩ => ((cut.2 i H).mp iH).1⟩
        obtain ⟨J₀,ran⟩ := ZF.exists_range_of_setFunction Z I (cut.isSetFunction seq.2.1) dom
        have row P : M.mem P J₀ ↔ ∃ i, M.mem i α ∧ Rd_entry_d i P F :=
          (ran P).trans (exists_congr fun i => cut.2 i P)
        have union : M.IsUnionOf H J₀ := fun z => (atLimit α H la αH z).trans
          ⟨fun ⟨i,P,hi,iP,h⟩ => ⟨P,(row P).mpr ⟨i,hi,iP⟩,h⟩,
            fun ⟨P,pJ,h⟩ => ((row P).mp pJ).imp fun i ih => ⟨P,ih.1,ih.2,h⟩⟩
        obtain_dep ⟨i,hi⟩ := la.2.1
        obtain_dep ⟨P,iP⟩ := (seq.2.2 i).mp (seq.1.transitive α αβ i hi)
        have dir P Q (pJ : M.mem P J₀) (qJ : M.mem Q J₀) :
            ∃ U, M.mem U J₀ ∧ M.MemberSubset P U ∧ M.MemberSubset Q U := by
          obtain_dep ⟨i,hi,iP⟩ := (row P).mp pJ
          obtain_dep ⟨j,hj,jQ⟩ := (row Q).mp qJ
          rcases oa.wellOrder.linear.compare i hi j hj with e | lt | gt
          · have eq := Z.1.eq_of_same_members i j e
            exact ⟨Q,qJ,fun z h => seq.2.1.2 j P Q (eq ▸ iP) jQ ▸ h,fun _ h => h⟩
          · exact ⟨Q,qJ,(ih j hj Q jQ).2.2.2.2 i lt P iP,fun _ h => h⟩
          · exact ⟨P,pJ,fun _ h => h,(ih i hi P iP).2.2.2.2 j gt Q jQ⟩
        obtain_dep ⟨_,_,_,_,_,_,_,_,b,N,S,r,u,_,_,_,_,_,_,m,tn,eu,ru⟩ :=
          nm_return_union_l Z hw target.terminal tw union ⟨P,(row P).mpr ⟨i,hi,iP⟩⟩ dir
            (fun Q h => by obtain_dep ⟨j,hj,jQ⟩ := (row Q).mp h; exact (ih j hj Q jQ).1)
        have up j hj Q jQ : M.MemberSubset Q H := fun z hz => (atLimit α H la αH z).mpr ⟨j,Q,hj,jQ,hz⟩
        refine ⟨⟨b,N,S,u,m,tn,eu,ru⟩,up i hi P iP K (ih i hi P iP).2.1,
          up i hi P iP U₀ (ih i hi P iP).2.2.1,?_,up⟩
        rcases atIndex αβ with hα | e
        · right
          intro z hz
          obtain_dep ⟨j,Q,hj,jQ,zQ⟩ := (atLimit α H la αH z).mp hz
          have jℓ := lim.1.transitive α hα j hj
          obtain_dep ⟨a,aj,az⟩ := ((ih j hj Q jQ).2.2.2.1).elim
            (fun e => (KP.mem_irrefl_d kp ℓ (e ▸ jℓ)).elim) (fun h => h z zQ)
          obtain_dep ⟨b,bα,ab⟩ := sys.total a j α aj ((order j α).mpr ⟨jℓ,hα,Or.inr hj⟩)
          obtain_dep ⟨v,_,bv⟩ := limit.projection.2.1 b (sys.index.bound_l bα).1
          exact ⟨b,bα,(limit.commute_l sys ab az bv).symm ▸ bv⟩
        · exact Or.inl e
  exact_pack ⟨β,F,H₀,K,U₀,root,succ,seq,kJ,uJ,er,hr,rs,base,next,atLimit,
    fun i H iH => all i ((seq.2.2 i).mpr ⟨H,iH⟩) H iH⟩

end YesMetaZFC.SetTheory.LargeCardinal
