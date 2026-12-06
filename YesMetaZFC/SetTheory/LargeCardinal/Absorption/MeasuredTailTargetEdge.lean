import YesMetaZFC.SetTheory.LargeCardinal.Absorption.MeasuredTailRangeCopy

/-! # 同一末模型中任意一条正规后继的两个锥映射 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- 任一后继的两条末模型锥映射都读取原有标签投影。
旧阶段的临界点及测度在末模型中的值始终由同一条原点嵌入确定。 -/
theorem nm_target_edge_l {ω κ ℓ U c Y R₀ L B p F V g W R A d J i j K M₀ v : M.Domain}
    (hw : M.IsOmega ω) (ol : M.IsOrdinal ℓ) (oκ : M.IsOrdinal κ) (κY : M.mem κ Y)
    (src : Smem_d I c Y R₀) (ty : M.TransitiveSet Y)
    (target : Nm_tail_frame_d Z ω κ ℓ U c Y L B p F V g W R A d J)
    (hi : M.mem i ℓ) (hj : M.mem j ℓ) (js : M.SuccessorOf j i)
    (kJ : Rd_entry_d κ K J) (uJ : Rd_entry_d U M₀ J) (av : Rd_entry_d i v A) :
    ∃ d₀ Y₀ R₀ d₁ Y₁ R₁ k l₀ l₁ D U₁ a,
      Smem_d I d₀ Y₀ R₀ ∧ M.TransitiveSet Y₀ ∧ Smem_d I d₁ Y₁ R₁ ∧ M.TransitiveSet Y₁ ∧
      Smap_d I ω d₀ d₁ Y₀ Y₁ k ∧ Smap_d I ω d₀ d Y₀ W l₀ ∧ Smap_d I ω d₁ d Y₁ W l₁ ∧
      M.IsOrdinal D ∧ Rd_entry_d D K l₀ ∧ Rd_entry_d U₁ M₀ l₀ ∧ Rd_entry_d a v l₁ ∧
      Nm_normal_step_d Z ω Y₀ R₀ Y₁ d₁ k D U₁ a ∧
      (∀ x y z, Rd_entry_d x y k → Rd_entry_d y z l₁ → Rd_entry_d x z l₀) ∧
      (∀ z, (∃ x, Rd_entry_d x z l₀) ↔ ∃ b, Rd_entry_d b i p ∧ Rd_entry_d b z g) ∧
      (∀ z, (∃ x, Rd_entry_d x z l₁) ↔ ∃ b, Rd_entry_d b j p ∧ Rd_entry_d b z g) ∧
      ∃ J₀, Smap_d I ω c d₀ Y Y₀ J₀ ∧ Rd_entry_d κ D J₀ ∧ Rd_entry_d U U₁ J₀ ∧
        ∀ x y z, Rd_entry_d x y J₀ → Rd_entry_d x z J → Rd_entry_d y z l₀ := by
  have ⟨S,G,H,Q,E₀,E,q,C,T,f,e,space,funs,terms,edge,diag,eqv,quot,tw,bf,_,_,sys,_,limit,mem,order,row,move,cone,_⟩ := target.frame
  have node a (ha : M.mem a ℓ) : ∃ d A R, Di_stage_d I B p V a d A R := by
    obtain ⟨t,tt,_⟩ := nm_ground_term_l Z (ℓ := a) hw funs κY
    obtain ⟨x,_,tx⟩ := quot.projection.function.2.1 t ((terms t).mpr (nm_term_mono_l Z tt (ol.transitive a ha)))
    obtain ⟨b,ba,_⟩ := (row a x).mpr ⟨ha,t,tt,tx⟩
    exact di_stage_exists_l Z sys ba
  obtain ⟨c₀,B₀,T₀,s₀⟩ := node i hi
  obtain ⟨c₁,B₁,T₁,s₁⟩ := node j hj
  obtain ⟨d₀,Y₀,R₀,d₁,Y₁,R₁,h₀,h₁,k,J₀,a,m₀,D,u,eJ,κD,Uu,native,m₁,t₀,t₁,bh₀,bh₁,eh₀,eh₁,ek,nm,ar,seed,root⟩ :=
    target.iteration i j c₀ B₀ T₀ c₁ B₁ T₁ js s₀ s₁
  obtain ⟨r₀,er₀,rs₀⟩ := di_elementary_limit_l Z hw sys limit target.elementary s₀ target.terminal.1
  obtain ⟨r₁,er₁,rs₁⟩ := di_elementary_limit_l Z hw sys limit target.elementary s₁ target.terminal.1
  obtain ⟨l₀,el₀,ls₀⟩ := smap_comp_l I Z eh₀ er₀
  obtain ⟨l₁,el₁,ls₁⟩ := smap_comp_l I Z eh₁ er₁
  obtain ⟨J',eJ',Js⟩ := smap_comp_l I Z eJ el₀
  have compare {i c A R X j k l : M.Domain} (st : Di_stage_d I B p V i c A R)
      (h : M.IsSetBijectionFromTo I j X A)
      (ls : ∀ x z, Rd_entry_d x z l ↔ M.mem x X ∧ ∃ y, Rd_entry_d x y j ∧ Rd_entry_d y z k)
      (rs : ∀ y z, Rd_entry_d y z k ↔ M.mem y A ∧ Rd_entry_d y z g) :
      ∀ z, (∃ x, Rd_entry_d x z l) ↔ ∃ b, Rd_entry_d b i p ∧ Rd_entry_d b z g := by
    intro z
    constructor
    · rintro ⟨x,xz⟩
      obtain ⟨_,b,xb,bz⟩ := (ls x z).mp xz
      exact ⟨b,((st.2.1 b).mp (h.1.1.output_mem_of_pairMember xb)).2,((rs b z).mp bz).2⟩
    · rintro ⟨b,bi,bz⟩
      have hb := (st.2.1 b).mpr ⟨(sys.index.bound_l bi).1,bi⟩
      obtain ⟨x,hx,xb⟩ := h.2 b hb
      exact ⟨x,(ls x z).mpr ⟨hx,b,xb,(rs b z).mpr ⟨hb,bz⟩⟩⟩
  obtain ⟨o,empty,ho,zero⟩ := target.zero
  have jr z : (∃ x, Rd_entry_d x z J') ↔ ∃ b, Rd_entry_d b o p ∧ Rd_entry_d b z g := by
    refine Iff.trans ?_ (root o z ho empty)
    constructor
    · rintro ⟨x,xz⟩
      obtain ⟨_,y,xy,yz⟩ := (Js x z).mp xz
      obtain ⟨_,b,yb,bz⟩ := (ls₀ y z).mp yz
      exact ⟨x,y,b,xy,yb,((rs₀ b z).mp bz).2⟩
    · rintro ⟨x,y,b,xy,yb,bz⟩
      exact ⟨x,(Js x z).mpr ⟨eJ.1.1.input_mem_of_pairMember xy,y,xy,
        (ls₀ y z).mpr ⟨eh₀.1.1.input_mem_of_pairMember yb,b,yb,
          (rs₀ b z).mpr ⟨eh₀.1.1.output_mem_of_pairMember yb,bz⟩⟩⟩⟩
  obtain ⟨H,hr⟩ := ZF.exists_range_of_setFunction Z I target.origin.1.1.1 target.origin.1.1.2.1
  have same := (nm_range_return_unique_l Z hw src src target.terminal ty ty target.origin eJ' hr
    (fun z => (hr z).trans ((zero z).trans (jr z).symm))).2
  have leg {x y z} (xy : Rd_entry_d x y J₀) (xz : Rd_entry_d x z J) : Rd_entry_d y z l₀ := by
    obtain ⟨_,y',xy',yz⟩ := (Js x z).mp (same ▸ xz)
    exact eJ.1.1.1.2 x y' y xy' xy ▸ yz
  have av' : Rd_entry_d a v l₁ := by
    obtain ⟨_,E,de,ae,_⟩ := nm
    obtain ⟨z,_,az⟩ := el₁.1.1.2.2 a (t₁ E (ek.1.1.output_mem_of_pairMember de) a ae)
    obtain ⟨_,b,ab,bz⟩ := (ls₁ a z).mp az
    exact target.seeds.1.2 i z v (seed b z ab ((rs₁ b z).mp bz).2) av ▸ az
  refine ⟨d₀,Y₀,R₀,d₁,Y₁,R₁,k,l₀,l₁,D.val,u.val,a,m₀,t₀,m₁,t₁,ek,el₀,el₁,
    eJ.ordinal_l Z hw ty t₀ src m₀ κD oκ,leg κD kJ,leg Uu uJ,av',nm,?_,
    compare s₀ bh₀ ls₀ rs₀,compare s₁ bh₁ ls₁ rs₁,⟨J₀,eJ,κD,Uu,fun _ _ _ => leg⟩⟩
  intro x y z xy yz
  obtain ⟨_,b,yb,bz⟩ := (ls₁ y z).mp yz
  obtain ⟨u,hu,xu⟩ := eh₀.1.1.2.2 x (ek.1.1.input_mem_of_pairMember xy)
  obtain ⟨v,_,uv⟩ := er₀.1.1.2.2 u hu
  have uz := limit.commute_l sys ((ar x y u b xu yb).mp xy) ((rs₀ u v).mp uv).2 ((rs₁ b z).mp bz).2
  exact (ls₀ x z).mpr ⟨ek.1.1.input_mem_of_pairMember xy,u,xu,uz ▸ uv⟩

end YesMetaZFC.SetTheory.LargeCardinal
