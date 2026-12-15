import YesMetaZFC.Model.Forcing.Functions.Coordinate
import YesMetaZFC.Model.Forcing.Collapse.PartialFunctionCertificate
import YesMetaZFC.Model.Forcing.Reflection.Criterion
import YesMetaZFC.Model.Forcing.Collapse.ProductCoordinates
import YesMetaZFC.SetTheory.Card.FiniteSequenceCountable
import YesMetaZFC.Model.Forcing.Collapse.KripkeGeneric
import YesMetaZFC.Model.Forcing.Collapse.ProductReflection
import YesMetaZFC.Model.Forcing.Ground.CheckPool
import YesMetaZFC.Tactic.DSL.SetTheory.Predicate
import YesMetaZFC.Tactic.Witness.Let

/-! # 条件坐标的满射坍缩证书

指定行沿加强增长，且每个输入和输出都能由真实加强覆盖。
泛型坐标并图给出满射，有限参数反射给出原偏序上的存在式力迫。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kpair_interpretation_l M (And.left hZF) (KP.exists_pair (ZF.modelsKP hZF))

structure Csurj_d (B R z i X Y : M.Domain) : Prop where
  blocks : ∀ p, M.mem p B → M.IsSetFunction I p
  rows : ∀ p, M.mem p B → ∃ s, Entry_d M i s p
  function : ∀ p, M.mem p B → ∀ s, Entry_d M i s p → Pfn_d I X Y s
  order : ∀ p q, Entry_d M p q R → ∀ s t, Entry_d M i s p → Entry_d M i t q → M.MemberSubset t s
  input : ∀ x, M.mem x X → ∀ p, M.mem p B → p ≠ z →
    ∃ q, Below_d M B R z q p ∧ ∃ s y, Entry_d M i s q ∧ Entry_d M x y s
  output : ∀ y, M.mem y Y → ∀ p, M.mem p B → p ≠ z →
    ∃ q, Below_d M B R z q p ∧ ∃ s x, Entry_d M i s q ∧ Entry_d M x y s

set_predicate Csurj_formula_d / csurj_m (B R z i X Y) in M using I, hZF.1 satisfies csurj_formula_l :=
  ⟪(∀ p ∈ B, Formula.satisfies_isFunction_iff(p)) ∧ (∀ p ∈ B, ∃ s, entry_sat_l(i, s, p)) ∧
    (∀ p ∈ B, ∀ s, entry_sat_l(i, s, p) → pfn_sat_l(X, Y, s)) ∧ (∀ p q, entry_sat_l(p, q, R) →
    ∀ s t, entry_sat_l(i, s, p) → entry_sat_l(i, t, q) → t ⊆ s) ∧
    (∀ x ∈ X, ∀ p ∈ B, (¬ Formula.satisfies_extensionalEq_iff_eq(p, z)) → ∃ q, below_sat_l(B, R, z, q, p) ∧
    (∃ s y, entry_sat_l(i, s, q) ∧ entry_sat_l(x, y, s))) ∧
    (∀ y ∈ Y, ∀ p ∈ B, (¬ Formula.satisfies_extensionalEq_iff_eq(p, z)) → ∃ q, below_sat_l(B, R, z, q, p) ∧
    (∃ s x, entry_sat_l(i, s, q) ∧ entry_sat_l(x, y, s)))⟫

theoremₛ csurj_sat_l {n} (ρ : Env M n) (B R z i X Y : Term n) :
    Formula.satisfies ρ (csurj_m B R z i X Y) ↔
      Csurj_d hZF (B.eval ρ) (R.eval ρ) (z.eval ρ) (i.eval ρ) (X.eval ρ) (Y.eval ρ) := by
  simp only [csurj_m,Formula.satisfies_conj_iff,Formula.satisfies_forallMem_iff,Formula.satisfies_forall_iff,
    Formula.satisfies_isFunction_iff I hZF.1,pfn_sat_l I hZF.1,Formula.satisfies_imp_iff,
    entry_sat_l M hZF.1,Formula.satisfies_subset_iff,Formula.satisfies_neg_iff,
    Formula.satisfies_extensionalEq_iff_eq hZF.1,Formula.satisfies_exists_iff,below_sat_l M hZF.1,
    Definitional.Term.eval_weaken]
  exact ⟨fun ⟨a,b,c,d,e,f⟩ => ⟨a,b,c,d,e,f⟩,
    fun h => ⟨h.blocks,h.rows,h.function,h.order,h.input,h.output⟩⟩

section
variable {M : Structure.{u}} (k : Bool) (hE : Extensional M)

private set_predicate Csurj_pick_d / csurj_pick_m (i a p) in M using k, hE :=
  ⟪∃ s y, entry_sat_l(i, s, p) ∧ if k then entry_sat_l(a, y, s) else entry_sat_l(y, a, s)⟫

end

section
variable (N : Structure.{u}) (hN : N.Models ZF)

private set_predicate Csurj_raw_d / csurj_raw_m (B R z i X Y a T w) bound in N using hN, hN.1 :=
  ⟪csurj_formula_l(B, R, z, i, X, Y) ∧ check_sat_l(a, X, T) ∧ check_sat_l(a, Y, w)⟫

end

private theoremₛ mem_ne_self_l {M : Structure.{u}} (hZF : M.Models ZF) {D p : M.Domain}
    (hmem : M.mem p D) : p ≠ D :=
  fun eq => KP.mem_irrefl_d (ZF.modelsKP hZF) D (eq ▸ hmem)

theoremₛ Csurj_d.value_l {B R z i X Y} (h : Csurj_d hZF B R z i X Y)
    (O : Cond_order_d M B R z) {G} (generic : Generic_d M B R z G) {b} (hb : G b)
    (j : M.Domain → (extension_l M hZF B R z G).Domain) (inj : Function.Injective j)
    (full : ∀ a y, (extension_l M hZF B R z G).mem y (j a) ↔ ∃ x, M.mem x a ∧ j x = y)
    (checks : ∀ a t, Check_d M b a t → Qval_d M B R z G t (j a)) :
    let E := extension_l M hZF B R z G
    let J := kpair_interpretation_l E (extension_ext_l O hZF generic) (internal_pair_l O hZF generic)
    ∃ f, E.IsSetFunctionFromTo J f (j X) (j Y) ∧ E.IsSetSurjectiveOnto J f (j X) (j Y) := by
  have pick (k : Bool) (a : M.Domain)
      (dense : ∀ p, M.mem p B → p ≠ z → ∃ q, Below_d M B R z q p ∧ Csurj_pick_d k i a q) :
      ∃ p, G p ∧ Csurj_pick_d k i a p := by
    let ρ : Env M 2 := ⟨fun m => [i,a].get m, fun _ => a⟩
    exact generic_pick_l hZF generic ⟨2, ⟨closedₛ csurj_pick_m k (.bound 1) (.bound 2) .newest⟩, ρ,
      fun p => (readₛ (csurj_pick_sat_l k hZF.1 (ρ.push p) (.bound 1) (.bound 2) .newest) : _ ↔ Csurj_pick_d k i a p)⟩
      hb (fun p hp => dense p hp.1 hp.2.1)
  obtain_dep ⟨f,fn,graph⟩ := generic_coordinate_l hZF O generic hb
    (fun p hp => h.blocks p (generic.proper p hp).1) (fun p hp => h.rows p (generic.proper p hp).1)
    (fun p hp => h.function p (generic.proper p hp).1) h.order (fun x hx => pick true x (h.input x hx)) j inj full checks
  refine ⟨f,fn,fun y hy => ?_⟩
  obtain ⟨a,ha,rfl⟩ := (full Y y).mp hy
  obtain_dep ⟨p,hp,s,x,is,xa⟩ := pick false a (h.output a ha)
  exact ⟨j x,(image_member_l j inj full).mpr ((h.function p (generic.proper p hp).1 s is).2 x a xa).1,
    (graph (j x) (j a)).mpr ⟨p,hp,s,x,a,is,xa,rfl,rfl⟩⟩

theoremₛ Csurj_d.collapse_l {B R z i X Y a} (h O) (ha : M.mem a B) (nz : a ≠ z) : Collapses_d B R z a X Y := by
  obtain_dep ⟨T,hT,nT,_⟩ := zf_check_l M hZF ha X
  obtain_dep ⟨w,hw,nw,_⟩ := zf_check_l M hZF ha Y
  let φ : Formula 1 2 := .existsE coll_surj_s.code.erase
  let ρ : Env M 9 := ⟨fun k => [B,R,z,i,X,Y,a,T,w].get k,fun _ => w⟩
  let e : Fin 2 → Term 9 := Fin.cases (.bound 7) (fun _ => .bound 8)
  have names : ∀ k, Name_d M B ((e k).eval ρ) := Fin.cases nT (fun _ => nw)
  have force := forces_of_generics_l φ coll_surj_s.code.closed csurj_raw_m csurj_raw_m_freeClosed
    e (.bound 0) (.bound 1) (.bound 2) (.bound 6)
    (Fin.cases rfl (fun _ => rfl)) rfl rfl rfl rfl (fun N hN η L _ _ _ hraw G generic accepted ξ values => by
      obtain_dep ⟨⟨hb₀,hr₀,hf₀,ho₀,hi₀,ho₁⟩,checkT,checkW⟩ := (csurj_raw_sat_l N hN η).mp hraw
      obtain_dep ⟨j,checks,full,inj⟩ := check_map_l L hN generic accepted
      obtain_dep ⟨f,fn,onto⟩ := Csurj_d.value_l hN ⟨hb₀,hr₀,hf₀,ho₀,hi₀,ho₁⟩ L generic accepted j inj full checks
      have eqT := qval_unique_l (checks _ _ checkT) (values 0)
      have eqW := qval_unique_l (checks _ _ checkW) (values 1)
      exact (Formula.satisfies_exists_iff ξ coll_surj_s.code.erase).mpr
        ⟨f,(Formula.satisfies_conj_iff (ξ.push f) fn_body_m onto_body_m).mpr
          ⟨(Formula.satisfies_isFunctionFromTo_iff _ (extension_ext_l L hN generic) (ξ.push f) .newest (.bound 1) (.bound 2)).mpr (eqT ▸ eqW ▸ fn),
           (Formula.satisfies_isSurjectiveOnto_iff _ (ξ.push f) .newest (.bound 1) (.bound 2)).mpr (eqT ▸ eqW ▸ onto)⟩⟩)
    hZF ρ O names ha nz ((csurj_raw_sat_l M hZF ρ).mpr ⟨⟨h.blocks,h.rows,h.function,h.order,h.input,h.output⟩,hT,hw⟩)
  let σ : Env M 2 := ⟨Fin.cases T (fun _ => w),fun _ => w⟩
  have force' := (forces_env_l (B := B) (R := R) (z := z) hZF.1 φ coll_surj_s.code.closed
    ⟨fun k => (e k).eval ρ,ρ.free⟩ σ (Fin.cases rfl (fun _ => rfl)) a).mp force
  exact_pack ⟨a,T,w,ha,O.refl a ha,hT,hw,force'⟩

end YesMetaZFC.Model.Forcing.Internal

/-! ## 有限前缀的大小界与实际坍缩证书

前缀嵌入两层有限序列空间，因而受最大字母表的无限基数约束。
末坐标的真实加强保留全部旧行，给出原前缀偏序自身的坍缩证书。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kpair_interpretation_l M (And.left hZF) (KP.exists_pair (ZF.modelsKP hZF))

theoremₛ Fp_prefix_d.bound_l {ω A n C S κ} (stage : Fp_prefix_d hZF ω A n C S)
    (hw : M.IsOmega ω) (hn : M.mem n ω) (hκ : M.IsInfiniteCardinal I ω κ)
    (bound : ∀ i α, M.mem i n → Entry_d M i α A → M.MemberSubset α κ) :
    M.CardinalLessOrEqual I C κ := by
  obtain_dep ⟨V,rows⟩ := ZF.fseq_space_exists_l I hZF hw κ
  obtain_dep ⟨W,blocks⟩ := ZF.fseq_space_exists_l I hZF hw V
  have sub : M.MemberSubset C W := by
    intro p hp
    have fp := (stage.conditions p).mp hp
    refine (blocks p).mpr ⟨n,hn,fp.function,fp.domain,fun i hi => ?_⟩
    obtain_dep ⟨s,is⟩ := (fp.domain i).mp hi
    obtain_dep ⟨α,m,ia,hm,fs⟩ := fp.coordinates i s is
    refine ⟨s,(rows s).mpr ⟨m,hm,fs.1,fs.2.1,fun j hj => ?_⟩,is⟩
    obtain_dep ⟨x,hx,jx⟩ := fs.2.2 j hj
    exact ⟨x,by balance [bound],jx⟩
  have id := ZF.exists_inclusionInjection hZF I (fun (x : M.Domain) (hx : M.mem x κ) => hx)
  letₛ f := ⟪C ↪ W⟫ using I via sub with hf
  obtain_dep ⟨g,hg⟩ := ZF.fseq_bound_l I hZF hw hκ (ZF.fseq_bound_l I hZF hw hκ id rows) blocks
  balance [ZF.exists_compositionInjection]

theoremₛ Fp_prefix_d.last_certificate_l {ω A n m C S κ} (stage : Fp_prefix_d hZF ω A m C S)
    (hw hn) (hm : M.mem m ω) (succ : M.SuccessorOf m n)
    (fa : M.IsSetFunction I A) (alphabet : Entry_d M n κ A) (inh : ∃ x, M.mem x κ) :
    Csurj_d hZF C S C n ω κ := by
  obtain_dep ⟨B,R,space,_,order⟩ := fseq_collapse_order_l hZF hw κ
  have row p (hp : M.mem p C) s (ns : Entry_d M n s p) : M.mem s B := by
    obtain_dep ⟨α,k,na,hk,fs⟩ := ((stage.conditions p).mp hp).coordinates n s ns
    cases fa.2 n α κ na alphabet
    exact (space s).mpr ⟨k,hk,fs⟩
  have extend p (hp : M.mem p C) s (ns : Entry_d M n s p) t (ht : M.mem t B)
      (st : M.MemberSubset s t) : ∃ q, Below_d M C S C q p ∧ Entry_d M n t q := by
    have fp := (stage.conditions p).mp hp
    obtain_dep ⟨q,s',fq,_,end₀⟩ := fp.split_l hZF hw hn hm succ fa alphabet space
    have ns' := (end₀.entries_l I hZF.1 fq.domain n s').mpr (Or.inr ⟨rfl,rfl⟩)
    cases fp.function.2 n s' s ns' ns
    obtain_dep ⟨r,fr,end₁⟩ := fq.snoc_l hZF hw hn succ alphabet ((space t).mp ht)
    have hr := (stage.conditions r).mpr fr
    exact ⟨r,⟨hr,mem_ne_self_l hZF hr,(stage.order r p).mpr ⟨hr,hp,
      (fp_snoc_order_l hZF fq.domain fq.domain end₁ end₀).mpr ⟨Fp_le_d.refl_l I q,st⟩⟩⟩,
      (end₁.entries_l I hZF.1 fq.domain n t).mpr (Or.inr ⟨rfl,rfl⟩)⟩
  have step {p} (hp : M.mem p C) {Q : M.Domain → M.Domain → Prop}
      (ext : ∀ s, M.mem s B → ∃ t, Below_d M B R B t s ∧ ∃ y, Q y t) :
      ∃ q, Below_d M C S C q p ∧ ∃ s y, Entry_d M n s q ∧ Q y s := by
    obtain_dep ⟨s,ns⟩ := (((stage.conditions p).mp hp).domain n).mp succ.predecessor_mem
    obtain_dep ⟨t,ts,y,ht⟩ := ext s (row p hp s ns)
    obtain_dep ⟨q,hq,nq⟩ := extend p hp s ns t ts.1 ((order t s).mp ts.2.2).2.2
    exact ⟨q,hq,t,y,nq,ht⟩
  refine_pack ⟨fun p hp => ((stage.conditions p).mp hp).function,
    fun p hp => (((stage.conditions p).mp hp).domain n).mp succ.predecessor_mem,?_,?_,?_,?_⟩
  · intro p hp s ns
    obtain_dep ⟨k,hk,fs⟩ := (space s).mp (row p hp s ns)
    exact ⟨fs.1,fun a x ax => ⟨by balance [hw.transitive, ZF.modelsKP, fs.input_mem_of_pairMember] ,
      fs.output_mem_of_pairMember ax⟩⟩
  · intro p q pq s t ns nt
    obtain_dep ⟨r,nr,tr⟩ := ((stage.order p q).mp pq).2.2 n t nt
    exact ((stage.conditions p).mp ((stage.order p q).mp pq).1).function.2 n r s nr ns ▸ tr
  · intro a ha p hp _; exact step hp fun s => fseq_input_extend_l hZF hw space order inh ha
  · intro x hx p hp _; exact step hp fun s => fseq_output_extend_l hZF hw space order hx

theoremₛ Fp_prefix_d.collapses_l {ω A n m C S κ a} (stage : Fp_prefix_d hZF ω A m C S)
    (hw hn hm succ fa alphabet inh)
    (ha : M.mem a C) : Collapses_d C S C a ω κ :=
  (stage.last_certificate_l hZF hw hn hm succ fa alphabet inh).collapse_l hZF (stage.order_l hZF) ha
    (mem_ne_self_l hZF ha)

end YesMetaZFC.Model.Forcing.Internal

/-! ## 有限前缀与指定小坍缩的实际泛型比较

在原前缀泛型接受的条件以下使用 Kripke 稠密图。源条件域与关系取调用方
已有的小坍缩，回拉同一个前缀泛型，得到保持全部地参数的扩张同构。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "hZF" => ZFC.models_zf_l hZFC
local_alias "I" => kpair_interpretation_l M (And.left hZFC) (KP.exists_pair (ZF.modelsKP hZF))

theoremₛ Fp_prefix_d.comparison_l {ω A n m C S κ Q T}
    (stage : Fp_prefix_d hZF ω A m C S)
    (hw : M.IsOmega ω) (hn : M.mem n ω) (hm : M.mem m ω) (succ : M.SuccessorOf m n)
    (fa : M.IsSetFunction I A) (alphabet : Entry_d M n κ A)
    (hκ : M.IsUncountableCardinal I ω κ)
    (bound : ∀ i α, M.mem i m → Entry_d M i α A → M.MemberSubset α κ)
    (space : Fseq_space_d I ω κ Q) (L : Cond_order_d M Q T Q)
    (order : ∀ p q, Entry_d M p q T ↔ M.mem p Q ∧ M.mem q Q ∧ M.MemberSubset q p)
    {H} (generic : Generic_d M C S C H) :
    ∃ a Γ, H a ∧ Dmap_at_d Q T Q C S C Γ a ∧
      Generic_d M Q T Q (Pull_generic_d M Γ H) ∧
      Miso_over_d (extension_l M hZF Q T Q (Pull_generic_d M Γ H)) (extension_l M hZF C S C H)
        (Gval_d M Q T Q (Pull_generic_d M Γ H)) (Gval_d M C S C H) := by
  have infinite : M.IsInfiniteCardinal I ω κ :=
    ⟨hκ.1,ZF.exists_inclusionInjection hZF I (hκ.1.1.transitive ω hκ.2)⟩
  have size := stage.bound_l hZF hw hm infinite bound
  obtain_dep ⟨a,ha⟩ := generic.inhabited
  have collapse := stage.collapses_l hZF hw hn hm succ fa alphabet ⟨ω,hκ.2⟩ (generic.proper a ha).1
  balance via [kripke_generic_l hZFC (stage.order_l hZF) hw hκ size space L order generic ha collapse]

end YesMetaZFC.Model.Forcing.Internal

/-! ## 从背景滤子列构造 7.23 所需的实际小泛型集合

有限前缀的稠密比较图属于原模型。沿该图回拉逐坐标接受条件，
在背景条件域上直接分离小泛型；同构使用这一个实际集合。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u v
variable {N : Structure.{u}} {M : Structure.{v}} (hN : N.Models ZFC) (hM : M.Models ZF)
local_alias "hZF" => ZFC.models_zf_l hN
local_alias "I" => kpair_interpretation_l N (And.left hN) (KP.exists_pair (ZF.modelsKP hZF))
local_alias "J" => kpair_interpretation_l M (And.left hM) (KP.exists_pair (ZF.modelsKP hM))
variable (k : N.Domain → M.Domain) (ki : Function.Injective k)
  (kf : ∀ a y, M.mem y (k a) ↔ ∃ x, N.mem x a ∧ k x = y)
variable {ω A n m C S κ Q T : N.Domain} {F : M.Domain}
local_alias "H" => (fun q : N.Domain => N.mem q C ∧ Fp_ready_d J (k m) F (k q))
include ki kf

theoremₛ fp_ground_comparison_l (stage : Fp_prefix_d hZF ω A m C S)
    (hw : N.IsOmega ω) (hn : N.mem n ω) (hm : N.mem m ω) (succ : N.SuccessorOf m n)
    (fa : N.IsSetFunction I A) (alphabet : Entry_d N n κ A) (hκ : N.IsUncountableCardinal I ω κ)
    (bound : ∀ i α, N.mem i m → Entry_d N i α A → N.MemberSubset α κ)
    (space : Fseq_space_d I ω κ Q) (L : Cond_order_d N Q T Q)
    (order : ∀ p q, Entry_d N p q T ↔ N.mem p Q ∧ N.mem q Q ∧ N.MemberSubset q p)
    (generic : Generic_d N C S C H) :
    ∃ a Γ K, H a ∧ Dmap_at_d Q T Q C S C Γ a ∧ M.MemberSubset K (k Q) ∧
      (∀ p, M.mem (k p) K ↔ Pull_generic_d N Γ H p) ∧
      Generic_d N Q T Q (fun p => M.mem (k p) K) ∧
      Miso_over_d (extension_l N hZF Q T Q (fun p => M.mem (k p) K)) (extension_l N hZF C S C H)
        (Gval_d N Q T Q (fun p => M.mem (k p) K)) (Gval_d N C S C H) := by
  obtain_dep ⟨a,Γ,ha,reg,small,iso⟩ := stage.comparison_l hN hw hn hm succ fa alphabet hκ bound space L order generic
  letₛ K := ⟪p ∈ (k Q) | ∃ q, entry_sat_l(p, q, ⌜k Γ⌝ₛ) ∧ fp_ready_sat_l(⌜k m⌝ₛ, F, q)⟫ using J with members
  have read p : M.mem (k p) K ↔ Pull_generic_d N Γ H p := by
    refine (members (k p)).trans ⟨fun ⟨_,q,⟨v,pair,vg⟩,ready⟩ => ?_, fun ⟨q,pq,hq,ready⟩ =>
      ⟨(image_member_l k ki kf).mpr (reg.domain p q pq).1,k q,
        (image_entry_iff_l k ki kf (KP.exists_pair (ZF.modelsKP hZF)) hM.1 p q Γ).mp pq,ready⟩⟩
    obtain_dep ⟨w,wg,eq⟩ := (kf Γ v).mp vg
    obtain_dep ⟨a,b,ab,ap,bq⟩ := image_kpair_pull_l (ZF.modelsKP hZF) hM.1 k ki kf (eq.symm ▸ pair)
    cases ki ap
    exact ⟨b,⟨w,ab,wg⟩,(reg.domain p b ⟨w,ab,wg⟩).2.2.1,bq.symm ▸ ready⟩
  have same : Pull_generic_d N Γ H = (fun p => M.mem (k p) K) := funext fun p => propext (read p).symm
  exact_pack ⟨a,Γ,K,ha,reg,fun p hp => ((members p).mp hp).1,read,same ▸ small,same ▸ iso⟩

end YesMetaZFC.Model.Forcing.Internal
