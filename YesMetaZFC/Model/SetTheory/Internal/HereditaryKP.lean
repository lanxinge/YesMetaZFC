import YesMetaZFC.SetTheory.HereditaryPairBound
import YesMetaZFC.Model.SetTheory.Embedding.RankFixed
import YesMetaZFC.Model.SetTheory.Embedding.ElementaryTrace
import YesMetaZFC.Model.SetTheory.ProjectLevy
import YesMetaZFC.Model.SetTheory.LevyReflection.Decode

/-! # 极限遗传片段的收集由同一小壳坍塌取得 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

/-- 有限参数的传递闭包有一个共同的实际小容器。 -/
theorem mh_param_bound_l (Z : M.Models ZF) {ω θ K : M.Domain}
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal θ) (wθ : M.mem ω θ)
    (hK : H_d (kp_pair_l (ZF.modelsKP Z)) θ K) {n : Nat} (p : Fin n → M.Domain)
    (inK : ∀ i, M.mem (p i) K) :
    let I := kp_pair_l (ZF.modelsKP Z)
    ∃ T μ, M.TransitiveSet T ∧ M.MemberSubset T K ∧ M.mem μ θ ∧ M.IsInfiniteCardinal I ω μ ∧
      M.CardinalLessOrEqual I T μ ∧ ∀ i, M.mem (p i) T := by
  let kp := ZF.modelsKP Z
  let I := kp_pair_l kp
  let tr := ZF.h_transitive_l I Z hK
  induction n with
  | zero =>
    obtain_dep ⟨e,empty⟩ := KP.exists_empty kp
    obtain_dep ⟨f,fi⟩ := ZF.exists_identityBijection Z I ω
    exact_pack ⟨e,ω,fun a h => (empty a h).elim,fun a h => (empty a h).elim,wθ,
      ⟨ZF.omega_cardinal_l I Z hw,f,fi.1⟩,ZF.exists_inclusionInjection Z I (fun a h => (empty a h).elim),
      fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain_dep ⟨T,μ,trT,tK,μθ,_,tμ,params⟩ := ih (fun i => p i.succ) (fun i => inK i.succ)
    obtain_dep ⟨U,ν,tc,νθ,uν⟩ := (hK (p 0)).mp (inK 0)
    obtain_dep ⟨κ,κθ,inf,μκ,νκ⟩ := ZF.common_cardinal_l I Z lim.1 wθ μθ νθ
    obtain_dep ⟨f,ff⟩ := tμ
    obtain_dep ⟨g,gg⟩ := uν
    obtain_dep ⟨j,jf⟩ := μκ
    obtain_dep ⟨k,kf⟩ := νκ
    obtain_dep ⟨V,un⟩ := KP.exists_unionOfTwo kp T U
    have trV : M.TransitiveSet V := fun a ha b hb => (un b).mpr (((un a).mp ha).elim
      (fun h => .inl (trT a h b hb)) (fun h => .inr (tc.1 a h b hb)))
    exact_pack ⟨V,κ,trV,fun a ha => ((un a).mp ha).elim (tK a) (tc.2.2 K tr (inK 0) a),κθ,inf,
      ZF.infinite_union_two_l I Z hw inf (ZF.exists_compositionInjection Z I ff jf)
        (ZF.exists_compositionInjection Z I gg kf) un,
      Fin.cases ((un _).mpr (.inr tc.2.1)) (fun i => (un _).mpr (.inl (params i)))⟩

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 直接在原片段取含参数传递闭包的小初等壳。坍塌固定输入，全部输出进入同一个集合。 -/
theorem mh_h_sigma1_collection_l {ω θ K c R : M.Domain} (hw : M.IsOmega ω)
    (lim : M.IsLimitOrdinal θ) (wθ : M.mem ω θ) (hK : H_d I θ K) (src : Smem_d I c K R)
    {n} (φ : BinarySchema n) (sigma : Formula.IsSigma1 φ.code.erase) (ρ : Env (smdl_structure_l I (R := R) src.1.2.1) n)
    (a : (smdl_structure_l I (R := R) src.1.2.1).Domain)
    (total : ∀ x, (smdl_structure_l I (R := R) src.1.2.1).mem x a →
      ∃ y, φ.denote ρ x y) :
    ∃ B : (smdl_structure_l I (R := R) src.1.2.1).Domain,
      ∀ x, (smdl_structure_l I (R := R) src.1.2.1).mem x a →
      ∃ y, (smdl_structure_l I (R := R) src.1.2.1).mem y B ∧ φ.denote ρ x y := by
  let kp := ZF.modelsKP Z
  let L := smdl_structure_l I (R := R) src.1.2.1
  let tr := ZF.h_transitive_l I Z hK
  let p (i : Fin (n+1)) := ((ρ.push a).bound i).val
  obtain_dep ⟨T,μ,trT,tK,μθ,inf,size,seed⟩ := mh_param_bound_l Z hw lim wθ hK p (fun i => ((ρ.push a).bound i).property)
  obtain_dep ⟨Y,d,S,sub,contains,yμ,elem⟩ := selem_hull_bound_l I CM hw inf src.1 tK size
  obtain_dep ⟨B,f,j,b,U,trB,iso,bj,inv,dst,map⟩ := selem_collapse_l Z hw tr src sub elem
  obtain_dep ⟨g,gi⟩ := yμ
  have bμ := ZF.exists_compositionInjection Z I bj.1 gi
  have bK := (hK B).mpr (ZF.hmem_of_subset_l I Z lim trB (fun _ h => h) μθ bμ)
  have rel x y u v (xu : Rd_entry_d x u j) (yv : Rd_entry_d y v j) : M.mem x y ↔ M.mem u v :=
    (iso.member u v x y ((inv u x).mp xu) ((inv v y).mp yv)).symm
  obtain_dep ⟨tB,fix⟩ := mem_embedding_fixed_l Z trB bj.1 rel trT
    (fun x h => (bj.2 x (contains x h)).imp fun _ h => h.2)
  have pa : M.mem a.val T := seed 0
  have ps i : M.mem (ρ.bound i).val T := seed i.succ
  let L₀ := smdl_structure_l I (R := U) dst.1.2.1
  let τ : Env L₀ n := ⟨fun i => ⟨(ρ.bound i).val,tB _ (ps i)⟩,fun _ => ⟨a.val,tB _ pa⟩⟩
  let B₀ : L.Domain := ⟨B,bK⟩
  let i (u : L₀.Domain) : L.Domain := ⟨u.val,tr B bK u.val u.property⟩
  have ii : Function.Injective i := fun _ _ h => Subtype.ext (congrArg (fun z : L.Domain => z.val) h)
  have full (a : L₀.Domain) (y : L.Domain) : L.mem y (i a) ↔ ∃ x, L₀.mem x a ∧ i x = y := by
    constructor
    · intro h
      have ya := (smem_member_l I src.1 src.2 y (i a)).mp h
      let x : L₀.Domain := ⟨y.val,trB a.val a.property y.val ya⟩
      exact ⟨x,(smem_member_l I dst.1 dst.2 x a).mpr ya,rfl⟩
    · rintro ⟨x,h,rfl⟩
      exact (smem_member_l I src.1 src.2 (i x) (i a)).mpr ((smem_member_l I dst.1 dst.2 x a).mp h)
  refine ⟨B₀,fun x xa => ?_⟩
  have xT := trT a.val pa x.val ((smem_member_l I src.1 src.2 x a).mp xa)
  let x₀ : L₀.Domain := ⟨x.val,tB _ xT⟩
  let ψ : Formula 1 (n+1) := .existsE φ.code.erase
  have closed : ψ.FreeClosed := φ.code.closed
  have move := smap_source_l I Z hw dst.1 src.1 map ψ closed (τ.push x₀) (ρ.push x)
    (Fin.cases (fix _ xT) (fun i => fix _ (ps i)))
  obtain_dep ⟨y,hy⟩ := total x xa
  obtain_dep ⟨u,hu⟩ := (Formula.satisfies_exists_iff _ _).mp
    (move.mpr ((Formula.satisfies_exists_iff _ _).mpr ⟨y, (BinarySchema.denote_iff φ ρ x y).mp hy⟩))
  have read := sigma1_image_up_l i ii full sigma ((τ.push x₀).push u) hu
  have eq : (image_env_l i ((τ.push x₀).push u)).bound = ((ρ.push x).push (i u)).bound := by
    funext k
    exact Fin.cases rfl (Fin.cases rfl (fun _ => rfl)) k
  exact ⟨i u,(smem_member_l I src.1 src.2 (i u) B₀).mpr u.property,
    (BinarySchema.denote_iff φ ρ x (i u)).mpr ((Formula.closed_env_l φ.code.erase φ.code.closed eq).mp read)⟩

/-- 用相对化的公式在背景作分离，所取子集仍在同一个遗传片段。 -/
theorem mh_h_separation_l {θ K c R : M.Domain} (lim : M.IsLimitOrdinal θ)
    (hK : H_d I θ K) (src : Smem_d I c K R)
    {n} (φ : UnarySchema n) (ρ : Env (smdl_structure_l I (R := R) src.1.2.1) n)
    (a : (smdl_structure_l I (R := R) src.1.2.1).Domain) :
    ∃ D : (smdl_structure_l I (R := R) src.1.2.1).Domain,
      ∀ x, (smdl_structure_l I (R := R) src.1.2.1).mem x D ↔
        (smdl_structure_l I (R := R) src.1.2.1).mem x a ∧ φ.denote ρ x := by
  let L := smdl_structure_l I (R := R) src.1.2.1
  let tr := ZF.h_transitive_l I Z hK
  let η := (image_env_l (M := L) (N := M) Subtype.val ρ).push K
  let e (i : Fin (n+1)) : Term (n+2) := .bound (Fin.cases 0 (fun k => k.succ.succ) i)
  let ψ : UnarySchema (n+1) := {
    code := closedₛ[lr_rel_closed_l _ φ.code.closed _ _ rfl (fun _ => rfl)] lr_rel_m φ.code.erase (.bound 1) e }
  have sat (x : L.Domain) : ψ.denote η x.val ↔ φ.denote ρ x := by
    apply (UnarySchema.denote_iff ψ η x.val).trans
    apply Iff.trans _ (UnarySchema.denote_iff φ ρ x).symm
    simp only [schema_read, ψ]
    exact lr_rel_decode_l I src.1 src.2 tr φ.code.erase φ.code.closed (ρ.push x) (η.push x.val) (.bound 1) e rfl
      (Fin.cases rfl (fun _ => rfl))
  obtain_dep ⟨D,sep⟩ := ZF.separation_exists_d Z ψ η a.val
  have dK := ZF.h_subsets_l I Z lim hK a.property D (fun x dx => ((sep x).mp dx).1)
  let v : L.Domain := ⟨D,dK⟩
  exact ⟨v,fun x => (smem_member_l I src.1 src.2 x v).trans
    ((sep x.val).trans (and_congr (smem_member_l I src.1 src.2 x a).symm (sat x)))⟩

/-- 原遗传片段实际满足 KP，收集由小初等壳提供，其余见证均在原传递界内。 -/
theorem mh_h_kp_l {ω θ K c R : M.Domain} (hw : M.IsOmega ω)
    (lim : M.IsLimitOrdinal θ) (wθ : M.mem ω θ) (hK : H_d I θ K) (src : Smem_d I c K R) :
    (smdl_structure_l I (R := R) src.1.2.1).Models KP := by
  let L := smdl_structure_l I (R := R) src.1.2.1
  let kp := ZF.modelsKP Z
  let tr := ZF.h_transitive_l I Z hK
  have ext := smem_ext_l I src.1 src.2 tr Z.1
  have mem (a b : L.Domain) : L.mem a b ↔ M.mem a.val b.val := smem_member_l I src.1 src.2 a b
  have same (a b : L.Domain) : (∀ x, L.mem x a ↔ L.mem x b) ↔ a.val = b.val :=
    ⟨fun h => congrArg Subtype.val (ext.eq_of_same_members a b h),fun h =>
      (show a = b from Subtype.ext h) ▸ (fun _ => Iff.rfl)⟩
  refine ⟨ext,fun s hs => ?_⟩
  rw [Structure.satisfiesSentence_iff]
  intro ρ
  cases hs with
  | extensionality =>
    simp only [Axioms.extensionality, Sentence.ofFormula, Formula.satisfies_forall_iff,
      Formula.satisfies_imp_iff, Formula.satisfies_iff_iff, Formula.satisfies_mem_iff,
      Formula.satisfies_extensionalEq_iff_eq ext]
    exact ext.eq_of_same_members
  | emptySet =>
    obtain_dep ⟨o,empty,ow⟩ := hw.1.1
    have oK := ZF.h_ordinal_l I Z lim hK (lim.1.transitive ω wθ o ow)
    exact (Axioms.satisfies_emptySet_iff ρ).mpr ⟨⟨o,oK⟩,fun a h => empty a.val ((mem a _).mp h)⟩
  | pairing =>
    apply (Axioms.satisfies_pairing_iff ρ).mpr
    intro a b
    obtain_dep ⟨T,μ,trT,_,μθ,_,size,at₀⟩ := mh_param_bound_l Z hw lim wθ hK
      (Fin.cases a.val (fun _ : Fin 1 => b.val)) (Fin.cases a.property (fun _ => b.property))
    obtain_dep ⟨p,pair⟩ := KP.exists_pair kp a.val b.val
    have pT : M.MemberSubset p T := fun x h => ((pair x).mp h).elim
      (fun hx => hx.symm ▸ (at₀ 0)) (fun hx => hx.symm ▸ (at₀ 1))
    let v : L.Domain := ⟨p,(hK p).mpr (ZF.hmem_of_subset_l I Z lim trT pT μθ size)⟩
    exact ⟨v,fun x => (mem x v).trans ((pair x.val).trans (or_congr (same x a).symm (same x b).symm))⟩
  | union =>
    apply (Axioms.satisfies_union_iff ρ).mpr
    intro a
    obtain_dep ⟨T,μ,tc,μθ,size⟩ := (hK a.val).mp a.property
    obtain_dep ⟨U,un⟩ := KP.exists_union kp a.val
    have sub : M.MemberSubset U T := fun x hx => by
      obtain_dep ⟨y,ya,xy⟩ := (un x).mp hx
      exact tc.1 y (tc.1 a.val tc.2.1 y ya) x xy
    let v : L.Domain := ⟨U,(hK U).mpr (ZF.hmem_of_subset_l I Z lim tc.1 sub μθ size)⟩
    refine ⟨v,fun x => (mem x v).trans ((un x.val).trans ⟨?_,?_⟩)⟩
    · rintro ⟨y,ya,xy⟩
      let y₀ : L.Domain := ⟨y,tr a.val a.property y ya⟩
      exact ⟨y₀,(mem y₀ a).mpr ya,(mem x y₀).mpr xy⟩
    · rintro ⟨y,ya,xy⟩
      exact ⟨y.val,(mem y a).mp ya,(mem x y).mp xy⟩
  | foundation =>
    apply (Axioms.foundation_sat_iff_d ρ).mpr
    intro a nonempty
    obtain_dep ⟨x,xa⟩ := nonempty
    obtain_dep ⟨y,ya,min⟩ := KP.mem_minimal_exists_d kp ⟨x.val,(mem x a).mp xa⟩
    let v : L.Domain := ⟨y,tr a.val a.property y ya⟩
    exact ⟨v,(mem v a).mpr ya,fun z za zv => min z.val ((mem z a).mp za) ((mem z v).mp zv)⟩
  | infinity =>
    apply (Axioms.satisfies_infinity_iff ρ).mpr
    let w : L.Domain := ⟨ω,ZF.h_ordinal_l I Z lim hK wθ⟩
    refine ⟨w,?_,?_⟩
    · obtain_dep ⟨e,empty,ew⟩ := hw.1.1
      let v : L.Domain := ⟨e,tr ω w.property e ew⟩
      exact ⟨v,fun a h => empty a.val ((mem a v).mp h),(mem v w).mpr ew⟩
    · intro a aw
      obtain_dep ⟨b,succ,bw⟩ := hw.1.2 a.val ((mem a w).mp aw)
      let v : L.Domain := ⟨b,tr ω w.property b bw⟩
      have em (x : L.Domain) : M.SameMembers x.val a.val ↔ L.SameMembers x a :=
        ⟨fun h => (same x a).mpr (Z.1.eq_of_same_members x.val a.val h),fun h =>
          (same x a).mp h ▸ (fun _ => Iff.rfl)⟩
      exact ⟨v,fun x => (mem x v).trans ((succ x.val).trans (or_congr (mem x a).symm (em x))),
        (mem v w).mpr bw⟩
  | separation φ =>
    apply (Formula.satisfies_forallClosure_iff ρ (Axioms.Schema.separationCore φ.toUnarySchema)).mpr
    intro b
    exact (Axioms.Schema.separation_sat_iff_d ⟨b,ρ⟩ φ.toUnarySchema).mpr
      (mh_h_separation_l CM lim hK src φ.toUnarySchema ⟨b,ρ⟩)
  | collection φ =>
    apply (Formula.satisfies_forallClosure_iff ρ (Axioms.Schema.collectionCore φ.toBinarySchema)).mpr
    intro b
    exact (Axioms.Schema.collection_sat_iff_d ⟨b,ρ⟩ φ.toBinarySchema).mpr
      (mh_h_sigma1_collection_l CM hw lim wθ hK src φ.toBinarySchema (.lift (.base φ.delta0)) ⟨b,ρ⟩)

/-- 原生句子沿大坍塌的逆初等图反射。 -/
theorem mh_collapse_sentence_l {ω K c R N d S j : M.Domain} (hw : M.IsOmega ω)
    (dst : Smem_d I c K R) (src : Smem_d I d N S) (map : Smap_d I ω d c N K j)
    (φ : Sentence) (h : (smdl_structure_l I (R := R) dst.1.2.1).SatisfiesSentence φ) :
    (smdl_structure_l I (R := S) src.1.2.1).SatisfiesSentence φ := by
  rw [Structure.satisfiesSentence_iff]
  intro f
  obtain_dep ⟨x,xK⟩ := dst.1.2.1
  let g : FreeVarId → (smdl_structure_l I (R := R) dst.1.2.1).Domain := fun _ => ⟨x,xK⟩
  exact (smap_source_l I Z hw src.1 dst.1 map φ.formula φ.freeClosed
    ⟨Fin.elim0,f⟩ ⟨Fin.elim0,g⟩ (fun i => Fin.elim0 i)).mpr
      ((Structure.satisfiesSentence_iff _ φ).mp h g)

/-- 同一逆初等图把 KP 的每条公理送回实际传递坍塌。 -/
theorem mh_collapse_kp_l {ω θ K c R N d S j : M.Domain}
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal θ) (wθ : M.mem ω θ) (hK : H_d I θ K)
    (dst : Smem_d I c K R) (src : Smem_d I d N S) (trN : M.TransitiveSet N)
    (map : Smap_d I ω d c N K j) : (smdl_structure_l I (R := S) src.1.2.1).Models KP :=
  ⟨smem_ext_l I src.1 src.2 trN Z.1,fun φ hφ => mh_collapse_sentence_l CM hw dst src map φ
    ((mh_h_kp_l CM hw lim wθ hK dst).2 φ hφ)⟩

end YesMetaZFC.SetTheory.Internal
