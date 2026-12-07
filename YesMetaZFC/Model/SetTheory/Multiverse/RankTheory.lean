import YesMetaZFC.Model.SetTheory.Multiverse.BackAndForth
import YesMetaZFC.Model.SetTheory.Multiverse.ObserverSaturation
import YesMetaZFC.Model.SetTheory.Multiverse.NativeTransport
import YesMetaZFC.Model.SetTheory.LevyReflection
import YesMetaZFC.Model.SetTheory.Embedding.ElementaryTrace
import YesMetaZFC.Model.SetTheory.Internal.Collapse
import YesMetaZFC.Model.FirstOrder.SubstitutionSemantics
import YesMetaZFC.SetTheory.CumulativeOmega

/-! # 在观察者内部反射其完整理论

有限片段由 Lévy 反射同时实现。标准系统给出完整理论的实际集合码，用
统一满足关系和溢出取得一个实际秩段，读出其全部标准句子真值。
-/

namespace YesMetaZFC.SetTheory.Multiverse.GhTruth
open Definitional.Project Internal FirstOrderSemantics
open Logic FirstOrder Automation.SyntaxNatCoding
universe u v
local_alias "s" => SetSort.set
local_alias "enc" => formula_encode pure_symbols_l
attribute [local implicit_reducible] SetTheory.signature
attribute [local irreducible] GhSyntax.read_m

private noncomputable def proj_term_m {Γ Δ : SortContext ℒ} : FirstOrder.Term ℒ Γ Δ s → Term Γ.length
  | .bvar i => .bound i.position
  | .fvar i => .free i.index

noncomputable def proj_m {Γ Δ : SortContext ℒ} : FirstOrder.Formula ℒ Γ Δ → Formula 1 Γ.length
  | .falsum => .falsum
  | .truth => .truth
  | .equal (sort := .set) t u => .extensionalEq (proj_term_m t) (proj_term_m u)
  | .rel .membership (.cons t (.cons u .nil)) => .mem (proj_term_m t) (proj_term_m u)
  | .neg p => .neg (proj_m p)
  | .conj p q => .conj (proj_m p) (proj_m q)
  | .disj p q => .disj (proj_m p) (proj_m q)
  | .imp p q => .imp (proj_m p) (proj_m q)
  | .iff p q => .iff (proj_m p) (proj_m q)
  | .forallE .set p => .forallE (proj_m p)
  | .existsE .set p => .existsE (proj_m p)
termination_by structural p => p

private theorem proj_term_closed_l {Γ Δ : SortContext ℒ} (t : FirstOrder.Term ℒ Γ Δ s) (h : Δ = []) :
    (proj_term_m t).freeSupport = [] := by
  subst Δ
  match t with
  | .bvar _ => rfl

theorem proj_closed_l {Γ Δ : SortContext ℒ} (φ : FirstOrder.Formula ℒ Γ Δ) (h : Δ = []) :
    (proj_m φ).FreeClosed := by
  induction φ with
  | falsum | truth => trivial
  | equal t u =>
    rename_i a
    cases a
    intro i
    exact Fin.cases (proj_term_closed_l t h)
      (fun j => Fin.cases (proj_term_closed_l u h) (fun k => Fin.elim0 k) j) i
  | rel r ts =>
    cases r
    match ts with
    | .cons t (.cons u .nil) => exact ⟨proj_term_closed_l t h,proj_term_closed_l u h⟩
  | neg _ ih => exact ih h
  | conj _ _ ih jh | disj _ _ ih jh | imp _ _ ih jh | iff _ _ ih jh => exact ⟨ih h,jh h⟩
  | forallE a _ ih | existsE a _ ih => cases a; exact ih h

private theorem proj_sat_l {M : SetTheory.Structure.{u}} (h : Extensional M)
    {Γ Δ : SortContext ℒ} (p : FirstOrder.Formula ℒ Γ Δ)
    (e : FirstOrder.Env (model_l M) Γ Δ) (ρ : SetTheory.Env M Γ.length)
    (he : ∀ (i : Variable Γ s), ρ.bound i.position = e.boundVal i)
    (hf : ∀ (i : Variable Δ s), ρ.free i.index = e.freeVal i) :
    Formula.satisfies ρ (proj_m p) ↔ p.satisfies e := by
  have term {Γ Δ : SortContext ℒ} (e : FirstOrder.Env (model_l M) Γ Δ) (ρ : SetTheory.Env M Γ.length)
      (he : ∀ (i : Variable Γ s), ρ.bound i.position = e.boundVal i)
      (hf : ∀ (i : Variable Δ s), ρ.free i.index = e.freeVal i) (t : FirstOrder.Term ℒ Γ Δ s) :
      (proj_term_m t).eval ρ = t.eval e := by
    match t with
    | .bvar i => exact he i
    | .fvar i => exact hf i
  induction p with
  | falsum | truth => rfl
  | equal t u =>
    rename_i a
    cases a
    have eq := Formula.satisfies_extensionalEq_iff_eq h ρ (proj_term_m t) (proj_term_m u)
    rw [term e ρ he hf t, term e ρ he hf u] at eq
    exact eq
  | rel r ts =>
    cases r
    match ts with
    | .cons t (.cons u .nil) =>
      have eq := Formula.satisfies_mem_iff ρ (proj_term_m t) (proj_term_m u)
      rw [term e ρ he hf t, term e ρ he hf u] at eq
      exact eq
  | neg _ ih => exact not_congr (ih e ρ he hf)
  | conj _ _ ih jh => exact and_congr (ih e ρ he hf) (jh e ρ he hf)
  | disj _ _ ih jh => exact or_congr (ih e ρ he hf) (jh e ρ he hf)
  | imp _ _ ih jh => exact imp_congr (ih e ρ he hf) (jh e ρ he hf)
  | iff _ _ ih jh => exact iff_congr (ih e ρ he hf) (jh e ρ he hf)
  | forallE a p ih | existsE a p ih =>
    cases a
    have push (x : M.Domain) : Formula.satisfies (ρ.push x) (proj_m p) ↔ p.satisfies (e.pushBound x) :=
      ih (e.pushBound x) (ρ.push x) (fun i => match i with | .here => rfl | .there i => he i) hf
    first | exact forall_congr' push | exact exists_congr push

theorem proj_sentence_l {M : SetTheory.Structure.{u}} (h : Extensional M)
    (φ : FirstOrder.Sentence ℒ) (ρ : SetTheory.Env M 0) :
    Formula.satisfies ρ (proj_m φ) ↔ φ.TrueIn (model_l M) :=
  proj_sat_l h φ FirstOrder.Env.empty ρ (fun i => nomatch i) (fun i => nomatch i)

private theorem proj_one_l {M : SetTheory.Structure.{u}} (E : Extensional M) (a : M.Domain)
    (φ : OpenFormula ℒ [s]) :
    Formula.satisfies (⟨fun _ => a,fun _ => a⟩ : SetTheory.Env M 1) (proj_m φ.abstractFreeTop) ↔
      φ.satisfies ((FirstOrder.Env.empty (M := model_l M)).pushFree a) := by
  let η : FirstOrder.Env (model_l M) [] [] := FirstOrder.Env.empty
  exact (proj_sat_l E φ.abstractFreeTop (η.pushBound a) ⟨fun _ => a,fun _ => a⟩
    (fun | .here => rfl | .there i => nomatch i) (fun i => nomatch i)).trans
    (FirstOrder.Formula.satisfies_abstractFreeTop (sort := s) η a φ)

/-- 初等映射给出反向嵌入所需的单参数完整型匹配。 -/
theorem gh_pe_point_l {M : SetTheory.Structure.{u}} {N : SetTheory.Structure.{v}}
    (hM : Extensional M) (hN : Extensional N) {e : M.Domain → N.Domain} (he : Pe_d e) (a : M.Domain) :
    Gh_agree_d (gh_env_m Prod.fst [(a,e a)]) (gh_env_m Prod.snd [(a,e a)]) := by
  intro φ
  let ψ := φ.abstractFreeTop
  let ρ : SetTheory.Env M 1 := ⟨fun _ => a,fun _ => a⟩
  exact (proj_one_l hM a φ).symm.trans
    ((he (proj_m ψ) (proj_closed_l ψ rfl) ρ).trans (proj_one_l hN (e a) φ))

private theorem gh_rank_finite_l (B : Mv_bg_m.{u}) (a : B.model.Domain) (L : List (FirstOrder.Sentence ℒ)) :
    ∃ (α : B.model.Domain) (N : B.world_m), V_d B.pair_l α N.carrier ∧ B.model.mem a N.carrier ∧
      Smem_d B.pair_l N.code N.carrier N.rel ∧
      ∀ φ ∈ L, φ.TrueIn (native_l N) ↔ φ.TrueIn (model_l B.model) := by
  let q (φ : FirstOrder.Sentence ℒ) : Lr_formula := ⟨0, proj_m φ, proj_closed_l φ rfl⟩
  obtain_dep ⟨α,X,V,_,ha,reflect⟩ := ZF.lr_finite_l B.pair_l B.zf (L.map q) a
  obtain_dep ⟨c,R,n,mem⟩ := smdl_membership_l B.pair_l B.zf ⟨a,ha⟩
  let N : B.world_m := ⟨c,X,R,n⟩
  have E := smem_ext_l B.pair_l n mem (v_transitive_l B.pair_l V) B.zf.1
  refine_pack ⟨α,N,V,ha,⟨n,mem⟩,fun φ hφ => ?_⟩
  let ρ : SetTheory.Env B.model 0 := ⟨Fin.elim0, fun _ => a⟩
  let η : SetTheory.Env N.native_l 0 := ⟨Fin.elim0, fun _ => ⟨a,ha⟩⟩
  have link := lr_model_l B.pair_l n mem (v_transitive_l B.pair_l V) (proj_m φ) (proj_closed_l φ rfl)
    (reflect (q φ) (List.mem_map_of_mem hφ)) ρ η (fun i => Fin.elim0 i)
  exact ((proj_sentence_l E φ η).symm.trans link.symm).trans (proj_sentence_l B.zf.1 φ ρ)

variable {H : SetTheory.Structure.{u}} (I : kpair_convention_l.Interpretation H)

set_predicate RankPrefix_d / rank_prefix_m (g:4 w z a A d) in H using I :=
  ⟪∃ α X c R E b, v_sat_l(α,X) ∧ A ∈ X ∧ Smem_d(c,X,R) ∧
    Formula.satisfies_isFunctionSpace_iff(E,w,X) ∧ b ∈ E ∧
    ∀ i ∈ d, i ∈ a → True_d(g,X,R,E,z,b,i,b)⟫

/-- 原模型的完整标准理论在其自身的一个实际秩段中成立。 -/
theorem gh_rank_theory_l (B : Mv_bg_m.{u}) (Z : B.model.Models ZFC)
    (S : Mv_saturated_d (model_l B.model)) (A : B.model.Domain) :
    ∃ (α : B.model.Domain) (N : B.world_m), V_d B.pair_l α N.carrier ∧ B.model.mem A N.carrier ∧
      Smem_d B.pair_l N.code N.carrier N.rel ∧ N.native_l.Models ZFC ∧
      ∀ φ : FirstOrder.Sentence ℒ, φ.TrueIn (native_l N) ↔ φ.TrueIn (model_l B.model) := by
  let I := B.pair_l
  let K := ZF.modelsKP B.zf
  let e : FirstOrder.Env (model_l B.model) [] [] := FirstOrder.Env.empty
  obtain ⟨a, type⟩ := gh_type_ssy_l K B.natural S e
  obtain ⟨v, num⟩ := Classical.axiomOfChoice (num_exists_l K)
  obtain ⟨g, D⟩ := decode_exists_l B Z num
  let f (n : Nat) := GhSyntax.read_m [] [] [] VariableRenaming.id (n+1) n
  have standard d (hd : Std_d d) : RankPrefix_d I g B.omega (v 0) a A d := by
    obtain ⟨n, dn⟩ := hd
    let L := (List.range n).map f
    obtain_dep ⟨α,N,V,cover,mem,ref⟩ := gh_rank_finite_l B A L
    obtain_dep ⟨E,space,b,hb⟩ := senv_space_l I B.zf B.omega N.spec.2.1
    refine_pack ⟨α,N.carrier,N.code,N.rel,E,b,V,cover,mem,space,hb,?_⟩
    intro i hi ia
    obtain ⟨k, ki⟩ := (num_members_l B.zf.1 dn).mp hi
    obtain_dep ⟨φ, eq, sat⟩ := (type k.val).mp ⟨i,ki,ia⟩
    have inL : φ ∈ L := by
      have read : f k.val = φ := by
        rw [← eq]
        exact (GhSyntax.read_encode_l VariableRenaming.id φ (Nat.lt_succ_self _)).trans (GhSyntax.rename_id_l φ)
      exact List.mem_map.mpr ⟨k.val,List.mem_range.mpr k.isLt,read⟩
    have ni : i = v (enc φ) := num_unique_l B.zf.1 ki (eq ▸ num (enc φ))
    rw [ni]
    exact (truth_read_l (M := N) B.zf D B.natural space hb hb FirstOrder.Env.empty
      (fun j => nomatch j) (fun j => nomatch j) φ).mpr ((ref φ inL).mpr sat)
  let ρ : SetTheory.Env B.model 8 := ⟨fun i => [g 0,g 1,g 2,g 3,B.omega,v 0,a,A].get i, fun _ => A⟩
  let t : Fin 4 → Term 9 := fun i => .bound ⟨i.val+1, by omega⟩
  let F := rank_prefix_m t (.bound 5) (.bound 6) (.bound 7) (.bound 8) .newest
  have hF : F.FreeClosed := by
    apply rank_prefix_m_freeClosed
    all_goals first | rfl | intro j; rfl
  let P : UnarySchema 8 := { code := closedₛ[hF] F }
  obtain ⟨C, sep⟩ := ZF.separation_exists_d B.zf P ρ B.omega
  have read d : P.denote ρ d ↔ RankPrefix_d I g B.omega (v 0) a A d := by
    have eg : (fun j => (t j).eval (ρ.push d)) = g := by
      funext j
      have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases h with rfl | rfl | rfl | rfl <;> rfl
    have eq := rank_prefix_sat_l I B.zf.1 (ρ.push d) t (.bound 5) (.bound 6) (.bound 7) (.bound 8) .newest
    rw [eg] at eq
    exact (UnarySchema.read_open F hF ρ d).trans eq
  have ns := gh_nonstandard_l K B.natural S
  obtain_dep ⟨d, dc, nd⟩ := std_overspill_l B.zf.1 B.natural ns (fun d h =>
    (sep d).mpr ⟨h.elim (fun k nk => num_mem_l B.zf.1 B.natural nk), (read d).mpr (standard d h)⟩)
  obtain_dep ⟨α,X,c,R,E,b,V,cover,mem,space,hb,truth⟩ := (read d).mp ((sep d).mp dc).2
  let N : B.world_m := ⟨c,X,R,mem.1⟩
  have keep (φ : FirstOrder.Sentence ℒ) (h : φ.TrueIn (model_l B.model)) : φ.TrueIn (native_l N) := by
    have ini := ns_above_l K B.natural ((sep d).mp dc).1 nd ⟨_,num (enc φ)⟩
    obtain_dep ⟨x,nx,xa⟩ := (type (enc φ)).mpr ⟨φ,rfl,h⟩
    have ax := num_unique_l B.zf.1 nx (num (enc φ)) ▸ xa
    exact (truth_read_l (M := N) B.zf D B.natural space hb hb FirstOrder.Env.empty
      (fun j => nomatch j) (fun j => nomatch j) φ).mp (truth _ ini ax)
  have same (φ : FirstOrder.Sentence ℒ) : φ.TrueIn (native_l N) ↔ φ.TrueIn (model_l B.model) := by
    refine ⟨fun h => Classical.byContradiction fun e => ?_, keep φ⟩
    exact keep (.neg φ) e h
  have ext := smem_ext_l I mem.1 mem.2 (v_transitive_l I V) B.zf.1
  have Z' : N.native_l.Models ZFC := (models_iff (ℳ := native_l N) ext _).mp
    (fun φ hp => (same φ).mpr (model_models_l Z φ hp))
  exact_pack ⟨α,N,V,cover,mem,Z',same⟩

/-- 以非标准有限幂集为种子取内部可数初等壳，经坍塌得到原模型的传递副本。 -/
theorem gh_countable_copy_l (B : Mv_bg_m.{u}) (Z : B.model.Models ZFC) (S : Mv_saturated_d (model_l B.model))
    (C : ∃ e : Nat → B.model.Domain, Function.Surjective e) :
    ∃ N : B.world_m, N.native_l.Models ZFC ∧ N.countable_d B.omega ∧ B.model.TransitiveSet N.carrier ∧
      Smem_d B.pair_l N.code N.carrier N.rel ∧
      ∃ e : N.native_l.Domain → B.model.Domain, Function.Injective e ∧ Function.Surjective e ∧
        ∀ x y, N.native_l.mem x y ↔ B.model.mem (e x) (e y) := by
  classical
  let I := B.pair_l
  let K := ZF.modelsKP B.zf
  have ns := gh_nonstandard_l K B.natural S
  obtain_dep ⟨⟨b,bw⟩,bn⟩ := omega_nonstd_l ns
  obtain ⟨A,pow⟩ := ZF.exists_powerSet B.zf b
  have finite : Finite_d I B.omega b := ⟨b,bw,ZF.exists_inclusionInjection B.zf I (fun _ h => h)⟩
  have small := ZF.finite_countable_l I B.zf B.natural (ZF.finite_power_l B.zf I B.natural finite pow)
  obtain_dep ⟨_,U,rank,cover,mem,UZ,Uth⟩ := gh_rank_theory_l B Z S A
  have trans := v_transitive_l I rank
  obtain_dep ⟨Y,c,R,sub,seed,count,elem⟩ :=
    selem_hull_l I Z B.natural U.spec (trans A cover) small
  let N : B.world_m := ⟨c,Y,R,sub.target⟩
  have sm := smem_sub_l I mem sub
  have edge (x y : N.native_l.Domain) : N.native_l.mem x y ↔ B.model.mem x.val y.val :=
    smem_member_l I sm.1 sm.2 x y
  have ext : Extensional N.native_l := ⟨fun x y h => Subtype.ext
    ((selem_sigma1_sub_l I B.zf B.natural mem sub elem).extensional_l B.zf.1 trans
      x.val x.property y.val y.property (fun t ht =>
        (edge ⟨t,ht⟩ x).symm.trans ((h ⟨t,ht⟩).trans (edge ⟨t,ht⟩ y))))⟩
  obtain ⟨q,hq⟩ := N.spec.2.1
  let eN : SetTheory.Env N.native_l 0 := ⟨Fin.elim0,fun _ => ⟨q,hq⟩⟩
  let eU : SetTheory.Env U.native_l 0 := ⟨Fin.elim0,fun _ => ⟨q,sub.subset q hq⟩⟩
  have th (φ : FirstOrder.Sentence ℒ) : φ.TrueIn (native_l N) ↔ φ.TrueIn (model_l B.model) :=
    ((proj_sentence_l ext φ eN).symm.trans
      ((selem_source_l I B.zf B.natural sub elem (proj_m φ) (proj_closed_l φ rfl) eU eN
        (fun i => Fin.elim0 i)).symm.trans
          (proj_sentence_l UZ.1 φ eU))).trans (Uth φ)
  have NZ : N.native_l.Models ZFC := (models_iff (ℳ := native_l N) ext _).mp
    (fun φ h => (th φ).mpr (model_models_l Z φ h))
  let NK := ZF.modelsKP (ZFC.models_zf_l NZ)
  have inside {n : Nat} {x : B.model.Domain} (h : Num_d n x) : B.model.mem x Y := by
    apply seed x ((pow x).mpr ?_)
    intro y hy
    obtain ⟨j,jy⟩ := (num_members_l B.zf.1 h).mp hy
    exact ns_above_l K B.natural bw bn ⟨j.val,jy⟩
  have lift (n : Nat) {x : B.model.Domain} (nx : Num_d n x) :
      Num_d (M := N.native_l) n (⟨x,inside nx⟩ : N.native_l.Domain) := by
    induction n generalizing x with
    | zero => exact fun y hy => nx y.val ((edge y _).mp hy)
    | succ n ih =>
      obtain_dep ⟨a,na,step⟩ := nx
      let a' : N.native_l.Domain := ⟨a,inside na⟩
      refine ⟨a', ih na, fun y => ?_⟩
      have same : B.model.SameMembers y.val a ↔ N.native_l.SameMembers y a' := by
        constructor
        · intro h
          have e : y = a' := Subtype.ext (B.zf.1.eq_of_same_members _ _ h)
          rw [e]
          exact fun _ => Iff.rfl
        · intro h
          have e : y.val = a := congrArg Subtype.val (ext.eq_of_same_members _ _ h)
          rw [e]
          exact fun _ => Iff.rfl
      exact (edge y _).trans ((step y.val).trans
        (or_congr (edge y a').symm same))
  have trace (a : N.native_l.Domain) (i : Nat) : Mv_trace_d a i ↔ Mv_trace_d a.val i := by
    obtain ⟨x,nx⟩ := num_exists_l K i
    let y : N.native_l.Domain := ⟨x,inside nx⟩
    have ny : Num_d i y := lift i nx
    constructor
    · rintro ⟨t,nt,ta⟩
      exact ⟨x,nx,(edge y a).mp (num_unique_l ext nt ny ▸ ta)⟩
    · rintro ⟨t,nt,ta⟩
      have h : B.model.mem x a.val := num_unique_l B.zf.1 nt nx ▸ ta
      exact ⟨y,ny,(edge y a).mpr h⟩
  have sys (P : Nat → Prop) : Mv_ssy_d N.native_l P ↔ Mv_ssy_d B.model P := by
    refine ⟨fun ⟨a,h⟩ => ⟨a.val,fun i => (trace a i).symm.trans (h i)⟩, ?_⟩
    rintro ⟨a,h⟩
    obtain ⟨x,hx⟩ := KP.intersection_exists_d K a b
    let y : N.native_l.Domain := ⟨x,seed x ((pow x).mpr fun t ht => ((hx t).mp ht).2)⟩
    refine ⟨y,fun i => (trace y i).trans (Iff.trans ?_ (h i))⟩
    exact ⟨fun ⟨t,nt,tx⟩ => ⟨t,nt,((hx t).mp tx).1⟩,
      fun ⟨t,nt,ta⟩ => ⟨t,nt,(hx t).mpr ⟨ta,ns_above_l K B.natural bw bn ⟨i,nt⟩⟩⟩⟩
  obtain ⟨e,he⟩ := C
  let r (i : Nat) : N.native_l.Domain := if h : B.model.mem (e i) Y then ⟨e i,h⟩ else ⟨q,hq⟩
  have onto : Function.Surjective r := by
    intro y
    obtain ⟨i,hi⟩ := he y.val
    have hy : B.model.mem (e i) Y := hi.symm ▸ y.property
    refine ⟨i, ?_⟩
    change (if h : B.model.mem (e i) Y then (⟨e i,h⟩ : N.native_l.Domain) else ⟨q,hq⟩) = y
    rw [dite_eq_left hy]
    exact Subtype.ext hi
  obtain ⟨w,hw⟩ := ZF.exists_omega (ZFC.models_zf_l NZ)
  obtain_dep ⟨j,hj,hm⟩ := gh_iso_l NK K hw B.natural (observer_saturated_l B Z ns N) S
    sys ⟨r,onto⟩ ⟨e,he⟩ th
  obtain_dep ⟨X,_,g,d,T,tr,hF,hg,inv,sm',_⟩ := selem_collapse_l B.zf B.natural trans mem sub elem
  let Q : B.world_m := ⟨d,X,T,sm'.1⟩
  have value (x : Q.native_l.Domain) :
      ∃ a : N.native_l.Domain, B.model.PairMember I x.val a.val g := by
    obtain_dep ⟨a,ha,p⟩ := hg.1.1.2.2 x.val x.property
    exact ⟨⟨a,ha⟩,p⟩
  obtain ⟨q,hq⟩ := Classical.axiomOfChoice value
  have qi : Function.Injective q := by
    intro x y h
    have p : B.model.PairMember I x.val (q y).val g := h ▸ hq x
    exact Subtype.ext (hg.1.2 _ _ _ p (hq y))
  have qo : Function.Surjective q := by
    intro a
    obtain_dep ⟨x,hx,p⟩ := hg.2 a.val a.property
    exact ⟨⟨x,hx⟩,Subtype.ext (hg.1.1.1.2 _ _ _ (hq ⟨x,hx⟩) p)⟩
  have qm (x y : Q.native_l.Domain) : Q.native_l.mem x y ↔ N.native_l.mem (q x) (q y) :=
    (smem_member_l I sm'.1 sm'.2 x y).trans
      ((hF.member _ _ _ _ ((inv _ _).mp (hq x)) ((inv _ _).mp (hq y))).symm.trans (edge _ _).symm)
  obtain ⟨p,hp⟩ := Classical.axiomOfChoice qo
  have QZ := gh_mem_models_l (M := N.native_l) (N := Q.native_l) p
    (fun x => ⟨q x,qi (hp (q x))⟩) (fun x y => by rw [qm,hp,hp]) NZ
  obtain ⟨i,hi⟩ := count
  exact_pack ⟨Q,QZ,ZF.exists_compositionInjection B.zf I hg.1 hi,tr,sm',
    j ∘ q,hj.1.comp qi,hj.2.comp qo,fun x y => (qm x y).trans (hm _ _)⟩

end YesMetaZFC.SetTheory.Multiverse.GhTruth
