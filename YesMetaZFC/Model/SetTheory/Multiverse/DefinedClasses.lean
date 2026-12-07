import YesMetaZFC.Model.SetTheory.Multiverse.RankTheory
import YesMetaZFC.Model.SetTheory.Multiverse.Ambient
import YesMetaZFC.Model.SetTheory.Multiverse.WorldModel
import YesMetaZFC.Model.SetTheory.Multiverse.Hamkins
import YesMetaZFC.Model.SetTheory.Multiverse.CodedStandardSystem

section _merged_0_CountableObservation
/-! # 小图背景中的复宇宙可数性公理 -/

namespace YesMetaZFC.SetTheory.Multiverse
open Definitional.Project Model.SmallGraph
universe u

/-- 观察者内部代码上的实际同构，给出小图背景中的读图。 -/
theorem gh_sg_reads_l {w : SG_set.{u}} (hw : sg_structure.IsOmega w)
    (M N : (gh_sg_m hw).world_m) {J : kpair_convention_l.Interpretation M.native_l}
    (K : Mv_code_m J) (e : K.native_l.Domain → N.native_l.Domain) (inj : Function.Injective e)
    (onto : Function.Surjective e) (mem : ∀ x y, K.native_l.mem x y ↔ N.native_l.mem (e x) (e y)) :
    M.reads_d J K N := by
  let B := gh_sg_m hw
  obtain_dep ⟨X, sep⟩ := SG_set.separation M.carrier
    (fun x => ∃ a : K.native_l.Domain, a.val.val = x)
  have carrier x : B.model.mem x X ↔ ∃ a : M.native_l.Domain, a.val = x ∧ M.native_l.mem a K.carrier :=
    (sep x).trans ⟨fun ⟨_,t,eq⟩ => ⟨t.val,eq,t.property⟩,
      fun ⟨t,eq,ht⟩ => ⟨eq ▸ t.property,⟨t,ht⟩,eq⟩⟩
  have inside (x : {x // B.model.mem x X}) : B.model.mem x.val M.carrier := ((sep _).mp x.property).1
  have bound (x : {x // B.model.mem x X}) : M.native_l.mem ⟨x.val,inside x⟩ K.carrier := by
    obtain_dep ⟨a,ha,hm⟩ := (carrier _).mp x.property
    exact (show a = ⟨x.val,inside x⟩ from Subtype.ext ha) ▸ hm
  let q (x : {x // B.model.mem x X}) : K.native_l.Domain := ⟨⟨x.val,inside x⟩,bound x⟩
  have qi : Function.Injective q := fun _ _ h => Subtype.ext (congrArg (fun a : K.native_l.Domain => a.val.val) h)
  have qo : Function.Surjective q := fun a =>
    ⟨⟨a.val.val,(carrier _).mpr ⟨a.val,rfl,a.property⟩⟩,Subtype.ext (Subtype.ext rfl)⟩
  obtain_dep ⟨f,bij,read⟩ := gh_sg_bij_l hw (X := X) (Y := N.carrier) (e ∘ q) (inj.comp qi) (onto.comp qo)
  refine ⟨X,f,carrier,bij,fun a b x y p r => ?_⟩
  obtain ⟨s,hs,rfl⟩ := (read a.val x).mp p
  obtain ⟨t,ht,rfl⟩ := (read b.val y).mp r
  have ea : (q s).val = a := Subtype.ext hs
  have eb : (q t).val = b := Subtype.ext ht
  rw [← ea,← eb]
  exact mem (q s) (q t)

/-- 原世界本身担任观察者，读出内部可数副本。 -/
theorem gh_sg_countability_l {w : SG_set.{u}} (hw : sg_structure.IsOmega w)
    (M : (gh_sg_m hw).world_m) (z : M.zfc_d w) (s : Mv_saturated_d (GhTruth.native_l M))
    (n : ∃ a : Nat → M.native_l.Domain, Function.Surjective a) :
    (gh_sg_m hw).observes_d M M z (fun V N => N.countable_d V.omega) := by
  let B := gh_sg_m hw
  have Z := B.models_l z
  obtain ⟨ω,hω⟩ := ZF.exists_omega (ZFC.models_zf_l Z)
  let V := B.inside_l M z ω hω
  obtain_dep ⟨N,_,count,_,_,e,inj,onto,mem⟩ := GhTruth.gh_countable_copy_l V Z s n
  exact ⟨ω,hω,N,gh_sg_reads_l hw M M N e inj onto mem,count⟩

end YesMetaZFC.SetTheory.Multiverse
end _merged_0_CountableObservation

section _merged_1_DefinedClasses
/-! # 可定义类在非标准观察者中成为集合结构 -/

namespace YesMetaZFC.SetTheory.Multiverse
open Definitional.Project Internal Model.SmallGraph FirstOrderSemantics
universe u

noncomputable def gh_arg_m {A : Type u} {n : Nat} (a : A) (v : Fin n → A) (k : Nat) : A :=
  if h : k < n then v ⟨k,h⟩ else a

/-- 同一公式的还原与赋值无关。默认参数也覆盖原程序用到的其余槽位。 -/
theorem gh_sg_holds_l {w : SG_set.{u}} (hw : sg_structure.IsOmega w)
    (M : (gh_sg_m hw).world_m) (ext : Extensional M.native_l) {q : SG_set.{u}}
    (hq : Mv_code_m.formula_d (I := (gh_sg_m hw).pair_l) w q) :
    ∃ (d : Nat) (k : Fin d → Nat) (φ : Formula 1 d), φ.FreeClosed ∧
      ∀ {n} (a : M.native_l.Domain) (v : Fin n → M.native_l.Domain),
        M.holds_d w q a.val (List.ofFn (fun i => (v i).val)) ↔
          Formula.satisfies ⟨fun i => gh_arg_m a v (k i), fun _ => a⟩ φ := by
  let B := gh_sg_m hw
  let I := B.pair_l
  let K := ZF.modelsKP B.zf
  obtain_dep ⟨l,F,r,prog⟩ := hq
  obtain_dep ⟨d,t,φ,_,ht,closed,dec⟩ := sfm_decompile_l B.zf SG_set.mem_wf hw prog.2.1 prog.2.2
  have std (i : {x // B.model.mem x w}) : ∃ k, Num_d (M := B.model) k i.val :=
    std_of_acc_l K hw (SG_set.mem_wf.apply i.val) i.property
  obtain_dep ⟨j,hj⟩ := Classical.axiomOfChoice std
  let k (i : Fin d) := j ⟨t i,ht i⟩
  obtain_dep ⟨E,hE⟩ := ZF.exists_functionSpace B.zf I w M.carrier
  refine ⟨d,k,φ,closed,?_⟩
  intro n a v
  let l := List.ofFn (fun i => (v i).val)
  let ρ : Env M.native_l d := ⟨fun i => gh_arg_m a v (k i),fun _ => a⟩
  have read {f : B.model.Domain} (hf : B.model.IsSetFunctionFromTo I f w M.carrier)
      (values : ∀ k i, Num_d (M := B.model) k i → B.model.PairMember I i (gh_arg_m a v k).val f) :
      Satisfies_d I w M.code q f ↔ Formula.satisfies ρ φ :=
    (satisfies_decode_l I B.zf.1 M.spec prog hE).trans
      (dec M.carrier M.rel E M.code f M.spec (gh_rf_ext_l M ext) hE ((hE f).mpr hf) ρ
        (fun i => values (k i) (t i) (hj ⟨t i,ht i⟩)))
  constructor
  · rintro ⟨f,hf,hv,ha,hs⟩
    refine (read hf (fun m i hi => ?_)).mp hs
    by_cases hm : m < n
    · let b : Fin l.length := ⟨m,by simpa [l] using hm⟩
      have h := hv b i hi
      simpa [l, b, gh_arg_m, hm] using h
    · have no (b : Fin l.length) : ¬ Num_d (M := B.model) b.val i := by
        intro h
        have eq := num_injective_l K hi h
        exact hm (eq ▸ (show b.val < n by simpa [l] using b.isLt))
      simpa only [gh_arg_m,dite_eq_right hm] using ha i (num_mem_l B.zf.1 hw hi) no
  · intro h
    let s (x : {x // B.model.mem x w}) := gh_arg_m a v (j x)
    obtain_dep ⟨f,hf,hfR⟩ := gh_sg_fun_l hw (X := w) (Y := M.carrier) s
    have values m i (hi : Num_d (M := B.model) m i) :
        B.model.PairMember I i (gh_arg_m a v m).val f := by
      let x : {x // B.model.mem x w} := ⟨i,num_mem_l B.zf.1 hw hi⟩
      have eq := num_injective_l K (hj x) hi
      exact (hfR i _).mpr ⟨x,rfl,by simp only [s,eq]⟩
    refine ⟨f,hf,?_,?_,(read hf values).mpr h⟩
    · intro i x xi
      have hi : i.val < n := by simpa [l] using i.isLt
      simpa [l,gh_arg_m,hi] using values i.val x xi
    · intro i hi no
      let x : {x // B.model.mem x w} := ⟨i,hi⟩
      have ge : ¬ j x < n := fun hlt => no ⟨j x,by simpa [l] using hlt⟩ (hj x)
      simpa only [gh_arg_m,dite_eq_right ge] using values (j x) i (hj x)

private noncomputable def gh_one_m {A : Type u} (a b : A) : Fin 2 → A := Fin.cases a (fun _ => b)
private noncomputable def gh_two_m {A : Type u} (a b c : A) : Fin 3 → A := Fin.cases a (gh_one_m b c)

@[simp] private theorem gh_one_arg_l {A : Type u} (a b : A) (k : Nat) :
    gh_arg_m b (gh_one_m a b) k = if k = 0 then a else b := by
  cases k with
  | zero => rfl
  | succ k => by_cases h : k+1 < 2 <;> simp [gh_arg_m,h,gh_one_m]

@[simp] private theorem gh_two_arg_l {A : Type u} (a b c : A) (k : Nat) :
    gh_arg_m c (gh_two_m a b c) k = if k = 0 then a else if k = 1 then b else c := by
  match k with
  | 0 | 1 => rfl
  | k+2 => by_cases h : k+2 < 3 <;> simp [gh_arg_m,h,gh_two_m,gh_one_m,show ¬ k+2 = 1 by omega]

/-- 可定义类的公式可在集合编码的同构副本上用两个规范槽位解释。 -/
theorem gh_sg_def_source_l {w : SG_set.{u}} (hw : sg_structure.IsOmega w)
    {M : (gh_sg_m hw).world_m} (ext : Extensional M.native_l) {A : SG_set.{u}} (hA : M.defines_d w A)
    {V : Mv_bg_m.{u+1}} (K : V.world_m) (e : K.native_l.Domain → M.native_l.Domain)
    (onto : Function.Surjective e) (mem : ∀ x y, K.native_l.mem x y ↔ M.native_l.mem (e x) (e y)) :
    ∃ (a : K.native_l.Domain) (ψ : Formula 1 2), ψ.FreeClosed ∧ ∀ x : K.native_l.Domain,
      Formula.satisfies ((⟨fun _ => a,fun _ => a⟩ : Env K.native_l 1).push x) ψ ↔ (e x).val ∈ A := by
  obtain_dep ⟨q,b,hq,hb,defn⟩ := hA
  obtain_dep ⟨d,k,φ,closed,holds⟩ := gh_sg_holds_l hw M ext hq
  obtain_dep ⟨a,ea⟩ := onto ⟨b,hb⟩
  let s (i : Fin d) : Term 2 := if k i = 0 then .newest else .bound 1
  refine ⟨a,φ.bind s,(Definitional.Formula.freeClosed_bind_iff_of_closed s (fun i => by
    by_cases h : k i = 0
    · rw [show s i = .newest from ite_eq_left h]
      rfl
    · rw [show s i = .bound 1 from ite_eq_right h]
      rfl) φ).mpr closed,?_⟩
  intro x
  let τ := (⟨fun _ => a,fun _ => a⟩ : Env K.native_l 1).push x
  let η : Env K.native_l d := ⟨fun i => if k i = 0 then x else a,fun _ => a⟩
  have eq : Definitional.Env.substitute τ s = η := by
    apply congrArg (fun t => (⟨t,fun _ => a⟩ : Env K.native_l d))
    funext i
    by_cases h : k i = 0 <;> simp [s,h] <;> rfl
  have val : M.holds_d w q b [(e x).val,b] ↔ Formula.satisfies (image_env_l e η) φ := by
    have eq' := congrArg Subtype.val ea
    have row : List.ofFn (fun i => (gh_one_m (e x) (e a) i).val) = [(e x).val,b] := by
      change [(e x).val,(e a).val] = _
      rw [eq']
    have r := holds (e a) (gh_one_m (e x) (e a))
    rw [row,eq'] at r
    simpa only [η,image_env_l,gh_one_arg_l,apply_ite] using r
  exact ((Formula.satisfies_bind τ s φ).trans (eq ▸ Iff.rfl)).trans
    ((formula_image_l e onto mem φ η).trans
      (val.symm.trans ((defn (e x).val).trans (and_iff_right (e x).property)).symm))

/-- 可定义的一元类在任意集合编码同构副本中都有内部迹。 -/
theorem gh_sg_def_carrier_l {w : SG_set.{u}} (hw : sg_structure.IsOmega w)
    {M : (gh_sg_m hw).world_m} (ext : Extensional M.native_l) {A : SG_set.{u}} (hA : M.defines_d w A)
    {V : Mv_bg_m.{u+1}} (K : V.world_m) (e : K.native_l.Domain → M.native_l.Domain)
    (onto : Function.Surjective e) (mem : ∀ x y, K.native_l.mem x y ↔ M.native_l.mem (e x) (e y)) :
    ∃ D, ∀ x, V.model.mem x D ↔ ∃ t : K.native_l.Domain, t.val = x ∧ (e t).val ∈ A := by
  obtain_dep ⟨a,φ,closed,source⟩ := gh_sg_def_source_l hw ext hA K e onto mem
  let ρ : Env V.model 3 := ⟨fun i => [K.carrier,K.rel,a.val].get i,fun _ => a.val⟩
  let s : Fin 2 → Term 4 := Fin.cases .newest (fun _ => .bound 3)
  let ψ := rr_rel_m kpair_convention_l φ (.bound 1) (.bound 2) s
  have hψ : ψ.FreeClosed := rr_rel_closed_l _ φ closed _ _ _ rfl rfl (Fin.cases rfl (fun _ => rfl))
  let P : UnarySchema 3 := {code := closedₛ[hψ] ψ}
  have read (x : K.native_l.Domain) : P.denote ρ x.val ↔ (e x).val ∈ A := by
    let η := (⟨fun _ => a,fun _ => a⟩ : Env K.native_l 1).push x
    have eq (i : Fin 2) : (s i).eval (ρ.push x.val) = (η.bound i).val :=
      Fin.cases rfl (fun _ => rfl) i
    exact (UnarySchema.read_open ψ hψ ρ x.val).trans
      ((rr_rel_sat_l V.pair_l K.spec.2.1 φ closed η (ρ.push x.val) (.bound 1) (.bound 2) s rfl rfl eq).trans (source x))
  obtain_dep ⟨D,hD⟩ := ZF.separation_exists_d V.zf P ρ K.carrier
  exact ⟨D,fun x => (hD x).trans ⟨fun ⟨hx,hd⟩ => ⟨⟨x,hx⟩,rfl,(read ⟨x,hx⟩).mp hd⟩,
    fun ⟨t,ht,ha⟩ => ht ▸ ⟨t.property,(read t).mpr ha⟩⟩⟩

/-- 二元定义在内部迹上分离出实际隶属关系图。 -/
theorem gh_sg_def_rel_l {w : SG_set.{u}} (hw : sg_structure.IsOmega w)
    {M : (gh_sg_m hw).world_m} (ext : Extensional M.native_l) {R : SG_set.{u}} (hR : M.defines_rel_d w R)
    {V : Mv_bg_m.{u+1}} (K : V.world_m) (e : K.native_l.Domain → M.native_l.Domain)
    (onto : Function.Surjective e) (mem : ∀ x y, K.native_l.mem x y ↔ M.native_l.mem (e x) (e y))
    {D : V.model.Domain} (hD : ∃ x, V.model.mem x D) :
    ∃ c S, Smdl_d V.pair_l c D S ∧ ∀ x y : K.native_l.Domain,
      V.model.mem x.val D → V.model.mem y.val D → (V.model.PairMember V.pair_l x.val y.val S ↔
        (gh_sg_m hw).model.PairMember (gh_sg_m hw).pair_l (e x).val (e y).val R) := by
  obtain_dep ⟨_,q,b,hq,hb,defn⟩ := hR
  obtain_dep ⟨d,k,φ,closed,holds⟩ := gh_sg_holds_l hw M ext hq
  obtain_dep ⟨a,ea⟩ := onto ⟨b,hb⟩
  let ρ : Env V.model 3 := ⟨fun i => [K.carrier,K.rel,a.val].get i,fun _ => a.val⟩
  let s (i : Fin d) : Term 5 := if k i = 0 then .bound 1 else if k i = 1 then .newest else .bound 4
  let ψ := rr_rel_m kpair_convention_l φ (.bound 2) (.bound 3) s
  have hψ : ψ.FreeClosed := rr_rel_closed_l _ φ closed _ _ _ rfl rfl (fun i => by
    by_cases h : k i = 0
    · rw [show s i = .bound 1 from ite_eq_left h]
      rfl
    · by_cases h' : k i = 1
      · rw [show s i = .newest by simp only [s,ite_eq_right h,ite_eq_left h']]
        rfl
      · rw [show s i = .bound 4 by simp only [s,ite_eq_right h,ite_eq_right h']]
        rfl)
  let P : BinarySchema 3 := {code := closedₛ[hψ] ψ}
  have read (x y : K.native_l.Domain) : P.denote ρ x.val y.val ↔
      (gh_sg_m hw).model.PairMember (gh_sg_m hw).pair_l (e x).val (e y).val R := by
    let η : Env K.native_l d := ⟨fun i => if k i = 0 then x else if k i = 1 then y else a,fun _ => a⟩
    let τ := (ρ.push x.val).push y.val
    have eq (i : Fin d) : (s i).eval τ = (η.bound i).val := by
      by_cases h : k i = 0 <;> by_cases h' : k i = 1 <;> simp [s,η,h,h'] <;> rfl
    have pref := (BinarySchema.read_open ψ hψ ρ x.val y.val).trans
      (rr_rel_sat_l V.pair_l K.spec.2.1 φ closed η τ (.bound 2) (.bound 3) s rfl rfl eq)
    have val : M.holds_d w q b [(e x).val,(e y).val,b] ↔ Formula.satisfies (image_env_l e η) φ := by
      have eq' := congrArg Subtype.val ea
      have row : List.ofFn (fun i => (gh_two_m (e x) (e y) (e a) i).val) = [(e x).val,(e y).val,b] := by
        change [(e x).val,(e y).val,(e a).val] = _
        rw [eq']
      have r := holds (e a) (gh_two_m (e x) (e y) (e a))
      rw [row,eq'] at r
      have eq_bound (i : Fin d) : gh_arg_m (e a) (gh_two_m (e x) (e y) (e a)) (k i) =
          e (η.bound i) := by
        change _ = e (if k i = 0 then x else if k i = 1 then y else a)
        rw [gh_two_arg_l]
        by_cases h : k i = 0
        · simp only [ite_eq_left h]
        · by_cases h' : k i = 1
          · simp only [ite_eq_right h,ite_eq_left h']
          · simp only [ite_eq_right h,ite_eq_right h']
      rw [show (⟨fun i => gh_arg_m (e a) (gh_two_m (e x) (e y) (e a)) (k i),fun _ => e a⟩ :
          Env M.native_l d) = image_env_l e η from
          congrArg (fun f => (⟨f,fun _ => e a⟩ : Env M.native_l d)) (funext eq_bound)] at r
      exact r
    exact pref.trans ((formula_image_l e onto mem φ η).trans
      (val.symm.trans ((defn (e x).val (e y).val).trans
        ((and_iff_right (e x).property).trans (and_iff_right (e y).property))).symm))
  obtain_dep ⟨c,S,h,hs⟩ := smdl_exists_l V.pair_l V.zf P ρ hD
  exact ⟨c,S,h,fun x y hx hy => (hs x.val y.val).trans
    ((and_iff_right hx).trans ((and_iff_right hy).trans (read x y)))⟩

theorem gh_sg_realizes_closed_l {w : SG_set.{u}} (hw : sg_structure.IsOmega w)
    {M N : (gh_sg_m hw).world_m} (z : M.zfc_d w) (hM : Gh_family_d (gh_sg_m hw) M.code)
    (hA : M.defines_d w N.carrier) (hR : M.defines_rel_d w N.rel) (hZ : N.zfc_d w) :
    Gh_family_d (gh_sg_m hw) N.code ∧ ∀ P, Mv_ssy_d M.native_l P ↔ Mv_ssy_d N.native_l P := by
  let B := gh_sg_m hw
  obtain_dep ⟨_,sat,count⟩ := gh_family_code_l M hM
  have Z := B.models_l z
  obtain ⟨ω,hω⟩ := ZF.exists_omega (ZFC.models_zf_l Z)
  let V := B.inside_l M z ω hω
  obtain_dep ⟨K,_,_,_,_,e,inj,onto,mem⟩ := GhTruth.gh_countable_copy_l V Z sat count
  obtain_dep ⟨D,hD⟩ := gh_sg_def_carrier_l hw Z.1 hA K e onto mem
  obtain_dep ⟨_,_,_,_,hc⟩ := hA
  have cover (y : N.native_l.Domain) : B.model.mem y.val M.carrier := ((hc _).mp y.property).1
  have ne : ∃ x, V.model.mem x D := by
    obtain ⟨y⟩ := N.native_l.nonempty
    obtain_dep ⟨t,ht⟩ := onto ⟨y.val,cover y⟩
    exact ⟨t.val,(hD _).mpr ⟨t,rfl, (congrArg Subtype.val ht).symm ▸ y.property⟩⟩
  obtain_dep ⟨c,R,hr,edge⟩ := gh_sg_def_rel_l hw Z.1 hR K e onto mem ne
  let Q : V.world_m := ⟨c,D,R,hr⟩
  have place (x : Q.native_l.Domain) : V.model.mem x.val K.carrier := by
    obtain_dep ⟨t,ht,_⟩ := (hD _).mp x.property
    exact ht ▸ t.property
  let i (x : Q.native_l.Domain) : K.native_l.Domain := ⟨x.val,place x⟩
  have image (x : Q.native_l.Domain) : B.model.mem (e (i x)).val N.carrier := by
    obtain_dep ⟨t,ht,h⟩ := (hD _).mp x.property
    exact (show t = i x from Subtype.ext ht) ▸ h
  let j (x : Q.native_l.Domain) : N.native_l.Domain := ⟨(e (i x)).val,image x⟩
  have ji : Function.Injective j := by
    intro x y h
    have eq : e (i x) = e (i y) :=
      Subtype.ext (congrArg (fun a : N.native_l.Domain => a.val) h)
    exact Subtype.ext (congrArg (fun a : K.native_l.Domain => a.val) (inj eq))
  have jo : Function.Surjective j := by
    intro y
    obtain_dep ⟨t,ht⟩ := onto ⟨y.val,cover y⟩
    let x : Q.native_l.Domain := ⟨t.val,(hD _).mpr ⟨t,rfl,(congrArg Subtype.val ht).symm ▸ y.property⟩⟩
    exact ⟨x,Subtype.ext (congrArg (fun a : M.native_l.Domain => a.val) ht)⟩
  have ns := gh_nonstandard_l (ZF.modelsKP V.zf) hω sat
  have sN := gh_mem_sat_l j ji jo (fun x y => edge (i x) (i y) x.property y.property)
    (GhTruth.observer_saturated_l V Z ns Q)
  have nN := gh_enum_of_inj_l N.native_l.nonempty (fun x : N.native_l.Domain =>
    (⟨x.val,cover x⟩ : M.native_l.Domain))
    (fun _ _ h => Subtype.ext (congrArg (fun a : M.native_l.Domain => a.val) h)) count
  have qe x y := edge (i x) (i y) x.property y.property
  have qZ := gh_mem_models_inv_l j ji jo qe (B.models_l hZ)
  exact ⟨⟨N,rfl,hZ,sN,nN⟩,fun P =>
    (gh_coded_ssy_l V ns Q (ZF.modelsKP (ZFC.models_zf_l qZ)) P).symm.trans (gh_mem_ssy_l j jo qe P)⟩

theorem gh_sg_realizability_l {w : SG_set.{u}} (hw : sg_structure.IsOmega w)
    (M N : (gh_sg_m hw).world_m) (z : M.zfc_d w) (hM : Gh_family_d (gh_sg_m hw) M.code)
    (hN : (gh_sg_m hw).realizes_d M N z) :
    (gh_sg_m hw).member_d (Gh_family_d (gh_sg_m hw)) N := by
  have h := (gh_sg_realizes_closed_l hw z hM hN.1 hN.2.1 hN.2.2.1).1
  obtain_dep ⟨f,bij,edges⟩ := gh_sg_bij_l hw (X := N.carrier) (Y := N.carrier) id
    (fun _ _ h => h) (fun x => ⟨x,rfl⟩)
  refine ⟨N,h,f,bij,fun x y a b hx hy => ?_⟩
  obtain ⟨t,rfl,rfl⟩ := (edges x a).mp hx
  obtain ⟨s,rfl,rfl⟩ := (edges y b).mp hy
  exact Iff.rfl

end YesMetaZFC.SetTheory.Multiverse
end _merged_1_DefinedClasses
