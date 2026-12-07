import YesMetaZFC.Model.SetTheory.EM.BlueprintQuotient
import YesMetaZFC.SetTheory.InnerModel.Relative.OrdinalWitness
import YesMetaZFC.SetTheory.InnerModel.Relative.SingletonOrdinal
import YesMetaZFC.Model.SetTheory.ProjectTarski

/-! # 相对构造层的存在见证保持原序数支撑 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel Relative Descriptive
universe u v
variable {M : Structure.{u}}

/-- 一个唯一值公式实际编译为原标准项的一个应用节点，子项不变。 -/
private theorem st_schema_app_l (z : M.Models ZF) {ω c X R u C S T D K : M.Domain}
    (hw : M.IsOmega ω) (source : Smem_d (kp_pair_l (ZF.modelsKP z)) c X R)
    (weak : Wsk_d (kp_pair_l (ZF.modelsKP z)) ω c X u C S T D K)
    {nx : Nonempty {x // M.mem x X}} {G : Type v} (seed : G → M.Domain) {n : Nat} (ψ : UnarySchema n)
    (t : Fin n → Wt_term_m G (St_label_m (kp_pair_l (ZF.modelsKP z)) ω T))
    (ρ : Env (rt_model_l X nx) n) (x : (rt_model_l X nx).Domain)
    (values : ∀ i, Wt_eval_d (kp_pair_l (ZF.modelsKP z)) K seed
      (St_realize_m (kp_pair_l (ZF.modelsKP z)) (t i)) (ρ.bound i).val)
    (unique : ∀ y, ψ.denote ρ y ↔ y = x) :
    ∃ l : St_label_m (kp_pair_l (ZF.modelsKP z)) ω T,
      Wt_eval_d (kp_pair_l (ZF.modelsKP z)) K seed
        (St_realize_m (kp_pair_l (ZF.modelsKP z)) (.app l n t)) x.val := by
  let kp := ZF.modelsKP z
  let I := kp_pair_l kp
  let N := smdl_structure_l I (R := R) source.1.2.1
  let φ₀ : Formula 1 (n+1) := pred_m ψ (fun i => .bound i.castSucc) (.bound (Fin.last n))
  let φ : Formula 0 (n+1) := source_core_l φ₀
  have fc := source_core_closed_l φ₀ (pred_m_freeClosed ψ _ _ (fun _ => rfl) rfl)
  obtain_dep ⟨l,arity,same⟩ := st_label_exists_l I z hw weak φ fc
  cases l with
  | mk d η ηc l raw =>
    change d = n at arity
    subst d
    change HEq η φ at same
    cases same
    obtain_dep ⟨a,i,li,code⟩ := raw
    obtain_dep ⟨s,seq⟩ := wt_seq_exists_l I kp (fun j => (ρ.bound j).val)
    have ev (y : N.Domain) : St_pred_d (N := N) φ ρ.free ρ.bound y ↔ ψ.denote ρ y := by
      let τ : Env (rt_model_l X nx) (n+1) := ⟨Fin.lastCases y ρ.bound,ρ.free⟩
      let η : Env N (n+1) := ⟨τ.bound,τ.free⟩
      have bound : (fun i : Fin n => (.bound i.castSucc : Term (n+1)).eval τ) = ρ.bound := by
        funext i
        exact Fin.lastCases_castSucc (motive := fun _ => (rt_model_l X nx).Domain) (last := y) (cast := ρ.bound) i
      have last : (.bound (Fin.last n) : Term (n+1)).eval τ = y :=
        Fin.lastCases_last (motive := fun _ => (rt_model_l X nx).Domain) (last := y) (cast := ρ.bound)
      have params : (⟨fun i : Fin n => (.bound i.castSucc : Term (n+1)).eval τ,τ.free⟩ :
          Env (rt_model_l X nx) n) = ρ := by
        rcases ρ with ⟨p,f⟩
        exact congrArg (fun p => (⟨p,f⟩ : Env (rt_model_l X nx) n)) bound
      exact (source_core_sat_l φ₀ η).trans
        ((smem_formula_l I source nx φ₀ τ).symm.trans (by
          rw [pred_sat_l,params,last]))
    let u₀ : N.Domain := ⟨u,weak.point⟩
    have read : St_unique_d (N := N) φ ρ.free ρ.bound x :=
      ⟨(ev x).mpr ((unique x).mpr rfl),fun y hy => (unique y).mp ((ev y).mp hy)⟩
    have pad := st_pad_self_l u₀ (ρ.bound : Fin n → N.Domain)
    have vx := (code.unique_l I z hw source.1 u₀ x ρ.bound ρ.free seq).mpr (pad.symm ▸ read)
    obtain_dep ⟨p,lp⟩ := I.total l.val s
    obtain_dep ⟨k,hk⟩ := num_exists_l kp n
    have hs := (weak.params s).mpr ⟨k,num_mem_l z.1 hw hk,seq.function_l I kp hk (fun j => (ρ.bound j).property)⟩
    have hp := (weak.domain p).mpr ⟨l.val,l.property,s,hs,lp⟩
    exact_pack ⟨⟨n,φ,ηc,l,a,i,li,code⟩,fun j => (ρ.bound j).val,s,p,values,seq,lp,
      (weak.spec p x.val).mpr ⟨hp,a,i,l.val,s,li,lp,Or.inl vx⟩⟩

variable (z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP z)

/-- 给定取值像中的全部原参数，存在公式有同一项域中的见证。
    新节点只增加基集实数常元；没有增加不可分辨元。 -/
theorem bq_relative_witness_l {ω c X R B C S T D K κ L : M.Domain}
    (hw : M.IsOmega ω) (source : Smem_d I c X R)
    (weak : Wsk_d I ω c X B C S T D K)
    (ωX : M.mem ω X) {nx : Nonempty {x // M.mem x X}}
    (native : (rt_model_l X nx).Models ZF)
    (space : Baire_d (kp_pair_l (ZF.modelsKP native)) (M := rt_model_l X nx)
      (⟨ω,ωX⟩ : (rt_model_l X nx).Domain) ⟨B,weak.point⟩)
    (cover : ∀ x : (rt_model_l X nx).Domain, Op_d (⟨B,weak.point⟩ : (rt_model_l X nx).Domain) x)
    {n} (φ : UnarySchema n) (ρ : Env (rt_model_l X nx) n)
    (t : Fin n → Bq_term_m I ω B κ T L)
    (values : ∀ i, Wt_eval_d I K bp_seed_l (St_realize_m I (t i).val) (ρ.bound i).val)
    (yes : ∃ x, φ.denote ρ x) :
    ∃ x : (rt_model_l X nx).Domain, φ.denote ρ x ∧
      ∃ t : Bq_term_m I ω B κ T L, Wt_eval_d I K bp_seed_l (St_realize_m I t.val) x.val := by
  let N := rt_model_l X nx
  let w : N.Domain := ⟨ω,ωX⟩
  let r : N.Domain := ⟨B,weak.point⟩
  let F := Wt_term_m ({x // M.mem x B} ⊕ {x // M.mem x κ}) (St_label_m I ω T)
  let τ := (ρ.push r).push w
  let V (v : F) (y : N.Domain) := Wt_eval_d I K bp_seed_l (St_realize_m I v) y.val
  obtain_dep ⟨q,b,x,hb,hx,bqx,least⟩ := ja_real_least_l native space cover φ ρ yes
  let empty : Fin 0 → F := Fin.elim0
  let ψ₀ : UnarySchema 0 := { code := closedₛ Formula.isOmega .newest }
  have uniq y : ψ₀.denote (⟨Fin.elim0,ρ.free⟩ : Env N 0) y ↔ y = w := by
    apply (UnarySchema.read_open _ _ (⟨Fin.elim0,ρ.free⟩ : Env N 0) y).trans
    refine (Formula.satisfies_isOmega_iff _ _).trans ⟨fun hy => native.1.eq_of_same_members y w (fun x =>
      ⟨hy.2 w space.1.1 x,space.1.2 y hy.1 x⟩),fun e => e.symm ▸ space.1⟩
  obtain ⟨l₀,wv⟩ := st_schema_app_l z hw source weak bp_seed_l ψ₀ empty ⟨Fin.elim0,ρ.free⟩ w
    (fun i => Fin.elim0 i) uniq
  let wt : F := .app l₀ 0 empty
  let ψB : UnarySchema 1 := { code := closedₛ Formula.isFunctionSpace kpair_convention_l .newest (.bound 1) (.bound 1) }
  let ρB : Env N 1 := ⟨fun _ => w,ρ.free⟩
  have bu y : ψB.denote ρB y ↔ y = r := by
    apply (UnarySchema.read_open _ _ ρB y).trans
    exact (Formula.satisfies_isFunctionSpace_iff (kp_pair_l (ZF.modelsKP native)) native.1 (ρB.push y) ..).trans
      ⟨fun h => native.1.eq_of_same_members y r (fun x => (h x).trans (space.2 x).symm),fun e => e.symm ▸ space.2⟩
  obtain_dep ⟨lB,bv⟩ := st_schema_app_l z hw source weak bp_seed_l ψB (fun _ => wt) ρB r (fun _ => wv) bu
  let bt : F := .app lB 1 (fun _ => wt)
  let p (i : Fin n) : Term (n+2+1) := .bound ⟨i.val+3,by omega⟩
  let ψ : UnarySchema (n+2) := {
    code := closedₛ[ja_real_least_closed_l φ p _ _ _ (fun _ => rfl) rfl rfl rfl] ja_real_least_m φ p (.bound 1) (.bound 2) .newest }
  let args : Fin (n+2) → F := Fin.cases wt (Fin.cases bt fun i => (t i).val)
  have argv : ∀ i, V (args i) (τ.bound i) := Fin.cases wv (Fin.cases bv values)
  obtain_dep ⟨l,qv⟩ := st_schema_app_l z hw source weak bp_seed_l ψ args τ q argv (fun y => readₛ least y)
  let qt : F := .app l (n+2) args
  let rt : F := .gen (.inl ⟨b.val,hb⟩)
  let υ : Env N 4 := ⟨Fin.cases w (Fin.cases r (Fin.cases b (fun _ => q))),ρ.free⟩
  let ts : Fin 4 → F := Fin.cases wt (Fin.cases bt (Fin.cases rt (fun _ => qt)))
  let χ : UnarySchema 4 := { code := closedₛ ja_real_value_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest }
  have xu y : χ.denote υ y ↔ y = x := by
    apply (UnarySchema.read_open _ _ υ y).trans
    exact (ja_real_value_sat_l (kp_pair_l (ZF.modelsKP native)) native.1 (υ.push y) ..).trans
      ⟨fun hy => hy.unique_l native space bqx,fun e => e.symm ▸ bqx⟩
  obtain_dep ⟨l',xv⟩ := st_schema_app_l z hw source weak bp_seed_l χ ts υ x
    (Fin.cases wv (Fin.cases bv (Fin.cases rfl (fun _ => qv)))) xu
  refine ⟨x,hx,⟨.app l' 4 ts,?_⟩,xv⟩
  have app {n : Nat} (l : St_label_m I ω T) (as : Fin n → F)
      (hs : ∀ i, Bp_supported_d I L (as i)) : Bp_supported_d I L (.app l n as) := by
    intro x hx
    simp only [Wt_term_m.ord_support,List.mem_flatten,List.mem_ofFn] at hx
    obtain_dep ⟨a,⟨i,rfl⟩,hx⟩ := hx
    exact hs i x hx
  have zero l : Bp_supported_d I L (.app l 0 empty) := app l empty (fun i => Fin.elim0 i)
  have bs : Bp_supported_d I L bt := app lB (fun _ => wt) (fun _ => zero l₀)
  have qs : Bp_supported_d I L qt := app l args (Fin.cases (zero l₀) (Fin.cases bs (fun i => (t i).property)))
  exact app l' ts (Fin.cases (zero l₀) (Fin.cases bs
    (Fin.cases (fun _ h => (List.not_mem_nil h).elim) (fun _ => qs))))

/-- 单点常元生成基集，最小序数码在一次项应用中给出见证。 -/
theorem bq_singleton_witness_l {ω c X R x B C S T D K κ L : M.Domain}
    (hw : M.IsOmega ω) (source : Smem_d I c X R)
    (weak : Wsk_d I ω c X B C S T D K)
    (single : ∀ y, M.mem y B ↔ y = x) (tr : M.TransitiveSet X)
    {nx : Nonempty {y // M.mem y X}} (native : (rt_model_l X nx).Models ZF)
    (cover : ∀ y : (rt_model_l X nx).Domain, Ob_d (⟨B,weak.point⟩ : (rt_model_l X nx).Domain) y)
    {n} (φ : UnarySchema n) (ρ : Env (rt_model_l X nx) n)
    (t : Fin n → Bq_term_m I ω B κ T L)
    (values : ∀ i, Wt_eval_d I K bp_seed_l (St_realize_m I (t i).val) (ρ.bound i).val)
    (yes : ∃ y, φ.denote ρ y) :
    ∃ y : (rt_model_l X nx).Domain, φ.denote ρ y ∧
      ∃ s : Bq_term_m I ω B κ T L, Wt_eval_d I K bp_seed_l (St_realize_m I s.val) y.val := by
  let N := rt_model_l X nx
  let U : N.Domain := ⟨B,weak.point⟩
  have xB := (single x).mpr rfl
  let a : N.Domain := ⟨x,tr B weak.point x xB⟩
  let F := Wt_term_m ({y // M.mem y B} ⊕ {y // M.mem y κ}) (St_label_m I ω T)
  let at₀ : F := .gen (.inl ⟨x,xB⟩)
  let η : Env N 1 := ⟨fun _ => a,ρ.free⟩
  let χ : UnarySchema 1 := {code := closedₛ pair0_m .newest (.bound 1) (.bound 1)}
  have one (b : N.Domain) : N.mem b U ↔ b = a := (single b.val).trans
    ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  obtain_dep ⟨l,uv⟩ := st_schema_app_l z hw source weak bp_seed_l χ (fun _ => at₀) η U (fun _ => rfl)
    (fun y => readₛ ja_singleton_parameter_l native.1 one ρ.free y)
  obtain_dep ⟨y,hy,pick⟩ := ja_ob_pick_l native (B := U) φ ρ (yes.elim fun v hv => ⟨v,cover v,hv⟩)
  let p (i : Fin n) : Term (n+1+1) := .bound ⟨i.val+2,by omega⟩
  let ψ : UnarySchema (n+1) := {
    code := closedₛ[ja_ob_pick_m_freeClosed φ p _ _ (fun _ => rfl) rfl rfl] ja_ob_pick_m φ p (.bound 1) .newest }
  let ts : Fin (n+1) → F := Fin.cases (.app l 1 (fun _ => at₀)) (fun i => (t i).val)
  have read b : ψ.denote (ρ.push U) b ↔ b = y := by
    apply (UnarySchema.read_open _ _ (ρ.push U) b).trans
    exact (ja_ob_pick_sat_l (kp_pair_l (ZF.modelsKP native)) φ native.1 ((ρ.push U).push b) p (.bound 1) .newest).trans (pick b)
  obtain_dep ⟨m,mv⟩ := st_schema_app_l z hw source weak bp_seed_l ψ ts (ρ.push U) y (Fin.cases uv values) read
  refine ⟨y,hy,⟨.app m (n+1) ts,?_⟩,mv⟩
  intro b hb
  simp only [Wt_term_m.ord_support,List.mem_flatten,List.mem_ofFn] at hb
  obtain_dep ⟨_,⟨i,rfl⟩,hi⟩ := hb
  refine Fin.cases ?_ (fun j hj => (t j).property b hj) i hi
  simp [ts,at₀,Wt_term_m.ord_support]

/-- 字面蓝图标准项商在原相对层中读出全部自由闭合公式。
    存在量词使用前一结论实际生成的新项，等同和子集原子也读取同一关系。 -/
theorem bq_witness_elementary_l
    {ω κ c X R B H J D Cw Sw T Dw K Cf Q S P Tf A F L : M.Domain} {W : Theory}
    (hw : M.IsOmega ω) (ord : M.IsOrdinal κ) (source : Smem_d I c X R)
    (tr : M.TransitiveSet X) (hκX : M.MemberSubset κ X) (hBX : M.MemberSubset B X)
    (weak : Wsk_d I ω c X B Cw Sw T Dw K)
    (family : Mc_family_d (ZF.modelsKP z) ω κ c X B B Cf Q S P Tf J A F)
    (bp : Bp_set_d I ω c X B B H J D) (ind : Mc_indiscernible_d I ω c X B B H) (sub : M.MemberSubset L H)
    {nx : Nonempty {x // M.mem x X}} (native : (rt_model_l X nx).Models W)
    (witness : ∀ {n} (φ : UnarySchema n) (ρ : Env (rt_model_l X nx) n)
      (t : Fin n → Bq_term_m I ω B κ T L),
      (∀ i, Wt_eval_d I K bp_seed_l (St_realize_m I (t i).val) (ρ.bound i).val) →
      (∃ x, φ.denote ρ x) → ∃ x, φ.denote ρ x ∧
        ∃ s : Bq_term_m I ω B κ T L, Wt_eval_d I K bp_seed_l (St_realize_m I s.val) x.val) :
    let ext := smem_ext_l I source.1 source.2 tr z.1
    let Γ := bq_structure_l z hw ord source.1 hκX hBX weak ext family bp ind sub
    let v := bq_realize_l z hw ord source.1 hκX hBX weak ext family bp ind sub
    Γ.Models W ∧ ∀ {n} (φ : Formula 1 n) (_closed : φ.FreeClosed) (ρ : Env Γ n) (τ : Env (rt_model_l X nx) n),
      (∀ i, Wt_value_d I K bp_seed_l (v (ρ.bound i)) (τ.bound i).val) →
      (Formula.satisfies ρ φ ↔ Formula.satisfies τ φ) := by
  let ext := smem_ext_l I source.1 source.2 tr z.1
  let Γ := bq_structure_l z hw ord source.1 hκX hBX weak ext family bp ind sub
  let v := bq_realize_l z hw ord source.1 hκX hBX weak ext family bp ind sub
  let N := rt_model_l X nx
  let V (a : Γ.Domain) (x : N.Domain) := Wt_value_d I K bp_seed_l (v a) x.val
  have seeds (a : {x // M.mem x B} ⊕ {x // M.mem x κ}) : M.mem (bp_seed_l a) X := by
    cases a with
    | inl a => exact hBX _ a.property
    | inr a => exact hκX _ a.property
  have total (a : Γ.Domain) : ∃ x, V a x := by
    obtain_dep ⟨x,hx,ax⟩ := wt_value_total_l I (ZF.modelsKP z) hw weak bp_seed_l seeds (v a)
    exact ⟨⟨x,hx⟩,ax⟩
  have mem {a b : Γ.Domain} {x y : N.Domain} (ax : V a x) (by₀ : V b y) : Γ.mem a b ↔ N.mem x y := by
    refine (bq_member_value_l z hw ord source.1 hκX hBX weak ext family bp ind sub a b).trans ⟨?_,?_⟩
    · rintro ⟨x',y',av,bv,edge⟩
      have ex := wt_value_unique_l I z.1 weak.graph.1 bp_seed_l (v a) av ax
      have ey := wt_value_unique_l I z.1 weak.graph.1 bp_seed_l (v b) bv by₀
      exact show M.mem x.val y.val from ex ▸ ey ▸ ((source.2 _ _).mp edge).2.2
    · exact fun h => ⟨x.val,y.val,ax,by₀,(source.2 _ _).mpr ⟨x.property,y.property,h⟩⟩
  have witnesses {n} (φ : UnarySchema n) (ρ : Env Γ n) (τ : Env N n) (par : ∀ i, V (ρ.bound i) (τ.bound i))
      (yes : ∃ x, φ.denote τ x) : ∃ a x, V a x ∧ φ.denote τ x := by
    obtain_dep ⟨t,rep⟩ := wt_collect_l (fun i => Quotient.exists_rep (ρ.bound i))
    have values i : Wt_eval_d I K bp_seed_l (St_realize_m I (t i).val) (τ.bound i).val :=
      show V (Quotient.mk _ (t i)) (τ.bound i) from (rep i).symm ▸ par i
    obtain_dep ⟨x,hx,s,sx⟩ := witness φ τ t values yes
    exact ⟨Quotient.mk _ s,x,sx,hx⟩
  have elem {n} (φ : Formula 1 n) (closed : φ.FreeClosed) (ρ : Env Γ n) (τ : Env N n)
      (par : ∀ i, V (ρ.bound i) (τ.bound i)) : Formula.satisfies ρ φ ↔ Formula.satisfies τ φ :=
    pc_tarski_l V total mem witnesses φ closed ρ τ par
  refine ⟨⟨⟨?_⟩,?_⟩,@elem⟩
  · intro a b same
    obtain_dep ⟨x,xv⟩ := total a
    obtain_dep ⟨y,yv⟩ := total b
    let ρ : Env Γ 2 := ⟨Fin.cases a (fun _ => b),fun _ => a⟩
    let τ : Env N 2 := ⟨Fin.cases x (fun _ => y),fun _ => x⟩
    let φ := Formula.extensionalEq (.bound 0 : Term 2) (.bound 1)
    have yes : Formula.satisfies ρ φ := (Formula.satisfies_atom_extensionalEq_iff ρ ..).mpr same
    have xy : x = y := (Formula.satisfies_extensionalEq_iff_eq native.1 τ (.bound 0) (.bound 1)).mp
      ((elem φ (by decide) ρ τ (Fin.cases xv (fun _ => yv))).mp yes)
    exact bq_realize_injective_l z hw ord source.1 hκX hBX weak ext family bp ind sub
      ((wt_value_eq_l I z.1 weak.graph.1 bp_seed_l (v a) (v b) xv yv).mpr (congrArg Subtype.val xy))
  · intro φ hφ
    apply (Structure.satisfiesSentence_iff Γ φ).mpr
    intro free
    obtain ⟨x⟩ := N.nonempty
    exact (elem φ.formula φ.freeClosed ⟨Fin.elim0,free⟩ ⟨Fin.elim0,fun _ => x⟩
      (fun i => Fin.elim0 i)).mpr ((Structure.satisfiesSentence_iff N φ).mp (native.2 φ hφ) (fun _ => x))

theorem bq_relative_elementary_l
    {ω κ c X R B H J D Cw Sw T Dw K Cf Q S P Tf A F L : M.Domain}
    (hw : M.IsOmega ω) (ord : M.IsOrdinal κ) (source : Smem_d I c X R)
    (tr : M.TransitiveSet X) (hκX : M.MemberSubset κ X) (hBX : M.MemberSubset B X)
    (weak : Wsk_d I ω c X B Cw Sw T Dw K)
    (family : Mc_family_d (ZF.modelsKP z) ω κ c X B B Cf Q S P Tf J A F)
    (bp : Bp_set_d I ω c X B B H J D) (ind : Mc_indiscernible_d I ω c X B B H) (sub : M.MemberSubset L H)
    (ωX : M.mem ω X) {nx : Nonempty {x // M.mem x X}} (native : (rt_model_l X nx).Models ZF)
    (space : Baire_d (kp_pair_l (ZF.modelsKP native)) (⟨ω,ωX⟩ : (rt_model_l X nx).Domain) ⟨B,weak.point⟩)
    (cover : ∀ x : (rt_model_l X nx).Domain, Op_d (⟨B,weak.point⟩ : (rt_model_l X nx).Domain) x) :
    let ext := smem_ext_l I source.1 source.2 tr z.1
    let Γ := bq_structure_l z hw ord source.1 hκX hBX weak ext family bp ind sub
    let v := bq_realize_l z hw ord source.1 hκX hBX weak ext family bp ind sub
    Γ.Models ZF ∧ ∀ {n} (φ : Formula 1 n) (_closed : φ.FreeClosed) (ρ : Env Γ n) (τ : Env (rt_model_l X nx) n),
      (∀ i, Wt_value_d I K bp_seed_l (v (ρ.bound i)) (τ.bound i).val) →
      (Formula.satisfies ρ φ ↔ Formula.satisfies τ φ) :=
  bq_witness_elementary_l z hw ord source tr hκX hBX weak family bp ind sub native
    (bq_relative_witness_l z hw source weak ωX native space cover)

/-- 单点实数蓝图的标准项商是 ZFC 的全公式初等子结构。 -/
theorem bq_singleton_elementary_l
    {ω κ c X R x B H J D Cw Sw T Dw K Cf Q S P Tf A F L : M.Domain}
    (hw : M.IsOmega ω) (ord : M.IsOrdinal κ) (source : Smem_d I c X R)
    (tr : M.TransitiveSet X) (hκX : M.MemberSubset κ X) (hBX : M.MemberSubset B X)
    (weak : Wsk_d I ω c X B Cw Sw T Dw K)
    (family : Mc_family_d (ZF.modelsKP z) ω κ c X B B Cf Q S P Tf J A F)
    (bp : Bp_set_d I ω c X B B H J D) (ind : Mc_indiscernible_d I ω c X B B H) (sub : M.MemberSubset L H)
    (single : ∀ y, M.mem y B ↔ y = x)
    {nx : Nonempty {x // M.mem x X}} (native : (rt_model_l X nx).Models ZF)
    (cover : ∀ x : (rt_model_l X nx).Domain, Ob_d (⟨B,weak.point⟩ : (rt_model_l X nx).Domain) x) :
    let ext := smem_ext_l I source.1 source.2 tr z.1
    let Γ := bq_structure_l z hw ord source.1 hκX hBX weak ext family bp ind sub
    let v := bq_realize_l z hw ord source.1 hκX hBX weak ext family bp ind sub
    Γ.Models ZFC ∧ ∀ {n} (φ : Formula 1 n) (_closed : φ.FreeClosed) (ρ : Env Γ n) (τ : Env (rt_model_l X nx) n),
      (∀ i, Wt_value_d I K bp_seed_l (v (ρ.bound i)) (τ.bound i).val) →
      (Formula.satisfies ρ φ ↔ Formula.satisfies τ φ) :=
  bq_witness_elementary_l z hw ord source tr hκX hBX weak family bp ind sub
    (ja_ob_zfc_l native ⟨B,weak.point⟩ cover)
    (bq_singleton_witness_l z hw source weak single tr native cover)

end YesMetaZFC.SetTheory.Internal
