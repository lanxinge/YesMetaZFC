import YesMetaZFC.Model.SetTheory.Internal.HereditaryKP
import YesMetaZFC.SetTheory.Pmax.Hull.HereditaryCollapse
import YesMetaZFC.Model.Forcing.Proper.Hereditary.Atomic
import YesMetaZFC.Model.Forcing.Proper.Generic.Hull
import YesMetaZFC.Model.Forcing.Ground.LocalExtension
import YesMetaZFC.Model.Forcing.Ground.CheckPool
import YesMetaZFC.Model.Forcing.Truth.ClosedTruth
import YesMetaZFC.Model.SetTheory.ProjectReflection

section _merged_0_PreparationSliceTruth
/-! # 在背景扩张中读取原遗传片段的力迫真值 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 原片段的全分离和成员归纳足以构造检查名称。名称和检查图沿实际成员包含读回背景。 -/
theorem co_slice_check_l {ω χ H c S : M.Domain} (hw : M.IsOmega ω)
    (lim : M.IsLimitOrdinal χ) (wχ : M.mem ω χ) (hH : H_d I χ H)
    (src : Smem_d I c H S) {B b : (smdl_structure_l I (R := S) src.1.2.1).Domain}
    (hb : M.mem b.val B.val) (x : (smdl_structure_l I (R := S) src.1.2.1).Domain) :
    ∃ t : (smdl_structure_l I (R := S) src.1.2.1).Domain,
      Check_d (smdl_structure_l I (R := S) src.1.2.1) b x t ∧
      Check_d M b.val x.val t.val ∧ Name_d M B.val t.val := by
  let L := smdl_structure_l I (R := S) src.1.2.1
  let k := mh_h_kp_l CM hw lim wχ hH src
  have tr := ZF.h_transitive_l I Z hH
  have sep : Sep_schema_d L := mh_h_separation_l CM lim hH src
  have mem := smem_member_l I src.1 src.2
  have ind : Mem_ind_d L := by
    intro n φ ρ step a
    let η := (image_env_l (M := L) (N := M) Subtype.val ρ).push H
    let e (i : Fin (n+1)) : Term (n+2) := .bound (Fin.cases 0 (fun k => k.succ.succ) i)
    let ψ : UnarySchema (n+1) := {
      code := closedₛ[⟨⟨rfl,rfl⟩,lr_rel_closed_l _ φ.code.closed _ _ rfl (fun _ => rfl)⟩] .imp (.mem .newest (.bound 1)) (lr_rel_m φ.code.erase (.bound 1) e) }
    have sat (y : M.Domain) : ψ.denote η y ↔ ∀ hy : M.mem y H, φ.denote ρ ⟨y,hy⟩ := by
      apply (UnarySchema.read_open _ _ η y).trans
      refine (Formula.satisfies_imp_iff ..).trans ?_
      rw [Formula.satisfies_mem_iff]
      change (M.mem y H → Formula.satisfies (η.push y) (lr_rel_m φ.code.erase (.bound 1) e)) ↔ _
      exact forall_congr' fun hy =>
        (lr_rel_decode_l I src.1 src.2 tr φ.code.erase φ.code.closed
          (ρ.push ⟨y,hy⟩) (η.push y) (.bound 1) e rfl (Fin.cases rfl (fun _ => rfl))).trans
          (UnarySchema.denote_iff φ ρ ⟨y,hy⟩).symm
    have h := check_ind_l M Z ψ η (fun y ih => (sat y).mpr fun hy => step ⟨y,hy⟩ (fun z zy =>
      (sat z.val).mp (ih z.val ((mem z ⟨y,hy⟩).mp zy)) z.property)) a.val
    exact (sat a.val).mp h a.property
  obtain_dep ⟨t,ht,_,_⟩ := check_weak_l L k sep ind ((mem b B).mpr hb) x
  have inj : Function.Injective (Subtype.val : L.Domain → M.Domain) := fun _ _ h => Subtype.ext h
  have image := image_check_l Subtype.val inj (smem_full_l I src tr) k Z.1 ht
  exact ⟨t,ht,image,check_name_l M (check_range_l M Z) hb image⟩

/-- 遗传片段的名字借背景商求值，量词恰好遍历该片段的名字值。
    原子力迫由遗传小支撑反射，全公式真值只消费片段自身的分离。 -/
theorem co_slice_eval_l {ω χ H c S : M.Domain} (hw : M.IsOmega ω)
    (lim : M.IsLimitOrdinal χ) (wχ : M.mem ω χ) (hH : H_d I χ H)
    (src : Smem_d I c H S) {B R z : (smdl_structure_l I (R := S) src.1.2.1).Domain}
    (O : Cond_order_d M B.val R.val z.val) {U : M.Domain → Prop} (g : Generic_d M B.val R.val z.val U)
    {Y : (extension_l M Z B.val R.val z.val U).Domain}
    (get : ∀ x, (extension_l M Z B.val R.val z.val U).mem x Y ↔ Ng_mem_d M B.val R.val z.val U H x)
    (ny : Nonempty {x // (extension_l M Z B.val R.val z.val U).mem x Y})
    {n} (φ : Formula 1 n) (closed : φ.FreeClosed)
    (ρ : Env (smdl_structure_l I (R := S) src.1.2.1) n) (η : Env (rt_model_l Y ny) n)
    (values : ∀ t : Term n, Qval_d M B.val R.val z.val U (t.eval ρ).val (t.eval η).val) :
    Eval_d (smdl_structure_l I (R := S) src.1.2.1) B R z (fun x => U x.val)
      (Forces_d (smdl_structure_l I (R := S) src.1.2.1) B R z φ ρ) (Formula.satisfies η φ) := by
  let L := smdl_structure_l I (R := S) src.1.2.1
  let E := extension_l M Z B.val R.val z.val U
  let F := rt_model_l Y ny
  let k := mh_h_kp_l CM hw lim wχ hH src
  have tr := ZF.h_transitive_l I Z hH
  have full := smem_full_l I src tr
  have inj : Function.Injective (Subtype.val : L.Domain → M.Domain) := fun _ _ h => Subtype.ext h
  have loc := image_cond_order_reflect_l k Z.1 Subtype.val inj full (Q := B) (T := R) (z := z) O
  have gen := g.ground_pull_l k Z.1 Subtype.val inj full (B := B) (R := R) (z := z)
  have atomName := smem_name_l CM hw lim wχ hH src.1 src.2 B
  have below := smem_below_l I src.1 src.2 tr B R z
  have pick {p : M.Domain} (pp : M.mem p B.val) : ∃ q : L.Domain, q.val = p := ⟨⟨p,tr B.val B.property p pp⟩,rfl⟩
  have atomEq {s t : L.Domain} (hs : Name_d M B.val s.val) (ht : Name_d M B.val t.val) (p : L.Domain) :=
    smem_eq_force_l CM hw lim wχ hH src.1 src.2 B R z p s t hs ht
  have regular {s t : L.Domain} (hs : Name_d M B.val s.val) (ht : Name_d M B.val t.val) :
      Regular_d L B R z (fun p => Eq_force_d L B R z p s t) := by
    have r := regular_eq_l O Z hs ht
    constructor
    · intro p q hp qp h
      exact (atomEq hs ht q).mpr (r.1 p.val q.val ((smem_member_l I src.1 src.2 p B).mp hp)
        ((below q p).mp qp) ((atomEq hs ht p).mp h))
    · intro p hp pn dense
      apply (atomEq hs ht p).mpr (r.2 p.val ((smem_member_l I src.1 src.2 p B).mp hp)
        (fun e => pn (Subtype.ext e)) ?_)
      intro q qp
      obtain ⟨w,rfl⟩ := pick qp.1
      obtain_dep ⟨r,rw,h⟩ := dense w ((below w p).mpr qp)
      exact ⟨r.val,(below r w).mp rw,(atomEq hs ht r).mp h⟩
  let V (t : L.Domain) (x : F.Domain) := Qval_d M B.val R.val z.val U t.val x.val
  have rd : Name_read_d (B := B) (R := R) (z := z) (U := fun p => U p.val) V := {
    value t ht := by
      obtain_dep ⟨x,hx⟩ := name_value_l (R := R.val) (z := z.val) (U := U) ((atomName t).mp ht)
      exact ⟨⟨x,(get x).mpr ⟨t.val,t.property,hx⟩⟩,hx⟩
    cover x := by
      obtain_dep ⟨t,th,tx⟩ := (get x.val).mp x.property
      exact ⟨⟨t,th⟩,(atomName ⟨t,th⟩).mpr (qval_name_l tx),tx⟩
    unique hx hy := Subtype.ext (qval_unique_l hx hy)
    mem_truth := by
      intro s t x y sx ty
      have mem p := smem_mem_force_l CM hw lim wχ hH src.1 src.2 B R z p s t (qval_name_l sx) (qval_name_l ty)
      refine ⟨fun ⟨p,hp,h⟩ => (qval_mem_forcing_l O Z g sx ty).mp ⟨p.val,hp,(mem p).mp h⟩,fun h => ?_⟩
      obtain_dep ⟨p,hp,h⟩ := (qval_mem_forcing_l O Z g sx ty).mpr h
      obtain ⟨q,rfl⟩ := pick (g.proper p hp).1
      exact ⟨q,hp,(mem q).mpr h⟩
    eq_eval := by
      intro s t x y sx ty
      have hs := qval_name_l sx
      have ht := qval_name_l ty
      refine ⟨regular hs ht,fun ⟨p,hp,h⟩ => ?_,fun h => ?_⟩
      · exact Subtype.ext ((qval_eq_l O Z g sx ty).mp ⟨p.val,hp,(atomEq hs ht p).mp h⟩)
      · obtain_dep ⟨p,hp,h⟩ := (qval_eq_l O Z g sx ty).mpr (congrArg (fun a : F.Domain => a.val) h)
        obtain ⟨q,rfl⟩ := pick (g.proper p hp).1
        exact ⟨q,hp,(atomEq hs ht q).mpr h⟩ }
  exact formula_eval_core_l loc k.1 (mh_h_separation_l CM lim hH src) gen rd
    (rt_model_ext_l (extension_ext_l O Z g) (ng_transitive_l O Z g tr get) ny) φ closed ρ η values

end YesMetaZFC.SetTheory.Pmax
end _merged_0_PreparationSliceTruth

section _merged_1_PreparationSliceForce
/-! # 背景的相对化力迫进入原遗传片段 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 在外部可枚举的背景下，每个条件以下都能实际检验片段的原力迫。
    反例加强后，在同一背景泛型中比较相对化真值与片段的名称求值。 -/
theorem co_slice_countable_force_l (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    {ω χ H c S : M.Domain} (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal χ)
    (wχ : M.mem ω χ) (hH : H_d I χ H) (src : Smem_d I c H S)
    {B R z p : (smdl_structure_l I (R := S) src.1.2.1).Domain}
    (O : Cond_order_d M B.val R.val z.val) (hp : M.mem p.val B.val) (hz : p.val ≠ z.val)
    {μ : M.Domain} (name : Ng_name_d M B.val H μ) {n} (φ : Formula 1 n) (closed : φ.FreeClosed)
    (ρ : Env (smdl_structure_l I (R := S) src.1.2.1) n)
    (names : ∀ t : Term n, Name_d M B.val (t.eval ρ).val)
    (force : Forces_d M B.val R.val z.val (lr_rel_m φ (.bound 0) (fun i => .bound i.succ))
      ⟨Fin.cases μ (fun i => (ρ.bound i).val),fun _ => μ⟩ p.val) :
    Forces_d (smdl_structure_l I (R := S) src.1.2.1) B R z φ ρ p := by
  let L := smdl_structure_l I (R := S) src.1.2.1
  let k := mh_h_kp_l CM hw lim wχ hH src
  let P := Forces_d L B R z φ ρ
  have tr := ZF.h_transitive_l I Z hH
  have mem := smem_member_l I src.1 src.2
  have full := smem_full_l I src tr
  have inj : Function.Injective (Subtype.val : L.Domain → M.Domain) := fun _ _ h => Subtype.ext h
  have realized {U} (g : Generic_d M B.val R.val z.val U) (pu : U p.val) :
      Regular_d L B R z P ∧ ∃ s : L.Domain, U s.val ∧ P s := by
    let E := extension_l M Z B.val R.val z.val U
    obtain_dep ⟨Y,hY⟩ := name_value_l (R := R.val) (z := z.val) (U := U) name.1
    have get := ng_value_l O Z g name hY
    have value (x : L.Domain) (h : Name_d M B.val x.val) :
        ∃ y : {a : E.Domain // E.mem a Y}, Qval_d M B.val R.val z.val U x.val y.val := by
      obtain_dep ⟨a,ha⟩ := name_value_l (R := R.val) (z := z.val) (U := U) h
      exact ⟨⟨a,(get a).mpr ⟨x.val,x.property,ha⟩⟩,ha⟩
    obtain_dep ⟨a,ha⟩ := Classical.axiomOfChoice (fun i => value (ρ.bound i) (names (.bound i)))
    obtain_dep ⟨b,hb⟩ := Classical.axiomOfChoice (fun i => value (ρ.free i) (names (.free i)))
    let ny : Nonempty {x : E.Domain // E.mem x Y} := ⟨b 0⟩
    let η : Env (rt_model_l (M := E) Y ny) n := ⟨a,b⟩
    let ξ : Env E (n+1) := ⟨Fin.cases Y (fun i => (a i).val),fun _ => Y⟩
    have val (t : Term n) : Qval_d M B.val R.val z.val U (t.eval ρ).val (t.eval η).val := by
      cases t with
      | bound i => exact ha i
      | free i => exact hb i
    have hξ := (forcing_closed_truth_l Z O g _ (lr_rel_closed_l φ closed _ _ rfl (fun _ => rfl))
      _ ξ (Fin.cases hY ha)).mp ⟨p.val,pu,force⟩
    have sat := (sc_relative_sat_l (ng_transitive_l O Z g tr get) ny φ closed η ξ (.bound 0)
      (fun i => .bound i.succ) rfl (fun _ => rfl)).mp hξ
    have e := co_slice_eval_l CM hw lim wχ hH src O g get ny φ closed ρ η val
    exact ⟨e.1,e.2.mpr sat⟩
  obtain_dep ⟨U,g,pu⟩ := internal_generic_l O enum onto hp hz
  apply Classical.byContradiction
  intro no
  have r := (realized g pu).1
  obtain_dep ⟨q,qp,neg⟩ := regular_neg_witness_l r ((mem p B).mpr hp) (fun h => hz (congrArg Subtype.val h)) no
  have below := smem_below_l I src.1 src.2 tr B R z
  have q₀ := (below q p).mp qp
  obtain_dep ⟨G,g,qG⟩ := internal_generic_l O enum onto q₀.1 q₀.2.1
  obtain_dep ⟨_,s,sG,hs⟩ := realized g (g.upward q.val p.val qG hp q₀.2.2)
  have loc := g.ground_pull_l k Z.1 Subtype.val inj full (B := B) (R := R) (z := z)
  obtain_dep ⟨u,uG,uq,us⟩ := loc.directed q s qG sG
  have u₀ := loc.proper u uG
  exact neg u ⟨u₀.1,u₀.2,uq⟩ (r.1 s u (loc.proper s sG).1 ⟨u₀.1,u₀.2,us⟩ hs)

/-- 任意背景中，把对整份遗传名称值域的相对化力迫写成原片段自身的力迫。
    可数反射只用于检验该力迫公式，反射后仍使用对应的整份背景名称值域。 -/
theorem co_slice_force_l {ω χ H c S : M.Domain} (hw : M.IsOmega ω)
    (lim : M.IsLimitOrdinal χ) (wχ : M.mem ω χ) (hH : H_d I χ H) (src : Smem_d I c H S)
    {B R z p : (smdl_structure_l I (R := S) src.1.2.1).Domain}
    (O : Cond_order_d M B.val R.val z.val) (hp : M.mem p.val B.val) (hz : p.val ≠ z.val)
    {μ : M.Domain} (name : Ng_name_d M B.val H μ) {n} (φ : Formula 1 n) (closed : φ.FreeClosed)
    (ρ : Env (smdl_structure_l I (R := S) src.1.2.1) n)
    (names : ∀ i, Name_d M B.val (ρ.bound i).val)
    (force : Forces_d M B.val R.val z.val (lr_rel_m φ (.bound 0) (fun i => .bound i.succ))
      ⟨Fin.cases μ (fun i => (ρ.bound i).val),fun _ => μ⟩ p.val) :
    Forces_d (smdl_structure_l I (R := S) src.1.2.1) B R z φ ρ p := by
  let L := smdl_structure_l I (R := S) src.1.2.1
  let a (i : Fin 8) : Term (8+n) := .bound (i.castAdd n)
  let b (i : Fin n) : Term (8+n) := .bound (i.natAdd 8)
  let τ : Env M (8+n) := ⟨Fin.addCases (fun i => [ω,χ,H,B.val,R.val,z.val,p.val,μ].get i)
    (fun i => (ρ.bound i).val),fun _ => μ⟩
  let ψ := lr_rel_m φ (.bound 0) (fun i => .bound i.succ)
  have ψc : ψ.FreeClosed := by balance [lr_rel_closed_l, Eq.refl]
  let s (i : Fin 4) : Term (4+n) := .bound (i.castAdd n)
  let t (i : Fin n) : Term (4+n) := .bound (i.natAdd 4)
  let θ := force_at_m φ t (s 0) (s 1) (s 2) (s 3)
  have θc : θ.FreeClosed := by balance [force_at_closed_l, Eq.refl]
  let u : Fin (4+n) → Term (8+n) := Fin.addCases (fun i => a ⟨i.val+3,by omega⟩) b
  have uc i : (u i).freeSupport = [] := Fin.addCases
    (motive := fun j => (u j).freeSupport = [])
    (fun j => by simp only [u,Fin.addCases_left]; rfl) (fun j => by simp only [u,Fin.addCases_right]; rfl) i
  let Φ := lr_rel_m θ (a 2) u
  have Φc : Φ.FreeClosed := lr_rel_closed_l θ θc (a 2) u rfl uc
  obtain_dep ⟨N,ne,th,η,move,enum,onto⟩ := FirstOrderSemantics.countable_env_l M CM.1 τ
  have nn := (th ZFC).mpr CM
  let zn := ZFC.models_zf_l nn
  let in₀ := kp_pair_l (ZF.modelsKP zn)
  let w := (a 0).eval η
  let χ' := (a 1).eval η
  let H' := (a 2).eval η
  let Q := (a 3).eval η
  let T := (a 4).eval η
  let z' := (a 5).eval η
  let p' := (a 6).eval η
  let μ' := (a 7).eval η
  have entry {A B : Term (8+n)} (ac : A.freeSupport = []) (bc : B.freeSupport = [])
      (h : M.mem (A.eval τ) (B.eval τ)) : N.mem (A.eval η) (B.eval η) :=
    (Formula.satisfies_mem_iff η _ _).mp ((move (.mem A B) ⟨ac,bc⟩).mp ((Formula.satisfies_mem_iff τ _ _).mpr h))
  have head (i : Fin 8) : (a i).eval τ = [ω,χ,H,B.val,R.val,z.val,p.val,μ].get i := by
    simp only [a,Term.eval_bound,τ,Fin.addCases_left]
  have tail (i : Fin n) : (b i).eval τ = (ρ.bound i).val := by
    simp only [b,Term.eval_bound,τ,Fin.addCases_right]
  have h0 : (a 0).eval τ = ω := (head 0).trans rfl
  have h1 : (a 1).eval τ = χ := (head 1).trans rfl
  have h2 : (a 2).eval τ = H := (head 2).trans rfl
  have h3 : (a 3).eval τ = B.val := (head 3).trans rfl
  have h4 : (a 4).eval τ = R.val := (head 4).trans rfl
  have h5 : (a 5).eval τ = z.val := (head 5).trans rfl
  have h6 : (a 6).eval τ = p.val := (head 6).trans rfl
  have h7 : (a 7).eval τ = μ := (head 7).trans rfl
  have wO : N.IsOmega w := (Formula.satisfies_isOmega_iff η _).mp
    ((move (Formula.isOmega (a 0)) (Formula.isOmega_freeClosed _ rfl)).mp
      ((Formula.satisfies_isOmega_iff τ _).mpr (h0.symm ▸ hw)))
  have lχ : N.IsLimitOrdinal χ' := (KP.limit0_sat_l (ZF.modelsKP zn) η _).mp
    ((move (KP.limit0_m (a 1)) (KP.limit0_m_freeClosed _ rfl)).mp
      ((KP.limit0_sat_l (ZF.modelsKP Z) τ _).mpr (h1.symm ▸ lim)))
  have hχ : H_d in₀ χ' H' := (h_sat_l in₀ ne η _ _).mp
    ((move (h_m (a 1) (a 2)) (h_m_freeClosed _ _ rfl rfl)).mp
      ((h_sat_l I Z.1 τ _ _).mpr (by simpa only [h1,h2] using hH)))
  have qH : N.mem Q H' := entry (A := a 3) (B := a 2) rfl rfl (by simpa only [h3,h2] using B.property)
  have tH : N.mem T H' := entry (A := a 4) (B := a 2) rfl rfl (by simpa only [h4,h2] using R.property)
  have zH : N.mem z' H' := entry (A := a 5) (B := a 2) rfl rfl (by simpa only [h5,h2] using z.property)
  have pH : N.mem p' H' := entry (A := a 6) (B := a 2) rfl rfl (by simpa only [h6,h2] using p.property)
  have nz : p' ≠ z' := by
    intro h
    have e := move (Formula.extensionalEq (a 6) (a 5)) ((Formula.extensionalEq_freeClosed_iff ..).mpr ⟨rfl,rfl⟩)
    exact hz (by simpa only [h6,h5] using ((Formula.satisfies_extensionalEq_iff_eq Z.1 τ _ _).mp
      (e.mpr ((Formula.satisfies_extensionalEq_iff_eq ne η _ _).mpr h))))
  have no : Cond_order_d N Q T z' := (cond_order_sat_l ne η _ _ _).mp
    ((move (cond_order_m (a 3) (a 4) (a 5)) (cond_order_m_freeClosed _ _ _ rfl rfl rfl)).mp
      ((cond_order_sat_l Z.1 τ _ _ _).mpr (by simpa only [h3,h4,h5] using O)))
  have nm : Ng_name_d N Q H' μ' := (ng_name_sat_l N ne η _ _ _).mp
    ((move (ng_name_m (a 3) (a 2) (a 7)) (ng_name_m_freeClosed _ _ _ rfl rfl rfl)).mp
      ((ng_name_sat_l M Z.1 τ _ _ _).mpr (by simpa only [h3,h2,h7] using name)))
  have nnames i : Name_d N Q ((b i).eval η) := (name_sat_l N ne η _ _).mp
    ((move (name_m (a 3) (b i)) (name_m_freeClosed _ _ rfl rfl)).mp
      ((name_sat_l M Z.1 τ _ _).mpr (by simpa only [h3,tail] using names i)))
  let f : Fin (n+1) → Term (8+n) := Fin.cases (a 7) b
  have nf : Forces_d N Q T z' ψ ⟨Fin.cases μ' (fun i => (b i).eval η),fun _ => μ'⟩ p' := by
    have eval {D : Structure.{u}} (σ : Env D (8+n)) :
        (fun i => (f i).eval σ) = Fin.cases ((a 7).eval σ) (fun i => (b i).eval σ) :=
      funext (Fin.cases rfl (fun _ => rfl))
    have read := force_at_anchor_sat_l Z.1 ψ ψc τ f (a 3) (a 4) (a 5) (a 6) (a 7)
    have forc := read.mpr (by simpa only [eval,h3,h4,h5,h6,h7,tail] using force)
    have closedf : ∀ i, (f i).freeSupport = [] := Fin.cases rfl (fun _ => rfl)
    have moved := (move _ (force_at_closed_l _ _ _ _ _ _ ψc closedf rfl rfl rfl rfl)).mp forc
    simpa only [eval,Q,T,z',p',μ'] using
      (force_at_anchor_sat_l ne ψ ψc η f (a 3) (a 4) (a 5) (a 6) (a 7)).mp moved
  obtain_dep ⟨c',S',sn⟩ := smdl_membership_l in₀ zn ⟨Q,qH⟩
  let src' : Smem_d in₀ c' H' S' := sn
  let L' := smdl_structure_l in₀ (R := S') src'.1.2.1
  let q : L'.Domain := ⟨Q,qH⟩
  let r : L'.Domain := ⟨T,tH⟩
  let v : L'.Domain := ⟨z',zH⟩
  let h : L'.Domain := ⟨p',pH⟩
  have ww : N.mem w χ' := entry (A := a 0) (B := a 1) rfl rfl (by simpa only [h0,h1] using wχ)
  have k' := mh_h_kp_l nn wO lχ ww hχ src'
  obtain_dep ⟨e,he⟩ := KP.exists_empty k'
  have en := (smem_name_l nn wO lχ ww hχ src'.1 src'.2 q e).mp
    (name_empty_l L' (KP.exists_pair k') q e he)
  let σ : Env L' n := ⟨fun i => ⟨(b i).eval η,
    entry (A := b i) (B := a 2) rfl rfl (by simpa only [h2,tail] using (ρ.bound i).property)⟩,fun _ => e⟩
  have nf' := co_slice_countable_force_l nn enum onto wO lχ ww hχ src' (B := q) (R := r) (z := v) (p := h)
    no (entry (A := a 6) (B := a 3) rfl rfl (by simpa only [h6,h3] using hp)) nz nm φ closed σ
    (fun j => match j with | .bound i => nnames i | .free _ => en) nf
  let ζ : Env L' (4+n) := ⟨Fin.addCases (fun i => [q,r,v,h].get i) σ.bound,fun _ => e⟩
  have ev (i : Fin (4+n)) : (u i).eval η = (ζ.bound i).val := Fin.addCases
    (motive := fun i => (u i).eval η = (ζ.bound i).val)
    (fun j => by simp only [u,ζ,Fin.addCases_left]; exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (fun i => Fin.elim0 i)))) j)
    (fun j => by simp only [u,ζ,Fin.addCases_right]; rfl) i
  have yes : Formula.satisfies η Φ := (lr_rel_decode_l in₀ src'.1 src'.2 (ZF.h_transitive_l in₀ zn hχ)
    θ θc ζ η (a 2) u rfl ev).mpr ((force_at_anchor_sat_l k'.1 φ closed ζ t (s 0) (s 1) (s 2) (s 3) (s 0)).mpr
      (by
        simp only [s,t,ζ,Term.eval_bound,Fin.addCases_left,Fin.addCases_right]
        change Forces_d L' q r v φ ⟨σ.bound,fun _ => q⟩ h
        exact (forces_env_l k'.1 φ closed σ ⟨σ.bound,fun _ => q⟩ (fun _ => rfl) h).mp nf'))
  let ρ₀ : Env L (4+n) := ⟨Fin.addCases (fun i => [B,R,z,p].get i) ρ.bound,fun _ => B⟩
  have ev₀ (i : Fin (4+n)) : (u i).eval τ = (ρ₀.bound i).val := Fin.addCases
    (motive := fun i => (u i).eval τ = (ρ₀.bound i).val)
    (fun j => by simp only [u,ρ₀,Fin.addCases_left,head]; exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (fun i => Fin.elim0 i)))) j)
    (fun j => by simp only [u,ρ₀,Fin.addCases_right,tail]) i
  have k := mh_h_kp_l CM hw lim wχ hH src
  have read := (lr_rel_decode_l I src.1 src.2 (ZF.h_transitive_l I Z hH) θ θc ρ₀ τ (a 2) u h2 ev₀).mp
    ((move Φ Φc).mpr yes)
  apply (forces_env_l k.1 φ closed ⟨ρ.bound,fun _ => B⟩ ρ (fun _ => rfl) p).mp
  have h := (force_at_anchor_sat_l k.1 φ closed ρ₀ t (s 0) (s 1) (s 2) (s 3) (s 0)).mp read
  simp only [s,t,ρ₀,Term.eval_bound,Fin.addCases_left,Fin.addCases_right] at h
  exact h

end YesMetaZFC.SetTheory.Pmax
end _merged_1_PreparationSliceForce
