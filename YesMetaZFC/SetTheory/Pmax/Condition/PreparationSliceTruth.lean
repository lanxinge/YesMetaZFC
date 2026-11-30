import YesMetaZFC.SetTheory.Pmax.Hull.SmallCollection
import YesMetaZFC.Model.Forcing.Proper.Hereditary.Atomic
import YesMetaZFC.Model.Forcing.Proper.Generic.Hull
import YesMetaZFC.Model.Forcing.Ground.LocalExtension
import YesMetaZFC.Model.Forcing.Ground.CheckPool

/-! # 在背景扩张中读取原遗传片段的力迫真值 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "I" => kp_pair_l (ZF.modelsKP Z)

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
  obtain ⟨t,ht,_,_⟩ := check_weak_l L k sep ind ((mem b B).mpr hb) x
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
      obtain ⟨r,rw,h⟩ := dense w ((below w p).mpr qp)
      exact ⟨r.val,(below r w).mp rw,(atomEq hs ht r).mp h⟩
  let V (t : L.Domain) (x : F.Domain) := Qval_d M B.val R.val z.val U t.val x.val
  have rd : Name_read_d (B := B) (R := R) (z := z) (U := fun p => U p.val) V := {
    value t ht := by
      obtain ⟨x,hx⟩ := name_value_l (R := R.val) (z := z.val) (U := U) ((atomName t).mp ht)
      exact ⟨⟨x,(get x).mpr ⟨t.val,t.property,hx⟩⟩,hx⟩
    cover x := by
      obtain ⟨t,th,tx⟩ := (get x.val).mp x.property
      exact ⟨⟨t,th⟩,(atomName ⟨t,th⟩).mpr (qval_name_l tx),tx⟩
    unique hx hy := Subtype.ext (qval_unique_l hx hy)
    mem_truth := by
      intro s t x y sx ty
      have mem p := smem_mem_force_l CM hw lim wχ hH src.1 src.2 B R z p s t (qval_name_l sx) (qval_name_l ty)
      refine ⟨fun ⟨p,hp,h⟩ => (qval_mem_forcing_l O Z g sx ty).mp ⟨p.val,hp,(mem p).mp h⟩,fun h => ?_⟩
      obtain ⟨p,hp,h⟩ := (qval_mem_forcing_l O Z g sx ty).mpr h
      obtain ⟨q,rfl⟩ := pick (g.proper p hp).1
      exact ⟨q,hp,(mem q).mpr h⟩
    eq_eval := by
      intro s t x y sx ty
      have hs := qval_name_l sx
      have ht := qval_name_l ty
      refine ⟨regular hs ht,fun ⟨p,hp,h⟩ => ?_,fun h => ?_⟩
      · exact Subtype.ext ((qval_eq_l O Z g sx ty).mp ⟨p.val,hp,(atomEq hs ht p).mp h⟩)
      · obtain ⟨p,hp,h⟩ := (qval_eq_l O Z g sx ty).mpr (congrArg (fun a : F.Domain => a.val) h)
        obtain ⟨q,rfl⟩ := pick (g.proper p hp).1
        exact ⟨q,hp,(atomEq hs ht q).mpr h⟩ }
  exact formula_eval_core_l loc k.1 (mh_h_separation_l CM lim hH src) gen rd
    (rt_model_ext_l (extension_ext_l O Z g) (ng_transitive_l O Z g tr get) ny) φ closed ρ η values

end YesMetaZFC.SetTheory.Pmax
