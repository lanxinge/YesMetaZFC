import YesMetaZFC.SetTheory.Pmax.Closure.ChainArchive
import YesMetaZFC.Model.SetTheory.Internal.FiniteRecordBounded

/-! # 原加强档案的有界语义与成员满运输 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {W : Structure.{v}}

theorem cl_height0_delta_l {n} (D ω k : Term n) : (cl_upper_height_m D ω k).IsDelta0 :=
  .conj (.mem ..) (.conj (.mem ..) (.conj (KP.ord0_delta_l ..)
    (.forallMem _ (.imp (KP.ord0_delta_l _) (.iff (.mem ..) (.existsMem _ (co_inj0_delta_l ..)))))))

theorem cl_height0_image_l (K : M.Models KP) (k : W.Models KP) (e : W.Domain → M.Domain)
    (ei : Function.Injective e) (ef : ∀ a y, M.mem y (e a) ↔ ∃ x, W.mem x a ∧ e x = y)
    {D ω κ : W.Domain} : Cl_upper_height_d D ω κ ↔ Cl_upper_height_d (e D) (e ω) (e κ) := by
  let ρ : Env W 3 := ⟨Fin.cases D (Fin.cases ω (fun _ => κ)),fun _ => D⟩
  exact (cl_upper_height_sat_l k ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans
    ((delta0_image_l e ei ef (cl_height0_delta_l ..) ρ).trans (cl_upper_height_sat_l K (image_env_l e ρ) ..))

variable (K : M.Models KP) in
set_predicate Cl_record0_d / cl_record0_m (ω z δ a p v:19) in M using K,K.1 :=
  ⟪Co_strength_check0_d(v) ∧ Formula.satisfies_extensionalEq_iff_eq(v[6] ,z) ∧
    Formula.satisfies_extensionalEq_iff_eq(v[10] ,δ) ∧ Formula.satisfies_extensionalEq_iff_eq(v[17] ,a) ∧
    rd_entry0_sat_l(v[7] ,δ,v[14] ) ∧ ∃ A ∈ v[9] , ∃ D ∈ A, ∃ B ∈ v[9] , ∃ S ∈ B,
      rt_tuple0_sat_l(consₛ(D,consₛ(v[8] ,constₛ(1,v[16] ))),p) ∧
      Co_member0_d(v[9] ,D,S) ∧ Cl_upper_height_d(D,ω,v[7] )⟫

theorem cl_record0_delta_l {n} (ω z δ a p : Term n) (v : Fin 19 → Term n) :
    (cl_record0_m ω z δ a p v).IsDelta0 := by
  refine .conj (co_strength_check0_delta_l ..) (.conj (.atom ..) (.conj (.atom ..) (.conj (.atom ..)
    (.conj (rd_entry0_delta_l ..) ?_))))
  iterate 4 apply Formula.IsDelta0.existsMem
  exact .conj (rt_tuple0_delta_l ..) (.conj (co_member0_delta_l ..) (cl_height0_delta_l ..))

theorem cl_record0_iff_l (K : M.Models KP) {ω z δ a p : M.Domain} {v : Fin 19 → M.Domain} :
    Cl_record0_d ω z δ a p v ↔ Cl_limit_record_d ω z δ a p v := by
  constructor
  · rintro ⟨h,zv,dv,av,edge,_,_,D,_,_,_,S,_,tag,model,height⟩
    exact_pack ⟨h,zv,dv,av,edge,D,S,tag,model,height⟩
  · rintro ⟨h,zv,dv,av,edge,D,S,tag,model,height⟩
    have pair := ((co_member0_iff_l K).mp model).2.1.1
    obtain_dep ⟨A,ha,da⟩ := (kpair_union_l M pair D).mpr (.inl rfl)
    obtain_dep ⟨B,hb,sb⟩ := (kpair_union_l M pair S).mpr (.inr rfl)
    exact_pack ⟨h,zv,dv,av,edge,A,ha,D,da,B,hb,S,sb,tag,model,height⟩

/-- 根模型两坐标受其原配对码界定，整个原档案可沿成员满嵌入双向运输。 -/
theorem cl_limit_record_image_l (K : M.Models KP) (k : W.Models KP)
    (e : W.Domain → M.Domain) (ei : Function.Injective e)
    (full : ∀ a x, M.mem x (e a) ↔ ∃ b, W.mem b a ∧ e b = x)
    {ω z δ a p : W.Domain} {v : Fin 19 → W.Domain} :
    Cl_limit_record_d ω z δ a p v ↔ Cl_limit_record_d (e ω) (e z) (e δ) (e a) (e p) (fun i => e (v i)) := by
  let η : Env W 19 := ⟨v,fun _ => p⟩
  let ρ : Env W 24 := ((((η.push p).push a).push δ).push z).push ω
  let t : Fin 19 → Term 24 := fun i => .bound i.succ.succ.succ.succ.succ
  let φ := cl_record0_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) t
  have source : Formula.satisfies ρ φ ↔ Cl_record0_d ω z δ a p v := cl_record0_sat_l k ρ ..
  have target : Formula.satisfies (image_env_l e ρ) φ ↔
      Cl_record0_d (e ω) (e z) (e δ) (e a) (e p) (fun i => e (v i)) := cl_record0_sat_l K (image_env_l e ρ) ..
  exact (cl_record0_iff_l k).symm.trans (source.symm.trans
    ((delta0_image_l e ei full (cl_record0_delta_l ..) ρ).trans (target.trans (cl_record0_iff_l K))))

theorem cl_tuple_image_l (ext : Extensional M) (wk : Extensional W)
    (e : W.Domain → M.Domain) (ei : Function.Injective e)
    (full : ∀ a x, M.mem x (e a) ↔ ∃ b, W.mem b a ∧ e b = x)
    {n : Nat} {v : Fin (n+1) → W.Domain} {p : W.Domain} :
    Rt_tuple_d v p ↔ Rt_tuple_d (fun i => e (v i)) (e p) := by
  let ρ : Env W (n+1) := ⟨v,fun _ => p⟩
  let t : Fin (n+1) → Term (n+1+1) := fun i => .bound i.succ
  exact (rt_tuple0_sat_l wk (ρ.push p) t .newest).symm.trans
    ((delta0_image_l e ei full (rt_tuple0_delta_l t .newest) (ρ.push p)).trans
      (rt_tuple0_sat_l ext (image_env_l e (ρ.push p)) t .newest))

/-- 只要原配对本身已在工作模型，其两个坐标也有实际原像。 -/
theorem cl_pair_coordinates_l (e : W.Domain → M.Domain)
    (full : ∀ a x, M.mem x (e a) ↔ ∃ b, W.mem b a ∧ e b = x)
    {p : W.Domain} {x y : M.Domain} (tag : KPair_d M (e p) x y) : (∃ a, e a = x) ∧ (∃ b, e b = y) := by
  have own t (ht : t = x ∨ t = y) : ∃ a, e a = t := by
    obtain_dep ⟨w,wp,tw⟩ := (kpair_union_l M tag t).mpr ht
    obtain ⟨u,_,rfl⟩ := (full p w).mp wp
    exact ((full u t).mp tw).imp fun a h => h.2
  exact ⟨own x (.inl rfl),own y (.inr rfl)⟩

/-- 归档元组在模型内时，所有外部读出的坐标都有实际原像。 -/
theorem cl_tuple_coordinates_l (e : W.Domain → M.Domain)
    (full : ∀ a x, M.mem x (e a) ↔ ∃ b, W.mem b a ∧ e b = x)
    {n : Nat} {v : Fin (n+1) → M.Domain} {p : W.Domain} (tag : Rt_tuple_d v (e p)) :
    ∃ w : Fin (n+1) → W.Domain, (fun i => e (w i)) = v := by
  induction n generalizing p with
  | zero =>
    exact ⟨fun _ => p,funext (Fin.cases tag (fun i => Fin.elim0 i))⟩
  | succ n ih =>
    obtain_dep ⟨q,pp,hq⟩ := tag
    obtain_dep ⟨⟨a,ea⟩,⟨b,rfl⟩⟩ := cl_pair_coordinates_l e full pp
    obtain_dep ⟨w,ew⟩ := ih hq
    exact ⟨Fin.cases a w,funext (Fin.cases ea (fun i => congrFun ew i))⟩

/-- 原加强档案全部列和上方载体的成员约束都随成员满包含双向保持。 -/
theorem cl_chain_archive_image_l (K : M.Models KP) (k : W.Models KP)
    (e : W.Domain → M.Domain) (ei : Function.Injective e)
    (full : ∀ a x, M.mem x (e a) ↔ ∃ b, W.mem b a ∧ e b = x)
    {ω z c κ J a q : W.Domain} {v : Fin 19 → W.Domain} :
    Cl_chain_archive_d ω z c κ J a q v ↔
      Cl_chain_archive_d (e ω) (e z) (e c) (e κ) (e J) (e a) (e q) (fun i => e (v i)) := by
  let ρ : Env W 19 := ⟨v,fun _ => q⟩
  let t : Fin 19 → Term 19 := .bound
  have check : Co_strength_check0_d v ↔ Co_strength_check0_d (fun i => e (v i)) :=
    (co_strength_check0_sat_l k ρ t).symm.trans
      ((delta0_image_l e ei full (co_strength_check0_delta_l t) ρ).trans
        (co_strength_check0_sat_l K (image_env_l e ρ) t))
  have shape D : Cl_archive_shape_d D ω z c κ J a v ↔
      Cl_archive_shape_d (e D) (e ω) (e z) (e c) (e κ) (e J) (e a) (fun i => e (v i)) := by
    let η : Env W 26 := (((((((ρ.push a).push J).push κ).push c).push z).push ω).push D)
    let s : Fin 19 → Term 26 := fun i => .bound (i.natAdd 7)
    have delta : (cl_archive_shape_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
        (.bound 6) s).IsDelta0 :=
      .conj (.atom ..) (.conj (.atom ..) (.conj (.atom ..) (.conj (.atom ..) (.conj (.atom ..)
        (.conj (cl_height0_delta_l ..) (rd_entry0_delta_l ..))))))
    exact (cl_archive_shape_sat_l k η (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
      (.bound 6) s).symm.trans ((delta0_image_l e ei full delta η).trans
        (cl_archive_shape_sat_l K (image_env_l e η) (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
          (.bound 5) (.bound 6) s))
  have tuple D : Rt_tuple_d (fun i : Fin 3 => [D,v 18,v 17].get i) q ↔
      Rt_tuple_d (fun i : Fin 3 => [e D,e (v 18),e (v 17)].get i) (e q) := by
    have eq : (fun i : Fin 3 => e ([D,v 18,v 17].get i)) =
        (fun i : Fin 3 => [e D,e (v 18),e (v 17)].get i) :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))
    rw [← eq]
    exact cl_tuple_image_l K.1 k.1 e ei full
  constructor
  · rintro ⟨D,tag,own,cert,sh⟩
    exact ⟨e D,(tuple D).mp tag,fun i => (image_member_l e ei full).mpr (own i),check.mp cert,(shape D).mp sh⟩
  · rintro ⟨D,tag,own,cert,sh⟩
    obtain_dep ⟨w,eq⟩ := cl_tuple_coordinates_l e full tag
    have d : e (w 0) = D := congrFun eq 0
    subst D
    exact ⟨w 0,(tuple _).mpr tag,fun i => (image_member_l e ei full).mp (own i),check.mpr cert,(shape _).mpr sh⟩

/-- 任意目标档案的原上方条件码在源中时，全部列随原上方载体回收。 -/
theorem cl_chain_archive_pull_l (K : M.Models KP) (k : W.Models KP)
    (e : W.Domain → M.Domain) (ei : Function.Injective e)
    (full : ∀ a x, M.mem x (e a) ↔ ∃ b, W.mem b a ∧ e b = x)
    {ω z c κ J a q : W.Domain} {v : Fin 19 → M.Domain}
    (h : Cl_chain_archive_d (e ω) (e z) (e c) (e κ) (e J) (e a) (e q) v) :
    ∃ w, Cl_chain_archive_d ω z c κ J a q w ∧ ∀ i, e (w i) = v i := by
  obtain_dep ⟨D,tag,own,cert,shape⟩ := h
  obtain_dep ⟨r,eq⟩ := cl_tuple_coordinates_l e full tag
  have d : e (r 0) = D := congrFun eq 0
  obtain_dep ⟨w,read⟩ := Classical.axiomOfChoice (fun i => (full (r 0) (v i)).mp (d.symm ▸ own i))
  have h' : Cl_chain_archive_d (e ω) (e z) (e c) (e κ) (e J) (e a) (e q) v :=
    ⟨D,tag,own,cert,shape⟩
  exact ⟨w,(cl_chain_archive_image_l K k e ei full).mpr ((funext fun i => (read i).2).symm ▸ h'),
    fun i => (read i).2⟩

end YesMetaZFC.SetTheory.Pmax
