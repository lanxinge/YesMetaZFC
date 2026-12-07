import YesMetaZFC.SetTheory.InnerModel.Relative.OrderedMinimum
import YesMetaZFC.SetTheory.KP.Finite

/-! # 最小相对构造候选的有界证书 -/
namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project
universe u
variable {M : Structure.{u}}

variable {n : Nat} (φ : Delta0UnarySchema n) (K : M.Models KP) in
set_predicate Ja_order_least0_d / ja_order_least0_m (p:assign[n] S s x W) in M using φ.toUnarySchema, K, K.1 :=
  ⟪pred_sat_l(p,x) ∧ ∃ a ∈ W, ∃ b ∈ W, ∃ U ∈ W, ∃ R ∈ W, ∃ q ∈ W, ∃ V ∈ W, ∃ T ∈ W,
    KP.ord0_sat_l(a) ∧ KP.ord0_sat_l(b) ∧ x ∈ U ∧ kpair0_sat_l(q,U,R) ∧
    rc_matrix_anchor_sat_l[ja_op_s] (rowₛ[S],a,U,V,S) ∧
    rc_matrix_anchor_sat_l[ja_order_op_s] (rowₛ[s],b,q,T,s) ∧
    ∀ y ∈ U, pred_sat_l(p,y) → ¬ rd_entry0_sat_l(y,x,R)⟫

theorem ja_order_least0_delta_l {n d} (φ : Delta0UnarySchema n) (p : Fin n → Term d) (S s x W : Term d) :
    (ja_order_least0_m φ p S s x W).IsDelta0 := by
  refine .conj (φ.delta0.bind_l _) ?_
  iterate 7 apply Formula.IsDelta0.existsMem
  exact .conj (KP.ord0_delta_l _) <| .conj (KP.ord0_delta_l _) <| .conj (.mem ..) <|
    .conj (kpair0_delta_l ..) <| .conj ((rc_value_s ja_op_s).matrix.delta0.bind_l _) <|
    .conj ((rc_value_s ja_order_op_s).matrix.delta0.bind_l _) <|
    .forallMem _ (.imp (φ.delta0.bind_l _) (.neg (rd_entry0_delta_l ..)))

/-- 候选检查和最小性在同一实际层内有界。其余无界对象仅为两份递归证书的共同支撑。 -/
theorem ja_order_least0_iff_l (K : M.Models KP) {n} (φ : Delta0UnarySchema n) (ρ : Env M n) {S s x : M.Domain} :
    Ja_order_least_d φ.toUnarySchema ρ S s x ↔ ∃ W, Ja_order_least0_d φ ρ S s x W := by
  have row (u : M.Domain) : Surface.sp_cons u Fin.elim0 = (fun _ : Fin 1 => u) :=
    funext (Fin.cases rfl (fun i => i.elim0))
  constructor
  · rintro ⟨candidate,a,b,U,R,oa,ob,lev,⟨q,state,tag⟩,xu,min⟩
    obtain_dep ⟨V,v⟩ := ((rc_value_s ja_op_s).sat_l (ja_env_l S) a U).mp lev
    obtain_dep ⟨T,t⟩ := ((rc_value_s ja_order_op_s).sat_l (ja_env_l s) b q).mp state
    have v₀ := (rc_matrix_sat_l K.1 ja_op_s (ja_env_l S) a U V).mp v
    have t₀ := (rc_matrix_sat_l K.1 ja_order_op_s (ja_env_l s) b q T).mp t
    obtain_dep ⟨W,cover⟩ := kp_finite_cover_l K [a,b,U,R,q,V,T]
    exact_pack ⟨W,candidate,a,(cover a (by simp)).2,b,(cover b (by simp)).2,U,(cover U (by simp)).2,
      R,(cover R (by simp)).2,q,(cover q (by simp)).2,V,(cover V (by simp)).2,T,(cover T (by simp)).2,
      oa,ob,xu,tag,by simpa only [row,ja_env_l] using v₀,by simpa only [row,ja_env_l] using t₀,min⟩
  · rintro ⟨W,candidate,a,_,b,_,U,_,R,_,q,_,V,_,T,_,oa,ob,xu,tag,v,t,min⟩
    exact_pack ⟨candidate,a,b,U,R,oa,ob,
      ((rc_value_s ja_op_s).sat_l (ja_env_l S) a U).mpr
        ⟨V,(rc_matrix_sat_l K.1 ja_op_s (ja_env_l S) a U V).mpr (by simpa only [row,ja_env_l] using v)⟩,
      ⟨q,((rc_value_s ja_order_op_s).sat_l (ja_env_l s) b q).mpr
        ⟨T,(rc_matrix_sat_l K.1 ja_order_op_s (ja_env_l s) b q T).mpr (by simpa only [row,ja_env_l] using t)⟩,tag⟩,xu,min⟩

end YesMetaZFC.SetTheory.InnerModel.Relative
