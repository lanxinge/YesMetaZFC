import YesMetaZFC.Model.Forcing.Ground.Collapse
import YesMetaZFC.SetTheory.CumulativeFunction

/-! # 检查序数以下的扩张秩层外部可达 -/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.InnerModel
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

/-- 满成员像精确保留旧对象的外部可达性。 -/
theorem image_acc_iff_l (e : M.Domain → N.Domain)
    (ef : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y) {a : M.Domain} :
    Acc N.mem (e a) ↔ Acc M.mem a := by
  constructor
  · intro h
    have pull {y : N.Domain} (hy : Acc N.mem y) : ∀ x, e x = y → Acc M.mem x := by
      induction hy with
      | intro y _ ih =>
        intro x eq
        exact .intro x (fun z zx => ih (e z) (eq ▸ (ef x _).mpr ⟨z,zx,rfl⟩) z rfl)
    exact pull h a rfl
  · intro h
    induction h with
    | intro x _ ih =>
      refine .intro _ (fun y hy => ?_)
      obtain ⟨z,hz,rfl⟩ := (ef x y).mp hy
      exact ih z hz

/-- 序数的完整成员像保留外部可达性。扩张中的新集合用其实际秩归纳。 -/
theorem image_rank_acc_l (z : N.Models ZF) (e : M.Domain → N.Domain)
    (ef : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {α : M.Domain} (ord : Acc M.mem α)
    {X : N.Domain} (rank : V_d (kp_pair_l (ZF.modelsKP z)) (e α) X) : Acc N.mem X := by
  let I := kp_pair_l (ZF.modelsKP z)
  have rows {β : N.Domain} (hβ : Acc N.mem β) : ∀ x, Rk_d I x β → Acc N.mem x := by
    induction hβ with
    | intro β _ ih =>
      intro x hx
      refine .intro _ (fun y hy => ?_)
      obtain ⟨γ,rγ⟩ := ZF.rk_exists_l I z y
      exact ih γ (ZF.rk_member_l I z rγ hx hy) y rγ
  refine .intro _ (fun x hx => ?_)
  obtain ⟨β,rβ⟩ := ZF.rk_exists_l I z x
  exact rows (((image_acc_iff_l e ef).mpr ord).inv ((ZF.rk_mem_l I z rβ rank).mp hx)) x rβ

/-- 地面低秩对象的检查值仍在扩张的同一序数秩界下。 -/
theorem image_rank_member_l (z : M.Models ZF) (Z : N.Models ZF) (e : M.Domain → N.Domain)
    (ei : Function.Injective e)
    (ef : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {α V : M.Domain} (acc : Acc M.mem α) (rV : V_d (kp_pair_l (ZF.modelsKP z)) α V)
    {W : N.Domain} (rank : V_d (kp_pair_l (ZF.modelsKP Z)) (e α) W) :
    ∀ a, M.mem a V → N.mem (e a) W := by
  let I := kp_pair_l (ZF.modelsKP z)
  let J := kp_pair_l (ZF.modelsKP Z)
  have step {α : M.Domain} (acc : Acc M.mem α) :
      ∀ V W, V_d I α V → V_d J (e α) W → ∀ a, M.mem a V → N.mem (e a) W := by
    induction acc with
    | intro α _ ih =>
      intro V W rV rW a ha
      obtain_dep ⟨β,V',βα,r',sub⟩ := (ZF.v_unfold_l I z rV a).mp ha
      have eβα := (image_member_l e ei ef).mpr βα
      obtain ⟨W',w'⟩ := ZF.v_exists_l J Z ((v_ordinal_l J rW).mem eβα)
      apply (ZF.v_unfold_l J Z rW (e a)).mpr
      refine ⟨e β,W',eβα,w',fun x hx => ?_⟩
      obtain ⟨b,hb,rfl⟩ := (ef a x).mp hx
      exact ih β βα V' W' r' w' b (sub b hb)
  exact step acc V W rV rank

/-- 对旧对象而言小强迫或传递包含也反映秩界。反向归纳只读取实际旧成员，
    不把整个扩张秩层视为旧层的像。 -/
theorem image_rank_mem_iff_l (z : M.Models ZF) (Z : N.Models ZF) (e : M.Domain → N.Domain)
    (ei : Function.Injective e)
    (ef : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {α V : M.Domain} (acc : Acc M.mem α) (rV : V_d (kp_pair_l (ZF.modelsKP z)) α V)
    {W : N.Domain} (rank : V_d (kp_pair_l (ZF.modelsKP Z)) (e α) W) (a : M.Domain) :
    N.mem (e a) W ↔ M.mem a V := by
  let I := kp_pair_l (ZF.modelsKP z)
  let J := kp_pair_l (ZF.modelsKP Z)
  have step {α : M.Domain} (h : Acc M.mem α) :
      ∀ V W, V_d I α V → V_d J (e α) W → ∀ a, N.mem (e a) W → M.mem a V := by
    induction h with
    | intro α _ ih =>
      intro V W rV rW a aw
      obtain_dep ⟨ξ,U,ξa,ru,sub⟩ := (ZF.v_unfold_l J Z rW (e a)).mp aw
      obtain ⟨β,βa,rfl⟩ := (ef α ξ).mp ξa
      obtain ⟨T,rT⟩ := ZF.v_exists_l I z ((v_ordinal_l I rV).mem βa)
      exact (ZF.v_unfold_l I z rV a).mpr ⟨β,T,βa,rT,fun b hb =>
        ih β βa T U rT ru b (sub (e b) ((ef a _).mpr ⟨b,hb,rfl⟩))⟩
  exact ⟨step acc V W rV rank a,image_rank_member_l z Z e ei ef acc rV rank a⟩

end YesMetaZFC.Model.Forcing.Internal
