import YesMetaZFC.SetTheory.Pmax.Condition.PreparationWoodinTrace

/-! # 坏壳与保迹捕获在同一泛型中的矛盾 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Prep LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- 所选主条件下，目标交壳保持原小壳的精确迹，并捕获指定行成员，与坏壳矛盾。 -/
theorem co_woodin_bad_selected_l
    {ω δ η L A R B V N S F i δ' W H X X₀ Y : M.Domain}
    (hw : M.IsOmega ω) (rank : V_d I η A) (lim : M.IsLimitOrdinal η)
    (rankL : V_d I L V) (limL : M.IsLimitOrdinal L) (δL : M.mem δ L)
    (rδ : M.IsRegularCardinal I δ) (rankδ : V_d I δ W) (WH : M.MemberSubset W H)
    (strong : Wd_closed_strength_d Z ω δ L A R B V N S F i δ')
    (ny : Nonempty {a // M.mem a N}) (ZE : (rt_model_l N ny).Models ZF)
    {C U t q h H' X' w k a c τ D p : (rt_model_l N ny).Domain}
    (O : Cond_order_d M C.val U.val C.val) (tC : M.mem t.val C.val)
    (empty : ∀ x, ¬ M.mem x t.val) (wω : w.val = ω) (κδ : M.mem k.val δ) (aκ : M.mem a.val k.val)
    (lift : Co_shell_lift_d strong.transitive ny ZE (H := H') (t := t) O D)
    (xd : M.mem Y D.val) (xy : Co_shell_intersect_d X H'.val Y) (τY : M.mem τ.val Y)
    (seed : ∀ x, M.mem x X → M.mem x H → ∃ y, M.mem y Y ∧ Rd_entry_d x y i)
    (image : Rd_entry_d X₀ X'.val i) (points : ∀ y, M.mem y X'.val ↔ ∃ x, M.mem x X₀ ∧ Rd_entry_d x y i)
    (old : ∀ x, M.mem x X₀ ↔ M.mem x X ∧ M.mem x H)
    (trace : ∀ β, M.mem β k.val → (M.mem β X ↔ M.mem β a.val))
    (closed : Co_trace_shell_d Z X k.val C.val U.val C.val t.val)
    (master : Mstr_d M C.val U.val C.val X p.val)
    (ξ : Env (rt_model_l N ny) 5) (names : ∀ j, Name_d (rt_model_l N ny) C (ξ.bound j))
    (carrier : Ng_name_d (rt_model_l N ny) C H' (ξ.bound 3))
    (shell : Ng_name_d (rt_model_l N ny) C X' h)
    (cat : Forces_d (rt_model_l N ny) C U C co_bad_catalog_s.code.erase ξ t)
    (hit : Mem_force_d (rt_model_l N ny) C U C q h (ξ.bound 0))
    (top : Entry_d (rt_model_l N ny) q t U)
    (cw : Check_d (rt_model_l N ny) t w (ξ.bound 1))
    (ck : Check_d (rt_model_l N ny) t k (ξ.bound 2))
    (ca : Check_d M t.val a.val c.val) (nτ : Name_d M C.val τ.val)
    (row : Entry_d M τ.val t.val (ξ.bound 4).val)
    (pq : Below_d M C.val U.val C.val p.val q.val)
    (pτ : Mem_force_d M C.val U.val C.val p.val c.val τ.val)
    {G : M.Domain → Prop} (g : Generic_d M C.val U.val C.val G) (tg : G t.val) (pg : G p.val) :
    False := by
  let E := rt_model_l N ny
  let G₀ : E.Domain → Prop := fun x => G x.val
  let E₀ := extension_l E ZE C U C G₀
  let tr := strong.transitive
  let O₀ := rt_cond_order_l tr ny (B := C) (R := U) (z := C) O
  let g₀ := rt_generic_l tr ny (B := C) (R := U) (z := C) g
  let Z₀ := preserves_zf_l O₀ ZE g₀
  let J := kp_pair_l (ZF.modelsKP Z₀)
  obtain ⟨η,X₁,T,e,ei,ef,ev,_,Hread,Xread,_,_,bad,vT,αT,TA⟩ :=
    co_woodin_bad_hit_l Z tr ny ZE O ξ names carrier shell cat hit tC top cw ck ca nτ row pq pτ g pg
  obtain ⟨Y₀,H₁,Y₁,v,d,P,b,Q,gy,readH,Yread,vo,count,mem,sub,elem⟩ :=
    lift X Y p xd xy master g tg pg
  have hEq : H₁ = η.bound 3 := Z₀.1.eq_of_same_members _ _ (fun x => (readH x).trans (Hread x).symm)
  have eω : E₀.IsOmega (e w) :=
    image_omega_l (hEN := Z₀.1) e ei ef ZE (internal_foundation_l O₀ ZE g₀)
      (rt_omega_l tr ny Z.1 w (wω.symm ▸ hw))
      (fun A => KP.difference_exists_d (ZF.modelsKP Z₀) A (e w))
  have wEq : v = e w := Z₀.1.eq_of_same_members _ _ (fun x => ⟨vo.2 (e w) eω.1 x,eω.2 v vo.1 x⟩)
  obtain ⟨_,_,_,_,map,_,_⟩ := strong.models
  have inY : E.MemberSubset X' Y₀ := by
    intro y yX
    obtain ⟨x,xX,edge⟩ := (points y.val).mp yX
    obtain ⟨u,uY,edge'⟩ := seed x ((old x).mp xX).1 ((old x).mp xX).2
    have eq := map.1.1.1.2 x u y.val edge' edge
    show M.mem y.val Y₀.val
    exact gy.symm ▸ eq ▸ uY
  have yX (x : E.Domain) (hx : E.mem x Y₀) : M.mem x.val X := ((xy x.val).mp (gy ▸ hx)).1
  obtain ⟨xy₀,αread,trace₀⟩ := co_woodin_trace_value_l CM hw rank lim rankL limL δL rδ rankδ WH
    strong ny ZE empty κδ aκ image inY old yX trace closed.1 O g tg (closed.2 p.val master g pg)
    e ef ev X₁ Y₁ Xread Yread
  have tY : E₀.mem T Y₁ := (Yread T).mpr ⟨τ,(show M.mem τ.val Y₀.val from gy.symm ▸ τY),vT⟩
  have source : Smem_d J d (η.bound 3) P := hEq ▸ mem
  have ex : Sp_hull_ext_d J (e w) (e k) d (η.bound 3) P (η.bound 4) X₁ Y₁ :=
    ⟨hEq ▸ sub.subset,wEq ▸ count,xy₀,trace₀,
      ⟨b,Q,hEq ▸ sub,wEq ▸ elem⟩,⟨T,e a,TA,tY,αread,αT⟩⟩
  exact bad.2.2 d P source ⟨Y₁,ex⟩

end YesMetaZFC.SetTheory.Pmax
