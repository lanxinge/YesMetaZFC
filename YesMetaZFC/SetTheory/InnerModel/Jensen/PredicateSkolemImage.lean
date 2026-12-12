import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSkolemElementary
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaRange
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrdinalSubstitution

/-! # 规范 Skolem 运算沿实际初等图搬运

函数图和值域一起搬运，保证内部有限实参列有完整的像。规范 Skolem 选值
由同一个 Σ₁ 公式解释，其存在式给出闭壳值域所需的反射。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

/-- 从实际值域取界，使函数图的定义域和全部边可以作有界传递。 -/
theorem Spred_s0map_d.function_image_l (k : M.Models KP)
    {c X A R d Y B S j m m' s t : M.Domain}
    (sx : Spred_d (kp_pair_l k) c X A R) (sy : Spred_d (kp_pair_l k) d Y B S)
    (f : Spred_s0map_d (kp_pair_l k) c R d S j sx.1 sy.1)
    (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y) (cl : Rd_closed_d X)
    (mm : Rd_entry_d m m' j) (st : Rd_entry_d s t j)
    (fn : M.IsSetFunctionFromTo (kp_pair_l k) s m X) : M.IsSetFunctionFromTo (kp_pair_l k) t m' Y := by
  let I := kp_pair_l k
  have sX := f.inject.1.input_mem_of_pairMember st
  obtain_dep ⟨E,eX,range⟩ := cl.exists_l k .range sX sX sX
  obtain_dep ⟨D,dY,ed⟩ := f.inject.1.2.2 E eX
  have cert := (fn0_of_function_l k fn).retarget_l (C := E) fun x y xy => (range y).mpr ⟨x,xy⟩
  let ρ (m E s : M.Domain) : Env M 3 := ⟨fun i => [m,E,s].get i,fun _ => s⟩
  let φ := fn0_m (.bound 0 : Term 3) (.bound 1) (.bound 2)
  have read m E s : Formula.satisfies (ρ m E s) φ ↔ Fn0_d m E s := fn0_sat_l k.1 ..
  have law := f.base_l I k sx sy tx ty (p := φ) (fn0_delta_l ..) (fn0_m_freeClosed (.bound 0) (.bound 1) (.bound 2) rfl rfl rfl)
    (ρ m E s) (ρ m' D t) (Fin.cases mm (Fin.cases ed (Fin.cases st (fun l => l.elim0))))
  exact fn0_function_l k (((read m' D t).mp (law.mp ((read m E s).mpr cert))).mono_target_l (ty D dY))

/-- 同一规范选值在图的两侧相符，而且目标的每个这样的返回值都有原像。 -/
theorem Spred_s1map_d.sw_graph_l (Z : M.Models ZF)
    {α β γ δ A X L c R B Y P d S j u u' a a' i i' s s' : M.Domain}
    (oa : M.IsOrdinal α) (hx : Ja_value_d A α X) (ob : M.IsOrdinal β) (hy : Ja_value_d B β Y)
    (og : M.IsOrdinal γ) (hl : Ra_order_value_d A γ X L) (od : M.IsOrdinal δ) (hp : Ra_order_value_d B δ Y P)
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R) (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) d Y B S)
    (f : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) c R d S j sx.1 sy.1)
    (uu : Rd_entry_d u u' j) (aa : Rd_entry_d a a' j) (ii : Rd_entry_d i i' j) (ss : Rd_entry_d s s' j) :
    let k := ZF.modelsKP Z
    (∀ x y, Rd_entry_d x y j → (Ra_sw_val_d k A X L u a i s x ↔ Ra_sw_val_d k B Y P u' a' i' s' y)) ∧
    ∀ y, M.mem y Y → Ra_sw_val_d k B Y P u' a' i' s' y → ∃ x, Rd_entry_d x y j ∧ Ra_sw_val_d k A X L u a i s x := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let I := kp_pair_l k
  let cl {x y} (xy : Rd_entry_d x y j) := f.inject.1.input_mem_of_pairMember xy
  let cr {x y} (xy : Rd_entry_d x y j) := f.inject.1.output_mem_of_pairMember xy
  let ρ : Env (smdl_structure_l I (R := R) sx.1.2.1) 4 :=
    ⟨fun l => [⟨u,cl uu⟩,⟨a,cl aa⟩,⟨i,cl ii⟩,⟨s,cl ss⟩].get l,fun _ => ⟨u,cl uu⟩⟩
  let η : Env (smdl_structure_l I (R := S) sy.1.2.1) 4 :=
    ⟨fun l => [⟨u',cr uu⟩,⟨a',cr aa⟩,⟨i',cr ii⟩,⟨s',cr ss⟩].get l,fun _ => ⟨u',cr uu⟩⟩
  have par : ∀ l, Rd_entry_d (ρ.bound l).val (η.bound l).val j :=
    Fin.cases uu (Fin.cases aa (Fin.cases ii (Fin.cases ss (fun l => l.elim0))))
  have left (x : {z // M.mem z X}) : Formula.satisfies (ρ.push x) pr_skw_m ↔ Ra_sw_val_d k A X L u a i s x.val :=
    pr_skw_read_l Z oa hx og hl sx (fun _ _ => Iff.rfl) (ρ.push x)
  have right (y : {z // M.mem z Y}) : Formula.satisfies (η.push y) pr_skw_m ↔ Ra_sw_val_d k B Y P u' a' i' s' y.val :=
    pr_skw_read_l Z ob hy od hp sy (fun _ _ => Iff.rfl) (η.push y)
  have read x y (xy : Rd_entry_d x y j) :
      Ra_sw_val_d k A X L u a i s x ↔ Ra_sw_val_d k B Y P u' a' i' s' y :=
    (left ⟨x,cl xy⟩).symm.trans
      ((f.source pr_skw_m pr_skw_closed_l pr_skw_sigma1_l (ρ.push ⟨x,cl xy⟩) (η.push ⟨y,cr xy⟩)
        (Fin.cases xy par)).trans (right ⟨y,cr xy⟩))
  refine ⟨read,fun y yY val => ?_⟩
  have ex := f.source (.existsE pr_skw_m) pr_skw_closed_l (.existsE pr_skw_sigma1_l) ρ η par
  obtain_dep ⟨x,hx⟩ := (Formula.satisfies_exists_iff ..).mp
    (ex.mpr ((Formula.satisfies_exists_iff ..).mpr ⟨⟨y,yY⟩,(right ⟨y,yY⟩).mpr val⟩))
  obtain_dep ⟨v,_,xv⟩ := f.inject.1.2.2 x.val x.property
  have src := (left x).mp hx
  have eq := ((read x.val v xv).mp src).unique_l val (ra_order_coherence_l K od hp).2.1
  exact ⟨x.val,eq ▸ xv,src⟩

end YesMetaZFC.SetTheory.InnerModel
