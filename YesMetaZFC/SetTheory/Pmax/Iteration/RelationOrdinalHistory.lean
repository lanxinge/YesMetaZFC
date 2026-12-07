import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryRecursionSyntax
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationOrdinalCover

/-! # 全长原关系迭代中的源序数共尾性 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 这个公式比较的是实际模型码读出的内部序数。 -/
set_predicate Il_root_cofinal_d / il_root_cofinal_m (γ Q G z N R i) in M using I, Z.1 :=
  ⟪i ∈ γ →
    ∀ f b C S, It_map_d(G,z,i,f) → esp_entry(i,b,Q) → Smdl_d(b,C,S) →
      ∀ y ∈ C, rr_ord_sat_l(C,S,y) → ∃ a ∈ N, rr_ord_sat_l(N,R,a) ∧
        ∃ a', esp_entry(a,a',f) ∧ esp_entry(y,a',S)⟫

/-- 同一个原关系序数码由该行的 KP 模型解释为其内部序数。 -/
theorem il_ord_native_l {b C S y : M.Domain} (m : Smdl_d I b C S)
    (kp : (smdl_structure_l I (R := S) m.2.1).Models KP) (hy : M.mem y C) :
    Rr_truth_d I C S (KP.ord0_m .newest) (fun _ : Fin 1 => y) ↔
      (smdl_structure_l I (R := S) m.2.1).IsOrdinal ⟨y,hy⟩ := by
  let K := smdl_structure_l I (R := S) m.2.1
  let a : K.Domain := ⟨y,hy⟩
  exact (rr_truth_native_l I m.2.1 (KP.ord0_m .newest)
    (KP.ord0_m_freeClosed _ rfl) (fun _ : Fin 1 => a)).trans (KP.ord0_sat_l kp _ .newest)

/-- 在全序数枝上，从实际表取出零行到任意指定行的箭头。 -/
theorem il_root_map_l {ω γ T Q G z i : M.Domain} (d : It_diagram_d I ω γ T Q G)
    (linear : ∀ j k, M.mem k γ → M.mem j k → Rd_entry_d j k T)
    (hz : ∀ x, ¬ M.mem x z) (zγ : M.mem z γ) (hi : M.mem i γ) : ∃ f, It_map_d G z i f := by
  by_cases e : i = z
  · exact d.map_l Z (e.symm ▸ d.order.refl z zγ)
  have ne : ∃ y, M.mem y i := by
    apply Classical.byContradiction
    intro empty
    exact e (Z.1.eq_of_same_members i z fun x => iff_of_false (fun h => empty ⟨x,h⟩) (hz x))
  exact d.map_l Z (linear z i hi ((d.order.ordinal.mem hi).empty_mem_of_nonempty (ZF.modelsKP Z) ne hz))

/-- 每个大行的内部序数都严格低于一个原根序数的常值像。
    极限先沿原腿回收代表，再在更早的行应用同一个共尾性。 -/
theorem il_diagram_ordinal_cofinal_l {ω α T Q G z κ J V c N R : M.Domain}
    (hw : M.IsOmega ω) (hz : ∀ x, ¬ M.mem x z)
    (d : It_diagram_d I ω α T Q G) (zc : Rd_entry_d z c Q)
    (steps : Il_input_successors_d Z ω α Q G z κ J V) (limits : Il_input_limits_d Z α Q G)
    (linear : ∀ i j, M.mem j α → M.mem i j → Rd_entry_d i j T)
    (κN : M.mem κ N) (jN : M.mem J N)
    (src : Smdl_d I c N R) (kp : (smdl_structure_l I (R := R) src.2.1).Models KP) :
    ∀ i, Il_root_cofinal_d Z α Q G z N R i := by
  have zγ := (d.model_domain z).mpr ⟨c,zc⟩
  let ρ : Env M 6 := ⟨fun n => [α,Q,G,z,N,R].get n,fun _ => z⟩
  let φ : UnarySchema 6 := {
    code := closedₛ il_root_cofinal_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) .newest }
  have sat i : φ.denote ρ i ↔ Il_root_cofinal_d Z α Q G z N R i :=
    readₛ il_root_cofinal_sat_l Z (ρ.push i) ..
  have all : ∀ i, φ.denote ρ i := ZF.mem_ind_l M Z I φ ρ (fun i ih => (sat i).mpr (by
    intro hi f b C T zf bi dst y hy yr
    have mf := d.elementary z i f c N R b C T zf zc bi src dst
    have kpC := mf.native_models_l Z hw src dst kp
    have oy := (il_ord_native_l Z dst kpC hy).mp yr
    have via {k n X S g q x y₀ : M.Domain} (ki : M.mem k i)
        (nk : Rd_entry_d k n Q) (pre : Smdl_d I n X S) (mg : It_map_d G k i g) (zq : It_map_d G z k q)
        (xX : M.mem x X) (ox : (smdl_structure_l I (R := S) pre.2.1).IsOrdinal ⟨x,xX⟩)
        (xy : Rd_entry_d x y₀ g) (lower : y = y₀ ∨ Rd_entry_d y y₀ T) :
        ∃ a, M.mem a N ∧ Rr_truth_d I N R (KP.ord0_m .newest) (fun _ : Fin 1 => a) ∧
          ∃ a', Rd_entry_d a a' f ∧ Rd_entry_d y a' T := by
      have kγ := d.order.ordinal.transitive i hi k ki
      have mq := d.elementary z k q c N R n X S zq zc nk src pre
      have kpX := mq.native_models_l Z hw src pre kp
      have pg := d.elementary k i g n X S b C T mg nk bi pre dst
      obtain_dep ⟨a,an,oa,t,at₀,xt⟩ := (sat k).mp (ih k ki) kγ q n X S zq nk pre x xX
        ((il_ord_native_l Z pre kpX xX).mpr ox)
      obtain_dep ⟨u,uc,tu⟩ := pg.1.1.2.2 t (mq.1.1.output_mem_of_pairMember at₀)
      have ll := (pg.relation_l I Z hw pre dst xy tu).mp xt
      have ou := (il_ord_arrow_l Z hw pre dst pg kpX tu).mp
        ((il_ord_arrow_l Z hw src pre mq kp at₀).mp ((il_ord_native_l Z src kp an).mp oa))
      refine_pack ⟨a,an,oa,u,d.comp z k i q g f zq mg zf a t u at₀ tu,?_⟩
      exact lower.elim (fun e => e.symm ▸ ll) (fun yy =>
        ou.transitive ⟨y₀,pg.1.1.output_mem_of_pairMember xy⟩ ll ⟨y,hy⟩ yy)
    have oi := d.order.ordinal.mem hi
    rcases oi.classify Z.1 with empty | ⟨k,_,ks⟩ | lim
    · have eq := Z.1.eq_of_same_members i z fun x => iff_of_false (empty x) (hz x)
      subst i
      have eb := d.model_function.2 z b c bi zc
      subst b
      obtain ⟨rfl,rfl⟩ := smdl_unique_l I dst src
      obtain_dep ⟨a,oa,ya⟩ := KP.ordinal_successor_l kp oy
      obtain_dep ⟨a',_,aa⟩ := mf.1.1.2.2 a.val a.property
      have e := d.identity z f zf a.val a' aa
      exact_pack ⟨a.val,a.property,(il_ord_native_l Z src kp a.property).mpr oa,a',aa,e ▸ ya.predecessor_mem⟩
    · have hk := d.order.ordinal.transitive i hi k ks.predecessor_mem
      obtain_dep ⟨n,X,S,kn,pre⟩ := d.model_l Z hk
      obtain_dep ⟨q,zq⟩ := il_root_map_l Z d linear hz zγ hk
      obtain_dep ⟨l,ki⟩ := d.map_l Z (linear k i hi ks.predecessor_mem)
      have mq := d.elementary z k q c N R n X S zq zc kn src pre
      have kpX := mq.native_models_l Z hw src pre kp
      obtain_dep ⟨ζ,ζX,kζ⟩ := mq.1.1.2.2 κ κN
      obtain_dep ⟨J',_,jJ⟩ := mq.1.1.2.2 J jN
      obtain_dep ⟨H,_,h⟩ := steps.2 i k hi ks
      have a := h q ζ J' n X S b C T l zq kζ jJ kn pre bi dst ki
      obtain_dep ⟨a,a',oa,aa,lt⟩ := a.ordinal_cofinal_l Z hw pre dst ζX kpX hy oy
      exact via ks.predecessor_mem kn pre ki zq a.property oa aa (.inr lt)
    · obtain_dep ⟨k,ki,g,x,kg,xy⟩ := limits i b C T hi lim bi dst y hy
      obtain_dep ⟨n,X,S,kn,pre⟩ := d.model_l Z (d.order.ordinal.transitive i hi k ki)
      obtain_dep ⟨q,zq⟩ := il_root_map_l Z d linear hz zγ (d.order.ordinal.transitive i hi k ki)
      have mq := d.elementary z k q c N R n X S zq zc kn src pre
      have pg := d.elementary k i g n X S b C T kg kn bi pre dst
      have ox := (il_ord_arrow_l Z hw pre dst pg (mq.native_models_l Z hw src pre kp) xy).mpr oy
      exact via ki kn pre kg zq (pg.1.1.input_mem_of_pairMember xy) ox xy (.inl rfl)))
  exact fun i => (sat i).mp (all i)

end YesMetaZFC.SetTheory.Pmax
