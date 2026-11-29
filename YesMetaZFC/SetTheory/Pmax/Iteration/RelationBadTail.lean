import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryTailInput
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationOrdinalHistory
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationDescentCheck

/-! # 实际坏下降图的极限缩窗及尾史 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- 从小行的实际下降图删除首项。把首项沿极限满覆盖拉回较早行后，
    同一余图就是该行所起真实尾史的严格较小坏窗口。 -/
theorem il_bad_tail_l {ω α γ T Q G z κ₀ J₀ H c X R b Y S f η η' d : M.Domain}
    (hw : M.IsOmega ω) (hz : ∀ x, ¬ M.mem x z) (zw : M.mem z ω)
    (hist : It_diagram_d I ω α T Q G)
    (linear : ∀ i j, M.mem j α → M.mem i j → Rd_entry_d i j T)
    (endα : M.SuccessorOf α γ) (limit : M.IsLimitOrdinal γ)
    (steps : Il_input_successors_d Z ω α Q G z κ₀ J₀ H) (lim : Il_input_limits_d Z α Q G)
    (zc : Rd_entry_d z c Q) (src : Smdl_d I c X R) (γb : Rd_entry_d γ b Q) (dst : Smdl_d I b Y S)
    (root : It_map_d G z γ f) (ηf : Rd_entry_d η η' f)
    (κX : M.mem κ₀ X) (JX : M.mem J₀ X)
    (kp : (smdl_structure_l I (R := R) src.2.1).Models KP)
    (ord : (smdl_structure_l I (R := R) src.2.1).IsOrdinal
      ⟨η,(hist.elementary z γ f c X R b Y S root zc γb src dst).1.1.input_mem_of_pairMember ηf⟩)
    (bad : Il_descent0_d ω Y S η' d) :
    ∃ k a C L q g κ J u ζ y e, M.mem k γ ∧ Rd_entry_d k a Q ∧ Smdl_d I a C L ∧
      It_map_d G z k q ∧ It_map_d G k γ g ∧ Rd_entry_d κ₀ κ q ∧ Rd_entry_d J₀ J q ∧
      Rd_entry_d η u q ∧ Rd_entry_d ζ u L ∧
      Rr_truth_d I C L (KP.ord0_m .newest) (fun _ : Fin 1 => ζ) ∧
      Rd_entry_d ζ y g ∧ Rd_entry_d y η' S ∧ Il_descent0_d ω Y S y e ∧
      ∃ β δ U Q' G' H', M.SuccessorOf β δ ∧ (δ = γ ∨ M.mem δ γ) ∧ δ ≠ z ∧ It_diagram_d I ω β U Q' G' ∧
        (∀ i j, M.mem j β → M.mem i j → Rd_entry_d i j U) ∧
        Il_input_successors_d Z ω β Q' G' z κ J H' ∧ Il_input_limits_d Z β Q' G' ∧
        Rd_entry_d z a Q' ∧ Rd_entry_d δ b Q' ∧ It_map_d G' z δ g := by
  have mf := hist.elementary z γ f c X R b Y S root zc γb src dst
  let K := smdl_structure_l I (R := S) dst.2.1
  let η₁ : K.Domain := ⟨η',mf.1.1.output_mem_of_pairMember ηf⟩
  have oη₁ : K.IsOrdinal η₁ := (il_ord_arrow_l Z hw src dst mf kp ηf).mp ord
  have trans x y w (hx : M.mem x Y) (hy : M.mem y Y) (hw' : M.mem w Y)
      (xη : Rd_entry_d x η' S) (yη : Rd_entry_d y η' S) (wη : Rd_entry_d w η' S)
      (xy : Rd_entry_d x y S) (yw : Rd_entry_d y w S) : Rd_entry_d x w S :=
    oη₁.wellOrder.linear.trans ⟨x,hx⟩ xη ⟨y,hy⟩ yη ⟨w,hw'⟩ wη xy yw
  obtain ⟨y,e,hy,_,yη,down⟩ := il_descent0_drop_l Z hw hz zw bad trans
  obtain ⟨k,kγ,g,ζ,kg,ζy⟩ := lim γ b Y S endα.predecessor_mem limit γb dst y hy
  have kα := hist.order.ordinal.transitive γ endα.predecessor_mem k kγ
  obtain ⟨a,C,L,ka,pre⟩ := hist.model_l Z kα
  obtain ⟨q,zq⟩ := il_root_map_l Z hist linear hz ((hist.model_domain z).mpr ⟨c,zc⟩) kα
  have mq := hist.elementary z k q c X R a C L zq zc ka src pre
  have pg := hist.elementary k γ g a C L b Y S kg ka γb pre dst
  obtain ⟨κ,_,kκ⟩ := mq.1.1.2.2 κ₀ κX
  obtain ⟨J,_,kJ⟩ := mq.1.1.2.2 J₀ JX
  obtain ⟨u,uC,ηq⟩ := mq.1.1.2.2 η (mf.1.1.input_mem_of_pairMember ηf)
  obtain ⟨v,_,uv⟩ := pg.1.1.2.2 u uC
  have eq := mf.1.1.1.2 η v η' (hist.comp z k γ q g f zq kg root η u v ηq uv) ηf
  have low := (pg.relation_l I Z hw pre dst ζy (show Rd_entry_d u η' g from eq ▸ uv)).mpr yη
  have ou := (il_ord_arrow_l Z hw src pre mq kp ηq).mp ord
  have hζ := pg.1.1.input_mem_of_pairMember ζy
  have oζ := ou.mem (show (smdl_structure_l I (R := L) pre.2.1).mem ⟨ζ,hζ⟩ ⟨u,uC⟩ from low)
  have cert := (il_ord_native_l Z pre (mq.native_models_l Z hw src pre kp) hζ).mpr oζ
  obtain ⟨β,δ,U,Q',G',H',endβ,le,later,tail,tailLinear,after,cover,first,last,leg⟩ :=
    il_history_tail_l Z hist linear hz limit.1 endα kγ zq kκ kJ steps lim
  exact ⟨k,a,C,L,q,g,κ,J,u,ζ,y,e,kγ,ka,pre,zq,kg,kκ,kJ,ηq,low,cert,ζy,yη,down,
    β,δ,U,Q',G',H',endβ,le,later,tail,tailLinear,after,cover,(first a).mpr ka,(last b).mpr γb,(leg g).mpr kg⟩

end YesMetaZFC.SetTheory.Pmax
