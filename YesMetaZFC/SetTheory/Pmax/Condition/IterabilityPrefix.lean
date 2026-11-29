import YesMetaZFC.SetTheory.Pmax.Condition.HistoryIterability
import YesMetaZFC.SetTheory.Pmax.Iteration.LimitExternalWellFounded
import YesMetaZFC.SetTheory.Card.Properties.SuccessorRegularity

/-! # 第一不可数末行的失败产生一份原可数前缀 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l K

/-- 在指定序数处限制原阶段、模型、箭头及滤子四张表。 -/
theorem il_input_prefix_l {ω α β T Q G z c κ J H : M.Domain}
    (diag : It_diagram_d I ω α T Q G) (linear : ∀ i j, M.mem j α → M.mem i j → Rd_entry_d i j T)
    (root : Rd_entry_d z c Q) (steps : Il_input_successors_d Z ω α Q G z κ J H)
    (limits : Il_input_limits_d Z α Q G) (ord : M.IsOrdinal β) (sub : M.MemberSubset β α) (zβ : M.mem z β) :
    ∃ T' Q' G' H', It_diagram_d I ω β T' Q' G' ∧
      (∀ i j, M.mem j β → M.mem i j → Rd_entry_d i j T') ∧ Rd_entry_d z c Q' ∧
      Il_input_successors_d Z ω β Q' G' z κ J H' ∧ Il_input_limits_d Z β Q' G' ∧
      (∀ i b, Rd_entry_d i b Q' ↔ M.mem i β ∧ Rd_entry_d i b Q) ∧
      (∀ i j f, It_map_d G' i j f ↔ M.mem j β ∧ It_map_d G i j f) ∧
      (∀ i h, Rd_entry_d i h H' ↔ M.mem i β ∧ Rd_entry_d i h H) := by
  obtain ⟨T',order,inc,tt⟩ := il_order_prefix_l Z diag.order ord sub
  obtain ⟨Q',G',pre,_,_,qq,gg⟩ := il_diagram_prefix_l Z diag sub order inc tt
  obtain ⟨H',rel,hh⟩ := ZF.exists_restriction Z I H β
  have hf : M.IsSetFunction I H' := ⟨rel,fun i a b ia ib => steps.1.2 i a b ((hh i a).mp ia).2 ((hh i b).mp ib).2⟩
  refine ⟨T',Q',G',H',pre,fun i j jβ ij => (tt i j).mpr ⟨linear i j (sub j jβ) ij,jβ⟩,
    (qq z c).mpr ⟨zβ,root⟩,⟨hf,?_⟩,?_,qq,gg,hh⟩
  · intro j k jβ sj
    obtain ⟨u,ju,read⟩ := steps.2 j k (sub j jβ) sj
    exact ⟨u,(hh j u).mpr ⟨jβ,ju⟩,fun p a B b X R d Y S f zp kpa jpb kb src jd dst kf =>
      read p a B b X R d Y S f ((gg z k p).mp zp).2 kpa jpb ((qq k b).mp kb).2 src
        ((qq j d).mp jd).2 dst ((gg k j f).mp kf).2⟩
  · intro i b X R iβ li ib dst x hx
    obtain ⟨j,ji,f,y,jf,yx⟩ := limits i b X R (sub i iβ) li ((qq i b).mp ib).2 dst x hx
    exact ⟨j,ji,f,y,(gg j i f).mpr ⟨iβ,jf⟩,yx⟩

/-- 一个实际失败档案只记录可数前缀的原图与末行上的实际下降列。 -/
def Co_short_bad_d (ω Ω z c κ J : M.Domain) : Prop :=
  ∃ α T Q G H i b B S f, M.mem α Ω ∧ M.SuccessorOf α i ∧ It_diagram_d I ω α T Q G ∧
    (∀ j k, M.mem k α → M.mem j k → Rd_entry_d j k T) ∧ Rd_entry_d z c Q ∧
    Il_input_successors_d Z ω α Q G z κ J H ∧ Il_input_limits_d Z α Q G ∧
    Rd_entry_d i b Q ∧ Smdl_d I b B S ∧ Il_descent_d ω B S f

variable (CM : M.Models ZFC)
local notation "Z₀" => ZFC.models_zf_l CM
local notation "K₀" => ZF.modelsKP Z₀
local notation "I₀" => kp_pair_l K₀

/-- 若坏行在 Ω，先沿真正的极限入腿把下降列拉回一个严格早期行，再取原前缀。 -/
theorem co_short_bad_iff_l {ω Ω z c κ J : M.Domain} (wf : WellFounded M.mem) (hw : M.IsOmega ω)
    (empty : ∀ a, ¬ M.mem a z) (hΩ : M.IsHartogsNumber I₀ Ω ω) :
    Co_short_bad_d Z₀ ω Ω z c κ J ↔ ¬ Co_iterable_d Z₀ ω Ω z c κ J := by
  constructor
  · rintro ⟨α,T,Q,G,H,i,b,B,S,f,aΩ,_,diag,lin,root,steps,limits,ib,dst,down⟩ it
    have bound k (kα : M.mem k α) : k = Ω ∨ M.mem k Ω := .inr (hΩ.1.transitive α aΩ k kα)
    exact il_descent_not_wf_l Z₀ hw dst down (it α T Q G H bound diag lin root steps limits i b B S ib dst)
  · intro no
    apply Classical.byContradiction
    intro short
    apply no
    intro α T Q G H bound diag lin root steps limits i b B S ib dst
    apply Classical.byContradiction
    intro bad
    obtain ⟨e,id⟩ := ZF.exists_identityBijection Z₀ I₀ ω
    have wΩ := (hΩ.2 ω (hw.isOrdinal K₀)).mpr ⟨e,id.1⟩
    have reg := ZFC.hartogs_regular_l I₀ CM hw ⟨ZF.omega_cardinal_l I₀ Z₀ hw,e,id.1⟩ hΩ
    obtain ⟨f,down⟩ := il_external_relation_descent_l Z₀ hw (ZFC.dc_l I₀ CM hw) wf bad
    have iα := (diag.model_domain i).mpr ⟨b,ib⟩
    have descend : ∃ k d X R g, M.mem k Ω ∧ Rd_entry_d k d Q ∧ Smdl_d I₀ d X R ∧ Il_descent_d ω X R g := by
      rcases bound i iα with e | iΩ
      · subst i
        obtain ⟨k,d,X,R,_,g,kΩ,kd,src,_,desc,_⟩ := il_limit_descent_pull_l Z₀ hw reg wΩ diag lin limits ib dst down
        exact ⟨k,d,X,R,g,kΩ,kd,src,desc⟩
      · exact ⟨i,b,B,S,f,iΩ,ib,dst,down⟩
    obtain ⟨k,d,X,R,g,kΩ,kd,src,desc⟩ := descend
    have kα := (diag.model_domain k).mpr ⟨d,kd⟩
    have ok := hΩ.1.mem kΩ
    obtain ⟨β,oβ,sk⟩ := KP.ordinal_successor_l K₀ ok
    obtain ⟨s,sΩ,ks⟩ := reg.isLimitOrdinal.2.2 k kΩ
    have bΩ : M.mem β Ω := by
      have sb : M.MemberSubset β s := fun j hj => ((sk j).mp hj).elim
        (fun jk => (hΩ.1.mem sΩ).transitive k ks j jk) (fun eq => (Z₀.1.eq_of_same_members j k eq).symm ▸ ks)
      rcases oβ.trichotomy Z₀.1 (hΩ.1.mem sΩ) (KP.difference_exists_d K₀) (KP.intersection_exists_d K₀ β s) with eq | lt | gt
      · exact (Z₀.1.eq_of_same_members β s eq).symm ▸ sΩ
      · exact hΩ.1.transitive s sΩ β lt
      · exact (KP.mem_irrefl_d K₀ s (sb s gt)).elim
    have sub : M.MemberSubset β α := fun j hj => ((sk j).mp hj).elim (diag.order.ordinal.transitive k kα j)
      (fun eq => (Z₀.1.eq_of_same_members j k eq).symm ▸ kα)
    have zβ : M.mem z β := oβ.empty_mem_of_nonempty K₀ ⟨k,sk.predecessor_mem⟩ empty
    obtain ⟨T',Q',G',H',pre,lin',root',steps',limits',qq,_,_⟩ := il_input_prefix_l Z₀ diag lin root steps limits oβ sub zβ
    exact short ⟨β,T',Q',G',H',k,d,X,R,g,bΩ,sk,pre,lin',root',steps',limits',
      (qq k d).mpr ⟨sk.predecessor_mem,kd⟩,src,desc⟩

end YesMetaZFC.SetTheory.Pmax
