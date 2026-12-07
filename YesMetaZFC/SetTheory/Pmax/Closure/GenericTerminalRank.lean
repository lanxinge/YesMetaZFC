import YesMetaZFC.SetTheory.Pmax.Condition.HistoryLimit
import YesMetaZFC.SetTheory.Pmax.Condition.HistoryCommonPrefix
import YesMetaZFC.SetTheory.Pmax.Iteration.LimitExternalWellFounded
import YesMetaZFC.SetTheory.Pmax.Closure.GenericOrdinalWellFounded
import YesMetaZFC.SetTheory.Pmax.Closure.CanonicalInside
import YesMetaZFC.SetTheory.Collapse.MembershipRank
import YesMetaZFC.SetTheory.Pmax.Condition.HistoryCritical

section _merged_0_GenericRawTerminal
/-! # 共尾于正则 ω₁ 的原末商及下降列 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 实际原末商、全部极限入腿和追加的历史表。原商中不存在模型内的 ω 下降图。 -/
noncomputable def Co_raw_terminal_d (ω Ω z c κ J T Q G H : M.Domain) : Prop :=
  ∃ β T' Q' G' d Y S P O, M.SuccessorOf β Ω ∧ It_diagram_d I ω β T' Q' G' ∧
    (∀ i k, M.mem k β → M.mem i k → Rd_entry_d i k T') ∧
    Il_input_successors_d Z ω β Q' G' z κ J H ∧ Il_input_limits_d Z β Q' G' ∧
    Rd_entry_d Ω d Q' ∧ It_cone_d I ω Ω Q G d Y S P ∧ Wc_ext_d Y S ∧
    Rd_entry_d z c Q' ∧ (∀ i k, M.mem k Ω → (Rd_entry_d i k T ↔ Rd_entry_d i k T')) ∧
    (∀ i, M.mem i Ω → Co_history_stage_same_d i Q Q' G G' H H) ∧
    (∀ i f, M.mem i Ω → (It_map_d G' i Ω f ↔ Rd_entry_d i f P)) ∧
    (∀ f, ¬ Il_descent_d ω Y S f) ∧
    (∀ b, M.mem b O ↔ M.mem b Y ∧ ∃ i x, Co_terminal_ord_rep_d P i x b) ∧ Wf_rel_d O S

private theorem co_transitive_no_descent_l {ω c X R f : M.Domain} (hw : M.IsOmega ω)
    (m : Smem_d I c X R) (h : Il_descent_d ω X R f) : False := by
  let fn := fn0_function_l K h.1
  obtain_dep ⟨B,ran⟩ := ZF.exists_range_of_setFunction Z I fn.1 fn.2.1
  obtain_dep ⟨o,_,ow⟩ := hw.1.1
  obtain_dep ⟨a,_,oa⟩ := fn.2.2 o ow
  obtain_dep ⟨x,xB,min⟩ := KP.mem_minimal_exists_d K ⟨a,(ran a).mpr ⟨o,oa⟩⟩
  obtain_dep ⟨i,ix⟩ := (ran x).mp xB
  have iw := fn.input_mem_of_pairMember ix
  obtain_dep ⟨j,s,jw⟩ := hw.1.2 i iw
  obtain_dep ⟨y,yX,jy⟩ := fn.2.2 j jw
  exact min y ((ran y).mpr ⟨j,jy⟩)
    ((m.2 y x).mp (h.2 i iw j jw s x (fn.output_mem_of_pairMember ix) y yX ix jy)).2.2

/-- 所有实际 ω 下降图在同一个真实的早期行中反拉。 -/
theorem co_generic_terminal_no_descent_l {ω Ω z c κ J T Q G H d Y S P : M.Domain} (hw : M.IsOmega ω)
    (hΩ : M.IsHartogsNumber I Ω ω) (reg : M.IsRegularCardinal I Ω)
    (hist : Co_trans_history_d Z ω z c κ J Ω T Q G H) (cone : It_cone_d I ω Ω Q G d Y S P) :
    ∀ f, ¬ Il_descent_d ω Y S f := by
  obtain_dep ⟨β,T',Q',G',hβ,diag,lin,steps,limits,models,legs,tip,bd⟩ :=
    co_history_add_limit_l Z hw reg.isLimitOrdinal hist.diagram hist.linear hist.steps hist.limits cone
  intro f desc
  obtain_dep ⟨w,id⟩ := ZF.exists_identityBijection Z I ω
  have wΩ := (hΩ.2 ω (hw.isOrdinal K)).mpr ⟨w,id.1⟩
  obtain_dep ⟨i,b,B,U,_,g,iΩ,ib,m,_,down,_⟩ :=
    il_limit_descent_pull_l Z hw reg wΩ diag lin limits bd cone.model desc
  have old : Rd_entry_d i b Q :=
    ((models i b).mp ib).resolve_right (fun e => KP.mem_irrefl_d K Ω (e.1 ▸ iΩ))
  obtain_dep ⟨C,V,_,s⟩ := hist.model_l Z old
  obtain ⟨rfl,rfl⟩ := smdl_unique_l I s.1 m
  exact co_transitive_no_descent_l Z hw s down

/-- 同一原成员商追加到 Ω 处，全部原腿及逐阶段的历史保留。
    任何实际下降列沿一个共同早期入腿回到传递行，由该行中的 Foundation 排除。 -/
theorem co_generic_raw_terminal_l {ω Ω z c κ J T Q G H : M.Domain} (hw : M.IsOmega ω)
    (hΩ : M.IsHartogsNumber I Ω ω) (reg : M.IsRegularCardinal I Ω)
    (hist : Co_trans_history_d Z ω z c κ J Ω T Q G H) :
    Co_raw_terminal_d Z ω Ω z c κ J T Q G H := by
  have lim := reg.isLimitOrdinal
  have branch := co_linear_full_l Z.1 hist.diagram.order hist.linear
  obtain_dep ⟨L,A,p,D,R,q,d,Y,S,_,system,elem,raw,model⟩ :=
    it_branch_data_l Z hw hist.diagram branch lim.2.1
  obtain_dep ⟨e,ident,read⟩ := smap_identity_l I Z (X := Y) (c := d) hw
  obtain_dep ⟨P,_,cone,_,_,_⟩ := it_limit_cone_l Z hw hist.diagram branch.subset system elem raw model model ident
    (fun y hy => ⟨y,hy,(read y y).mpr ⟨hy,rfl⟩⟩)
  obtain_dep ⟨β,T',Q',G',hβ,diag,lin,steps,limits,models,legs,tip,bd⟩ :=
    co_history_add_limit_l Z hw lim hist.diagram hist.linear hist.steps hist.limits cone
  obtain_dep ⟨X,R₀,tr,src⟩ := hist.model_l Z hist.first
  have zΩ := (hist.diagram.model_domain z).mpr ⟨c,hist.first⟩
  obtain_dep ⟨j,zj⟩ := (cone.domain z).mp zΩ
  have em := cone.elementary z j c X R₀ zj hist.first src.1
  have ext := em.extensional_l Z hw src.1 model (rf_ext_mem_l I Z.1 tr src)
  have good := co_generic_terminal_no_descent_l Z hw hΩ reg hist cone
  obtain_dep ⟨O,ord,well⟩ := co_terminal_ordinal_wf_l Z hw hist.diagram cone good
  refine_pack ⟨β,T',Q',G',d,Y,S,P,O,hβ,diag,lin,steps,limits,bd,cone,ext,(models z c).mpr (.inl hist.first),?_,?_,tip,good,ord,well⟩
  · intro i k kΩ
    have kβ := (hβ k).mpr (.inl kΩ)
    exact ⟨fun old => (hist.diagram.order.forward i k old).elim
        (fun eq => eq.symm ▸ diag.order.refl k kβ) (lin i k kβ),
      fun new => (diag.order.forward i k new).elim
        (fun eq => eq.symm ▸ hist.diagram.order.refl k kΩ) (hist.linear i k kΩ)⟩
  · intro i iΩ
    exact ⟨fun a => ⟨fun h => (models i a).mpr (.inl h),fun h =>
        ((models i a).mp h).resolve_right (fun e => KP.mem_irrefl_d K Ω (e.1 ▸ iΩ))⟩,
      fun k _ f => (legs k i f iΩ).symm,fun _ => Iff.rfl⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_0_GenericRawTerminal

section _merged_1_GenericTerminalRank
/-! # 以原模型的局部序数秩验证末商良基性 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u v
variable {M : Structure.{u}}

variable (hE : Extensional M) in
private set_predicate Co_local_rank_d / co_local_rank_m (a) in M using hE :=
  ⟪∃ T θ F, Formula.satisfies_isTransitive_iff(T) ∧ a ∈ T ∧ Formula.satisfies_isOrdinal_iff(θ) ∧
    Fn0_d(T,θ,F) ∧ ∀ x ∈ T, ∀ y ∈ T, x ∈ y → ∀ u ∈ θ, ∀ v ∈ θ,
      rd_entry0_sat_l(x,u,F) → rd_entry0_sat_l(y,v,F) → u ∈ v⟫

variable (hE : Extensional M) in
set_predicate Co_local_ranks_d / co_local_ranks_m () bound in M using hE :=
  ⟪∀ a, Co_local_rank_d(a)⟫

/-- 良基原生 KP 加全分离中，每个对象有实际传递覆盖及序数秩。 -/
theorem co_local_ranks_l (K : M.Models KP) (sep : Sep_schema_d M) (wf : WellFounded M.mem) :
    Co_local_ranks_d (M := M) := by
  intro a
  obtain_dep ⟨T,θ,F,tr,aT,ord,f,dec⟩ := kp_membership_rank_l K sep wf a
  exact_pack ⟨T,θ,F,tr,aT,ord,f,fun x _ y _ xy u _ v _ xu yv => dec x y u v xu yv (.single xy)⟩

/-- 同一个原成员结构的两种呈示保留上述原生秩公理。 -/
theorem co_local_ranks_image_l {N : Structure.{v}} (e : M.Domain → N.Domain)
    (onto : Function.Surjective e) (rel : ∀ a b, M.mem a b ↔ N.mem (e a) (e b))
    (em : Extensional M) (en : Extensional N) (h : Co_local_ranks_d (M := M)) :
    Co_local_ranks_d (M := N) := by
  obtain ⟨a⟩ := M.nonempty
  let ρ : Env M 0 := ⟨Fin.elim0,fun _ => a⟩
  exact (co_local_ranks_sat_l en (image_env_l e ρ)).mp
    ((formula_image_l e onto rel co_local_ranks_m ρ).mp ((co_local_ranks_sat_l em ρ).mpr h))

private noncomputable def co_terminal_pair_m : Formula 1 3 :=
  rd_entry0_m (.bound 0) (.bound 1) (.bound 2)

@[local simp] private theorem co_terminal_pair_closed_l : co_terminal_pair_m.FreeClosed :=
  rd_entry0_m_freeClosed _ _ _ rfl rfl rfl

variable (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

variable (k : M.Models KP) in
private set_predicate Co_terminal_bad_rank_d / co_terminal_bad_rank_m (Y S A T F b) in M
    using (kp_pair_l k), k.1 :=
  ⟪∃ x ∈ A, rd_entry0_sat_l(x,T,S) ∧ rr_truth_sat_l[co_terminal_pair_m] (Y,S,rowₛ[x,b,F])⟫

/-- 商中的原生序数可以沿一个实际入腿选取真实序数代表。 -/
private theorem co_terminal_ordinal_read_l {ω Ω z c κ J T Q G H d X R Y S P : M.Domain}
    (hw : M.IsOmega ω) (zero : ∀ a, ¬ M.mem a z)
    (src : Smem_d I c X R) (kx : (smdl_structure_l I (R := R) src.1.2.1).Models KP)
    (hist : Co_trans_history_d Z ω z c κ J Ω T Q G H)
    (cone : It_cone_d I ω Ω Q G d Y S P)
    (b : (smdl_structure_l I (R := S) cone.model.2.1).Domain)
    (ob : (smdl_structure_l I (R := S) cone.model.2.1).IsOrdinal b) :
    ∃ i x, Co_terminal_ord_rep_d P i x b.val := by
  obtain_dep ⟨i,f,x,if',xb⟩ := cone.cover b.val b.property
  have iΩ := (cone.domain i).mpr ⟨f,if'⟩
  obtain_dep ⟨c',D,V,ic,tr,sm⟩ := hist.rows i iΩ
  obtain_dep ⟨g,zg⟩ := hist.root_leg_l Z zero iΩ
  have root := hist.diagram.elementary z i g c X R c' D V zg hist.first ic src.1 sm.1
  let kD := root.native_models_l Z hw src.1 sm.1 kx
  have leg := cone.elementary i f c' D V if' ic sm.1
  let a : (smdl_structure_l I (R := V) sm.1.2.1).Domain := ⟨x,leg.1.1.input_mem_of_pairMember xb⟩
  let ρ : Env (smdl_structure_l I (R := V) sm.1.2.1) 1 := ⟨fun _ => a,fun _ => a⟩
  let η : Env (smdl_structure_l I (R := S) cone.model.2.1) 1 := ⟨fun _ => b,fun _ => b⟩
  have aa := (Formula.satisfies_isOrdinal_iff ρ .newest).mp
    ((smap_source_l I Z hw sm.1 cone.model leg (Formula.isOrdinal .newest)
      (Formula.isOrdinal_freeClosed _ rfl) ρ η (fun _ => xb)).mpr
      ((Formula.satisfies_isOrdinal_iff η .newest).mpr ob))
  exact_pack ⟨i,x,(cl_inside_ordinal_l Z sm tr kD a).mp aa,f,if',xb⟩

/-- 局部秩由原根沿末腿送入同一个商。坏子集在一个原生传递覆盖内的秩像
    有极小序数，任何实际较小成员都给出更小的秩，因而整个商内部良基。 -/
theorem co_terminal_cone_wf_l {ω Ω z c κ J T Q G H d X R Y S P O : M.Domain}
    (hw : M.IsOmega ω) (zero : ∀ a, ¬ M.mem a z)
    (src : Smem_d I c X R) (kx : (smdl_structure_l I (R := R) src.1.2.1).Models KP)
    (ranks : Co_local_ranks_d (M := smdl_structure_l I (R := R) src.1.2.1))
    (hist : Co_trans_history_d Z ω z c κ J Ω T Q G H) (cone : It_cone_d I ω Ω Q G d Y S P)
    (ord : ∀ b, M.mem b O ↔ M.mem b Y ∧ ∃ i x, Co_terminal_ord_rep_d P i x b)
    (well : Wf_rel_d O S) : Wf_rel_d Y S := by
  let A₀ := smdl_structure_l I (R := R) src.1.2.1
  let B := smdl_structure_l I (R := S) cone.model.2.1
  have zΩ := (hist.diagram.model_domain z).mpr ⟨c,hist.first⟩
  obtain_dep ⟨j,zj⟩ := (cone.domain z).mp zΩ
  have e := cone.elementary z j c X R zj hist.first src.1
  let kB := e.native_models_l Z hw src.1 cone.model kx
  have nativeRanks : Co_local_ranks_d (M := B) := by
    obtain_dep ⟨a,ha⟩ := src.1.2.1
    obtain_dep ⟨b,hb⟩ := cone.model.2.1
    let ρ : Env A₀ 0 := ⟨Fin.elim0,fun _ => ⟨a,ha⟩⟩
    let η : Env B 0 := ⟨Fin.elim0,fun _ => ⟨b,hb⟩⟩
    exact (co_local_ranks_sat_l kB.1 η).mp
      ((smap_source_l I Z hw src.1 cone.model e co_local_ranks_m co_local_ranks_m_freeClosed ρ η
        (fun i => i.elim0)).mp ((co_local_ranks_sat_l kx.1 ρ).mpr ranks))
  have ownOrd (a : B.Domain) (oa : B.IsOrdinal a) : M.mem a.val O :=
    (ord a.val).mpr ⟨a.property,co_terminal_ordinal_read_l Z hw zero src kx hist cone a oa⟩
  intro A ay ne
  obtain_dep ⟨a,ha⟩ := ne
  let a₀ : B.Domain := ⟨a,ay a ha⟩
  obtain_dep ⟨U,θ,F,tr,ua,oθ,fn,dec⟩ := nativeRanks a₀
  let ρ : Env M 5 := ⟨fun i => [Y,S,A,U.val,F.val].get i,fun _ => a⟩
  let φ : UnarySchema 5 := {
    code := closedₛ[co_terminal_bad_rank_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl] co_terminal_bad_rank_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest }
  have sat b : φ.denote ρ b ↔ Co_terminal_bad_rank_d K Y S A U.val F.val b :=
    readₛ co_terminal_bad_rank_sat_l K co_terminal_pair_closed_l (ρ.push b) ..
  obtain_dep ⟨C,rc⟩ := ZF.separation_exists_d Z φ ρ O
  have read b := (rc b).trans (and_congr_right fun _ => sat b)
  have readPair (x b : B.Domain) :
      Rr_truth_d I Y S co_terminal_pair_m
          (Surface.sp_cons x.val (Surface.sp_cons b.val (Surface.sp_cons F.val Fin.elim0))) ↔
        Rd_entry_d x b F := by
    let v : Fin 3 → B.Domain := fun i => [x,b,F].get i
    have eq : (fun i => (v i).val) =
        Surface.sp_cons x.val (Surface.sp_cons b.val (Surface.sp_cons F.val Fin.elim0)) :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))
    exact (eq ▸ rr_truth_native_l I cone.model.2.1 co_terminal_pair_m co_terminal_pair_closed_l v).trans
      (rd_entry0_sat_l kB.1 (⟨v,fun _ => x⟩ : Env B 3) (.bound 0) (.bound 1) (.bound 2))
  have intoC (x b : B.Domain) (xa : M.mem x.val A) (xu : B.mem x U) (bθ : B.mem b θ)
      (xb : Rd_entry_d x b F) : M.mem b.val C :=
    (read b.val).mpr ⟨ownOrd b (oθ.mem bθ),x.val,xa,xu,(readPair x b).mpr xb⟩
  obtain_dep ⟨ba,baθ,ab⟩ := fn.2.1 a₀ ua
  obtain_dep ⟨r,hr,rmin⟩ := well C (fun b hb => ((read b).mp hb).1) ⟨ba.val,intoC a₀ ba ha ua baθ ab⟩
  obtain_dep ⟨rO,y,yA,yU,yr⟩ := (read r).mp hr
  let r₀ : B.Domain := ⟨r,((ord r).mp rO).1⟩
  let y₀ : B.Domain := ⟨y,ay y yA⟩
  have yr₀ := (readPair y₀ r₀).mp yr
  have rθ := (fn.bound_l yr₀).2
  refine ⟨y,yA,fun x xA xy => ?_⟩
  let x₀ : B.Domain := ⟨x,ay x xA⟩
  have xu := tr y₀ yU x₀ xy
  obtain_dep ⟨u,uθ,xu'⟩ := fn.2.1 x₀ xu
  exact rmin u.val (intoC x₀ u xA xu uθ xu') (dec x₀ xu y₀ yU xy u uθ r₀ rθ xu' yr₀)

/-- Ω 处的实际传递末行，含根末腿及保留所有早期行的完整原表。 -/
noncomputable def Co_generic_terminal_d (ω Ω z c κ J Q G H j Y : M.Domain) : Prop :=
  ∃ β T' Q' G' d S P, M.SuccessorOf β Ω ∧ Co_trans_history_d Z ω z c κ J β T' Q' G' H ∧
    Rd_entry_d Ω d Q' ∧ M.TransitiveSet Y ∧ Smem_d I d Y S ∧ It_cone_d I ω Ω Q G d Y S P ∧
    It_map_d G' z Ω j ∧ Rd_entry_d z j P ∧ Rd_entry_d κ Ω j ∧
    (∀ i f, M.mem i Ω → (It_map_d G' i Ω f ↔ Rd_entry_d i f P)) ∧
    (∀ i, M.mem i Ω → Co_history_stage_same_d i Q Q' G G' H H) ∧
    ∀ i u a x f, It_map_d G z i u → Rd_entry_d κ a u → M.mem x a →
      Rd_entry_d i f P → Rd_entry_d x x f

/-- 在真实背景中坍塌同一原末商，并沿坍塌重建全部实际极限入腿。 -/
theorem co_generic_terminal_l {ω Ω z c κ J T Q G H X R : M.Domain}
    (hw : M.IsOmega ω) (hΩ : M.IsHartogsNumber I Ω ω) (reg : M.IsRegularCardinal I Ω)
    (zero : ∀ a, ¬ M.mem a z) (src : Smem_d I c X R) (tr : M.TransitiveSet X)
    (κX : M.mem κ X) (oκ : M.IsOrdinal κ)
    (kx : (smdl_structure_l I (R := R) src.1.2.1).Models KP)
    (ranks : Co_local_ranks_d (M := smdl_structure_l I (R := R) src.1.2.1))
    (hist : Co_trans_history_d Z ω z c κ J Ω T Q G H)
    (fixed : ∀ i, M.mem i Ω → ∃ k, M.mem k Ω ∧ M.mem i k ∧
      ∃ f, It_map_d G z k f ∧ Rd_entry_d κ k f)
    (fix : ∀ i k f u a x, It_map_d G i k f → It_map_d G z i u → Rd_entry_d κ a u →
      M.mem x a → Rd_entry_d x x f) :
    ∃ j Y, Co_generic_terminal_d Z ω Ω z c κ J Q G H j Y := by
  have branch := co_linear_full_l Z.1 hist.diagram.order hist.linear
  have lim := reg.isLimitOrdinal
  obtain_dep ⟨L,A,p,D,R₀,q,d,Y,S,_,system,elem,raw,model⟩ :=
    it_branch_data_l Z hw hist.diagram branch lim.2.1
  obtain_dep ⟨e,ident,read⟩ := smap_identity_l I Z (X := Y) (c := d) hw
  obtain_dep ⟨P,_,cone,_,_,_⟩ := it_limit_cone_l Z hw hist.diagram branch.subset system elem raw model model ident
    (fun y hy => ⟨y,hy,(read y y).mpr ⟨hy,rfl⟩⟩)
  obtain_dep ⟨O,ord,well⟩ := co_terminal_ordinal_wf_l Z hw hist.diagram cone
    (co_generic_terminal_no_descent_l Z hw hΩ reg hist cone)
  have wf := co_terminal_cone_wf_l Z hw zero src kx ranks hist cone ord well
  have zΩ := (hist.diagram.model_domain z).mpr ⟨c,hist.first⟩
  obtain_dep ⟨u,zu⟩ := (cone.domain z).mp zΩ
  have ext := (cone.elementary z u c X R zu hist.first src.1).extensional_l Z hw src.1 model
    (rf_ext_mem_l I Z.1 tr src)
  obtain_dep ⟨B,F,_,b,V,tB,_,onto,bm,sm,_,_,_⟩ := wc_smaps_l Z hw model wf ext
  obtain_dep ⟨C,_,target,_,_,_⟩ := it_limit_cone_l Z hw hist.diagram branch.subset system elem raw model bm.1 sm onto.2
  obtain_dep ⟨β,T',Q',G',hβ,next,lin,steps,limits,models,legs,tip,bd⟩ :=
    co_history_add_limit_l Z hw lim hist.diagram hist.linear hist.steps hist.limits target
  have h : Co_trans_history_d Z ω z c κ J β T' Q' G' H := by
    refine_pack ⟨next,lin,(models z c).mpr (.inl hist.first),?_,steps,limits,?_⟩
    · intro i iβ
      rcases (hβ i).mp iβ with iΩ | eq
      · obtain_dep ⟨a,D,S,ia,tD,m⟩ := hist.rows i iΩ
        exact_pack ⟨a,D,S,(models i a).mpr (.inl ia),tD,m⟩
      · have e := Z.1.eq_of_same_members _ _ eq
        exact_pack ⟨b,B,V,e.symm ▸ bd,tB,bm⟩
    · intro i u iu
      obtain_dep ⟨iΩ,k,sk⟩ := hist.filter_index i u iu
      exact ⟨(hβ i).mpr (.inl iΩ),k,sk⟩
  obtain_dep ⟨j,zj⟩ := (target.domain z).mp zΩ
  have root := target.elementary z j c X R zj hist.first src.1
  obtain_dep ⟨a,_,κa⟩ := root.1.1.2.2 κ κX
  obtain_dep ⟨D,seq,values⟩ := co_critical_trace_l Z hist.diagram hist.first src.1 κX zero
  have ord i a (ia : Rd_entry_d i a D) : M.IsOrdinal a := by
    obtain_dep ⟨iΩ,f,zf,kf⟩ := (values i a).mp ia
    obtain_dep ⟨b,U,S,ib,tu,mu⟩ := hist.rows i iΩ
    exact (hist.diagram.elementary z i f c X R b U S zf hist.first ib src.1 mu.1).ordinal_l
      Z hw tr tu src mu kf oκ
  obtain_dep ⟨hold,F,ran,un⟩ := co_critical_limit_l Z hw hist.diagram hist.linear hist.first src.1
    ⟨seq,fun i _ a ia => ord i a ia⟩ values hist.rows
    (fun i k f a x hf ia xa => by
      obtain_dep ⟨_,u,zu,κu⟩ := (values i a).mp ia
      exact fix i k f u a x hf zu κu xa) target bm tB zj κa
  have val : a = Ω := Z.1.eq_of_same_members _ _ fun x => by
    constructor
    · intro xa
      obtain_dep ⟨c₀,cF,xc⟩ := (un x).mp xa
      obtain_dep ⟨i,ic⟩ := (ran c₀).mp cF
      obtain_dep ⟨iΩ,p,zp,pc⟩ := (values i c₀).mp ic
      obtain_dep ⟨k,kΩ,ik,q,zq,qk⟩ := fixed i iΩ
      obtain_dep ⟨u,iu⟩ := hist.leg_l Z kΩ (.inr ik)
      obtain_dep ⟨b,U,S,ib,tU,mU⟩ := hist.rows i iΩ
      obtain_dep ⟨d,D',R',kd,tD,mD⟩ := hist.rows k kΩ
      have first := hist.diagram.elementary z i p c X R b U S zp hist.first ib src.1 mU.1
      have tail := hist.diagram.elementary i k u b U S d D' R' iu ib kd mU.1 mD.1
      have last := hist.diagram.elementary z k q c X R d D' R' zq hist.first kd src.1 mD.1
      obtain_dep ⟨l,_,cl⟩ := tail.1.1.2.2 c₀ (first.1.1.output_mem_of_pairMember pc)
      have lk := last.1.1.1.2 κ l k (hist.diagram.comp z i k p u q zp iu zq κ c₀ l pc cl) qk
      exact lim.1.transitive k kΩ x (tail.ordinal_le_l Z hw tU tD mU mD (lk ▸ cl) (ord i c₀ ic) x xc)
    · intro xΩ
      obtain_dep ⟨k,kΩ,xk,f,zf,kf⟩ := fixed x xΩ
      exact (un x).mpr ⟨k,(ran k).mpr ⟨k,(values k k).mpr ⟨kΩ,f,zf,kf⟩⟩,xk⟩
  refine_pack ⟨j,B,β,T',Q',G',b,V,C,hβ,h,bd,tB,bm,target,(tip z j zΩ).mpr zj,zj,val ▸ κa,tip,?_,?_⟩
  · intro i iΩ
    exact ⟨fun a => ⟨fun ha => (models i a).mpr (.inl ha),fun ha =>
      ((models i a).mp ha).resolve_right (fun he => KP.mem_irrefl_d K Ω (he.1 ▸ iΩ))⟩,
      fun k _ f => (legs k i f iΩ).symm,fun _ => Iff.rfl⟩
  · intro i u a x f zu ka xa fi
    exact hold i f a x fi ((values i a).mpr ⟨(target.domain i).mpr ⟨f,fi⟩,u,zu,ka⟩) xa

end YesMetaZFC.SetTheory.Pmax
end _merged_1_GenericTerminalRank
