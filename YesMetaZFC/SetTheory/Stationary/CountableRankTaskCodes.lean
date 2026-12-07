import YesMetaZFC.SetTheory.Stationary.CountableLimitBlueprint
import YesMetaZFC.SetTheory.Stationary.CountableRankOmega
import YesMetaZFC.SetTheory.HereditarySequences
import YesMetaZFC.SetTheory.Card.Properties.SuccessorRegularity

/-! # 地面完整任务码在低塔坍塌中逐点固定 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {E : Structure.{v}} (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 实参数列和公式的程序码均有可数传递闭包，包含模型内部的全部有限长度。 -/
theorem cr_task_tc_countable_l {ω B J x : M.Domain} (hw : M.IsOmega ω)
    (space : Baire_d I ω B) (tasks : Cr_task_domain_d I ω B J) (hx : M.mem x J) :
    ∃ S, Tc_d (M := M) x S ∧ M.CardinalLessOrEqual I S ω := by
  obtain ⟨κ,hκ⟩ := ZF.exists_hartogsNumber Z I ω
  have id := (ZF.exists_identityBijection Z I ω).imp fun _ h => h.1
  have wκ := (hκ.2 ω (hw.isOrdinal (ZF.modelsKP Z))).mpr id
  have reg := ZFC.hartogs_regular_l I hZFC hw ⟨ZF.omega_cardinal_l I Z hw,id⟩ hκ
  obtain_dep ⟨H,hH⟩ := ZF.h_exists_l I Z reg.isCardinal
  have wH := ZF.h_ordinal_l I Z reg.isLimitOrdinal hH wκ
  have trans := ZF.h_transitive_l I Z hH
  have pair {p a b} (h : KPair_d M p a b) (ha : M.mem a H) (hb : M.mem b H) : M.mem p H :=
    ZFC.h_kpair_l hZFC hw reg wκ hH h ha hb
  have seq {n f : M.Domain} (hn : M.mem n ω) (hf : Fn0_d n H f) : M.mem f H :=
    ZFC.h_function_l hZFC hw reg wκ hH (trans ω wH n hn) (fn0_function_l (ZF.modelsKP Z) hf)
  have real r (hr : M.mem r B) : M.mem r H :=
    ZFC.h_function_l hZFC hw reg wκ hH wH
      ⟨((space.2 r).mp hr).1,((space.2 r).mp hr).2.1,fun i hi =>
        (((space.2 r).mp hr).2.2 i hi).imp fun n hn => ⟨trans ω wH n hn.1,hn.2⟩⟩
  obtain_dep ⟨C,Q,T,hC,hQ,hT,hJ⟩ := tasks
  obtain_dep ⟨a,ha,p,hp,hx⟩ := (hJ x).mp hx
  obtain_dep ⟨c,hc,i,hi,ha⟩ := (hT a).mp ha
  obtain_dep ⟨n,hn,hp⟩ := (hQ p).mp hp
  have pH := ZFC.h_function_l hZFC hw reg wκ hH (trans ω wH n hn)
    ⟨hp.1,hp.2.1,fun j hj => (hp.2.2 j hj).imp fun r hr => ⟨real r hr.1,hr.2⟩⟩
  obtain_dep ⟨l,F,k,cF,hF,hk⟩ := (hC c).mp hc
  have num {i : M.Domain} (hi : M.mem i ω) : M.mem i H := trans ω wH i hi
  have op {s b i j} (hb : Sop_d I s b i j) (hi : M.mem i ω) (hj : M.mem j ω) : M.mem b H := by
    obtain_dep ⟨a,o,ho,ha,hb⟩ := hb
    exact pair hb (num (num_mem_l Z.1 hw ho)) (pair ha (num hi) (num hj))
  have program := seq hF.1
    (show Fn0_d l H F from by
      have val j b (hj : M.mem j l) (hb : M.PairMember I j b F) : M.mem b H := by
        have jw := hw.transitive (ZF.modelsKP Z) l hF.1 j hj
        rcases hF.2.2 j b hb with ⟨i,k,h,hi,hk⟩ | ⟨i,k,h,hi,hk⟩ |
          ⟨i,k,h,hi,hk⟩ | ⟨i,k,h,hi,hk⟩
        · exact op h hi hk
        · exact op h hi hk
        · exact op h (hw.transitive (ZF.modelsKP Z) j jw i hi) (hw.transitive (ZF.modelsKP Z) j jw k hk)
        · exact op h hi (hw.transitive (ZF.modelsKP Z) j jw k hk)
      have hf := hF.2.1.2.1
      have dom := hF.2.1.2.2
      refine ⟨?_,?_,fun j _ b _ a _ => hf.2 j b a⟩
      · intro b hb
        obtain_dep ⟨j,a,jb⟩ := hf.1 b hb
        have hj := (dom j).mpr ⟨a,⟨b,jb,hb⟩⟩
        exact ⟨j,hj,a,val j a hj ⟨b,jb,hb⟩,jb⟩
      · intro j hj
        obtain_dep ⟨a,ha⟩ := (dom j).mp hj
        exact ⟨a,val j a hj ha,ha⟩)
  have cH := pair cF program (num (hw.transitive (ZF.modelsKP Z) l hF.1 k hk))
  obtain_dep ⟨S,μ,tc,μκ,bound⟩ := (hH x).mp (pair hx (pair ha cH (num hi)) pH)
  obtain_dep ⟨f,hf⟩ := bound
  obtain_dep ⟨g,hg⟩ := (hκ.2 μ (hκ.1.mem μκ)).mp μκ
  exact ⟨S,tc,ZF.exists_compositionInjection Z I hf hg⟩

variable {ω m W P R a U K η L ρ : M.Domain} {G : M.Domain → Prop}
  (h : Cr_context_d hZFC ω m W P R a U K η L ρ G)
local_alias "N" => cr_structure_l hZFC h
local_alias "NZ" => ZFC.models_zf_l (cr_models_zfc_l hZFC h)
local_alias "J" => kp_pair_l (ZF.modelsKP NZ)

/-- 单射到实际固定的 ω，保证小集合在原始直极限中没有新增元素。 -/
theorem cr_countable_image_l {w p : (N).Domain} (iw : Cr_image_d hZFC h ω w)
    (nums : ∀ r, (N).mem r w → ∃ n, M.mem n ω ∧ Cr_image_d hZFC h n r)
    {u : M.Domain} (ip : Cr_image_d hZFC h u p) (size : M.CardinalLessOrEqual I u ω) :
    ∀ r, (N).mem r p ↔ ∃ v, M.mem v u ∧ Cr_image_d hZFC h v r := by
  obtain_dep ⟨f,hf⟩ := size
  obtain_dep ⟨q,iq⟩ := cr_image_total_l hZFC h f
  let σ : Env M 3 := ⟨fun i => [f,u,ω].get i,fun _ => ω⟩
  let τ : Env (N) 3 := ⟨fun i => [q,p,w].get i,fun _ => w⟩
  have maps : ∀ i, Cr_image_d hZFC h (σ.bound i) (τ.bound i) := by
    intro i
    exact Fin.cases iq (Fin.cases ip (Fin.cases iw (fun i => Fin.elim0 i))) i
  let φ : Formula 1 3 := Formula.isInjectionFromTo kpair_convention_l (.bound 0) (.bound 1) (.bound 2)
  have hφ : φ.FreeClosed := Formula.isInjectionFromTo_freeClosed _ _ _ _ rfl rfl rfl
  have ft := (Formula.satisfies_isInjectionFromTo_iff J NZ.1 τ (.bound 0) (.bound 1) (.bound 2)).mp
    ((cr_ground_elementary_l hZFC h φ hφ σ τ maps).mp
      ((Formula.satisfies_isInjectionFromTo_iff I Z.1 σ (.bound 0) (.bound 1) (.bound 2)).mpr hf))
  change (N).IsSetInjectionFromTo J q p w at ft
  intro r
  refine ⟨?_,fun ⟨v,hv,iv⟩ => (cr_image_member_l hZFC h iv ip).mpr hv⟩
  intro hr
  obtain_dep ⟨s,sw,rs⟩ := ft.1.2.2 r hr
  obtain_dep ⟨n,_,in'⟩ := nums s sw
  let σ' : Env M 3 := ⟨fun i => [u,n,f].get i,fun _ => ω⟩
  let τ' : Env (N) 3 := ⟨fun i => [p,s,q].get i,fun _ => w⟩
  have maps' : ∀ i, Cr_image_d hZFC h (σ'.bound i) (τ'.bound i) := by
    intro i
    exact Fin.cases ip (Fin.cases in' (Fin.cases iq (fun i => Fin.elim0 i))) i
  let ψ : Formula 1 3 := .existsMem (.bound 0) (rd_entry0_m .newest (.bound 2) (.bound 3))
  have hψ : ψ.FreeClosed := (Formula.existsMem_freeClosed _ _).mpr
    ⟨rfl,rd_entry0_m_freeClosed _ _ _ rfl rfl rfl⟩
  have hit := (cr_ground_elementary_l hZFC h ψ hψ σ' τ' maps').mpr
    ((Formula.satisfies_existsMem_iff τ' _ _).mpr ⟨r,hr,(rd_entry0_sat_l NZ.1 ..).mpr rs⟩)
  obtain_dep ⟨v,hv,vs⟩ := (Formula.satisfies_existsMem_iff σ' _ _).mp hit
  obtain_dep ⟨t,it⟩ := cr_image_total_l hZFC h v
  have mv := (cr_ground_elementary_l hZFC h (rd_entry0_m .newest (.bound 2) (.bound 3))
    (rd_entry0_m_freeClosed _ _ _ rfl rfl rfl) (σ'.push v) (τ'.push t) (Fin.cases it maps')).mp vs
  have ts : Rd_entry_d t s q := (rd_entry0_sat_l NZ.1 (τ'.push t) .newest (.bound 2) (.bound 3)).mp mv
  exact ⟨v,hv,(ft.2 t r s ts rs) ▸ it⟩

/-- 对实际传递闭包作外部良基归纳，逐点固定所有地面遗传可数对象。 -/
theorem cr_rank_hc_fixed_l (z : E.Models ZF) (e : M.Domain → E.Domain)
    (ei : Function.Injective e) (ef : ∀ a x, E.mem x (e a) ↔ ∃ b, M.mem b a ∧ e b = x)
    (lim : M.IsLimitOrdinal m) (above : M.mem ω m)
    {A q C S j D F : E.Domain} (quot : Fe_quotient_d Z (G := G) e W A q C S)
    {b w : (N).Domain} (ib : Cr_image_d hZFC h W b) (iw : Cr_image_d hZFC h ω w)
    (tb : (N).TransitiveSet b) (td : E.TransitiveSet D) (rel : Cr_rank_iso_d hZFC h e q j F D b)
    (wc : Cr_rank_copy_d hZFC h e q j F w (e ω))
    {u T : M.Domain} (hu : M.mem u W) (acc : Acc M.mem u) (tc : Tc_d (M := M) u T)
    (size : M.CardinalLessOrEqual I T ω) {p : (N).Domain} (ip : Cr_image_d hZFC h u p) :
    Cr_rank_copy_d hZFC h e q j F p (e u) := by
  have nums r (hr : (N).mem r w) : ∃ n, M.mem n ω ∧ Cr_image_d hZFC h n r := by
    obtain_dep ⟨x,rx⟩ := (rel.left r).mp (tb w ((rel.left w).mpr ⟨_,wc⟩) r hr)
    obtain_dep ⟨n,hn,ex⟩ := (ef ω x).mp ((rel.compare r w x _ rx wc).2.mp hr)
    obtain_dep ⟨v,iv⟩ := cr_image_total_l hZFC h n
    have nv := cr_rank_omega_point_l hZFC h z e ei ef lim above quot ib tb td rel n v hn iv
    have rig := (rel.compare v r _ x nv rx).1.mpr ex
    exact ⟨n,hn,rig ▸ iv⟩
  have fixed (v : M.Domain) (av : Acc M.mem v) :
      M.mem v T → M.mem v W → ∀ r, Cr_image_d hZFC h v r → Cr_rank_copy_d hZFC h e q j F r (e v) := by
    induction av with
    | intro v _ ih =>
      intro hv hW r ir
      obtain_dep ⟨x,rx⟩ := (rel.left r).mp ((cr_image_member_l hZFC h ir ib).mpr hW)
      obtain_dep ⟨f,hf⟩ := ZF.exists_inclusionInjection Z I (tc.1 v hv)
      obtain_dep ⟨g,hg⟩ := size
      have small := ZF.exists_compositionInjection Z I hf hg
      have members := cr_countable_image_l hZFC h iw nums ir small
      have eq := z.1.eq_of_same_members x (e v) fun y => by
        constructor
        · intro hy
          obtain_dep ⟨s,sy⟩ := (rel.right y).mp (td x ((rel.right x).mpr ⟨r,rx⟩) y hy)
          obtain_dep ⟨a,ha,ia⟩ := (members s).mp ((rel.compare s r y x sy rx).2.mpr hy)
          have sa := ih a ha (tc.1 v hv a ha) (v_transitive_l I h.rank v hW a ha) s ia
          exact (ef v y).mpr ⟨a,ha,(rel.compare s s (e a) y sa sy).1.mp rfl⟩
        · intro hy
          obtain ⟨a,ha,rfl⟩ := (ef v y).mp hy
          obtain_dep ⟨s,is⟩ := cr_image_total_l hZFC h a
          have sa := ih a ha (tc.1 v hv a ha) (v_transitive_l I h.rank v hW a ha) s is
          exact (rel.compare s r _ _ sa rx).2.mp ((members s).mpr ⟨a,ha,is⟩)
      exact eq ▸ rx
  exact fixed u acc tc.2.1 hu p ip

/-- SH16 的实际地面迹使用逐点固定的任务码，而无需重新编号。 -/
theorem cr_rank_ground_trace_l (z : E.Models ZF) (e : M.Domain → E.Domain)
    (ei : Function.Injective e) (ef : ∀ a x, E.mem x (e a) ↔ ∃ b, M.mem b a ∧ e b = x)
    (lim : M.IsLimitOrdinal m) (above : M.mem ω m) (acc : Acc M.mem W)
    {A q C S j D F BN : E.Domain} (quot : Fe_quotient_d Z (G := G) e W A q C S)
    {b w r d : (N).Domain} (ib : Cr_image_d hZFC h W b)
    (tb : (N).TransitiveSet b) (td : E.TransitiveSet D) (rel : Cr_rank_iso_d hZFC h e q j F D b)
    (wc : Cr_rank_copy_d hZFC h e q j F w (e ω)) (dc : Cr_rank_copy_d hZFC h e q j F d BN)
    {Jg dg : M.Domain} (ground : Cr_ground_blueprint_d hZFC h w r d Jg dg) :
    ∀ u, M.mem u Jg → (M.mem u dg ↔ E.mem (e u) BN) := by
  obtain_dep ⟨iw,_,id,hJ,_,B,_,_,_,_,_,hb,_,_,_,tasks,_⟩ := ground
  intro u hu
  have hW := v_transitive_l I h.rank Jg hJ u hu
  obtain_dep ⟨T,tc,size⟩ := cr_task_tc_countable_l hZFC h.omega hb tasks hu
  obtain_dep ⟨p,ip⟩ := cr_image_total_l hZFC h u
  have fixed := cr_rank_hc_fixed_l hZFC h z e ei ef lim above quot ib iw tb td rel wc hW (acc.inv hW) tc size ip
  exact (cr_image_member_l hZFC h ip id).symm.trans (rel.compare _ _ _ _ fixed dc).2

end YesMetaZFC.SetTheory.Stationary
