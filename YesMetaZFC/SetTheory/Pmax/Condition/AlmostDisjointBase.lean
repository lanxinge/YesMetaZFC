import YesMetaZFC.SetTheory.Pmax.Condition.AlmostDisjointRule
import YesMetaZFC.SetTheory.Ord.Code.NaturalReflection

/-! # 由自然数配对的纤维生成初始无限族 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

variable (K : M.Models KP) in
set_predicate Co_ad_pair0_d / co_ad_pair0_m (ω p n W) in M using K, K.1 :=
  ⟪∃ t ∈ W, ∃ D ∈ W, ∃ a ∈ W, ∃ G ∈ W,
    t ∈ ω ∧ Oc_square_d(t,D,a,G) ∧ p ∈ D ∧ rd_entry0_sat_l(p,n,G)⟫

theorem co_ad_pair0_delta_l {n} (ω p a W : Term n) : (co_ad_pair0_m ω p a W).IsDelta0 :=
  .existsMem _ <| .existsMem _ <| .existsMem _ <| .existsMem _ <|
    .conj (.mem ..) (.conj (oc_square_delta_l ..) (.conj (.mem ..) (rd_entry0_delta_l ..)))

def co_ad_pair_s : S1_binary 1 where
  matrix := {code := closedₛ co_ad_pair0_m (.bound 3) (.bound 2) (.bound 1) .newest,delta0 := deltaₛ co_ad_pair0_delta_l ..}

def co_ad_pair_env_l (ω : M.Domain) : Env M 1 := ⟨fun _ => ω,fun _ => ω⟩

theorem co_ad_pair_sat_l (K : M.Models KP) (ω p n : M.Domain) :
    co_ad_pair_s.schema.denote (co_ad_pair_env_l ω) p n ↔ ∃ t D a G,
      M.mem t ω ∧ Oc_square_d t D a G ∧ M.mem p D ∧ Rd_entry_d p n G := by
  rw [S1_binary.sat_l]
  have read W : co_ad_pair_s.matrix.toUnarySchema.denote (((co_ad_pair_env_l ω).push p).push n) W ↔
      Co_ad_pair0_d ω p n W := by
    simp only [co_ad_pair_s, schema_read]
    exact co_ad_pair0_sat_l K ..
  constructor
  · rintro ⟨W,h⟩
    obtain ⟨t,_,D,_,a,_,G,_,ht,h,d,p⟩ := (read W).mp h
    exact ⟨t,D,a,G,ht,h,d,p⟩
  · rintro ⟨t,D,a,G,ht,h,d,p⟩
    obtain ⟨W,cover⟩ := kp_finite_cover_l K [t,D,a,G]
    exact ⟨W,(read W).mpr ⟨t,(cover t (by simp)).2,D,(cover D (by simp)).2,
      a,(cover a (by simp)).2,G,(cover G (by simp)).2,ht,h,d,p⟩⟩

theorem co_ad_pair_code_l (Z : M.Models ZF) {ω p n i j : M.Domain} (tag : KPair_d M p i j)
    (h : co_ad_pair_s.schema.denote (co_ad_pair_env_l ω) p n) : Oc_pair_d (kp_pair_l (ZF.modelsKP Z)) i j n := by
  obtain ⟨t,D,a,G,_,cert,pD,pn⟩ := (co_ad_pair_sat_l (ZF.modelsKP Z) ω p n).mp h
  exact ((cert.codes_l Z i j n).mpr ⟨p,pD,tag,pn⟩).1

theorem co_ad_pair_up_l (e : N.Domain → M.Domain)
    (ei : Function.Injective e) (ef : ∀ x y, M.mem y (e x) ↔ ∃ z, N.mem z x ∧ e z = y)
    {w p n : N.Domain} (cert : co_ad_pair_s.schema.denote (co_ad_pair_env_l w) p n) :
    co_ad_pair_s.schema.denote (co_ad_pair_env_l (e w)) (e p) (e n) := by
  obtain ⟨V,mat⟩ := (co_ad_pair_s.sat_l (co_ad_pair_env_l w) p n).mp cert
  refine (co_ad_pair_s.sat_l (co_ad_pair_env_l (e w)) (e p) (e n)).mpr
    ⟨e V,(UnarySchema.denote_iff co_ad_pair_s.matrix.toUnarySchema _ _).mpr ?_⟩
  let ρ := (((co_ad_pair_env_l w).push p).push n).push V
  have h := (delta0_image_l e ei ef co_ad_pair_s.matrix.delta0 ρ).mp
    ((UnarySchema.denote_iff co_ad_pair_s.matrix.toUnarySchema _ V).mp mat)
  have env : image_env_l e ρ = (((co_ad_pair_env_l (e w)).push (e p)).push (e n)).push (e V) := by
    simp only [ρ,image_env_push_l]
    rfl
  exact env ▸ h

set_predicate Co_ad_cell0_d / co_ad_cell0_m (ω X C i r) in M :=
  ⟪r ⊆ ω ∧ ∀ n ∈ ω, n ∈ r ↔ ∃ j ∈ ω, ∃ p ∈ X, kpair0_sat_l(p,i,j) ∧ rd_entry0_sat_l(p,n,C)⟫

theorem co_ad_cell0_delta_l {n} (ω X C i r : Term n) : (co_ad_cell0_m ω X C i r).IsDelta0 :=
  .conj (.atom ..) (.forallMem _ (.iff (.mem ..) (.existsMem _ (.existsMem _
    (.conj (kpair0_delta_l ..) (rd_entry0_delta_l ..))))))

variable (K : M.Models KP) in
set_predicate Co_ad_base_d / co_ad_base_m (ω B) in M using K, K.1 :=
  ⟪∃ X C Y, Oc_grid_d(ω,X) ∧ Fn0_d(X,ω,C) ∧ Fn0_d(ω,Y,B) ∧
    (∀ p ∈ X, ∀ n ∈ ω, rd_entry0_sat_l(p,n,C) → ∃ W, Co_ad_pair0_d(ω,p,n,W)) ∧
    ∀ i ∈ ω, ∀ r ∈ Y, rd_entry0_sat_l(i,r,B) → Co_ad_cell0_d(ω,X,C,i,r)⟫

/-- 每个有限方块证书都已在目标 KP 模型中。Σ₁ 收集配对值，再以有界分离造出各纤维和整列。 -/
theorem co_ad_base_exists_l (Z : M.Models ZF) (wf : WellFounded M.mem) (k : N.Models KP)
    (e : N.Domain → M.Domain) (ei : Function.Injective e)
    (ef : ∀ x y, M.mem y (e x) ↔ ∃ z, N.mem z x ∧ e z = y)
    {ω : M.Domain} (hw : M.IsOmega ω) {w : N.Domain} (nw : N.IsOmega w) (wω : e w = ω) :
    ∃ B, Co_ad_base_d w B := by
  let kp := ZF.modelsKP Z
  let I := kp_pair_l kp
  let J := kp_pair_l k
  obtain ⟨X,hX⟩ := rd_fun_exists_l k .prod w w w
  have prod : N.IsCartesianProduct J X w w := fun p => (hX p).trans
    ⟨fun ⟨a,b,aw,bw,tag⟩ => ⟨a,aw,b,bw,tag⟩,fun ⟨a,aw,b,bw,tag⟩ => ⟨a,b,aw,bw,tag⟩⟩
  have grid := (oc_grid_read_l k.1 (KP.exists_pair k)).mpr prod
  have exists_value p (pX : N.mem p X) : ∃ n, co_ad_pair_s.schema.denote (co_ad_pair_env_l w) p n := by
    obtain ⟨i,iw,j,jw,tag⟩ := (prod p).mp pX
    obtain ⟨t,tw,it,jt⟩ : ∃ t, N.mem t w ∧ N.mem i t ∧ N.mem j t := by
      rcases (nw.isOrdinal k).wellOrder.linear.compare i iw j jw with eq | ij | ji
      · obtain ⟨t,st,tw⟩ := nw.1.2 j jw
        exact ⟨t,tw,(st i).mpr (.inr eq),st.predecessor_mem⟩
      · obtain ⟨t,st,tw⟩ := nw.1.2 j jw
        exact ⟨t,tw,(st i).mpr (.inl ij),st.predecessor_mem⟩
      · obtain ⟨t,st,tw⟩ := nw.1.2 i iw
        exact ⟨t,tw,st.predecessor_mem,(st j).mpr (.inl ji)⟩
    obtain ⟨D,a,G,cert,_⟩ := oc_finite_square_down_l Z wf k e ei ef hw wω tw
    have pD := ((oc_grid_read_l k.1 (KP.exists_pair k)).mp cert.2.1 p).mpr ⟨i,it,j,jt,tag⟩
    obtain ⟨n,_,pn⟩ := cert.2.2.2.1.2.1 p pD
    exact ⟨n,(co_ad_pair_sat_l k w p n).mpr ⟨t,D,a,G,tw,cert,pD,pn⟩⟩
  have classify p (pX : N.mem p X) n (h : co_ad_pair_s.schema.denote (co_ad_pair_env_l w) p n) :
      ∃ i j, N.mem i w ∧ N.mem j w ∧ KPair_d N p i j ∧ Oc_pair_d I (e i) (e j) (e n) := by
    obtain ⟨i,iw,j,jw,tag⟩ := (prod p).mp pX
    exact ⟨i,j,iw,jw,tag,co_ad_pair_code_l Z (image_kpair_l e ef tag) (co_ad_pair_up_l e ei ef h)⟩
  obtain ⟨C,fn,read⟩ := s1_function_l k co_ad_pair_s (co_ad_pair_env_l w) X w exists_value (by
    intro p pX n m pn pm
    obtain ⟨i,j,_,_,tag,h⟩ := classify p pX n pn
    obtain ⟨a,b,_,_,tag',g⟩ := classify p pX m pm
    obtain ⟨rfl,rfl⟩ := kpair_injective_l N tag tag'
    exact ei (oc_pair_unique_l I Z h g)) (by
    intro p pX n pn
    obtain ⟨i,j,iw,jw,_,h⟩ := classify p pX n pn
    exact (image_member_l e ei ef).mp (wω.symm ▸ oc_pair_natural_l I Z hw
      (wω ▸ (image_member_l e ei ef).mpr iw) (wω ▸ (image_member_l e ei ef).mpr jw) h))
  let φ : Delta0BinarySchema 3 := {
    code := closedₛ co_ad_cell0_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest
    delta0 := deltaₛ co_ad_cell0_delta_l .. }
  let ρ : Env N 3 := ⟨fun i => [w,X,C].get i,fun _ => w⟩
  have sat i r : φ.toBinarySchema.denote ρ i r ↔ Co_ad_cell0_d w X C i r := readₛ co_ad_cell0_sat_l (hE := k.1) ..
  have total i : ∃ r, φ.toBinarySchema.denote ρ i r := by
    let ψ : Delta0UnarySchema 4 := {
      code := closedₛ Formula.existsMem (.bound 1) (Formula.existsMem (.bound 3)
        (.conj (kpair0_m .newest (.bound 6) (.bound 1)) (rd_entry0_m .newest (.bound 2) (.bound 5))))
      delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (rd_entry0_delta_l ..))) }
    let η := ρ.push i
    let θ : Env N 4 := ⟨fun j => [w,X,C,i].get j,η.free⟩
    have cells n : ψ.toUnarySchema.denote θ n ↔ ∃ j, N.mem j w ∧ ∃ p, N.mem p X ∧
        KPair_d N p i j ∧ Rd_entry_d p n C := by
      simp only [ψ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,kpair0_sat_l k.1,rd_entry0_sat_l k.1]
      rfl
    obtain ⟨r,hr⟩ := KP.separation_exists_d k ψ θ w
    exact ⟨r,(sat i r).mpr ⟨fun n nr => ((hr n).mp nr).1,fun n nw =>
      (hr n).trans ((and_iff_right nw).trans (cells n))⟩⟩
  have unique i r t (hr : φ.toBinarySchema.denote ρ i r) (ht : φ.toBinarySchema.denote ρ i t) : r = t := by
    have a := (sat i r).mp hr
    have b := (sat i t).mp ht
    exact k.1.eq_of_same_members r t fun n => ⟨fun nr => (b.2 n (a.1 n nr)).mpr ((a.2 n (a.1 n nr)).mp nr),
      fun nt => (a.2 n (b.1 n nt)).mpr ((b.2 n (b.1 n nt)).mp nt)⟩
  let χ := S1_binary.of_delta0 φ
  have laws i r := S1_binary.of_delta0_sat_l φ ρ i r
  obtain ⟨Y,yr⟩ := KP.d0_image_l k φ ρ w (fun i _ => total i) (fun i _ => unique i)
  obtain ⟨B,b,observe⟩ := s1_function_l k χ ρ w Y (fun i _ => (total i).imp fun r h => (laws i r).mpr h)
    (fun i _ r t h g => unique i r t ((laws i r).mp h) ((laws i t).mp g))
    (fun i iw r h => (yr r).mpr ⟨i,iw,(laws i r).mp h⟩)
  refine ⟨B,X,C,Y,grid,fn,b,?_,fun i _ r _ ir => (sat i r).mp ((laws i r).mp ((observe i r).mp ir).2)⟩
  intro p _ n _ pn
  obtain ⟨W,h⟩ := (co_ad_pair_s.sat_l (co_ad_pair_env_l w) p n).mp ((read p n).mp pn).2
  exact ⟨W,(co_ad_pair0_sat_l k (((co_ad_pair_env_l w).push p).push n |>.push W)
    (.bound 3) (.bound 2) (.bound 1) .newest).mp h⟩

def Co_ad_rows_d (ω B : M.Domain) : Prop :=
  (∀ i r, Rd_entry_d i r B → M.MemberSubset r ω ∧ ∀ n, M.mem n ω → ∃ m, M.mem m r ∧ M.mem n m) ∧
  ∀ i j r t, Rd_entry_d i r B → Rd_entry_d j t B → i ≠ j →
    ∃ b, M.mem b ω ∧ ∀ m, M.mem m r → M.mem m t → M.mem m b

/-- 初始分块公式连同每一项的有限配对证书可经传递包含上传。 -/
theorem co_ad_base_image_l (k : N.Models KP) (l : M.Models KP) (e : N.Domain → M.Domain)
    (ei : Function.Injective e) (ef : ∀ x y, M.mem y (e x) ↔ ∃ z, N.mem z x ∧ e z = y)
    {w B : N.Domain} (base : Co_ad_base_d w B) : Co_ad_base_d (e w) (e B) := by
  obtain ⟨X,C,Y,grid,fn,b,codes,cells⟩ := base
  have push {A R T : N.Domain} (fn : Fn0_d A R T) : Fn0_d (e A) (e R) (e T) := by
    let ρ : Env N 3 := ⟨fun i => [A,R,T].get i,fun _ => T⟩
    exact (fn0_sat_l l.1 (image_env_l e ρ) (.bound 0) (.bound 1) (.bound 2)).mp
      ((delta0_image_l e ei ef (fn0_delta_l ..) ρ).mp ((fn0_sat_l k.1 ρ ..).mpr fn))
  let ρ : Env N 2 := ⟨fun i => [w,X].get i,fun _ => w⟩
  have g := (oc_grid_sat_l (hE := l.1) (image_env_l e ρ) (.bound 0) (.bound 1)).mp
    ((delta0_image_l e ei ef (oc_grid_delta_l ..) ρ).mp ((oc_grid_sat_l (hE := k.1) ρ ..).mpr grid))
  refine ⟨e X,e C,e Y,g,push fn,push b,?_,?_⟩
  · intro p hp n hn pn
    obtain ⟨q,hq,rfl⟩ := (ef X p).mp hp
    obtain ⟨a,ha,rfl⟩ := (ef w n).mp hn
    obtain ⟨W,hW⟩ := codes q hq a ha ((image_entry_iff_l e ei ef (KP.exists_pair k) l.1 q a C).mpr pn)
    let τ : Env N 4 := ⟨fun i => [w,q,a,W].get i,fun _ => w⟩
    exact ⟨e W,(co_ad_pair0_sat_l l (image_env_l e τ) (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mp
      ((delta0_image_l e ei ef (co_ad_pair0_delta_l ..) τ).mp ((co_ad_pair0_sat_l k τ ..).mpr hW))⟩
  · intro i iw r ry ir
    obtain ⟨j,jw,rfl⟩ := (ef w i).mp iw
    obtain ⟨s,sy,rfl⟩ := (ef Y r).mp ry
    have h := cells j jw s sy ((image_entry_iff_l e ei ef (KP.exists_pair k) l.1 j s B).mpr ir)
    let τ : Env N 5 := ⟨fun i => [w,X,C,j,s].get i,fun _ => w⟩
    exact (co_ad_cell0_sat_l (hE := l.1) (image_env_l e τ) (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).mp
      ((delta0_image_l e ei ef (co_ad_cell0_delta_l ..) τ).mp ((co_ad_cell0_sat_l (hE := k.1) τ ..).mpr h))

/-- 纤维成员关系由环境中的实际自然数配对确定。 -/
theorem co_ad_base_cell_l (Z : M.Models ZF) (k : N.Models KP)
    (e : N.Domain → M.Domain) (ei : Function.Injective e)
    (ef : ∀ x y, M.mem y (e x) ↔ ∃ z, N.mem z x ∧ e z = y)
    {w B i r : N.Domain} (base : Co_ad_base_d w B) (ir : Rd_entry_d i r B) :
    N.mem i w ∧ ∀ n, N.mem n r ↔ N.mem n w ∧ ∃ j, N.mem j w ∧
      Oc_pair_d (kp_pair_l (ZF.modelsKP Z)) (e i) (e j) (e n) := by
  obtain ⟨X,C,Y,grid,fn,b,codes,cells⟩ := base
  have iw := (b.bound_l ir).1
  have cell := cells i iw r (b.bound_l ir).2 ir
  have prod := (oc_grid_read_l k.1 (KP.exists_pair k)).mp grid
  have read {p j n} (pX : N.mem p X) (tag : KPair_d N p i j) (pn : Rd_entry_d p n C) :
      Oc_pair_d (kp_pair_l (ZF.modelsKP Z)) (e i) (e j) (e n) := by
    obtain ⟨W,h⟩ := codes p pX n (fn.bound_l pn).2 pn
    have cert := (co_ad_pair_s.sat_l (co_ad_pair_env_l w) p n).mpr ⟨W,
      (co_ad_pair0_sat_l k (((co_ad_pair_env_l w).push p).push n |>.push W)
        (.bound 3) (.bound 2) (.bound 1) .newest).mpr h⟩
    exact co_ad_pair_code_l Z (image_kpair_l e ef tag) (co_ad_pair_up_l e ei ef cert)
  refine ⟨iw,fun n => ⟨?_,?_⟩⟩
  · intro nr
    have nw := cell.1 n nr
    obtain ⟨j,jw,p,pX,tag,pn⟩ := (cell.2 n nw).mp nr
    exact ⟨nw,j,jw,read pX tag pn⟩
  · rintro ⟨nw,j,jw,code⟩
    obtain ⟨p,tag⟩ := (kp_pair_l k).total i j
    have pX := (prod p).mpr ⟨i,iw,j,jw,tag⟩
    obtain ⟨m,_,pm⟩ := fn.2.1 p pX
    have eq := ei (oc_pair_unique_l (kp_pair_l (ZF.modelsKP Z)) Z (read pX tag pm) code)
    exact (cell.2 n nw).mpr ⟨j,jw,p,pX,tag,eq ▸ pm⟩

/-- 两个传递模型中构造的同编号纤维具有完全相同的环境像。 -/
theorem co_ad_base_cell_image_l (Z : M.Models ZF) (k : N.Models KP)
    (e : N.Domain → M.Domain) (ei : Function.Injective e)
    (ef : ∀ x y, M.mem y (e x) ↔ ∃ z, N.mem z x ∧ e z = y)
    {w B i r : N.Domain} (base : Co_ad_base_d w B) (ir : Rd_entry_d i r B) (m : M.Domain) :
    M.mem m (e r) ↔ M.mem m (e w) ∧ ∃ j, M.mem j (e w) ∧
      Oc_pair_d (kp_pair_l (ZF.modelsKP Z)) (e i) j m := by
  have cell := (co_ad_base_cell_l Z k e ei ef base ir).2
  constructor
  · intro mr
    obtain ⟨n,nr,rfl⟩ := (ef r m).mp mr
    obtain ⟨nw,j,jw,h⟩ := (cell n).mp nr
    exact ⟨(image_member_l e ei ef).mpr nw,e j,(image_member_l e ei ef).mpr jw,h⟩
  · rintro ⟨mw,j,jw,h⟩
    obtain ⟨n,nw,rfl⟩ := (ef w m).mp mw
    obtain ⟨a,aw,rfl⟩ := (ef w j).mp jw
    exact (image_member_l e ei ef).mpr ((cell n).mpr ⟨nw,a,aw,h⟩)

/-- 自然数配对的各个留数类在目标模型中无界且两两不交。 -/
theorem co_ad_base_rows_l (Z : M.Models ZF) (k : N.Models KP)
    (e : N.Domain → M.Domain) (ei : Function.Injective e)
    (ef : ∀ x y, M.mem y (e x) ↔ ∃ z, N.mem z x ∧ e z = y)
    {w B : N.Domain} (nw : N.IsOmega w) (mw : M.IsOmega (e w)) (base : Co_ad_base_d w B) :
    Co_ad_rows_d w B := by
  let I := kp_pair_l (ZF.modelsKP Z)
  have rows {i r} (ir : Rd_entry_d i r B) := co_ad_base_cell_l Z k e ei ef base ir
  obtain ⟨X,C,Y,grid,fn,_,codes,_⟩ := base
  refine ⟨?_,?_⟩
  · intro i r ir
    have cell := rows ir
    refine ⟨fun n nr => ((cell.2 n).mp nr).1,?_⟩
    intro n nw'
    obtain ⟨j,s,jw⟩ := nw.1.2 n nw'
    obtain ⟨q,pair⟩ := (kp_pair_l k).total i j
    have qX := ((oc_grid_read_l k.1 (KP.exists_pair k)).mp grid q).mpr ⟨i,cell.1,j,jw,pair⟩
    obtain ⟨m,mw',qm⟩ := fn.2.1 q qX
    obtain ⟨W,h⟩ := codes q qX m mw' qm
    have cert := (co_ad_pair_s.sat_l (co_ad_pair_env_l w) q m).mpr ⟨W,
      (co_ad_pair0_sat_l k (((co_ad_pair_env_l w).push q).push m |>.push W)
        (.bound 3) (.bound 2) (.bound 1) .newest).mpr h⟩
    have code := co_ad_pair_code_l Z (image_kpair_l e ef pair) (co_ad_pair_up_l e ei ef cert)
    exact ⟨m,(cell.2 m).mpr ⟨mw',j,jw,code⟩,(image_member_l e ei ef).mp
      (oc_pair_right_bound_l I Z mw ((image_member_l e ei ef).mpr cell.1)
        ((image_member_l e ei ef).mpr jw) code (e n) ((image_member_l e ei ef).mpr s.predecessor_mem))⟩
  · intro i j r t ir jt ij
    obtain ⟨z,_,zw⟩ := nw.1.1
    refine ⟨z,zw,fun m mr mt => False.elim ?_⟩
    obtain ⟨_,a,_,h⟩ := ((rows ir).2 m).mp mr
    obtain ⟨_,a',_,h'⟩ := ((rows jt).2 m).mp mt
    exact ij (ei (oc_pair_injective_l I Z h h').1)

end YesMetaZFC.SetTheory.Pmax
