import YesMetaZFC.SetTheory.Pmax.Closure.CriticalPairedSchedule

/-! # 配对阶段实际选择正集并兑现旧滤子记录 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal LargeCardinal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "K" => ZF.modelsKP (ZFC.models_zf_l CM)
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))

variable (z : M.Models ZF) in
/-- 逆函数指出此前的阶段，两张原根箭头和两行滤子同时读取该步的成员决定。 -/
set_predicate Cl_pair_bit_d / cl_pair_bit_m (o A B g ξ G H U) in M using z.1 :=
  ⟪∀ i, rd_entry0_sat_l(ξ,i,g) → ∃ j p q V a b,
    KP.succ0_sat_l(j,i) ∧ It_map_d(G,o,i,p) ∧ It_map_d(G,o,ξ,q) ∧
    rd_entry0_sat_l(A,a,p) ∧ rd_entry0_sat_l(B,b,q) ∧ rd_entry0_sat_l(j,V,H) ∧ (a ∈ V ↔ b ∈ U)⟫

set_predicate Cl_pair_disjoint_d / cl_pair_disjoint_m (A B) in M :=
  ⟪∀ x ∈ A, ¬ x ∈ B⟫

/-- 真正的原正集泛型不能同时接受一对不相交的集合。 -/
private theorem cl_pair_filter_disjoint_l {ω c X R κ J P q U a b : M.Domain}
    (row : Co_row_d Z ω c X R κ J P) (gen : Il_pos_generic_d X R κ J q U)
    (dis : Cl_pair_disjoint_d a b) (aU : M.mem a U) (bU : M.mem b U) : False := by
  obtain ⟨d,dU,da,db⟩ := gen.2.2.2.2.2.2.1 a aU b bU
  have dX := gen.2.1 d dU
  have empty x (xd : M.mem x d) : False := by
    have xX := row.transitive d dX x xd
    have x_d := (row.model.2 x d).mpr ⟨xX,dX,xd⟩
    exact dis x ((row.model.2 x a).mp (da.2.2 x xX x_d)).2.2
      ((row.model.2 x b).mp (db.2.2 x xX x_d)).2.2
  obtain ⟨o,oEmpty,oJ⟩ := row.ideal.1.2.1
  have dJ := row.ideal.1.2.2.1 o ⟨d,dX⟩ oJ (fun x xd => (empty x.val ((row.model.2 x.val d).mp xd).2.2).elim)
  exact ((gen.2.2.1 d dX).mp ((gen.2.2.2.1 d dU).1)).2 dJ

/-- 在配对的后一个阶段，由旧滤子决定在两个原正集的像中选择哪一个。
    其他阶段保留 Ulam 选择。两种情况都生成同一个原后继算子的真实延长。 -/
theorem cl_paired_advance_l
    {ω Ω z c₀ X₀ R₀ κ₀ J₀ P₀ A₀ B₀ B₁ S₀ D₀ E₀ g α T Q G H E : M.Domain}
    (hw : M.IsOmega ω) (dc : Dc_d I ω) (limΩ : M.IsLimitOrdinal Ω) (hΩ : M.IsHartogsNumber I Ω ω)
    (αΩ : α = Ω ∨ M.mem α Ω) (zero : ∀ x, ¬ M.mem x z)
    (iter : Co_iterable_d Z ω Ω z c₀ κ₀ J₀) (root : Co_row_d Z ω c₀ X₀ R₀ κ₀ J₀ P₀)
    (aX : M.mem A₀ X₀) (bX : M.mem B₀ X₀) (b'X : M.mem B₁ X₀)
    (bpos : Id_pos_d κ₀ J₀ B₀) (b'pos : Id_pos_d κ₀ J₀ B₁) (disB : Cl_pair_disjoint_d B₀ B₁)
    (gf : M.IsSetFunctionFromTo I g E₀ D₀) (earlier : ∀ i j, Rd_entry_d j i g → M.mem i j)
    (apart : ∀ i, M.mem i E₀ → ¬ M.mem i D₀)
    (kept : ∀ t U, Rd_entry_d t U S₀ → M.MemberSubset U D₀)
    (dis : ∀ p q C D, Rd_entry_d p C S₀ → Rd_entry_d q D S₀ → p ≠ q → ∀ a, M.mem a C → ¬ M.mem a D)
    {S : M.Domain} (points : ∀ a, M.mem a E₀ → Cl_root_point_d CM ω z c₀ κ₀ J₀ S a)
    (hist : Co_history_d Z ω Ω z c₀ κ₀ J₀ S₀ α T Q G H E) :
    ∃ β T' Q' G' H' E', M.SuccessorOf β α ∧ Co_history_d Z ω Ω z c₀ κ₀ J₀ S₀ β T' Q' G' H' E' ∧
      Co_keeps_d α Q G H E Q' G' H' E' ∧
      ∀ ξ, M.SuccessorOf α ξ → ∃ U, Rd_entry_d α U H' ∧ Cl_pair_bit_d z A₀ B₀ g ξ G' H' U := by
  classical
  have old := hist
  obtain ⟨diag,lin,zc,stage,ef,eb,hi,steps,limits,_⟩ := old
  have rows i (ia : M.mem i α) : ∃ d Y R, Rd_entry_d i d Q ∧ M.TransitiveSet Y ∧ Smem_d I d Y R := by
    obtain ⟨d,Y,R,id,tr,src,_⟩ := stage i ia
    exact ⟨d,Y,R,id,tr,src⟩
  have trans : Co_trans_history_d Z ω z c₀ κ₀ J₀ α T Q G H := ⟨diag,lin,zc,rows,steps,limits,hi⟩
  have enums i e (ie : Rd_entry_d i e E) : M.IsSetFunction I e := by
    obtain ⟨iα,iΩ⟩ := eb i e ie
    obtain ⟨_,_,_,_,_,_,only⟩ := stage i iα
    obtain ⟨_,f,if',fn,_⟩ := co_enum_read_l Z (only iΩ)
    exact ef.2 i f e if' ie ▸ fn.1
  let policy (ξ p _ _ A : M.Domain) := ∀ i, Rd_entry_d ξ i g → ∃ j q V a b n,
    M.SuccessorOf j i ∧ M.mem j α ∧ It_map_d G z i q ∧ Rd_entry_d A₀ a q ∧
    Rd_entry_d B₀ b p ∧ Rd_entry_d B₁ n p ∧ Rd_entry_d j V H ∧ Cl_pair_disjoint_d b n ∧
    (M.mem a V ∧ A = b ∨ ¬ M.mem a V ∧ A = n)
  obtain ⟨β,T',Q',G',H',E',hβ,new,keep,chosen⟩ := co_scheduled_advance_seed_l CM (policy := policy)
    hw dc limΩ hΩ αΩ zero iter root hist (by
      intro ξ d X R p k J P hα ξd zp kk jJ row
      by_cases next : ∃ i, Rd_entry_d ξ i g
      · obtain ⟨i,ξi⟩ := next
        have eξ := gf.input_mem_of_pairMember ξi
        have ξα := hα.predecessor_mem
        have iξ := earlier i ξ ξi
        have iα := diag.order.ordinal.transitive ξ ξα i iξ
        have m := diag.elementary z ξ p c₀ X₀ R₀ d X R zp zc ξd root.model.1 row.model.1
        obtain ⟨p',zp',kk'⟩ := (points ξ eξ).2.2.1 trans ξα
        have eq := diag.map_unique_l Z zp' zp
        have kξ := m.1.1.1.2 κ₀ k ξ kk (eq ▸ kk')
        have noReq C (req : Co_seed_request_d S₀ E G ξ k J C) : False := by
          obtain ⟨_,_,i,n,t,D,e,B,q,_,tD,kD,_,_,_,_⟩ := req
          exact apart ξ eξ (kept t D tD ξ (kξ ▸ kD))
        obtain ⟨j,oj,sj⟩ := KP.ordinal_successor_l K (diag.order.ordinal.mem iα)
        have ojα := ordinal_down_l K oj diag.order.ordinal (b := ξ) (fun x hx => ((sj x).mp hx).elim
          ((diag.order.ordinal.mem ξα).transitive i iξ x) (fun e => (Z.1.eq_of_same_members x i e).symm ▸ iξ)) ξα
        obtain ⟨V,jV,_⟩ := steps.2 j i ojα sj
        obtain ⟨q,zq⟩ := trans.root_leg_l Z zero iα
        obtain ⟨d',X',R',id,_,src⟩ := rows i iα
        have mq := diag.elementary z i q c₀ X₀ R₀ d' X' R' zq zc id root.model.1 src.1
        obtain ⟨a,_,Aa⟩ := mq.1.1.2.2 A₀ aX
        obtain ⟨b,bX',Bb⟩ := m.1.1.2.2 B₀ bX
        obtain ⟨n,nX',Bn⟩ := m.1.1.2.2 B₁ b'X
        have pos {B y : M.Domain} (By : Rd_entry_d B y p) (yX : M.mem y X) (h : Id_pos_d κ₀ J₀ B) :
            M.mem y P ∧ ¬ M.mem y J :=
          ⟨(row.power y).mpr ⟨yX,(m.subset_l Z hw root.transitive row.transitive root.model row.model By kk).mp h.1⟩,
          fun hy => h.2 ((m.member_l I Z hw root.model row.model By jJ).mpr hy)⟩
        let φ := cl_pair_disjoint_m (.bound (0 : Fin 2)) (.bound 1)
        let ρ : Env M 2 := ⟨Fin.cases B₀ (fun _ => B₁),fun _ => B₀⟩
        let τ : Env M 2 := ⟨Fin.cases b (fun _ => n),fun _ => b⟩
        have dis' := (cl_pair_disjoint_sat_l τ ..).mp ((smap_delta_l I Z hw root.transitive row.transitive
          root.model row.model m φ (cl_pair_disjoint_m_freeClosed _ _ rfl rfl) (.forallMem _ (.neg (.mem ..)))
          ρ τ (Fin.cases Bb fun _ => Bn)).mp ((cl_pair_disjoint_sat_l ρ ..).mpr disB))
        have captured {L : M.Domain} (h : M.mem a V ∧ L = b ∨ ¬ M.mem a V ∧ L = n) : policy ξ p k J L := by
          intro i' hit
          have eq := gf.1.2 ξ i i' ξi hit
          exact ⟨j,q,V,a,b,n,eq ▸ sj,ojα,eq ▸ zq,Aa,Bb,Bn,jV,dis',h⟩
        by_cases h : M.mem a V
        · exact ⟨b,(pos Bb bX' bpos).1,(pos Bb bX' bpos).2,fun C req => (noReq C req).elim,captured (Or.inl ⟨h,rfl⟩)⟩
        · exact ⟨n,(pos Bn nX' b'pos).1,(pos Bn nX' b'pos).2,fun C req => (noReq C req).elim,captured (Or.inr ⟨h,rfl⟩)⟩
      · obtain ⟨A,_,AP,nJ,only⟩ := co_seed_selection_l Z diag ξd row.model.1 row.power row.kappa_mem
          (row.proper_l Z) ef enums dis
        exact ⟨A,AP,nJ,only,fun i h => (next ⟨i,h⟩).elim⟩)
  refine ⟨β,T',Q',G',H',E',hβ,new,keep,?_⟩
  intro ξ hα
  obtain ⟨p,k,J,A,U,zp,kk,jJ,αU,AU,decision⟩ := chosen ξ hα
  refine ⟨U,αU,?_⟩
  intro i gi
  obtain ⟨j,q,V,a,b,n,ji,jα,zq,Aa,Bb,Bn,jV,bd,sign⟩ := decision i gi
  have ξα := hα.predecessor_mem
  have iα := diag.order.ordinal.transitive ξ ξα i (earlier i ξ gi)
  obtain ⟨d,X,R,ξd,tr,src⟩ := rows ξ ξα
  have m := diag.elementary z ξ p c₀ X₀ R₀ d X R zp zc ξd root.model.1 src.1
  obtain ⟨k',J',P,kk',jJ',_,row⟩ := root.image_l Z hw tr src m
  have kEq := m.1.1.1.2 κ₀ k' k kk' kk
  have jEq := m.1.1.1.2 J₀ J' J jJ' jJ
  subst k' J'
  obtain ⟨diag',lin',_,stage',_,_,_,steps',_,_⟩ := new
  obtain ⟨d',Y,R',αd',_,src',_⟩ := stage' α hβ.predecessor_mem
  obtain ⟨f,ξf⟩ := diag'.map_l Z (lin' ξ α hβ.predecessor_mem ξα)
  obtain ⟨V',αV',archive⟩ := steps'.2 α ξ hβ.predecessor_mem hα
  have eq := steps'.1.2 α V' U αV' αU
  have leg := archive p k J d X R d' Y R' f ((keep.2.1 z ξ p ξα).mpr zp) kk jJ
    ((keep.1 ξ ξα d).mpr ξd) src.1 αd' src'.1 ξf
  obtain ⟨q₀,_,_,_,_,_,_,_,_,_,_,_,filter,_⟩ := leg
  have both : M.mem a V ↔ M.mem b U := by
    rcases sign with ⟨ha,Ae⟩ | ⟨na,Ae⟩
    · exact ⟨fun _ => Ae ▸ AU,fun _ => ha⟩
    · exact ⟨fun h => (na h).elim,fun h => (cl_pair_filter_disjoint_l CM row (eq ▸ filter) bd h (Ae ▸ AU)).elim⟩
  exact ⟨j,q,p,V,a,b,ji,(keep.2.1 z i q iα).mpr zq,(keep.2.1 z ξ p ξα).mpr zp,
    Aa,Bb,(keep.2.2.1 j jα V).mpr jV,both⟩

end YesMetaZFC.SetTheory.Pmax
