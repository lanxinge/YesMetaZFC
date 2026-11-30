import YesMetaZFC.SetTheory.Pmax.Closure.CanonicalOrder

/-! # 在同一弱源内收集规范函数及回归见证 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

variable (K₀ : M.Models KP) in
set_predicate Cl_otp_d / cl_otp_m (i β p θ) in M using K₀, K₀.1 :=
  ⟪∃ A R F, Cl_slice0_d(i,β,p,A,R,θ,F)⟫

variable (K : M.Models KP) in
private set_predicate Cl_otp_box0_d / cl_otp_box0_m (i β p θ W) in M using K, K.1 :=
  ⟪∃ A ∈ W, ∃ R ∈ W, ∃ F ∈ W, Cl_slice0_d(i,β,p,A,R,θ,F)⟫

private theorem cl_otp_box0_delta_l {d} (i β p θ W : Term d) : (cl_otp_box0_m i β p θ W).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (cl_slice0_delta_l ..)))

private def cl_otp_s : S1_binary 2 where
  matrix := {
    code := closedₛ cl_otp_box0_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest
    delta0 := deltaₛ cl_otp_box0_delta_l ..}

private theorem cl_otp_s1_sat_l (K : M.Models KP) (β p i θ : M.Domain) :
    cl_otp_s.schema.denote (⟨Fin.cases β (fun _ => p),fun _ => p⟩ : Env M 2) i θ ↔ Cl_otp_d i β p θ := by
  rw [S1_binary.sat_l]
  have read W : cl_otp_s.matrix.toUnarySchema.denote (((⟨Fin.cases β (fun _ => p),fun _ => p⟩ : Env M 2).push i).push θ) W ↔ Cl_otp_box0_d i β p θ W := by
    simp only [schema_read, cl_otp_s]
    exact cl_otp_box0_sat_l K ..
  constructor
  · rintro ⟨W,h⟩
    obtain ⟨A,_,R,_,F,_,slice⟩ := (read W).mp h
    exact ⟨A,R,F,slice⟩
  · rintro ⟨A,R,F,h⟩
    obtain ⟨W,box⟩ := kp_finite_cover_l K [A,R,F]
    exact ⟨W,(read W).mpr ⟨A,(box A (by simp)).2,R,(box R (by simp)).2,F,(box F (by simp)).2,h⟩⟩

/-- KP 的 Σ₁ 收集把逐点序型收成真正的函数图，图中每一值有原截面证书。 -/
theorem cl_canonical_exists_l (K : M.Models KP) (sep : Sep_schema_d M) {κ β p : M.Domain}
    (o : M.IsOrdinal β) : ∃ f, M.IsSetFunction (kp_pair_l K) f ∧
      ∀ i θ, Rd_entry_d i θ f ↔ M.mem i κ ∧ Cl_otp_d i β p θ := by
  let ρ : Env M 2 := ⟨Fin.cases β (fun _ => p),fun _ => p⟩
  obtain ⟨f,rows⟩ := KP.s1_graph_l K cl_otp_s ρ κ (fun i _ => by
    obtain ⟨A,R,θ,F,h⟩ := cl_slice_exists_l K sep (i := i) (p := p) o
    exact ⟨θ,(cl_otp_s1_sat_l K β p i θ).mpr ⟨A,R,F,h⟩⟩) (fun i _ x y hx hy => by
    obtain ⟨A,R,F,h⟩ := (cl_otp_s1_sat_l K β p i x).mp hx
    obtain ⟨B,S,G,g⟩ := (cl_otp_s1_sat_l K β p i y).mp hy
    exact cl_slice_unique_l K sep h g)
  have read i θ : Rd_entry_d i θ f ↔ M.mem i κ ∧ Cl_otp_d i β p θ := by
    constructor
    · rintro ⟨t,tag,tf⟩
      obtain ⟨j,jκ,y,h,tag'⟩ := (rows t).mp tf
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag tag'
      exact ⟨jκ,(cl_otp_s1_sat_l K β p i θ).mp h⟩
    · rintro ⟨iκ,h⟩
      obtain ⟨t,tag⟩ := (kp_pair_l K).total i θ
      exact ⟨t,tag,(rows t).mpr ⟨i,iκ,θ,(cl_otp_s1_sat_l K β p i θ).mpr h,tag⟩⟩
  refine ⟨f,⟨fun t tf => ?_,fun i x y ix iy => ?_⟩,read⟩
  · obtain ⟨i,_,y,_,tag⟩ := (rows t).mp tf
    exact ⟨i,y,tag⟩
  · obtain ⟨A,R,F,h⟩ := ((read i x).mp ix).2
    obtain ⟨B,S,G,g⟩ := ((read i y).mp iy).2
    exact cl_slice_unique_l K sep h g

private def Cl_first_d (i β p h n : M.Domain) : Prop :=
  ∃ t θ A R F a, Rd_entry_d i t h ∧ Cl_slice0_d i β p A R θ F ∧ Rd_entry_d a t F ∧
    M.mem n i ∧ Rd_entry_d n a p ∧ ∀ j, M.mem j n → ¬ Rd_entry_d j a p

variable (K : M.Models KP) in
private set_predicate Cl_first_box0_d / cl_first_box0_m (i β p h n W) in M using K, K.1 :=
  ⟪∃ t ∈ W, ∃ θ ∈ W, ∃ A ∈ W, ∃ R ∈ W, ∃ F ∈ W, ∃ a ∈ W,
    rd_entry0_sat_l(i,t,h) ∧ Cl_slice0_d(i,β,p,A,R,θ,F) ∧ rd_entry0_sat_l(a,t,F) ∧
    n ∈ i ∧ rd_entry0_sat_l(n,a,p) ∧ ∀ j ∈ n, ¬ rd_entry0_sat_l(j,a,p)⟫

private theorem cl_first_box0_delta_l {d} (i β p h n W : Term d) : (cl_first_box0_m i β p h n W).IsDelta0 := by
  iterate 6 apply Formula.IsDelta0.existsMem
  exact .conj (rd_entry0_delta_l ..) (.conj (cl_slice0_delta_l ..) (.conj (rd_entry0_delta_l ..)
    (.conj (.mem ..) (.conj (rd_entry0_delta_l ..) (.forallMem _ (.neg (rd_entry0_delta_l ..)))))))

private def cl_first_s : S1_binary 3 where
  matrix := {
    code := closedₛ cl_first_box0_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest
    delta0 := deltaₛ cl_first_box0_delta_l ..}

private theorem cl_first_sat_l (K : M.Models KP) (β p h i n : M.Domain) :
    cl_first_s.schema.denote (⟨fun j => [β,p,h].get j,fun _ => h⟩ : Env M 3) i n ↔ Cl_first_d i β p h n := by
  rw [S1_binary.sat_l]
  have read W : cl_first_s.matrix.toUnarySchema.denote (((⟨fun j => [β,p,h].get j,fun _ => h⟩ : Env M 3).push i).push n) W ↔ Cl_first_box0_d i β p h n W := by
    simp only [schema_read, cl_first_s]
    exact cl_first_box0_sat_l K ..
  constructor
  · rintro ⟨W,g⟩
    obtain ⟨t,_,θ,_,A,_,R,_,F,_,a,_,s⟩ := (read W).mp g
    exact ⟨t,θ,A,R,F,a,s⟩
  · rintro ⟨t,θ,A,R,F,a,g⟩
    obtain ⟨W,box⟩ := kp_finite_cover_l K [t,θ,A,R,F,a]
    exact ⟨W,(read W).mpr ⟨t,(box t (by simp)).2,θ,(box θ (by simp)).2,A,(box A (by simp)).2,
      R,(box R (by simp)).2,F,(box F (by simp)).2,a,(box a (by simp)).2,g⟩⟩

/-- 在 h 小于规范函数的实际集上，取对应序位的最小旧编号。
    见证图属于同一弱源，且值严格小于输入。 -/
theorem cl_regressive_exists_l (K : M.Models KP) (sep : Sep_schema_d M) {κ β p h C : M.Domain}
    (ok : M.IsOrdinal κ) (ob : M.IsOrdinal β) (cκ : M.MemberSubset C κ)
    (pf : M.IsSetFunction (kp_pair_l K) p) (hf : M.IsSetFunction (kp_pair_l K) h)
    (lt : ∀ i, M.mem i C → ∃ t θ, Rd_entry_d i t h ∧ Cl_otp_d i β p θ ∧ M.mem t θ) :
    ∃ r, Fn0_d C κ r ∧ (∀ i n, Rd_entry_d i n r → M.mem n i) ∧
      ∀ i n t a, Rd_entry_d i n r → Rd_entry_d i t h → Rd_entry_d n a p →
        ∃ A R θ F, Cl_slice0_d i β p A R θ F ∧ Rd_entry_d a t F := by
  let ρ : Env M 3 := ⟨fun j => [β,p,h].get j,fun _ => h⟩
  have read i n : cl_first_s.schema.denote ρ i n ↔ Cl_first_d i β p h n := cl_first_sat_l K β p h i n
  have edge {i n} (v : Cl_first_d i β p h n) : M.mem n i := by
    obtain ⟨_,_,_,_,_,_,_,_,_,hi,_⟩ := v
    exact hi
  obtain ⟨r,rf,rows⟩ := s1_function_l K cl_first_s ρ C κ (by
    intro i iC
    obtain ⟨t,θ,it,⟨A,R,F,s⟩,tθ⟩ := lt i iC
    obtain ⟨a,aA,a_t⟩ := s.2.2.2.onto t tθ
    obtain ⟨_,j,ji,ja⟩ := s.carrier_l.mp aA
    let ψ : Delta0UnarySchema 2 := {code := closedₛ rd_entry0_m .newest (.bound 1) (.bound 2),delta0 := deltaₛ rd_entry0_delta_l ..}
    let η : Env M 2 := ⟨Fin.cases a (fun _ => p),fun _ => p⟩
    obtain ⟨B,cut⟩ := KP.separation_exists_d K ψ η i
    have pick v : M.mem v B ↔ M.mem v i ∧ Rd_entry_d v a p :=
      (cut v).trans (and_congr_right fun _ => readₛ rd_entry0_sat_l K.1 ..)
    have oi := ok.mem (cκ i iC)
    obtain ⟨n,nB,min⟩ := oi.wellOrder.least B (fun v hv => ((pick v).mp hv).1) ⟨j,(pick j).mpr ⟨ji,ja⟩⟩
    obtain ⟨ni,na⟩ := (pick n).mp nB
    refine ⟨n,(read i n).mpr ⟨t,θ,A,R,F,a,it,s,a_t,ni,na,fun v vn va => ?_⟩⟩
    have vi := oi.transitive n ni v vn
    rcases min v ((pick v).mpr ⟨vi,va⟩) with e | nv
    · exact KP.mem_irrefl_d K n ((K.1.eq_of_same_members n v e).symm ▸ vn)
    · exact KP.mem_irrefl_d K n (oi.wellOrder.linear.trans n ni v vi n ni nv vn)) (by
    intro i iC n m hn hm
    obtain ⟨t,θ,A,R,F,a,it,s,a_t,ni,na,nmin⟩ := (read i n).mp hn
    obtain ⟨u,τ,B,S,G,b,iu,s',bu,mi,mb,mmin⟩ := (read i m).mp hm
    have eq := hf.2 i t u it iu
    subst u
    have aB := s'.carrier_l.mpr (s.carrier_l.mp (s.2.2.2.function.bound_l a_t).1)
    obtain ⟨v,_,av⟩ := s'.2.2.2.function.2.1 a aB
    have e := cl_slice_rank_l K sep ob (fun _ x => x) s s' a_t av
    have ab := (s'.2.2.2.bijection_l K).1.2 a b t (e.symm ▸ av) bu
    subst b
    rcases (ok.mem (cκ i iC)).wellOrder.linear.compare n ni m mi with eq | nm | mn
    · exact K.1.eq_of_same_members n m eq
    · exact (mmin n nm na).elim
    · exact (nmin m mn mb).elim) (fun i iC n hn => ok.transitive i (cκ i iC) n (edge ((read i n).mp hn)))
  refine ⟨r,rf,fun i n ir => edge ((read i n).mp ((rows i n).mp ir).2),?_⟩
  intro i n t a ir it na
  obtain ⟨u,θ,A,R,F,b,iu,s,bu,_,nb,_⟩ := (read i n).mp ((rows i n).mp ir).2
  exact ⟨A,R,θ,F,s,(pf.2 n b a nb na) ▸ (hf.2 i u t iu it) ▸ bu⟩

end YesMetaZFC.SetTheory.Pmax
