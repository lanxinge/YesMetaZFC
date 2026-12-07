import YesMetaZFC.SetTheory.Pmax.Closure.CanonicalOrder
import YesMetaZFC.SetTheory.Pmax.Hull.TransitiveKP
import YesMetaZFC.Model.Forcing.Ground.Collapse
import YesMetaZFC.Model.SetTheory.Internal.RealTrace

section _merged_0_CanonicalFunction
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

private noncomputable def cl_otp_s : S1_binary 2 where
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
    obtain_dep ⟨A,_,R,_,F,_,slice⟩ := (read W).mp h
    exact ⟨A,R,F,slice⟩
  · rintro ⟨A,R,F,h⟩
    obtain_dep ⟨W,box⟩ := kp_finite_cover_l K [A,R,F]
    exact ⟨W,(read W).mpr ⟨A,(box A (by simp)).2,R,(box R (by simp)).2,F,(box F (by simp)).2,h⟩⟩

/-- KP 的 Σ₁ 收集把逐点序型收成真正的函数图，图中每一值有原截面证书。 -/
theorem cl_canonical_exists_l (K : M.Models KP) (sep : Sep_schema_d M) {κ β p : M.Domain}
    (o : M.IsOrdinal β) : ∃ f, M.IsSetFunction (kp_pair_l K) f ∧
      ∀ i θ, Rd_entry_d i θ f ↔ M.mem i κ ∧ Cl_otp_d i β p θ := by
  let ρ : Env M 2 := ⟨Fin.cases β (fun _ => p),fun _ => p⟩
  obtain ⟨f,rows⟩ := KP.s1_graph_l K cl_otp_s ρ κ (fun i _ => by
    obtain_dep ⟨A,R,θ,F,h⟩ := cl_slice_exists_l K sep (i := i) (p := p) o
    exact ⟨θ,(cl_otp_s1_sat_l K β p i θ).mpr ⟨A,R,F,h⟩⟩) (fun i _ x y hx hy => by
    obtain_dep ⟨A,R,F,h⟩ := (cl_otp_s1_sat_l K β p i x).mp hx
    obtain_dep ⟨B,S,G,g⟩ := (cl_otp_s1_sat_l K β p i y).mp hy
    exact cl_slice_unique_l K sep h g)
  have read i θ : Rd_entry_d i θ f ↔ M.mem i κ ∧ Cl_otp_d i β p θ := by
    constructor
    · rintro ⟨t,tag,tf⟩
      obtain_dep ⟨j,jκ,y,h,tag'⟩ := (rows t).mp tf
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag tag'
      exact ⟨jκ,(cl_otp_s1_sat_l K β p i θ).mp h⟩
    · rintro ⟨iκ,h⟩
      obtain_dep ⟨t,tag⟩ := (kp_pair_l K).total i θ
      exact ⟨t,tag,(rows t).mpr ⟨i,iκ,θ,(cl_otp_s1_sat_l K β p i θ).mpr h,tag⟩⟩
  refine ⟨f,⟨fun t tf => ?_,fun i x y ix iy => ?_⟩,read⟩
  · obtain_dep ⟨i,_,y,_,tag⟩ := (rows t).mp tf
    exact ⟨i,y,tag⟩
  · obtain_dep ⟨A,R,F,h⟩ := ((read i x).mp ix).2
    obtain_dep ⟨B,S,G,g⟩ := ((read i y).mp iy).2
    exact cl_slice_unique_l K sep h g

private noncomputable def Cl_first_d (i β p h n : M.Domain) : Prop :=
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

private noncomputable def cl_first_s : S1_binary 3 where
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
    obtain_dep ⟨t,_,θ,_,A,_,R,_,F,_,a,_,s⟩ := (read W).mp g
    exact_pack ⟨t,θ,A,R,F,a,s⟩
  · rintro ⟨t,θ,A,R,F,a,g⟩
    obtain_dep ⟨W,box⟩ := kp_finite_cover_l K [t,θ,A,R,F,a]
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
    obtain_dep ⟨_,_,_,_,_,_,_,_,_,hi,_⟩ := v
    exact hi
  obtain_dep ⟨r,rf,rows⟩ := s1_function_l K cl_first_s ρ C κ (by
    intro i iC
    obtain_dep ⟨t,θ,it,⟨A,R,F,s⟩,tθ⟩ := lt i iC
    obtain_dep ⟨a,aA,a_t⟩ := s.2.2.2.onto t tθ
    obtain_dep ⟨_,j,ji,ja⟩ := s.carrier_l.mp aA
    let ψ : Delta0UnarySchema 2 := {code := closedₛ rd_entry0_m .newest (.bound 1) (.bound 2),delta0 := deltaₛ rd_entry0_delta_l ..}
    let η : Env M 2 := ⟨Fin.cases a (fun _ => p),fun _ => p⟩
    obtain_dep ⟨B,cut⟩ := KP.separation_exists_d K ψ η i
    have pick v : M.mem v B ↔ M.mem v i ∧ Rd_entry_d v a p :=
      (cut v).trans (and_congr_right fun _ => readₛ rd_entry0_sat_l K.1 ..)
    have oi := ok.mem (cκ i iC)
    obtain_dep ⟨n,nB,min⟩ := oi.wellOrder.least B (fun v hv => ((pick v).mp hv).1) ⟨j,(pick j).mpr ⟨ji,ja⟩⟩
    obtain_dep ⟨ni,na⟩ := (pick n).mp nB
    refine ⟨n,(read i n).mpr ⟨t,θ,A,R,F,a,it,s,a_t,ni,na,fun v vn va => ?_⟩⟩
    have vi := oi.transitive n ni v vn
    rcases min v ((pick v).mpr ⟨vi,va⟩) with e | nv
    · exact KP.mem_irrefl_d K n ((K.1.eq_of_same_members n v e).symm ▸ vn)
    · exact KP.mem_irrefl_d K n (oi.wellOrder.linear.trans n ni v vi n ni nv vn)) (by
    intro i iC n m hn hm
    obtain_dep ⟨t,θ,A,R,F,a,it,s,a_t,ni,na,nmin⟩ := (read i n).mp hn
    obtain_dep ⟨u,τ,B,S,G,b,iu,s',bu,mi,mb,mmin⟩ := (read i m).mp hm
    have eq := hf.2 i t u it iu
    subst u
    have aB := s'.carrier_l.mpr (s.carrier_l.mp (s.2.2.2.function.bound_l a_t).1)
    obtain_dep ⟨v,_,av⟩ := s'.2.2.2.function.2.1 a aB
    have e := cl_slice_rank_l K sep ob (fun _ x => x) s s' a_t av
    have ab := (s'.2.2.2.bijection_l K).1.2 a b t (e.symm ▸ av) bu
    subst b
    rcases (ok.mem (cκ i iC)).wellOrder.linear.compare n ni m mi with eq | nm | mn
    · exact K.1.eq_of_same_members n m eq
    · exact (mmin n nm na).elim
    · exact (nmin m mn mb).elim) (fun i iC n hn => ok.transitive i (cκ i iC) n (edge ((read i n).mp hn)))
  refine ⟨r,rf,fun i n ir => edge ((read i n).mp ((rows i n).mp ir).2),?_⟩
  intro i n t a ir it na
  obtain_dep ⟨u,θ,A,R,F,b,iu,s,bu,_,nb,_⟩ := (read i n).mp ((rows i n).mp ir).2
  exact_pack ⟨A,R,θ,F,s,(pf.2 n b a nb na) ▸ (hf.2 i u t iu it) ▸ bu⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_0_CanonicalFunction

section _merged_1_CanonicalInside
/-! # 从传递工作行读出规范序型和回归图 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K₀" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K₀

theorem cl_inside_ordinal_l {c X R : M.Domain} (src : Smem_d I c X R) (tr : M.TransitiveSet X)
    (K : (smdl_structure_l I (R := R) src.1.2.1).Models KP)
    (a : (smdl_structure_l I (R := R) src.1.2.1).Domain) :
    (smdl_structure_l I (R := R) src.1.2.1).IsOrdinal a ↔ M.IsOrdinal a.val := by
  let L := smdl_structure_l I (R := R) src.1.2.1
  let ρ : Env L 1 := ⟨fun _ => a,fun _ => a⟩
  exact (KP.ord0_sat_l K ρ .newest).symm.trans
    ((smem_delta_image_l I src tr (KP.ord0_delta_l _) ρ).trans (KP.ord0_sat_l K₀ (image_env_l Subtype.val ρ) .newest))

theorem cl_slice_image_l {c X R : M.Domain} (src : Smem_d I c X R) (tr : M.TransitiveSet X)
    (K : (smdl_structure_l I (R := R) src.1.2.1).Models KP)
    {i β p A S θ F : (smdl_structure_l I (R := R) src.1.2.1).Domain} :
    Cl_slice0_d i β p A S θ F ↔ Cl_slice0_d i.val β.val p.val A.val S.val θ.val F.val := by
  let L := smdl_structure_l I (R := R) src.1.2.1
  let ρ : Env L 7 := ⟨fun j => [i,β,p,A,S,θ,F].get j,fun _ => p⟩
  exact (cl_slice0_sat_l K ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)).symm.trans
    ((smem_delta_image_l I src tr (cl_slice0_delta_l ..) ρ).trans (cl_slice0_sat_l K₀
      (image_env_l Subtype.val ρ) (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)))

/-- 同一传递工作行造出的规范函数，其各取值在背景中仍是原来截面的序型。 -/
theorem cl_canonical_inside_l {c X R : M.Domain} (src : Smem_d I c X R) (tr : M.TransitiveSet X)
    (K : (smdl_structure_l I (R := R) src.1.2.1).Models KP)
    (sep : Sep_schema_d (smdl_structure_l I (R := R) src.1.2.1)) {κ β p : M.Domain}
    (kX : M.mem κ X) (bX : M.mem β X) (pX : M.mem p X) (o : M.IsOrdinal β) :
    ∃ f, M.mem f X ∧ Fn0_d κ X f ∧ ∀ i θ, Rd_entry_d i θ f ↔ M.mem i κ ∧ Cl_otp_d i β p θ := by
  let L := smdl_structure_l I (R := R) src.1.2.1
  let k : (L).Domain := ⟨κ,kX⟩
  let b : (L).Domain := ⟨β,bX⟩
  let p₀ : (L).Domain := ⟨p,pX⟩
  let e : (L).Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have full := smem_full_l I src tr
  have entry := image_entry_iff_l e ei full (KP.exists_pair K) Z.1
  have mem (a b : (L).Domain) := smem_member_l I src.1 src.2 a b
  have ob := (cl_inside_ordinal_l Z src tr K b).mpr o
  obtain_dep ⟨f,fn,rows⟩ := cl_canonical_exists_l K sep (κ := k) (p := p₀) ob
  have owned {i θ} (it : Rd_entry_d i θ f.val) := rd_entry_transitive_l tr f.property it
  have direct i θ (it : Rd_entry_d i θ f.val) : M.mem i κ ∧ Cl_otp_d i β p θ := by
    let a : (L).Domain := ⟨i,(owned it).1⟩
    let y : (L).Domain := ⟨θ,(owned it).2⟩
    obtain_dep ⟨ik,A,S,F,h⟩ := (rows a y).mp ((entry a y f).mpr it)
    exact ⟨(mem a k).mp ik,A.val,S.val,F.val,(cl_slice_image_l Z src tr K).mp h⟩
  have total i (ik : M.mem i κ) : ∃ θ, M.mem θ X ∧ Rd_entry_d i θ f.val := by
    let a : (L).Domain := ⟨i,tr κ kX i ik⟩
    obtain_dep ⟨A,S,y,F,h⟩ := cl_slice_exists_l K sep (i := a) (p := p₀) ob
    exact ⟨y.val,y.property,(entry a y f).mp ((rows a y).mpr ⟨(mem a k).mpr ik,A,S,F,h⟩)⟩
  have unique i x y (hx : Cl_otp_d i β p x) (hy : Cl_otp_d i β p y) : x = y := by
    obtain_dep ⟨A,S,F,h⟩ := hx
    obtain_dep ⟨B,T,G,g⟩ := hy
    exact cl_slice_unique_l K₀ (ZF.separates_l Z) h g
  refine ⟨f.val,f.property,⟨?_,total,fun i _ x _ y _ ix iy =>
    unique i x y (direct i x ix).2 (direct i y iy).2⟩,fun i θ => ⟨direct i θ,?_⟩⟩
  · intro t tf
    obtain ⟨q,qf,rfl⟩ := (full f t).mp tf
    obtain_dep ⟨a,b,ab⟩ := fn.1 q qf
    have tag := image_kpair_l e full ab
    have de := direct a.val b.val ⟨q.val,tag,tf⟩
    exact ⟨a.val,de.1,b.val,b.property,tag⟩
  · rintro ⟨ik,h⟩
    obtain_dep ⟨y,_,iy⟩ := total i ik
    exact unique i y θ (direct i y iy).2 h ▸ iy

/-- 在容纳 h 与正集 C 的工作行内构造正规性所需的回归图。 -/
theorem cl_regressive_inside_l {c X R : M.Domain} (src : Smem_d I c X R) (tr : M.TransitiveSet X)
    (K : (smdl_structure_l I (R := R) src.1.2.1).Models KP)
    (sep : Sep_schema_d (smdl_structure_l I (R := R) src.1.2.1)) {κ β p h C : M.Domain}
    (kX : M.mem κ X) (bX : M.mem β X) (pX : M.mem p X) (hX : M.mem h X) (cX : M.mem C X)
    (ok : M.IsOrdinal κ) (ob : M.IsOrdinal β) (cκ : M.MemberSubset C κ)
    (pf : M.IsSetFunction I p) (hf : M.IsSetFunction I h)
    (lt : ∀ i, M.mem i C → ∃ t θ, Rd_entry_d i t h ∧ Cl_otp_d i β p θ ∧ M.mem t θ) :
    ∃ r, M.mem r X ∧ Fn0_d C κ r ∧ (∀ i n, Rd_entry_d i n r → M.mem n i) ∧
      ∀ i n t a, Rd_entry_d i n r → Rd_entry_d i t h → Rd_entry_d n a p →
        ∃ A S θ F, Cl_slice0_d i β p A S θ F ∧ Rd_entry_d a t F := by
  let L := smdl_structure_l I (R := R) src.1.2.1
  let k : (L).Domain := ⟨κ,kX⟩
  let b : (L).Domain := ⟨β,bX⟩
  let p₀ : (L).Domain := ⟨p,pX⟩
  let h₀ : (L).Domain := ⟨h,hX⟩
  let C₀ : (L).Domain := ⟨C,cX⟩
  let e : (L).Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have full := smem_full_l I src tr
  have entry := image_entry_iff_l e ei full (KP.exists_pair K) Z.1
  have mem (a b : (L).Domain) := smem_member_l I src.1 src.2 a b
  have fn (f : (L).Domain) (ff : M.IsSetFunction I f.val) : (L).IsSetFunction (kp_pair_l K) f := by
    refine ⟨?_,fun i x y ix iy => ei (ff.2 i.val x.val y.val ((entry i x f).mp ix) ((entry i y f).mp iy))⟩
    intro q qf
    obtain_dep ⟨a,b,tag⟩ := ff.1 q.val ((mem q f).mp qf)
    have ab := tag.mem_l M tr q.property
    let a₀ : (L).Domain := ⟨a,ab.1⟩
    let b₀ : (L).Domain := ⟨b,ab.2⟩
    let ρ : Env L 3 := ⟨fun j => [q,a₀,b₀].get j,fun _ => q⟩
    exact ⟨a₀,b₀,(kpair0_sat_l K.1 ρ (.bound 0) (.bound 1) (.bound 2)).mp
      ((smem_delta_image_l I src tr (kpair0_delta_l ..) ρ).mpr
        ((kpair0_sat_l Z.1 (image_env_l e ρ) (.bound 0) (.bound 1) (.bound 2)).mpr tag))⟩
  have ord := cl_inside_ordinal_l Z src tr K
  have ok' := (ord k).mpr ok
  have ob' := (ord b).mpr ob
  obtain_dep ⟨r,rf,reg,read⟩ := cl_regressive_exists_l K sep ok' ob' (C := C₀)
    (fun i iC => (mem i k).mpr (cκ i.val ((mem i C₀).mp iC))) (fn p₀ pf) (fn h₀ hf) (by
      intro i iC
      obtain_dep ⟨t,θ,it,⟨A,S,F,sc⟩,tθ⟩ := lt i.val ((mem i C₀).mp iC)
      let t₀ : (L).Domain := ⟨t,(rd_entry_transitive_l tr hX it).2⟩
      obtain_dep ⟨A',S',θ',F',sc'⟩ := cl_slice_exists_l K sep (i := i) (p := p₀) ob'
      have eq := cl_slice_unique_l K₀ (ZF.separates_l Z) sc ((cl_slice_image_l Z src tr K).mp sc')
      exact ⟨t₀,θ',(entry i t₀ h₀).mpr it,⟨A',S',F',sc'⟩,(mem t₀ θ').mpr (eq ▸ tθ)⟩)
  have f := fn0_of_function_l K₀ (image_function_l e ei full (fn0_function_l K rf))
  refine ⟨r.val,r.property,f,?_,?_⟩
  · intro i n ir
    let i₀ : (L).Domain := ⟨i,tr C cX i (f.bound_l ir).1⟩
    let n₀ : (L).Domain := ⟨n,tr κ kX n (f.bound_l ir).2⟩
    exact (mem n₀ i₀).mp (reg i₀ n₀ ((entry i₀ n₀ r).mpr ir))
  · intro i n t a ir it na
    let i₀ : (L).Domain := ⟨i,tr C cX i (f.bound_l ir).1⟩
    let n₀ : (L).Domain := ⟨n,tr κ kX n (f.bound_l ir).2⟩
    let t₀ : (L).Domain := ⟨t,(rd_entry_transitive_l tr hX it).2⟩
    let a₀ : (L).Domain := ⟨a,(rd_entry_transitive_l tr pX na).2⟩
    obtain_dep ⟨A,S,θ,F,s,at₀⟩ := read i₀ n₀ t₀ a₀ ((entry i₀ n₀ r).mpr ir) ((entry i₀ t₀ h₀).mpr it) ((entry n₀ a₀ p₀).mpr na)
    exact_pack ⟨A.val,S.val,θ.val,F.val,(cl_slice_image_l Z src tr K).mp s,(entry a₀ t₀ F).mp at₀⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_1_CanonicalInside
