import YesMetaZFC.SetTheory.Pmax.Parameter.TemplatePacking
import YesMetaZFC.SetTheory.Descriptive.Coding.RealSequenceMap
import YesMetaZFC.SetTheory.Descriptive.Coding.PrefixMap
import YesMetaZFC.Model.SetTheory.Source.Theory

/-! # 固定实际尾列时的二值载荷前缀图 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}}

private set_predicate Kq_prefix_bit_d / kq_prefix_bit_m (ω B L J o a s u k) in M :=
  ⟪∃ l ∈ ω, ∃ j ∈ ω, ∃ y ∈ ω, Kq_pair_d(L,J,j,y,l) ∧
    ((Kq_pair_d(L,J,o,l,k) ∧ rd_entry0_sat_l(j,y,u)) ∨
      ∃ i ∈ a, ∃ h ∈ ω, ∃ r ∈ B, KP.succ0_sat_l(h,i) ∧ Kq_pair_d(L,J,h,l,k) ∧
        rd_entry0_sat_l(i,r,s) ∧ rd_entry0_sat_l(j,y,r))⟫

private theorem kq_prefix_bit_delta_l {n} (ω B L J o a s u k : Term n) :
    (kq_prefix_bit_m ω B L J o a s u k).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.conj (kq_pair_delta_l ..)
    (.disj (.conj (kq_pair_delta_l ..) (rd_entry0_delta_l ..))
      (.existsMem _ (.existsMem _ (.existsMem _ (.conj (KP.succ0_delta_l ..)
        (.conj (kq_pair_delta_l ..) (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))))))))))

set_predicate Kq_prefix_d / kq_prefix_m (ω B L J o a s n u v) in M using (Extensional M) :=
  ⟪Fn0_d(n,ω,u) ∧ Fn0_d(n,ω,v) ∧ ∀ k ∈ n, ∀ e ∈ ω,
    rd_entry0_sat_l(k,e,v) ↔ (KP.succ0_sat_l(e,k) ∧ Kq_prefix_bit_d(ω,B,L,J,o,a,s,u,k)) ∨
      (Formula.satisfies_extensionalEq_iff_eq(e,o) ∧ ¬ Kq_prefix_bit_d(ω,B,L,J,o,a,s,u,k))⟫

theorem kq_prefix_delta_l {d} (ω B L J o a s n u v : Term d) :
    (kq_prefix_m ω B L J o a s n u v).IsDelta0 :=
  .conj (fn0_delta_l ..) (.conj (fn0_delta_l ..) (.forallMem _ (.forallMem _
    (.iff (rd_entry0_delta_l ..) (.disj (.conj (KP.succ0_delta_l ..) (kq_prefix_bit_delta_l ..))
      (.conj (.atom ..) (.neg (kq_prefix_bit_delta_l ..))))))))

variable (Z : M.Models ZF)
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

/-- 在传递工作模型中对一个实际集合分离有界公式，结果按母背景的同一公式读取。 -/
theorem kq_separate_delta_l {X c R : M.Domain} (src : Smem_d I c X R) (tr : M.TransitiveSet X)
    (sep : Sep_schema_d (smdl_structure_l I (R := R) src.1.2.1))
    {n} (φ : UnarySchema n) (δ : YesMetaZFC.SetTheory.Definitional.Project.Formula.IsDelta0 φ.code.erase)
    (ρ : Env (smdl_structure_l I (R := R) src.1.2.1) n) (A : (smdl_structure_l I (R := R) src.1.2.1).Domain) :
    ∃ D, M.mem D X ∧ ∀ p, M.mem p D ↔ M.mem p A.val ∧ φ.denote (image_env_l Subtype.val ρ) p := by
  let N := smdl_structure_l I (R := R) src.1.2.1
  let e : N.Domain → M.Domain := Subtype.val
  obtain_dep ⟨D,hD⟩ := sep φ ρ A
  have read (q : N.Domain) : φ.denote ρ q ↔ φ.denote (image_env_l e ρ) q.val := by
    rw [UnarySchema.denote_iff, UnarySchema.denote_iff]
    rw [← image_env_push_l e ρ q]
    exact smem_delta_image_l I src tr δ (ρ.push q)
  refine ⟨D.val,D.property,fun p => ⟨?_,?_⟩⟩
  · intro h
    let x : N.Domain := ⟨p,tr D.val D.property p h⟩
    obtain_dep ⟨a,b⟩ := (hD x).mp ((smem_member_l I src.1 src.2 x D).mpr h)
    exact ⟨(smem_member_l I src.1 src.2 x A).mp a,(read x).mp b⟩
  · rintro ⟨h,b⟩
    let x : N.Domain := ⟨p,tr A.val A.property p h⟩
    exact (smem_member_l I src.1 src.2 x D).mp
      ((hD x).mpr ⟨(smem_member_l I src.1 src.2 x A).mpr h,(read x).mpr b⟩)

/-- 核对有限输入词上的直接位计算，输出是同一份规范载荷的前缀。 -/
theorem kq_prefix_read_l {ω B L J o a s n u v x t z : M.Domain}
    (hw : M.IsOmega ω) (hz : ∀ y, ¬ M.mem y o) (ow : M.mem o ω)
    (table : ∀ i j k, Kq_pair_d L J i j k ↔ M.mem i ω ∧ M.mem j ω ∧ Oc_pair_d I i j k)
    (fs : Fn0_d a B s) (reals : ∀ r, M.mem r B → Fn0_d ω ω r)
    (nw : M.mem n ω) (fu : Fn0_d n ω u) (fv : Fn0_d n ω v)
    (fx : Fn0_d ω ω x) (ux : M.MemberSubset u x) (vz : M.MemberSubset v z)
    (cons : Cons_d I o x s t) (pack : Rs_pack_d I ω t z) :
    Kq_prefix_d ω B L J o a s n u v := by
  have w := hw.isOrdinal kp
  have zv := fn0_function_l kp pack.1.1
  have cut := (ds_restrict_iff_l I (fn0_function_l kp fv) zv.1).mpr vz
  have xu := (ds_restrict_iff_l I (fn0_function_l kp fu) (fn0_function_l kp fx).1).mpr ux
  have bit k (kn : M.mem k n) : (∃ d, M.SuccessorOf d k ∧ Rd_entry_d k d z) ↔
      Kq_prefix_bit_d ω B L J o a s u k := by
    rw [pack.2 k]
    constructor
    · rintro ⟨kw,i,iw,l,lw,il,r,j,y,ir,jy,jyl⟩
      rcases (cons.2 i r).mp ir with ⟨io,rx⟩ | ⟨h,hr,step⟩
      · subst i r
        obtain_dep ⟨jw,yw⟩ := fx.bound_l jy
        have jk : M.MemberSubset j k := fun a ha =>
          oc_pair_right_bound_l I Z hw ow lw il a (oc_pair_left_bound_l I Z hw jw yw jyl a ha)
        have jn := ordinal_down_l kp (w.mem jw) (w.mem nw) jk kn
        exact_pack ⟨l,lw,j,jw,y,yw,(table j y l).mpr ⟨jw,yw,jyl⟩,
          .inl ⟨(table o l k).mpr ⟨ow,lw,il⟩,(xu.2 j y).mpr ⟨jn,jy⟩⟩⟩
      · have rb := (fs.bound_l hr).2
        obtain_dep ⟨jw,yw⟩ := (reals r rb).bound_l jy
        exact_pack ⟨l,lw,j,jw,y,yw,(table j y l).mpr ⟨jw,yw,jyl⟩,
          .inr ⟨h,(fs.bound_l hr).1,i,iw,r,rb,step,(table i l k).mpr ⟨iw,lw,il⟩,hr,jy⟩⟩
    · rintro ⟨l,lw,j,jw,y,yw,jyl,h⟩
      have jyl := ((table j y l).mp jyl).2.2
      have kw := w.transitive n nw k kn
      rcases h with ⟨ol,ju⟩ | ⟨i,ia,h,hw,r,rb,step,hl,ir,jr⟩
      · exact_pack ⟨kw,o,ow,l,lw,((table o l k).mp ol).2.2,x,j,y,
          (cons.2 o x).mpr (.inl ⟨rfl,rfl⟩),((xu.2 j y).mp ju).2,jyl⟩
      · exact_pack ⟨kw,h,hw,l,lw,((table h l k).mp hl).2.2,r,j,y,
          (cons.2 h r).mpr (.inr ⟨i,ir,step⟩),jr,jyl⟩
  refine ⟨fu,fv,fun k kn d dw => ?_⟩
  refine ((cut.2 k d).trans (and_iff_right kn)).trans ⟨?_,?_⟩
  · intro kd
    rcases pack.1.2 k d kd with e | suc
    · have eq := Z.1.eq_of_same_members d o fun y => iff_of_false (e y) (hz y)
      refine .inr ⟨eq,fun set => ?_⟩
      obtain_dep ⟨j,step,kj⟩ := (bit k kn).mpr set
      exact e k ((zv.1.2 k j d kj kd) ▸ step.predecessor_mem)
    · exact .inl ⟨suc,(bit k kn).mp ⟨d,suc,kd⟩⟩
  · rintro (⟨sd,h⟩ | ⟨eq,no⟩)
    · obtain_dep ⟨e,se,ke⟩ := (bit k kn).mpr h
      exact (se.eq Z.1 sd) ▸ ke
    · subst d
      obtain_dep ⟨e,_,ke⟩ := pack.1.1.2.1 k (w.transitive n nw k kn)
      rcases pack.1.2 k e ke with e₀ | step
      · exact (Z.1.eq_of_same_members e o fun y => iff_of_false (e₀ y) (hz y)) ▸ ke
      · exact (no ((bit k kn).mp ⟨e,step,ke⟩)).elim

private set_predicate Kq_prefix_entry_d / kq_prefix_entry_m (ω B L J o a s F p) in M using (Extensional M) :=
  ⟪∃ u ∈ F, ∃ v ∈ F, kpair0_sat_l(p,u,v) ∧ ∃ n ∈ ω, Kq_prefix_d(ω,B,L,J,o,a,s,n,u,v)⟫

/-- 绝对的逐位检验在实际有限词积上分离出整个规约图。给定尾列可以是准备后才出现的实参数列。 -/
theorem kq_prefix_graph_l {X c R ω B B₀ L J o a s F : M.Domain}
    (src : Smem_d I c X R) (tr : M.TransitiveSet X)
    (sep : Sep_schema_d (smdl_structure_l I (R := R) src.1.2.1)) (alg : Sc_algebra_d X)
    (hw : M.IsOmega ω) (hz : ∀ u, ¬ M.mem u o) (ow : M.mem o ω) (aw : M.mem a ω)
    (wX : M.mem ω X) (bX : M.mem B X) (lX : M.mem L X) (jX : M.mem J X)
    (sX : M.mem s X) (fX : M.mem F X)
    (ba : Baire_d I ω B₀) (fs : Fn0_d a B s) (reals : ∀ r, M.mem r B → Fn0_d ω ω r)
    (table : ∀ i j k, Kq_pair_d L J i j k ↔ M.mem i ω ∧ M.mem j ω ∧ Oc_pair_d I i j k)
    (space : Fseq_space_d I ω ω F) :
    ∃ g, M.mem g X ∧ Pf_map_d I ω F g ∧
      ∀ x t z, M.mem x B₀ → Cons_d I o x s t → Rs_pack_d I ω t z → Pf_eval_d g x z := by
  have tail := (fn0_function_l kp fs).mono_target_l I (fun r rb => (ba.2 r).mpr (fn0_function_l kp (reals r rb)))
  obtain_dep ⟨f,map⟩ := rs_cons_map_l Z ba hz aw tail
  obtain_dep ⟨g₀,g,eval⟩ := pf_map_exists_l Z ba space map.function
    (fun x y b c n xb yc nw => map.same_length x y b c xb yc n nw)
  have read {u v n : M.Domain} (uv : Rd_entry_d u v g₀) (nw : M.mem n ω) (fu : Fn0_d n ω u) :
      Kq_prefix_d ω B L J o a s n u v := by
    obtain_dep ⟨x,fx,ux,_⟩ := ds_extend_l I Z hw nw (fn0_function_l kp fu) ow
    have xB := (ba.2 x).mpr fx
    obtain_dep ⟨z,zB,xz⟩ := map.function.2.2 x xB
    obtain_dep ⟨_,t,cons,pack⟩ := (map.read x z).mp xz
    exact kq_prefix_read_l Z hw hz ow table fs reals nw fu (g.length u v n uv nw fu)
      (fn0_of_function_l kp fx) ((ds_restrict_iff_l I (fn0_function_l kp fu) fx.1).mp ux)
      (eval x z xz u v uv ((ds_restrict_iff_l I (fn0_function_l kp fu) fx.1).mp ux)) cons pack
  obtain_dep ⟨A,aX,prod⟩ := alg.product F F fX fX
  let N := smdl_structure_l I (R := R) src.1.2.1
  let ρ : Env N 8 := ⟨fun i => [⟨ω,wX⟩,⟨B,bX⟩,⟨L,lX⟩,⟨J,jX⟩,⟨o,tr ω wX o ow⟩,
    ⟨a,tr ω wX a aw⟩,⟨s,sX⟩,⟨F,fX⟩].get i,fun _ => ⟨F,fX⟩⟩
  let φ : UnarySchema 8 := {
    code := closedₛ kq_prefix_entry_m (.bound 1) (.bound 2) (.bound 3) (.bound 4)
      (.bound 5) (.bound 6) (.bound 7) (.bound 8) .newest }
  have δ : YesMetaZFC.SetTheory.Definitional.Project.Formula.IsDelta0 φ.code.erase := by
    simp only [schema_read, φ]
    exact .existsMem _ (.existsMem _
      (.conj (kpair0_delta_l ..) (.existsMem _ (kq_prefix_delta_l ..))))
  obtain_dep ⟨g₁,hg₁,spec⟩ := kq_separate_delta_l Z src tr sep φ δ ρ ⟨A,aX⟩
  have read₁ p : φ.denote (image_env_l Subtype.val ρ) p ↔ Kq_prefix_entry_d ω B L J o a s F p :=
    readₛ kq_prefix_entry_sat_l Z.1 _ (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8) .newest
  have eq : g₁ = g₀ := Z.1.eq_of_same_members _ _ fun p => by
    constructor
    · intro h
      obtain_dep ⟨u,uF,v,vF,puv,n,nw,cert⟩ := (read₁ p).mp ((spec p).mp h).2
      obtain_dep ⟨t,_,ut⟩ := g.function.2.2 u uF
      have known := read ut nw cert.1
      have z : v = t := (fn0_function_l kp cert.2.1).1.1.eq_of_pairMember_iff Z.1
        (fn0_function_l kp known.2.1).1.1 fun k e => ⟨
        fun ke => (known.2.2 k (cert.2.1.bound_l ke).1 e (cert.2.1.bound_l ke).2).mpr
          ((cert.2.2 k (cert.2.1.bound_l ke).1 e (cert.2.1.bound_l ke).2).mp ke),
        fun ke => (cert.2.2 k (known.2.1.bound_l ke).1 e (known.2.1.bound_l ke).2).mpr
          ((known.2.2 k (known.2.1.bound_l ke).1 e (known.2.1.bound_l ke).2).mp ke)⟩
      subst v
      obtain_dep ⟨q,hq,qg⟩ := ut
      exact ((I).unique hq puv) ▸ qg
    · intro h
      obtain_dep ⟨u,v,puv⟩ := g.function.1.1 p h
      have e : Rd_entry_d u v g₀ := ⟨p,puv,h⟩
      have uF := g.function.input_mem_of_pairMember e
      have vF := g.function.output_mem_of_pairMember e
      obtain_dep ⟨n,nw,fu⟩ := (space u).mp uF
      exact (spec p).mpr ⟨(prod p).mpr ⟨u,uF,v,vF,puv⟩,
        (read₁ p).mpr ⟨u,uF,v,vF,puv,n,nw,read e nw (fn0_of_function_l kp fu)⟩⟩
  refine ⟨g₀,eq ▸ hg₁,g,fun x t z xB cons pack => eval x z ?_⟩
  exact (map.read x z).mpr ⟨xB,t,cons,pack⟩

end YesMetaZFC.SetTheory.Pmax
