import YesMetaZFC.Model.Forcing.Check.BoundedName
import YesMetaZFC.SetTheory.Ideal.GenericUltrapower
import YesMetaZFC.Model.SetTheory.Nonstandard.StandardCut

section _merged_0_WeakSuccessorChoice
/-! # 由实际滤子和旧代表枚举决定最早的下降后继 -/
namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project InnerModel Model.Forcing.Internal Model.SmallGraph
universe u
variable {M : Structure.{u}}

section
variable (hE : Extensional M)

set_predicate Il_desc_condition_d / il_desc_condition_m (Q R T f g p) in M using hE :=
  ⟪∃ q ∈ Q, entry_sat_l(p,q,R) ∧ ∀ x ∈ q, desc_witness_sat_l(T,f,g,x)⟫

private set_predicate Il_step_index_d / il_step_index_m (Q R b τ T L i f p) in M using hE :=
  ⟪∃ g, rd_entry0_sat_l(i,g,L) ∧ named_mem_sat_l(Q,R,Q,b,τ,g,p) ∧ Il_desc_condition_d(Q,R,T,f,g,p)⟫

private set_predicate Il_earlier_d / il_earlier_m (Q R b τ T L i f p) in M using hE :=
  ⟪∃ j ∈ i, Il_step_index_d(Q,R,b,τ,T,L,j,f,p)⟫

set_predicate Il_pick_d / il_pick_m (Q R b τ T ν L f g p) in M using hE :=
  ⟪∃ i ∈ ν, rd_entry0_sat_l(i,g,L) ∧ named_mem_sat_l(Q,R,Q,b,τ,g,p) ∧ Il_desc_condition_d(Q,R,T,f,g,p) ∧
    ∀ s, below_sat_l(Q,R,Q,s,p) → ¬ Il_earlier_d(Q,R,b,τ,T,L,i,f,s)⟫

end

private theorem il_desc_lower_l {Q R T f g : M.Domain} (O : Cond_order_d M Q R Q) :
    Lower_d M Q R Q (Il_desc_condition_d Q R T f g) := by
  rintro p r hp rp ⟨q,hq,pq,h⟩
  exact ⟨q,hq,O.trans r p q rp.1 hp hq rp.2.2 pq,h⟩

private theorem il_hit_lower_l {Q R b τ T L f i : M.Domain} (O : Cond_order_d M Q R Q) :
    Lower_d M Q R Q (Il_step_index_d Q R b τ T L i f) := by
  rintro p q hp qp ⟨g,ig,h,k⟩
  exact ⟨g,ig,named_mem_lower_l O p q hp qp h,il_desc_lower_l O p q hp qp k⟩

theorem il_pick_lower_l {Q R b τ T ν L f g : M.Domain} (O : Cond_order_d M Q R Q) :
    Lower_d M Q R Q (Il_pick_d Q R b τ T ν L f g) := by
  rintro p q hp qp ⟨i,hi,ig,h,k,least⟩
  exact_pack ⟨i,hi,ig,named_mem_lower_l O p q hp qp h,il_desc_lower_l O p q hp qp k,
    fun r rq => least r (below_trans_l O hp rq qp)⟩

/-- 次值资格和点态下降见证读自被接受的同一选择条件。 -/
theorem il_pick_read_l (kp : M.Models KP) (sep : Sep_schema_d M)
 (wf : _root_.WellFounded M.mem)
    {Q R b τ T ν L f g : M.Domain} (O : Cond_order_d M Q R Q) {U : M.Domain → Prop}
    (gen : Generic_d M Q R Q U) (gb : U b) {Y : SG_set.{u}} (val : Val_d M Q U τ Y)
    (hit : ∃ p, U p ∧ Il_pick_d Q R b τ T ν L f g p) :
    ground_map_l M wf g ∈ Y ∧
      ∃ q, U q ∧ ∀ x, M.mem x q → ∃ y z, Rd_entry_d x y f ∧ Rd_entry_d x z g ∧ Rd_entry_d z y T := by
  obtain_dep ⟨p,hp,_,_,_,hy,⟨q,hq,pq,d⟩,_⟩ := hit
  exact ⟨(named_mem_val_l kp sep wf O gen gb val g).mp ⟨p,hp,hy⟩,q,gen.upward p q hp hq pq,d⟩

/-- 先在外部取首个合格的旧序数下标，再由一个泛型条件统一排除所有更早下标。 -/
theorem il_pick_exists_l (kp : M.Models KP) (sep : Sep_schema_d M)
 (wf : _root_.WellFounded M.mem)
    {Q R b τ T ν L C f : M.Domain} (O : Cond_order_d M Q R Q) {U : M.Domain → Prop}
    (gen : Generic_d M Q R Q U) (gb : U b) {Y : SG_set.{u}} (val : Val_d M Q U τ Y)
    (o : M.IsOrdinal ν) (fo : M.IsSetSurjectiveOnto (kp_pair_l kp) L ν C)
    (next : ∃ g, M.mem g C ∧ ground_map_l M wf g ∈ Y ∧
      ∃ q, U q ∧ ∀ x, M.mem x q → ∃ y z, Rd_entry_d x y f ∧ Rd_entry_d x z g ∧ Rd_entry_d z y T) :
    ∃ g p, U p ∧ Il_pick_d Q R b τ T ν L f g p := by
  classical
  let A i := M.mem i ν ∧ ∃ p, U p ∧ Il_step_index_d Q R b τ T L i f p
  have nonempty : ∃ i, A i := by
    obtain_dep ⟨g,gC,gY,q,hq,d⟩ := next
    obtain_dep ⟨i,hi,ig⟩ := fo g gC
    obtain_dep ⟨p,hp,m⟩ := (named_mem_val_l kp sep wf O gen gb val g).mpr gY
    obtain_dep ⟨r,hr,rp,rq⟩ := gen.directed p q hp hq
    have rQ := gen.proper r hr
    exact_pack ⟨i,hi,r,hr,g,ig,named_mem_lower_l O p r (gen.proper p hp).1 ⟨rQ.1,rQ.2,rp⟩ m,
      q,(gen.proper q hq).1,rq,d⟩
  have min (i : M.Domain) (hi : A i) : ∃ j, A j ∧ ∀ k, M.mem k j → ¬ A k := by
    induction i using wf.induction with
    | h i ih =>
      by_cases h : ∃ k, M.mem k i ∧ A k
      · obtain_dep ⟨k,ki,hk⟩ := h
        exact ih k ki hk
      · exact ⟨i,hi,fun k ki hk => h ⟨k,ki,hk⟩⟩
  obtain_dep ⟨i,hi⟩ := nonempty
  obtain_dep ⟨j,⟨hj,p,hp,g,jg,pg,d⟩,least⟩ := min i hi
  let η : Env M 8 := ⟨fun n => [Q,R,b,τ,T,L,j,f].get n,fun _ => Q⟩
  let ψ : UnarySchema 8 := {
    code := closedₛ il_earlier_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
      (.bound 6) (.bound 7) (.bound 8) .newest }
  have defBad : Defined_d M (Il_earlier_d Q R b τ T L j f) :=
    ⟨8,ψ,η,fun q => readₛ il_earlier_sat_l kp.1 (η.push q) ..⟩
  have lower : Lower_d M Q R Q (Il_earlier_d Q R b τ T L j f) := by
    rintro p q hp qp ⟨k,kj,h⟩
    exact ⟨k,kj,il_hit_lower_l O p q hp qp h⟩
  obtain_dep ⟨s,hs,neg⟩ := (generic_neg_sep_l O kp.1 sep gen defBad lower).mpr (by
    rintro ⟨r,hr,k,kj,h⟩
    exact least k kj ⟨o.transitive j hj k kj,r,hr,h⟩)
  obtain_dep ⟨r,hr,rp,rs⟩ := gen.directed p s hp hs
  have rQ := gen.proper r hr
  have rp' : Below_d M Q R Q r p := ⟨rQ.1,rQ.2,rp⟩
  exact_pack ⟨g,r,hr,j,hj,jg,named_mem_lower_l O p r (gen.proper p hp).1 rp' pg,
    il_desc_lower_l O p r (gen.proper p hp).1 rp' d,
    fun q qr => neg q (below_trans_l O (gen.proper s hs).1 qr ⟨rQ.1,rQ.2,rs⟩)⟩

theorem il_pick_unique_l (kp : M.Models KP) {Q R b τ T ν L C f g h : M.Domain}
    (O : Cond_order_d M Q R Q) (o : M.IsOrdinal ν)
    (fn : M.IsSetFunctionFromTo (kp_pair_l kp) L ν C)
    {U : M.Domain → Prop} (gen : Generic_d M Q R Q U)
    (gg : ∃ p, U p ∧ Il_pick_d Q R b τ T ν L f g p)
    (hh : ∃ p, U p ∧ Il_pick_d Q R b τ T ν L f h p) : g = h := by
  obtain_dep ⟨p,hp,i,hi,ig,pg,dg,li⟩ := gg
  obtain_dep ⟨q,hq,j,hj,jh,qh,dh,lj⟩ := hh
  obtain_dep ⟨r,hr,rp,rq⟩ := gen.directed p q hp hq
  have rQ := gen.proper r hr
  have pp : Below_d M Q R Q r p := ⟨rQ.1,rQ.2,rp⟩
  have qq : Below_d M Q R Q r q := ⟨rQ.1,rQ.2,rq⟩
  rcases o.wellOrder.linear.compare i hi j hj with e | ij | ji
  · exact fn.1.2 i g h ig ((kp.1.eq_of_same_members _ _ e).symm ▸ jh)
  · exact (lj r qq ⟨i,ij,il_hit_lower_l O p r (gen.proper p hp).1 pp ⟨g,ig,pg,dg⟩⟩).elim
  · exact (li r pp ⟨j,ji,il_hit_lower_l O q r (gen.proper q hq).1 qq ⟨h,jh,qh,dh⟩⟩).elim

end YesMetaZFC.SetTheory.Ideal
end _merged_0_WeakSuccessorChoice

section _merged_1_WeakSuccessor
/-! # 从实际命名坏子集生成下降列名称 -/
namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project InnerModel Model.Forcing.Internal Model.SmallGraph
universe u
variable {M : Structure.{u}}

private theorem il_append_l (kp : M.Models KP) {n m C F a : M.Domain}
    (s : M.SuccessorOf m n) (f : Fn0_d n C F) (aC : M.mem a C) :
    ∃ G, Fn0_d m C G ∧ ∀ i x, Rd_entry_d i x G ↔ Rd_entry_d i x F ∨ i = n ∧ x = a := by
  obtain_dep ⟨p,c⟩ := (kp_pair_l kp).total n a
  obtain_dep ⟨G,hG⟩ := KP.exists_insert kp F p
  have read i x : Rd_entry_d i x G ↔ Rd_entry_d i x F ∨ i = n ∧ x = a := by
    constructor
    · rintro ⟨q,code,h⟩
      rcases (hG q).mp h with h | rfl
      · exact .inl ⟨q,code,h⟩
      · exact .inr (kpair_injective_l M code c)
    · rintro (⟨q,code,h⟩ | ⟨rfl,rfl⟩)
      · exact ⟨q,code,(hG q).mpr (.inl h)⟩
      · exact ⟨p,c,(hG p).mpr (.inr rfl)⟩
  refine ⟨G,⟨?_,?_,?_⟩,read⟩
  · intro q h
    rcases (hG q).mp h with h | rfl
    · obtain_dep ⟨i,hi,x,hx,code⟩ := f.1 q h
      exact ⟨i,(s i).mpr (.inl hi),x,hx,code⟩
    · exact ⟨n,s.predecessor_mem,a,aC,c⟩
  · intro i hi
    rcases (s i).mp hi with h | e
    · obtain_dep ⟨x,hx,ix⟩ := f.2.1 i h
      exact ⟨x,hx,(read i x).mpr (.inl ix)⟩
    · exact ⟨a,aC,(read i a).mpr (.inr ⟨kp.1.eq_of_same_members _ _ e,rfl⟩)⟩
  · intro i _ x hx y hy ix iy
    rcases (read i x).mp ix with e | ⟨i₁,e⟩ <;> rcases (read i y).mp iy with v | ⟨i₂,v⟩
    · exact f.2.2 i (f.bound_l e).1 x hx y hy e v
    · exact (KP.mem_irrefl_d kp n (i₂ ▸ (f.bound_l e).1)).elim
    · exact (KP.mem_irrefl_d kp n (i₁ ▸ (f.bound_l v).1)).elim
    · exact e.trans v.symm

section
variable (hE : Extensional M)

private set_predicate Il_path_d / il_path_m (Q R b τ T ν L F p) in M using hE :=
  ⟪∀ i j f g, Formula.satisfies_isSuccessor_iff(j,i) → rd_entry0_sat_l(i,f,F) → rd_entry0_sat_l(j,g,F) →
    il_pick_sat_l(Q,R,b,τ,T,ν,L,f,g,p)⟫

private set_predicate Il_trace_d / il_trace_m (Q R b τ T ν L ω C z a n f p) in M using hE :=
  ⟪∃ m ∈ ω, Formula.satisfies_isSuccessor_iff(m,n) ∧ ∃ F,
    fn0_sat_l(m,C,F) ∧ rd_entry0_sat_l(z,a,F) ∧ rd_entry0_sat_l(n,f,F) ∧ Il_path_d(Q,R,b,τ,T,ν,L,F,p)⟫

private set_predicate Il_trace_pair_d / il_trace_pair_m (Q R b τ T ν L ω C z a w p) in M using hE :=
  ⟪∃ n ∈ ω, ∃ f ∈ C, kpair0_sat_l(w,n,f) ∧ Il_trace_d(Q,R,b,τ,T,ν,L,ω,C,z,a,n,f,p)⟫

end

/-- 有界的旧代表关系在命名子集上逐点有下降后继时，产生整个下降列的实际名称。 -/
theorem il_descent_name_l (kp : M.Models KP) (sep : Sep_schema_d M)
 (wf : _root_.WellFounded M.mem)
    {Q R b τ T ω C ν L a : M.Domain} (hw : M.IsOmega ω) (O : Cond_order_d M Q R Q)
    (o : M.IsOrdinal ν) (fn : M.IsSetFunctionFromTo (kp_pair_l kp) L ν C)
    (onto : M.IsSetSurjectiveOnto (kp_pair_l kp) L ν C)
    {U : M.Domain → Prop} (gen : Generic_d M Q R Q U) (gb : U b)
    {Y : SG_set.{u}} (val : Val_d M Q U τ Y) (aC : M.mem a C) (aY : ground_map_l M wf a ∈ Y)
    (next : ∀ f, M.mem f C → ground_map_l M wf f ∈ Y → ∃ g, M.mem g C ∧ ground_map_l M wf g ∈ Y ∧
      ∃ q, U q ∧ ∀ x, M.mem x q → ∃ y z, Rd_entry_d x y f ∧ Rd_entry_d x z g ∧ Rd_entry_d z y T) :
    let E := sg_structure.{u}
    let i := ground_map_l M wf
    ∃ t A, Val_d M Q U t A ∧ Fn0_d (M := E) (i ω) (i C) A ∧
      ∀ n m f g, M.mem n ω → M.mem m ω → M.SuccessorOf m n → M.mem f C → M.mem g C →
        Rd_entry_d (M := E) (i n) (i f) A → Rd_entry_d (M := E) (i m) (i g) A →
        ∃ q, U q ∧ ∀ x, M.mem x q → ∃ y z, Rd_entry_d x y f ∧ Rd_entry_d x z g ∧ Rd_entry_d z y T := by
  let E := sg_structure.{u}
  let i := ground_map_l M wf
  have ii := ground_map_injective_l M wf kp.1
  have full c y : E.mem y (i c) ↔ ∃ x, M.mem x c ∧ i x = y := ground_map_full_l M wf c y
  have mem {c d} : E.mem (i c) (i d) ↔ M.mem c d := image_member_l (N := E) i ii full
  have opair {p x y : M.Domain} : KPair_d M p x y → KPair_d E (i p) (i x) (i y) :=
    image_kpair_l (N := E) i full
  have ow := hw.isOrdinal kp
  obtain_dep ⟨z,hz,zw⟩ := hw.1.1
  have pred n := SetTheory.Internal.omega_cases_eq_l kp hw hz (x := n)
  have total n : M.mem n ω → ∃ f p, U p ∧ M.mem f C ∧ i f ∈ Y ∧ Il_trace_d Q R b τ T ν L ω C z a n f p := by
    induction n using wf.induction with
    | h n ih =>
      intro hn
      obtain_dep ⟨m,sm,hm⟩ := hw.1.2 n hn
      rcases pred n hn with eq | ⟨k,hk,sk⟩
      · subst n
        obtain_dep ⟨e,he⟩ := KP.exists_empty kp
        have f₀ : Fn0_d z C e := ⟨fun q h => (he q h).elim,fun q h => (hz q h).elim,
          fun q h => (hz q h).elim⟩
        obtain_dep ⟨F,ff,read⟩ := il_append_l kp sm f₀ aC
        have za := (read z a).mpr (.inr ⟨rfl,rfl⟩)
        refine_pack ⟨a,b,gb,aC,aY,m,hm,sm,F,ff,za,za,fun j l x y s jx ly => ?_⟩
        have only {j x} : Rd_entry_d j x F → j = z := fun h => ((read j x).mp h).elim
          (fun e => (hz j (f₀.bound_l e).1).elim) And.left
        exact (hz j (only ly ▸ s.predecessor_mem)).elim
      · obtain_dep ⟨f,p,hp,fC,fY,l,hl,sl,F,ff,root,kf,path⟩ := ih k sk.predecessor_mem hk
        have e := sl.eq kp.1 sk
        subst l
        obtain_dep ⟨g,q,hq,step⟩ := il_pick_exists_l kp sep wf O gen gb val o onto (next f fC fY)
        have gC : M.mem g C := by
          obtain_dep ⟨_,_,ag,_⟩ := step
          exact fn.output_mem_of_pairMember ag
        have gY := (il_pick_read_l kp sep wf O gen gb val ⟨q,hq,step⟩).1
        obtain_dep ⟨G,gf,read⟩ := il_append_l kp sm ff gC
        obtain_dep ⟨r,hr,rp,rq⟩ := gen.directed p q hp hq
        have rQ := gen.proper r hr
        have r₁ : Below_d M Q R Q r p := ⟨rQ.1,rQ.2,rp⟩
        have r₂ : Below_d M Q R Q r q := ⟨rQ.1,rQ.2,rq⟩
        refine_pack ⟨g,r,hr,gC,gY,m,hm,sm,G,gf,(read z a).mpr (.inl root),
          (read n g).mpr (.inr ⟨rfl,rfl⟩),fun j l x y s jx ly => ?_⟩
        rcases (read j x).mp jx with jx | ⟨jn,xg⟩ <;> rcases (read l y).mp ly with ly | ⟨ln,yg⟩
        · exact il_pick_lower_l O p r (gen.proper p hp).1 r₁ (path j l x y s jx ly)
        · subst l y
          have e := sk.predecessor_eq kp.1 (ow.mem hk) s
          subst j
          have e := ff.2.2 k (ff.bound_l kf).1 f (ff.bound_l kf).2 x (ff.bound_l jx).2 kf jx
          subst x
          exact il_pick_lower_l O q r (gen.proper q hq).1 r₂ step
        · exact (KP.mem_irrefl_d kp n ((ow.mem hn).transitive l (ff.bound_l ly).1 n (jn ▸ s.predecessor_mem))).elim
        · have nl : M.mem n l := jn ▸ s.predecessor_mem
          exact (KP.mem_irrefl_d kp n (ln ▸ nl)).elim
  have agree {l m F G p q : M.Domain} (hl : M.mem l ω) (hm : M.mem m ω)
      (fF : Fn0_d l C F) (fG : Fn0_d m C G) (hp : U p) (hq : U q)
      (af : Rd_entry_d z a F) (ag : Rd_entry_d z a G)
      (sF : Il_path_d Q R b τ T ν L F p) (sG : Il_path_d Q R b τ T ν L G q) :
      ∀ n f g, Rd_entry_d n f F → Rd_entry_d n g G → f = g := by
    intro n
    induction n using wf.induction with
    | h n ih =>
      intro f g nf ng
      have hn := ow.transitive l hl n (fF.bound_l nf).1
      rcases pred n hn with eq | ⟨k,hk,s⟩
      · subst n
        have e₁ := fF.2.2 z (fF.bound_l af).1 f (fF.bound_l nf).2 a (fF.bound_l af).2 nf af
        have e₂ := fG.2.2 z (fG.bound_l ag).1 a (fG.bound_l ag).2 g (fG.bound_l ng).2 ag ng
        exact e₁.trans e₂
      · have kl := (ow.mem hl).transitive n (fF.bound_l nf).1 k s.predecessor_mem
        have km := (ow.mem hm).transitive n (fG.bound_l ng).1 k s.predecessor_mem
        obtain_dep ⟨x,_,kx⟩ := fF.2.1 k kl
        obtain_dep ⟨y,_,ky⟩ := fG.2.1 k km
        have e := ih k s.predecessor_mem _ _ kx ky
        subst y
        exact il_pick_unique_l kp O o fn gen ⟨p,hp,sF k n x f s kx nf⟩ ⟨q,hq,sG k n x g s ky ng⟩
  obtain_dep ⟨P,hP⟩ := KP.kprod_exists_l kp ω C
  let ρ : Env M 11 := ⟨fun n => [Q,R,b,τ,T,ν,L,ω,C,z,a].get n,fun _ => Q⟩
  let φ : BinarySchema 11 := {
    code := closedₛ il_trace_pair_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8)
      (.bound 9) (.bound 10) (.bound 11) (.bound 12) (.bound 1) .newest }
  have sat w p : φ.denote ρ w p ↔ ∃ n, M.mem n ω ∧ ∃ f, M.mem f C ∧
      KPair_d M w n f ∧ Il_trace_d Q R b τ T ν L ω C z a n f p :=
    readₛ il_trace_pair_sat_l kp.1 ((ρ.push w).push p) ..
  obtain_dep ⟨t,A,hA,read⟩ := check_subset_name_l kp sep wf (A := P) gen gb φ ρ
  have elem w (h : E.mem w A) : ∃ n, M.mem n ω ∧ ∃ f, M.mem f C ∧ KPair_d E w (i n) (i f) ∧
      ∃ p, U p ∧ Il_trace_d Q R b τ T ν L ω C z a n f p := by
    obtain_dep ⟨d,_,⟨p,hp,guard⟩,rfl⟩ := (read w).mp h
    obtain_dep ⟨n,hn,f,hf,c,k⟩ := (sat d p).mp guard
    exact_pack ⟨n,hn,f,hf,opair c,p,hp,k⟩
  have entry n f : Rd_entry_d (M := E) (i n) (i f) A ↔ M.mem n ω ∧ M.mem f C ∧
      ∃ p, U p ∧ Il_trace_d Q R b τ T ν L ω C z a n f p := by
    constructor
    · rintro ⟨w,c,wA⟩
      obtain_dep ⟨j,hj,g,hg,d,p,hp,t⟩ := elem w wA
      obtain ⟨e₁,e₂⟩ := kpair_injective_l E d c
      obtain rfl := ii e₁
      obtain rfl := ii e₂
      exact ⟨hj,hg,p,hp,t⟩
    · rintro ⟨hn,hf,p,hp,h⟩
      obtain_dep ⟨w,c⟩ := (kp_pair_l kp).total n f
      exact ⟨i w,opair c,(read (i w)).mpr ⟨w,(hP w).mpr ⟨n,hn,f,hf,c⟩,
        ⟨p,hp,(sat w p).mpr ⟨n,hn,f,hf,c,h⟩⟩,rfl⟩⟩
  refine ⟨t,A,hA,⟨?_,?_,?_⟩,?_⟩
  · intro w h
    obtain_dep ⟨n,hn,f,hf,k,_⟩ := elem w h
    exact ⟨i n,mem.mpr hn,i f,mem.mpr hf,k⟩
  · intro y hy
    obtain ⟨n,hn,rfl⟩ := (full ω y).mp hy
    obtain_dep ⟨f,p,hp,hf,_,h⟩ := total n hn
    exact ⟨i f,mem.mpr hf,(entry n f).mpr ⟨hn,hf,p,hp,h⟩⟩
  · intro y hy c hc d hd ec ed
    obtain ⟨n,hn,rfl⟩ := (full ω y).mp hy
    obtain ⟨f,hf,rfl⟩ := (full C c).mp hc
    obtain ⟨g,hg,rfl⟩ := (full C d).mp hd
    obtain_dep ⟨_,_,p,hp,l,hl,_,F,fF,af,nf,sF⟩ := (entry n f).mp ec
    obtain_dep ⟨_,_,q,hq,m,hm,_,G,fG,ag,ng,sG⟩ := (entry n g).mp ed
    exact congrArg i (agree hl hm fF fG hp hq af ag sF sG n f g nf ng)
  · intro n m f g hn hm s hf hg nf mg
    obtain_dep ⟨_,_,p,hp,l,hl,_,F,fF,af,nf,sF⟩ := (entry n f).mp nf
    obtain_dep ⟨_,_,q,hq,r,hr,sr,G,fG,ag,mg,sG⟩ := (entry m g).mp mg
    obtain_dep ⟨y,_,ny⟩ := fG.2.1 n ((sr n).mpr (.inl s.predecessor_mem))
    have e := agree hl hr fF fG hp hq af ag sF sG n f y nf ny
    subst y
    exact (il_pick_read_l kp sep wf O gen gb val ⟨q,hq,sG n m f g s ny mg⟩).2

/-- 弱扩张中的任何实际命名非空子集都有模泛型理想的极小代表。 -/
theorem id_named_subset_min_l (kp : M.Models KP) (sep : Sep_schema_d M)
    (power : ∀ A, ∃ P, M.IsPowerSetOf P A)
    (enum : ∀ A, ∃ ν t, M.IsOrdinal ν ∧ M.IsSetFunctionFromTo (kp_pair_l kp) t ν A ∧
      M.IsSetSurjectiveOnto (kp_pair_l kp) t ν A)
    (wf : _root_.WellFounded M.mem) {ω D J Q R b τ X T C : M.Domain}
    (hw : M.IsOmega ω) (ideal : Id_ideal_d D J) (prec : Id_precipitous_d ω D J)
    (O : Cond_order_d M Q R Q) (pos : Id_pos_carrier_d D J Q)
    (order : ∀ p q, Entry_d M p q R ↔ M.mem p Q ∧ M.mem q Q ∧ M.MemberSubset p q)
    {U : M.Domain → Prop} (gen : Generic_d M Q R Q U) (hb : U b)
    (well : Wf_rel_d X T) (pool : ∀ f, M.mem f C → Fn0_d D X f)
    {Y : SG_set.{u}} (val : Val_d M Q U τ Y) :
    let i := ground_map_l M wf
    (∀ y, y ∈ Y → y ∈ i C) → (∃ y, y ∈ Y) →
    ∃ f, M.mem f C ∧ i f ∈ Y ∧ ¬ ∃ g, M.mem g C ∧ i g ∈ Y ∧
      ∃ q, U q ∧ ∀ x, M.mem x q → ∃ y z, Rd_entry_d x y f ∧ Rd_entry_d x z g ∧ Rd_entry_d z y T := by
  classical
  dsimp only
  intro sub nonempty
  let i := ground_map_l M wf
  apply Classical.byContradiction
  intro fail
  have next f (hf : M.mem f C) (fy : i f ∈ Y) :
      ∃ g, M.mem g C ∧ i g ∈ Y ∧ ∃ q, U q ∧ ∀ x, M.mem x q →
        ∃ y z, Rd_entry_d x y f ∧ Rd_entry_d x z g ∧ Rd_entry_d z y T :=
    Classical.byContradiction fun no => fail ⟨f,hf,fy,no⟩
  obtain_dep ⟨y,hy⟩ := nonempty
  obtain ⟨a,ha,rfl⟩ := (ground_map_full_l M wf C y).mp (sub y hy)
  obtain_dep ⟨ν,L,o,fn,onto⟩ := enum C
  obtain_dep ⟨t,A,eval,seq,down⟩ := il_descent_name_l kp sep wf hw O o fn onto gen hb val ha hy next
  exact id_named_val_descent_false_l kp sep power enum wf hw ideal prec O pos order gen hb well pool eval seq down

end YesMetaZFC.SetTheory.Ideal
end _merged_1_WeakSuccessor
