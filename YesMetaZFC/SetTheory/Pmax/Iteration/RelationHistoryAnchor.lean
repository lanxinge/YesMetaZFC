import YesMetaZFC.SetTheory.Pmax.Iteration.RelationRankCoordinates

/-! # 固定传递参数的数字坐标匹配 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}}

/-- 每个固定坐标的全部前驱须在固定参数的副本内命中，且精确对应原成员关系。 -/
set_predicate Il_anchor0_d / il_anchor0_m (E S D R F) in M :=
  ⟪Fn0_d(E,D,F) ∧ ∀ i ∈ E, ∀ x ∈ D, rd_entry0_sat_l(i,x,F) → ∀ y ∈ D,
    rd_entry0_sat_l(y,x,R) ↔ ∃ j ∈ E, rd_entry0_sat_l(j,i,S) ∧ rd_entry0_sat_l(j,y,F)⟫

theorem il_anchor0_delta_l {n} (E S D R F : Term n) : (il_anchor0_m E S D R F).IsDelta0 :=
  .conj (fn0_delta_l ..) (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (.forallMem _
    (.iff (rd_entry0_delta_l ..) (.existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))))))))

variable (kp : M.Models KP)
include kp

/-- 在档案的传递值域内固定参数逐点保留时，由两张实际编号图算出相容坐标。 -/
theorem il_anchor_exists_l {E S A j D R B k : M.Domain}
    (ref : Wc_iso_d E S A j) (code : Wc_iso_d D R B k) (sub : M.MemberSubset A B) :
    ∃ F, Il_anchor0_d E S D R F ∧ Cp0_d E D B F k j := by
  obtain_dep ⟨g,fn,inv⟩ := fn0_inverse_l kp code.function (code.bijection_l kp).1.2
    (fun x xB => (code.onto x xB).imp fun _ h => h.2)
  have jB := ref.function.mono_target_l sub
  obtain_dep ⟨F,h⟩ := cp0_exists_l kp jB fn
  have values i x (ix : Rd_entry_d i x F) : ∃ a, M.mem a A ∧ Rd_entry_d i a j ∧ Rd_entry_d x a k := by
    obtain_dep ⟨a,_,ia⟩ := ref.function.2.1 i (h.1.bound_l ix).1
    exact ⟨a,(ref.function.bound_l ia).2,ia,(inv a x).mp ((h.value_l jB fn ia).mp ix)⟩
  refine ⟨F,⟨h.1,fun i _ x _ ix y yD => ?_⟩,⟨jB,?_⟩⟩
  · obtain_dep ⟨a,aA,ia,xa⟩ := values i x ix
    obtain_dep ⟨b,bB,yb⟩ := code.function.2.1 y yD
    have edge := code.member y yD x (code.function.bound_l xa).1 b bB a (sub a aA) yb xa
    constructor
    · intro yx
      have ba := edge.mp yx
      have bA := ref.transitive a aA b ba
      obtain_dep ⟨l,lE,lb⟩ := ref.onto b bA
      exact ⟨l,lE,(ref.member l lE i (ref.function.bound_l ia).1 b bA a aA lb ia).mpr ba,
        (h.value_l jB fn lb).mpr ((inv b y).mpr yb)⟩
    · rintro ⟨l,lE,li,ly⟩
      obtain_dep ⟨c,cA,lc,yc⟩ := values l y ly
      have eq := (fn0_function_l kp code.function).1.2 y c b yc yb
      exact edge.mpr (eq ▸ (ref.member l lE i (ref.function.bound_l ia).1 c cA a aA lc ia).mp li)
  · intro i iE
    obtain_dep ⟨x,xD,ix⟩ := h.1.2.1 i iE
    obtain_dep ⟨a,aA,ia,xa⟩ := values i x ix
    exact_pack ⟨x,xD,a,sub a aA,ix,xa,ia⟩

/-- 从数字检验读回固定参数。任何合格档案的坍塌都与固定传递参数的值逐点相等。 -/
theorem Il_anchor0_d.read_l (sep : Sep_schema_d M) {E S A j D R B k F : M.Domain}
    (h : Il_anchor0_d E S D R F) (ref : Wc_iso_d E S A j) (code : Wc_iso_d D R B k) :
    ∀ i x a b, Rd_entry_d i x F → Rd_entry_d i a j → Rd_entry_d x b k → b = a := by
  obtain_dep ⟨g,cp⟩ := cp0_exists_l kp h.1 code.function
  have graph : Wc_graph_d E S g := by
    refine ⟨fun p hp => (cp.1.1 p hp).elim fun i hi => hi.2.elim fun a ha => ⟨i,a,ha.2⟩,?_⟩
    intro i a ia
    have iE := (cp.1.bound_l ia).1
    obtain_dep ⟨x,xD,ix⟩ := h.1.2.1 i iE
    have xa := (cp.value_l h.1 code.function ix).mp ia
    refine ⟨iE,fun j jE _ => (cp.1.2.1 j jE).imp fun _ b => b.2,fun b => ?_⟩
    constructor
    · intro ba
      have bB := code.transitive a (code.function.bound_l xa).2 b ba
      obtain_dep ⟨y,yD,yb⟩ := code.onto b bB
      have yx := (code.member y yD x xD b bB a (code.function.bound_l xa).2 yb xa).mpr ba
      obtain_dep ⟨j,jE,ji,jy⟩ := (h.2 i iE x xD ix y yD).mp yx
      exact ⟨j,jE,ji,(cp.value_l h.1 code.function jy).mpr yb⟩
    · rintro ⟨j,jE,ji,jb⟩
      obtain_dep ⟨y,yD,jy⟩ := h.1.2.1 j jE
      have yb := (cp.value_l h.1 code.function jy).mp jb
      have yx := (h.2 i iE x xD ix y yD).mpr ⟨j,jE,ji,jy⟩
      exact (code.member y yD x xD b (code.function.bound_l yb).2 a (code.function.bound_l xa).2 yb xa).mp yx
  intro i x a b ix ia xb
  exact wc_value_unique_l kp.1 sep (ref.well_founded_l kp)
    ⟨g,graph,(cp.value_l h.1 code.function ix).mpr xb⟩ ⟨j,ref.graph_l,ia⟩

/-- 用数字秩和参数匹配直接读回坏历史；固定槽位的坍塌值由原参数副本决定。 -/
theorem il_bad_root_numbered_read_l (sep : Sep_schema_d M)
    {D R o E S θ h j E₀ S₀ A k F : M.Domain} {v : Fin 22 → M.Domain}
    (oD : M.mem o D) (typed : ∀ i, M.mem (v i) D)
    (test : Il_bad_number_d (kp_pair_l kp) D R o v) (ext : Wc_ext_d D R)
    (ord : Wc_iso_d E S θ j) (rank : Il_rank_num_d D R E S h)
    (ref : Wc_iso_d E₀ S₀ A k) (anchor : Il_anchor0_d E₀ S₀ D R F) :
    ∃ (B K p : M.Domain) (w : Fin 22 → M.Domain),
      Wc_iso_d D R B K ∧ Rd_entry_d o p K ∧ (∀ i, Rd_entry_d (v i) (w i) K) ∧
      Rt_tuple_d w p ∧ Il_bad_cols_d kp w ∧
      ∀ i n a, Rd_entry_d n (v i) F → Rd_entry_d n a k → w i = a := by
  obtain_dep ⟨_,_,actual⟩ := rank.read_l kp ord
  obtain_dep ⟨B,K,p,w,iso,root,edges,record,hist⟩ :=
    il_bad_root_ranked_read_l kp sep oD typed test ext actual
  exact_pack ⟨B,K,p,w,iso,root,edges,record,hist,fun i n a nv na =>
    anchor.read_l kp sep ref iso n (v i) a (w i) nv na (edges i)⟩

/-- 输入还给出实际二值实码时，根值由同一实码读取。 -/
theorem Il_bad_real_d.numbered_read_l (sep : Sep_schema_d M)
    {ω b D R o E S θ h j E₀ S₀ A k F : M.Domain} {v : Fin 22 → M.Domain}
    (test : Il_bad_real_d (kp_pair_l kp) ω b D R o v) (ext : Wc_ext_d D R)
    (ord : Wc_iso_d E S θ j) (rank : Il_rank_num_d D R E S h)
    (ref : Wc_iso_d E₀ S₀ A k) (anchor : Il_anchor0_d E₀ S₀ D R F) :
    ∃ (B K p : M.Domain) (w : Fin 22 → M.Domain),
      Wc_iso_d D R B K ∧ Rd_entry_d o p K ∧ (∀ i, Rd_entry_d (v i) (w i) K) ∧
      Rc_read_d (kp_pair_l kp) ω b p ∧ Rt_tuple_d w p ∧ Il_bad_cols_d kp w ∧
      ∀ i n a, Rd_entry_d n (v i) F → Rd_entry_d n a k → w i = a := by
  obtain_dep ⟨binary,read,oD,zero,typed,number⟩ := test
  obtain_dep ⟨B,K,p,w,iso,root,edges,record,hist,fixed⟩ :=
    il_bad_root_numbered_read_l kp sep oD typed number ext ord rank ref anchor
  have ow : M.mem o ω := by
    obtain_dep ⟨U,rel,_,diag,_,_⟩ := read
    exact (rel.2 o o ((diag o).mp oD)).1
  exact_pack ⟨B,K,p,w,iso,root,edges,⟨binary,o,D,R,B,K,ow,zero,read,iso,root⟩,record,hist,fixed⟩

end YesMetaZFC.SetTheory.Pmax
