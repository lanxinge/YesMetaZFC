import YesMetaZFC.SetTheory.Pmax.Iteration.RelationPair
import YesMetaZFC.Model.SetTheory.Relations.Ultrafilter
import YesMetaZFC.SetTheory.Ideal.QuotientOrder
import YesMetaZFC.Model.Forcing.Boolean.GroundGeneric

/-! # 未坍塌行上的原理想泛型 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project Internal InnerModel Ideal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 在原关系成员码上构造小模型原偏序。同一个实际小泛型遇到大模型的稠密集，
    并在两套代表所用的实际子集迹上给出相对超滤。 -/
theorem il_relation_generic_l {c N R d D S m κ P J E t A : M.Domain}
    (sub : Ssub_d I c d N R D S) (cut : ∀ x, M.mem x D ↔ Rd_entry_d x m R)
    (mN : M.mem m N) (κD : M.mem κ D) (pD : M.mem P D) (jD : M.mem J D)
    (kpD : (smdl_structure_l I (R := S) sub.target.2.1).Models KP)
    (kpN : (smdl_structure_l I (R := R) sub.source.2.1).Models KP)
    (budget : Il_budget_d (M := smdl_structure_l I (R := R) sub.source.2.1)
      ⟨κ,sub.subset κ κD⟩ ⟨m,mN⟩ ⟨P,sub.subset P pD⟩)
    (ideal : Id_ideal_d (M := smdl_structure_l I (R := R) sub.source.2.1)
      ⟨κ,sub.subset κ κD⟩ ⟨J,sub.subset J jD⟩)
    (coords : ∀ x, M.mem x E ↔ Rd_entry_d x κ R)
    (rows : ∀ x y, Rd_entry_d x y t ↔ M.mem x E ∧ x = y)
    (ft : M.IsSetFunctionFromTo I t E N)
    (source : Rt_source_d I N R E t A) :
    let L := smdl_structure_l I (R := S) sub.target.2.1
    let K := smdl_structure_l I (R := R) sub.source.2.1
    ∃ (Q T B a : M.Domain) (q₀ s₀ : L.Domain) (q s : K.Domain),
      Id_pos_carrier_d (M := L) ⟨κ,κD⟩ ⟨J,jD⟩ q₀ ∧
      (∀ x y, Entry_d L x y s₀ ↔ L.mem x q₀ ∧ L.mem y q₀ ∧ L.MemberSubset x y) ∧
      Id_pos_carrier_d (M := K) ⟨κ,sub.subset κ κD⟩ ⟨J,sub.subset J jD⟩ q ∧
      (∀ x y, Entry_d K x y s ↔ K.mem x q ∧ K.mem y q ∧ K.MemberSubset x y) ∧
      (∀ x, M.mem x Q ↔ Rd_entry_d x q.val R) ∧
      M.MemberSubset Q D ∧
      (∀ x y, Entry_d M x y T ↔ M.mem x Q ∧ M.mem y Q ∧
        ∀ z, M.mem z E → Rd_entry_d z x R → Rd_entry_d z y R) ∧
      Cond_order_d M Q T Q ∧ (∀ x y, Rd_entry_d x y a ↔ M.mem x Q ∧ x = y) ∧
      Rt_source_d I D R Q a B ∧
      (∀ H, Gset_d Q T Q B H ↔ M.MemberSubset H D ∧ Generic_d L q₀ s₀ q₀ (fun x => M.mem x.val H)) ∧
      (∀ H, M.MemberSubset H N → Generic_d K q s q (fun x => M.mem x.val H) → Gset_d Q T Q B H) ∧
      ∀ H, Gset_d Q T Q B H → Generic_d K q s q (fun x => M.mem x.val H) ∧
        ∃ U, FilterZF.Rel_ultra_d (ℳ := M) E A U ∧
          ∀ B, M.mem B U ↔ ∃ x, M.mem x H ∧ Rt_trace_d I E t R x B := by
  dsimp only
  let L := smdl_structure_l I (R := S) sub.target.2.1
  let K := smdl_structure_l I (R := R) sub.source.2.1
  let k : K.Domain := ⟨κ,sub.subset κ κD⟩
  let p : K.Domain := ⟨P,sub.subset P pD⟩
  let j : K.Domain := ⟨J,sub.subset J jD⟩
  let φ : Delta0UnarySchema 1 := {code := .neg (.mem 0 1),delta0 := .neg (.mem ..)}
  obtain_dep ⟨q,sep⟩ := KP.separation_exists_d kpN φ ⟨fun _ => j,fun _ => j⟩ p
  have posA x : K.mem x q ↔ K.mem x p ∧ ¬ K.mem x j := sep x
  have positive : Id_pos_carrier_d k j q := fun x => (posA x).trans (and_congr (budget.2.2.2.1 x) Iff.rfl)
  have qD := (cut q.val).mpr (budget.2.2.2.2.1 p ((cut P).mp pD) q (fun x hx => ((posA x).mp hx).1))
  let e := il_cut_map_l Z sub
  let q₀ : L.Domain := ⟨q.val,qD⟩
  have ef := il_cut_map_full_l Z sub mN cut budget.1
  have mem (a b : L.Domain) : L.mem a b ↔ K.mem (e a) (e b) := il_cut_map_mem_l Z sub a b
  have compare (a b : L.Domain) : L.MemberSubset a b ↔ K.MemberSubset (e a) (e b) := by
    refine ⟨fun h x xa => ?_,fun h x xa => (mem x b).mpr (h _ ((mem x a).mp xa))⟩
    obtain ⟨y,hy,rfl⟩ := (ef a x).mp xa
    exact (mem y b).mp (h y hy)
  have pos₀ : Id_pos_carrier_d (M := L) ⟨κ,κD⟩ ⟨J,jD⟩ q₀ := fun x =>
    (mem x q₀).trans ((positive (e x)).trans
      (and_congr (compare x ⟨κ,κD⟩).symm (not_congr (mem x ⟨J,jD⟩).symm)))
  obtain_dep ⟨s₀,ord₀,_,pairs⟩ := id_quotient_order_l kpD q₀
  let s : K.Domain := e s₀
  have spec (x y : K.Domain) : Entry_d K x y s ↔ K.mem x q ∧ K.mem y q ∧ K.MemberSubset x y := by
    rw [image_entries_l e ef pairs x y]
    refine ⟨?_,?_⟩
    · rintro ⟨a,b,ab,rfl,rfl⟩
      obtain_dep ⟨aq,bq,ab⟩ := (ord₀ a b).mp ab
      exact ⟨(mem a q₀).mp aq,(mem b q₀).mp bq,(compare a b).mp ab⟩
    · rintro ⟨xq,yq,xy⟩
      obtain ⟨a,aq,rfl⟩ := (ef q₀ x).mp xq
      obtain ⟨b,bq,rfl⟩ := (ef q₀ y).mp yq
      exact ⟨a,b,(ord₀ a b).mpr ⟨aq,bq,(compare a b).mpr xy⟩,rfl,rfl⟩
  have kq := (positive k).mpr ⟨fun _ h => h,ideal.2⟩
  obtain_dep ⟨Q,a,read,fa,ra⟩ := il_domain_coordinates_l Z (κ := q.val) sub.source
  obtain_dep ⟨B,algebra⟩ := rt_source_exists_l I Z D R Q a
  have qN {x} (h : M.mem x Q) : M.mem x N := (sub.source.2.2.2 x q.val ((read x).mp h)).1
  have qSmall {x} (h : M.mem x Q) : M.mem x D :=
    (cut x).mpr (budget.1 q ((cut q.val).mp qD) ⟨x,qN h⟩ ((read x).mp h))
  have subr {x y : K.Domain} (xq : K.mem x q) : K.MemberSubset x y ↔
      ∀ z, M.mem z E → Rd_entry_d z x.val R → Rd_entry_d z y.val R := by
    refine ⟨fun h z _ zx => h ⟨z,(sub.source.2.2.2 z x.val zx).1⟩ zx,fun h z zx => h z.val ?_ zx⟩
    exact (coords z.val).mpr (((positive x).mp xq).1 z zx)
  let ρ : Env M 2 := ⟨Fin.cases E (fun _ => R),fun _ => E⟩
  let ψ : BinarySchema 2 := {code := closedₛ (Formula.forallMem (.bound 2)
    (.imp (rd_entry0_m .newest (.bound 2) (.bound 4)) (rd_entry0_m .newest (.bound 1) (.bound 4))))}
  have test x y : ψ.denote ρ x y ↔ ∀ z, M.mem z E → Rd_entry_d z x R → Rd_entry_d z y R := by
    simp only [ψ,schema_eval,Formula.satisfies_forallMem_iff,Formula.satisfies_imp_iff,rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨T,_,order⟩ := ZF.exists_setRelationOn_of_denote Z I ψ ρ Q
  have ord x y : Entry_d M x y T ↔ M.mem x Q ∧ M.mem y Q ∧
      ∀ z, M.mem z E → Rd_entry_d z x R → Rd_entry_d z y R :=
    (order x y).trans (and_congr_right fun _ => and_congr_right fun _ => test x y)
  have O : Cond_order_d M Q T Q := ⟨fun x hx => (ord x x).mpr ⟨hx,hx,fun _ _ h => h⟩,
    fun x y z hx _ hz xy yz => (ord x z).mpr ⟨hx,hz,fun a ha ax => ((ord y z).mp yz).2.2 a ha (((ord x y).mp xy).2.2 a ha ax)⟩,
    fun x _ xQ => False.elim (KP.mem_irrefl_d (ZF.modelsKP Z) Q ((ord x Q).mp xQ).2.1)⟩
  have edge (x y : K.Domain) : Entry_d K x y s ↔ Entry_d M x.val y.val T :=
    (spec x y).trans ((and_congr_right (fun hx => and_congr (read y.val).symm (subr (y := y) hx))).trans
      ((and_congr (read x.val).symm Iff.rfl).trans (ord x.val y.val).symm))
  have below {x y : K.Domain} : Below_d K q s q x y ↔ Below_d M Q T Q x.val y.val := by
    refine ⟨fun h => ⟨(read x.val).mpr h.1,fun e => KP.mem_irrefl_d (ZF.modelsKP Z) Q
      (e ▸ (read x.val).mpr h.1), (edge x y).mp h.2.2⟩,fun h => ⟨(read x.val).mp h.1,?_,(edge x y).mpr h.2.2⟩⟩
    exact fun e => KP.mem_irrefl_d kpN q (e ▸ (read x.val).mp h.1)
  have edge₀ (x y : L.Domain) : Entry_d L x y s₀ ↔ Entry_d M x.val y.val T :=
    (image_entry_iff_l e (il_cut_map_inj_l Z sub) ef (KP.exists_pair kpD) kpN.1 x y s₀).trans (edge (e x) (e y))
  have read₀ (x : L.Domain) : L.mem x q₀ ↔ M.mem x.val Q := (mem x q₀).trans (read x.val).symm
  have below₀ {x y : L.Domain} : Below_d L q₀ s₀ q₀ x y ↔ Below_d M Q T Q x.val y.val :=
    ⟨fun h => ⟨(read₀ x).mp h.1,fun a => KP.mem_irrefl_d (ZF.modelsKP Z) Q (a ▸ (read₀ x).mp h.1),
        (edge₀ x y).mp h.2.2⟩,
      fun h => ⟨(read₀ x).mpr h.1,fun a => KP.mem_irrefl_d kpD q₀ (a ▸ (read₀ x).mpr h.1),(edge₀ x y).mpr h.2.2⟩⟩
  have vals {F C : M.Domain} (tc : Rt_trace_d I Q a R F C) z (zq : M.mem z Q) : M.mem z C ↔ Rd_entry_d z F R :=
    tc.value_l I (fn0_function_l (ZF.modelsKP Z) fa) ((ra z z).mpr ⟨zq,rfl⟩)
  have readD {F C : M.Domain} (Fd : M.mem F D) (tc : Rt_trace_d I Q a R F C) (z : L.Domain) (zq : L.mem z q₀) :
      M.mem z.val C ↔ L.mem z ⟨F,Fd⟩ := (vals tc _ ((read₀ z).mp zq)).trans (mem z ⟨F,Fd⟩).symm
  have dense₀ (F : L.Domain) {C : M.Domain} (tc : Rt_trace_d I Q a R F.val C) (x : L.Domain) :
      Dense_d L q₀ s₀ q₀ (fun z => L.mem z F) x ↔ Dense_d M Q T Q (fun z => M.mem z C) x.val := by
    refine ⟨fun h z hz => ?_,fun h z hz => ?_⟩
    · obtain_dep ⟨r,hr,rF⟩ := h ⟨z,qSmall hz.1⟩ (below₀.mpr hz)
      exact ⟨r.val,below₀.mp hr,(readD F.property tc r hr.1).mpr rF⟩
    · obtain_dep ⟨r,hr,rC⟩ := h z.val (below₀.mp hz)
      let w : L.Domain := ⟨r,qSmall hr.1⟩
      have h := (below₀ (x := w) (y := z)).mpr hr
      exact ⟨w,h,(readD F.property tc w h.1).mp rC⟩
  have exact_generic (H : M.Domain) :
      Gset_d Q T Q B H ↔ M.MemberSubset H D ∧ Generic_d L q₀ s₀ q₀ (fun x => M.mem x.val H) := by
    constructor
    · intro g
      have gp {x} (hx : M.mem x H) := (g.proper x hx).1
      refine ⟨fun _ h => qSmall (gp h),⟨fun x hx => ⟨(read₀ x).mpr (gp hx),fun a =>
        KP.mem_irrefl_d kpD q₀ (a ▸ (read₀ x).mpr (gp hx))⟩,?_,
        fun x y hx hy xy => g.upward x.val y.val hx ((read₀ y).mp hy) ((edge₀ x y).mp xy),?_,?_⟩⟩
      · obtain_dep ⟨x,hx⟩ := g.inhabited
        exact ⟨⟨x,qSmall (gp hx)⟩,hx⟩
      · intro x y hx hy
        obtain_dep ⟨z,hz,zx,zy⟩ := g.directed x.val y.val hx hy
        exact ⟨⟨z,qSmall (gp hz)⟩,hz,(edge₀ _ x).mpr zx,(edge₀ _ y).mpr zy⟩
      · intro x hx F dense
        obtain_dep ⟨C,tc⟩ := rt_trace_exists_l I Z Q a R F.val
        obtain_dep ⟨z,hz,zc⟩ := g.meets x.val hx C ((algebra C).mpr ⟨F.val,F.property,tc⟩) ((dense₀ F tc x).mp dense)
        let w : L.Domain := ⟨z,qSmall (gp hz)⟩
        exact ⟨w,hz,(readD F.property tc w ((read₀ w).mpr (gp hz))).mp zc⟩
    · rintro ⟨hD,g⟩
      have gp {z} (hz : M.mem z H) := (read₀ ⟨z,hD z hz⟩).mp (g.proper ⟨z,hD z hz⟩ hz).1
      refine ⟨fun z hz => ⟨gp hz,fun a => KP.mem_irrefl_d (ZF.modelsKP Z) Q (a ▸ gp hz)⟩,?_,?_,?_,?_⟩
      · obtain_dep ⟨x,hx⟩ := g.inhabited
        exact ⟨x.val,hx⟩
      · intro x y hx hy xy
        let a : L.Domain := ⟨x,hD x hx⟩
        let b : L.Domain := ⟨y,qSmall hy⟩
        exact g.upward a b hx ((read₀ b).mpr hy) ((edge₀ a b).mpr xy)
      · intro x y hx hy
        let a : L.Domain := ⟨x,hD x hx⟩
        let b : L.Domain := ⟨y,hD y hy⟩
        obtain_dep ⟨z,hz,za,zb⟩ := g.directed a b hx hy
        exact ⟨z.val,hz,(edge₀ z a).mp za,(edge₀ z b).mp zb⟩
      · intro x hx C cB dense
        obtain_dep ⟨F,hF,tc⟩ := (algebra C).mp cB
        let a : L.Domain := ⟨x,hD x hx⟩
        obtain_dep ⟨z,hz,zF⟩ := g.meets a hx ⟨F,hF⟩ ((dense₀ ⟨F,hF⟩ tc a).mpr dense)
        exact ⟨z.val,hz,(readD hF tc z (g.proper z hz).1).mpr zF⟩
  -- 大泛型直接遇到小截面中稠密集的原码，且所有条件已经在小截面。
  have from_big H (hN : M.MemberSubset H N) (g : Generic_d K q s q (fun x => M.mem x.val H)) :
      Gset_d Q T Q B H := by
    have hb {x} (hx : M.mem x H) := (read x).mpr (g.proper ⟨x,hN x hx⟩ hx).1
    refine ⟨fun x hx => ⟨hb hx,fun e => KP.mem_irrefl_d (ZF.modelsKP Z) Q (e ▸ hb hx)⟩,?_,?_,?_,?_⟩
    · obtain_dep ⟨x,hx⟩ := g.inhabited
      exact ⟨x.val,hx⟩
    · intro x y hx hy xy
      let a : K.Domain := ⟨x,hN x hx⟩
      let b : K.Domain := ⟨y,qN hy⟩
      exact g.upward a b hx ((read y).mp hy) ((edge a b).mpr xy)
    · intro x y hx hy
      let a : K.Domain := ⟨x,hN x hx⟩
      let b : K.Domain := ⟨y,hN y hy⟩
      obtain_dep ⟨z,hz,zx,zy⟩ := g.directed a b hx hy
      exact ⟨z.val,hz,(edge z a).mp zx,(edge z b).mp zy⟩
    · intro x hx C cB dense
      obtain_dep ⟨F,hF,tc⟩ := (algebra C).mp cB
      let a : K.Domain := ⟨x,hN x hx⟩
      let U : K.Domain := ⟨F,sub.subset F hF⟩
      have d : Dense_d K q s q (fun z => K.mem z U) a := by
        intro z hz
        obtain_dep ⟨r,hr,rc⟩ := dense z.val (below.mp hz)
        let w : K.Domain := ⟨r,qN hr.1⟩
        exact ⟨w,below.mpr hr,(vals tc r hr.1).mp rc⟩
      obtain_dep ⟨z,hz,zF⟩ := g.meets a hx U d
      exact ⟨z.val,hz,(vals tc z.val (hb hz)).mpr zF⟩
  refine_pack ⟨Q,T,B,a,q₀,s₀,q,s,pos₀,ord₀,positive,spec,read,fun _ h => qSmall h,ord,O,ra,algebra,exact_generic,
    from_big,fun H g => ?_⟩
  let U₀ (x : K.Domain) := M.mem x.val H
  have gp {x} (hx : M.mem x H) := (g.proper x hx).1
  have G : Generic_d K q s q U₀ := by
    refine ⟨fun x hx => ⟨(read x.val).mp (gp hx),fun e => KP.mem_irrefl_d kpN q
      (e ▸ (read x.val).mp (gp hx))⟩,?_,
      fun x y hx hy xy => g.upward x.val y.val hx ((read y.val).mpr hy) ((edge x y).mp xy),?_,?_⟩
    · obtain_dep ⟨x,hx⟩ := g.inhabited
      exact ⟨⟨x,qN (gp hx)⟩,hx⟩
    · intro x y hx hy
      obtain_dep ⟨z,hz,zx,zy⟩ := g.directed x.val y.val hx hy
      exact ⟨⟨z,qN (gp hz)⟩,hz,(edge _ x).mpr zx,(edge _ y).mpr zy⟩
    · intro x hx F dense
      obtain_dep ⟨B,inter⟩ := KP.intersection_exists_d kpN F q
      have bD := (cut B.val).mpr (budget.2.2.2.2.1 q ((cut q.val).mp qD) B (fun z hz => ((inter z).mp hz).2))
      have dense' : Dense_d M Q T Q (fun z => Rd_entry_d z B.val R) x.val := by
        intro z hz
        let a : K.Domain := ⟨z,qN hz.1⟩
        obtain_dep ⟨r,hr,hF⟩ := dense a (below.mpr hz)
        exact ⟨r.val,below.mp hr,(inter r).mpr ⟨hF,hr.1⟩⟩
      -- 先对小行的稠密集原码取实际成员迹，再调用同一个小泛型滤子。
      obtain_dep ⟨C,tc⟩ := rt_trace_exists_l I Z Q a R B.val
      obtain_dep ⟨r,hr,rc⟩ := g.meets x.val hx C ((algebra C).mpr ⟨B.val,bD,tc⟩) (fun z hz => by
        obtain_dep ⟨w,hw,wb⟩ := dense' z hz
        exact ⟨w,hw,(vals tc w hw.1).mpr wb⟩)
      exact ⟨⟨r,qN (gp hr)⟩,hr,((inter ⟨r,qN (gp hr)⟩).mp ((vals tc r (gp hr)).mp rc)).1⟩
  let ξ : Env M 4 := ⟨fun i => [E,t,R,H].get i, fun _ => H⟩
  let χ : UnarySchema 4 := {code := closedₛ (Formula.existsMem (.bound 4)
    (rt_trace_m (𝒞 := kpair_convention_l) (.bound 2) (.bound 3) (.bound 4) .newest (.bound 1)))}
  have test' B : χ.denote ξ B ↔ ∃ x, M.mem x H ∧ Rt_trace_d I E t R x B := by
    simp only [χ,schema_eval,Formula.satisfies_existsMem_iff,rt_trace_sat_l I]
    rfl
  obtain_dep ⟨W,power⟩ := ZF.exists_powerSet Z E
  obtain_dep ⟨U,sep⟩ := ZF.separation_exists_d Z χ ξ W
  have values B : M.mem B U ↔ ∃ x, M.mem x H ∧ Rt_trace_d I E t R x B :=
    (sep B).trans ⟨fun h => (test' B).mp h.2,fun ⟨x,hx,h⟩ =>
      ⟨(power B).mpr (fun a ha => ((h a).mp ha).1),(test' B).mpr ⟨x,hx,h⟩⟩⟩
  have bnd a (ha : U₀ a) := ((positive a).mp (G.proper a ha).1).1
  have top : U₀ k := by
    obtain_dep ⟨a,ha⟩ := G.inhabited
    exact G.upward a k ha kq ((spec a k).mpr ⟨(G.proper a ha).1,kq,bnd a ha⟩)
  refine ⟨G,U,rt_predicate_ultra_l I Z sub.source.2.1 kpN k ft ?_ ?_ source U₀ top bnd ?_ ?_ ?_ ?_ ?_,values⟩
  · intro x y xy
    obtain ⟨hx,rfl⟩ := (rows x y).mp xy
    exact (coords x).mp hx
  · intro x _ hx
    exact ⟨x,(coords x).mpr hx,(rows x x).mpr ⟨(coords x).mpr hx,rfl⟩⟩
  · intro a b ha hb
    obtain_dep ⟨c,hc,ca,cb⟩ := G.directed a b ha hb
    exact ⟨c,hc,((spec c a).mp ca).2.2,((spec c b).mp cb).2.2⟩
  · intro a b ha ab bk
    have aq := (G.proper a ha).1
    have bq := (positive b).mpr ⟨bk,fun bj => ((positive a).mp aq).2 (ideal.1.2.2.1 b a bj ab)⟩
    exact G.upward a b ha bq ((spec a b).mpr ⟨aq,bq,ab⟩)
  · intro a ha
    apply Classical.byContradiction
    intro h
    obtain_dep ⟨e,_,ej⟩ := ideal.1.2.1
    exact ((positive a).mp (G.proper a ha).1).2 (ideal.1.2.2.1 e a ej (fun x xa => (h ⟨x,xa⟩).elim))
  · intro a b ak comp
    classical
    by_cases h : U₀ b
    · exact .inr h
    · exact .inl ((id_generic_decides_l kpN ideal positive spec G ak comp).mpr h)
  · intro B
    exact (values B).trans ⟨fun ⟨a,ha,ta⟩ => ⟨⟨a,qN (gp ha)⟩,ha,ta⟩,fun ⟨a,ha,ta⟩ => ⟨a.val,ha,ta⟩⟩

end YesMetaZFC.SetTheory.Pmax
