import YesMetaZFC.SetTheory.Pmax.Parameter.TemplateNumberTruth
import YesMetaZFC.Model.SetTheory.Relations.NumericProgramPack
import YesMetaZFC.Model.SetTheory.Relations.NumericProgramImage
import YesMetaZFC.Model.SetTheory.Relations.NumericColumnRead
import YesMetaZFC.Model.SetTheory.Relations.NumericLayout

/-! # 真值程序使用同一遗传有限层作为键域 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_option genCtorIdx false in set_option genInjectivity false in set_option genSizeOf false in
structure Kq_num_program_d (ω A E k : M.Domain) {n : Nat} (φ : Nr_formula n) where
  S : M.Domain
  P : M.Domain
  Q : M.Domain
  zero : M.Domain
  one : M.Domain
  dt : M.Domain
  rt : M.Domain
  root : M.Domain
  tags : Nr_trace M φ
  X : Nat → M.Domain
  Y : Nat → M.Domain
  iso : Wc_iso_d E S A k
  num : M.MemberSubset E ω
  naturals : M.MemberSubset ω A
  zw : M.mem zero ω
  ow : M.mem one ω
  ne : zero ≠ one
  grid : Nr_grid_d ω X Y
  rows : ∀ n, M.MemberSubset (X n) A
  keys : ∀ t p r, M.mem t ω → M.mem p A → KPair_d M r t p → M.mem r A
  prodA : ∀ p, M.mem p P ↔ ∃ a, M.mem a A ∧ ∃ x, M.mem x ω ∧ KPair_d M p a x
  prodω : ∀ p, M.mem p Q ↔ ∃ a, M.mem a ω ∧ ∃ x, M.mem x ω ∧ KPair_d M p a x
  tag_mem : ∀ s ∈ dt :: rt :: nr_tags_l M φ root tags, M.mem s ω
  tag_nodup : (dt :: rt :: nr_tags_l M φ root tags).Nodup

theorem kq_num_program_l {ω : M.Domain} {n : Nat} (c : Kq_num_domain_d Z ω n)
    (hw : M.IsOmega ω) (φ : Nr_formula n) :
    Nonempty (Kq_num_program_d ω c.V c.B c.H φ) := by
  have ord := hw.isOrdinal K
  obtain_dep ⟨o,empty,ow⟩ := hw.1.1
  obtain_dep ⟨a,oa,aw⟩ := hw.1.2 o ow
  have lim : M.IsLimitOrdinal ω := ⟨ord,⟨o,ow⟩,fun k kw =>
    (hw.1.2 k kw).elim fun b h => ⟨b,h.2,h.1.predecessor_mem⟩⟩
  have natV x (xw : M.mem x ω) := ZF.v_ordinal_mem_l I Z c.rank xw
  have pairU {a b r : M.Domain} := ZF.v_kpair_mem_l Z (a := a) (b := b) (p := r) lim c.rank
  obtain_dep ⟨S,_,read⟩ := kq_number_graph_l Z (V := c.V) (H := c.H) (D := c.B)
    (n := 0) Fin.elim0 Fin.elim0
  have fn := c.decode.1.1
  have iso : Wc_iso_d c.B S c.V c.H := ⟨v_transitive_l I c.rank,fn0_of_function_l K fn,c.decode.2,
    fun a _ b _ x _ => c.decode.1.2 a b x,fun a aB b bB x xV y yV ax by₀ => by
      refine (read a b).trans ⟨?_,?_⟩
      · rintro ⟨_,_,h | ⟨i,_⟩⟩
        · obtain_dep ⟨u,_,v,_,au,bv,uv⟩ := h
          exact fn.1.2 a u x au ax ▸ fn.1.2 b v y bv by₀ ▸ uv
        · exact Fin.elim0 i
      · exact fun xy => ⟨aB,bB,.inl ⟨x,xV,y,yV,ax,by₀,xy⟩⟩⟩
  obtain_dep ⟨X,Y,g⟩ := nr_grid_exists_l K ω
  have rows j : M.MemberSubset (X j) c.V := by
    induction j with
    | zero => exact g.start.symm ▸ natV
    | succ j ih =>
      intro p hp
      obtain_dep ⟨s,sw,t,tx,st⟩ := (g.step j p).mp hp
      exact pairU (natV s sw) (ih t tx) st
  obtain_dep ⟨P,prodA⟩ := KP.kprod_exists_l K c.V ω
  obtain ⟨Q,prodω⟩ := KP.kprod_exists_l K ω ω
  obtain_dep ⟨dt,rt,t,b,l,hl,distinct,tag⟩ := nr_layout_exists_l Z.1 hw ord φ 0
  have eq := List.length_eq_zero_iff.mp hl
  subst l
  refine ⟨⟨S,P,Q,o,a,dt,rt,t,b,X,Y,iso,fun x hx => c.numeric x ((c.cover x).mpr (.inl hx)),natV,ow,aw,
    fun h => empty o (h.symm ▸ oa.predecessor_mem),g,rows,fun t p r tw pV h => pairU (natV t tw) pV h,
    prodA,prodω,?_,?_⟩⟩
  · simpa only [List.append_nil] using tag
  · simpa only [List.append_nil] using distinct

/-- 把原程序的键域和标签同时搬运，继续使用地面的逐项编号。 -/
noncomputable def Kq_num_program_d.image_m {E' : Structure.{v}} (ZE : E'.Models ZF)
    (e : M.Domain → E'.Domain) (ei : Function.Injective e)
    (ef : ∀ a x, E'.mem x (e a) ↔ ∃ b, M.mem b a ∧ e b = x)
    {ω A E k : M.Domain} {n : Nat} {φ : Nr_formula n} (p : Kq_num_program_d ω A E k φ) :
    Kq_num_program_d (e ω) (e A) (e E) (e k) φ where
  S := e p.S
  P := e p.P
  Q := e p.Q
  zero := e p.zero
  one := e p.one
  dt := e p.dt
  rt := e p.rt
  root := e p.root
  tags := Nr_trace.image_m e φ p.tags
  X := e ∘ p.X
  Y := e ∘ p.Y
  iso := by
    let ρ : Env M 4 := ⟨fun i => [E,p.S,A,k].get i,fun _ => A⟩
    exact (wc_iso_sat_l ZE.1 (image_env_l e ρ) (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mp
      ((delta0_image_l e ei ef (wc_iso_delta_l ..) ρ).mp
        ((wc_iso_sat_l Z.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mpr p.iso))
  num := (image_subset_iff_l e ei ef).mpr p.num
  naturals := (image_subset_iff_l e ei ef).mpr p.naturals
  zw := (image_member_l e ei ef).mpr p.zw
  ow := (image_member_l e ei ef).mpr p.ow
  ne := fun h => p.ne (ei h)
  grid := p.grid.image_l Z.1 ZE.1 (KP.exists_pair K) (KP.exists_pair (ZF.modelsKP ZE)) e ei ef
  rows := fun j => (image_subset_iff_l e ei ef).mpr (p.rows j)
  keys := by
    intro t q r tw qA tag
    obtain ⟨t₀,tω,rfl⟩ := (ef ω t).mp tw
    obtain ⟨q₀,qA₀,rfl⟩ := (ef A q).mp qA
    obtain ⟨r₀,code⟩ := (I).total t₀ q₀
    exact kpair_unique_l E' ZE.1 (image_kpair_l e ef code) tag ▸
      (image_member_l e ei ef).mpr (p.keys t₀ q₀ r₀ tω qA₀ code)
  prodA := image_product_l (hEN := ZE.1) (hPN := KP.exists_pair (ZF.modelsKP ZE)) e ei ef
    (show M.IsCartesianProduct I p.P A ω from p.prodA)
  prodω := image_product_l (hEN := ZE.1) (hPN := KP.exists_pair (ZF.modelsKP ZE)) e ei ef
    (show M.IsCartesianProduct I p.Q ω ω from p.prodω)
  tag_mem := by
    intro t ht
    rw [← Nr_trace.tags_image_l e φ p.root p.tags] at ht
    change t ∈ (p.dt :: p.rt :: nr_tags_l M φ p.root p.tags).map e at ht
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
    exact (image_member_l e ei ef).mpr (p.tag_mem s hs)
  tag_nodup := by
    rw [← Nr_trace.tags_image_l e φ p.root p.tags]
    change ((p.dt :: p.rt :: nr_tags_l M φ p.root p.tags).map e).Nodup
    rw [List.Nodup,List.pairwise_map]
    exact p.tag_nodup.imp (fun h eq => h (ei eq))

noncomputable def Kq_num_program_d.rules_m {ω A E k : M.Domain} {n : Nat} {φ : Nr_formula n}
    (p : Kq_num_program_d ω A E k φ) : List (Af_rule M) :=
  nr_program_m ω A k p.one p.dt p.rt p.X φ p.root p.tags

include Z in
/-- 直接从实际边图与数字公式真值生成整份全长证书，载体、边和根行使用同一标签表。 -/
theorem Kq_num_program_d.cert_l {ω A E k D R : M.Domain} {n : Nat} {φ : Nr_formula n}
    (p : Kq_num_program_d ω A E k φ) (hw : M.IsOmega ω)
    (w : Rt_env ω n) {row : M.Domain} (rowX : M.mem row (p.X n)) (wr : Rt_tuple_d (fun i => (w i).val) row)
    (truth : nr_eval_d ω D R φ w) :
    ∃ f, Fn0_d ω ω f ∧ (∀ a ∈ p.rules_m, ¬ a.reject_d f) ∧ Nr_tag_value_d A k f p.root row p.one ∧
      Nr_bits_read_d A k f p.one ω p.dt D ∧ Nr_bits_read_d A k f p.one (p.X 1) p.rt R := by
  have sep : Sep0_schema_d M := Sep_schema_d.bounded_l (ZF.separates_l Z)
  have ord := hw.isOrdinal K
  obtain_dep ⟨T,t⟩ := nr_truth_table_l Z.1 sep p.grid φ (D := D) (R := R)
  obtain_dep ⟨c,check⟩ := nr_trace_exists_l Z.1 sep (I).total ord p.zw p.grid φ t
  let d := n + φ.height_l + 1
  obtain_dep ⟨f,ff,dom,edge,store,_,pass⟩ := nr_program_pack_l Z.1 sep (I).total ord p.zw p.ow p.ne p.num p.iso
    p.naturals p.prodA p.prodω p.grid (d := d) (by omega)
    (fun j _ => p.rows j) (fun j _ t q r tw qx h => p.keys t q r tw (p.rows j q qx) h)
    φ p.root p.tags T c (by omega) p.tag_mem [] (by simp) (by simp) (by simpa using p.tag_nodup) check
  exact_pack ⟨f,ff,pass,(nr_stores_root_l φ store row rowX).mpr ((t.read_l w wr).mpr truth),dom,edge⟩

include Z in
/-- 原程序的任何全长接受证书产生真实载体与边图，并严格解释根位。 -/
theorem Kq_num_program_d.read_l {ω A E k f : M.Domain} {n : Nat} {φ : Nr_formula n}
    (p : Kq_num_program_d ω A E k φ) (ff : Fn0_d ω ω f) (pass : ∀ a ∈ p.rules_m, ¬ a.reject_d f)
    (w : Rt_env ω n) {row : M.Domain} (wr : Rt_tuple_d (fun i => (w i).val) row) :
    ∃ D R, M.MemberSubset D ω ∧ Nr_bits_read_d A k f p.one ω p.dt D ∧
      Nr_bits_read_d A k f p.one (p.X 1) p.rt R ∧ (Nr_tag_value_d A k f p.root row p.one ↔ nr_eval_d ω D R φ w) := by
  have sep : Sep0_schema_d M := Sep_schema_d.bounded_l (ZF.separates_l Z)
  obtain_dep ⟨D,R,dw,hD,hR,edge⟩ := nr_program_atoms_l (one := p.one) (dt := p.dt) (rt := p.rt) (f := f) Z.1 sep p.iso p.grid
  let d := n + φ.height_l + 1
  have info := nr_program_read_l Z.1 (I).total p.num p.iso p.naturals ff p.grid (d := d) (by omega)
    (fun j _ => p.rows j) (fun j _ t b a tw bX h => p.keys t b a tw (p.rows j b bX) h)
    (p.tag_mem _ (.head _)) (p.tag_mem _ (.tail _ (.head _))) φ p.root p.tags (by omega)
    (fun s hs => p.tag_mem s (.tail _ (.tail _ hs))) pass w wr
  exact_pack ⟨D,R,dw,fun a aw => ⟨fun h => (hD a).mpr ⟨aw,h⟩,fun h => ((hD a).mp h).2⟩,
    fun b bX => ⟨fun h => (hR b).mpr ⟨bX,h⟩,fun h => ((hR b).mp h).2⟩,
    info.trans (Nr_formula.denote_congr_l (fun x xw => ⟨fun h => (hD x).mpr ⟨xw,h⟩,fun h => ((hD x).mp h).2⟩)
      (fun x y xw yw => (edge x y xw yw).symm) φ _ fun i => (w i.castSucc).property)⟩

end YesMetaZFC.SetTheory.Pmax
