import YesMetaZFC.SetTheory.Pmax.Hull.TreeFamily
import YesMetaZFC.SetTheory.Pmax.Prep.Semiproper
import YesMetaZFC.Model.SetTheory.Embedding.RankFixed
import YesMetaZFC.SetTheory.Collapse.Uniqueness

/-! # 共同低片段给出两个实际传递坍塌的同步 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project Internal InnerModel YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- 在成员封闭的子载体上，两个传递坍塌给出同一函数值。 -/
private theorem mh_collapse_agree_l (Z : M.Models ZF) {X Y A B f g : M.Domain}
    (small : Mc_map_d X A f) (large : Mc_map_d Y B g) (trA : M.TransitiveSet A) (trB : M.TransitiveSet B)
    (down : ∀ a, M.mem a X → ∀ z, M.mem z a → M.mem z Y → M.mem z X)
    (incl : M.MemberSubset X Y) : ∀ a u, Rd_entry_d a u f → Rd_entry_d a u g := by
  let ρ : Env M 2 := ⟨Fin.cases f (fun _ => g),fun _ => f⟩
  let φ : UnarySchema 2 := {code := closedₛ .forallE (.imp (rd_entry0_m (.bound 1) .newest (.bound 2))
    (rd_entry0_m (.bound 1) .newest (.bound 3)))}
  have sat a : φ.denote ρ a ↔ ∀ u, Rd_entry_d a u f → Rd_entry_d a u g := by
    simp only [φ,schema_eval,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,rd_entry0_sat_l Z.1]
    rfl
  intro a
  apply (sat a).mp (ZF.mem_ind_l M Z (kp_pair_l (ZF.modelsKP Z)) φ ρ ?_ a)
  intro a ih
  apply (sat a).mpr
  intro u au
  have aX := (small.function.bound_l au).1
  obtain ⟨v,_,av⟩ := large.function.2.1 a (incl a aX)
  have eq : u = v := Z.1.eq_of_same_members u v fun y => by
    constructor
    · intro yu
      obtain ⟨z,zf⟩ := small.onto y (trA u (small.function.bound_l au).2 y yu)
      have za := (small.member z a y u zf au).mpr yu
      exact (large.member z a y v ((sat z).mp (ih z za) y zf) av).mp za
    · intro yv
      obtain ⟨z,zg⟩ := large.onto y (trB v (large.function.bound_l av).2 y yv)
      have za := (large.member z a y v zg av).mpr yv
      have zX := down a aX z za (large.function.bound_l zg).1
      obtain ⟨w,_,zf⟩ := small.function.2.1 z zX
      have e := (fn0_function_l (ZF.modelsKP Z) large.function).1.2 z w y ((sat z).mp (ih z za) w zf) zg
      exact e ▸ (small.member z a w u zf au).mp za
  exact eq.symm ▸ av

/-- 初始壳在 C 上的旧迹与扩壳在 K 上的坍塌同时实现。小坍塌正是大坍塌对 C 的值，
    并保留两条回到原载体的实际初等图。 -/
theorem mh_synchronized_collapse_l {ω H c R B d S Y e V C a T K b U : M.Domain}
    (hw : M.IsOmega ω) (outer : Smem_d I c H R) (trH : M.TransitiveSet H)
    (low : Smem_d I a C T) (trC : M.TransitiveSet C)
    (high : Smem_d I b K U) (trK : M.TransitiveSet K)
    (small : Ssub_d I c d H R B S) (es : Selem_d I ω c d)
    (large : Ssub_d I c e H R Y V) (el : Selem_d I ω c e)
    (incl : M.MemberSubset B Y) (trace : ∀ x, M.mem x C → (M.mem x Y ↔ M.mem x B))
    (cB : M.mem C B) (kB : M.mem K B) (cK : M.mem C K) (wC : M.mem ω C) (wB : M.mem ω B)
    (bc : M.CardinalLessOrEqual I B ω) :
    ∃ X X' A N f g j l c₀ R₀ c₁ R₁,
      (∀ x, M.mem x X ↔ M.mem x B ∧ M.mem x C) ∧ (∀ x, M.mem x X' ↔ M.mem x Y ∧ M.mem x K) ∧
      M.TransitiveSet A ∧ M.TransitiveSet N ∧
      M.CardinalLessOrEqual I A ω ∧ Mc_iso_d X A f ∧ Mc_iso_d X' N g ∧
      M.MemberSubset f g ∧ Rd_entry_d C A g ∧ M.mem A N ∧ M.MemberSubset A N ∧
      Smem_d I c₀ A R₀ ∧ Smem_d I c₁ N R₁ ∧ Smap_d I ω c₀ a A C j ∧ Smap_d I ω c₁ b N K l ∧
      (∀ x y, Rd_entry_d y x j ↔ Rd_entry_d x y f) ∧ (∀ x y, Rd_entry_d y x l ↔ Rd_entry_d x y g) ∧
      Rd_entry_d ω ω j ∧ Rd_entry_d ω ω l ∧
      (∀ x, M.mem x X' → Fn0_d ω ω x → Rd_entry_d x x g) ∧
      (∀ s t, Rd_entry_d s t g → (∀ x, M.mem x s → Fn0_d ω ω x) →
        ∀ x, M.mem x t ↔ M.mem x s ∧ M.mem x N) ∧
      (∀ s t, Rd_entry_d s t f → (∀ x, M.mem x s → Fn0_d ω ω x) →
        ∀ x, M.mem x t ↔ M.mem x s ∧ M.mem x A) := by
  let kp := ZF.modelsKP Z
  obtain ⟨X,x⟩ := KP.intersection_exists_d kp B C
  obtain ⟨Y₀,y⟩ := KP.intersection_exists_d kp Y K
  have cH := small.subset C cB
  have kH := small.subset K kB
  have cy := incl C cB
  have wK := trK C cK ω wC
  have sCX := (x ω).mpr ⟨wB,wC⟩
  have sKY := (y ω).mpr ⟨incl ω wB,wK⟩
  obtain ⟨u,RX,subX,EX⟩ := Prep.selem_restrict_l Z hw outer trH low cH (trH C cH) small es cB x ⟨ω,sCX⟩
  obtain ⟨v,RY,subY,EY⟩ := Prep.selem_restrict_l Z hw outer trH high kH (trH K kH) large el (incl K kB) y ⟨ω,sKY⟩
  obtain ⟨A,f,j,c₀,R₀,trA,fiso,ji,ij,src₀,e₀⟩ := selem_collapse_l Z hw trC low subX EX
  obtain ⟨N,g,l,c₁,R₁,trN,giso,_,il,src₁,e₁⟩ := selem_collapse_l Z hw trK high subY EY
  have sub : M.MemberSubset X Y₀ := fun t tx => (y t).mpr
    ⟨incl t ((x t).mp tx).1,trK C cK t ((x t).mp tx).2⟩
  have down t (tx : M.mem t X) a (at₀ : M.mem a t) (ay : M.mem a Y₀) : M.mem a X := by
    have aC := trC t ((x t).mp tx).2 a at₀
    exact (x a).mpr ⟨(trace a aC).mp ((y a).mp ay).1,aC⟩
  have same := mh_collapse_agree_l Z fiso.toMc_map_d giso.toMc_map_d trA trN down sub
  have graph : M.MemberSubset f g := by
    intro p pf
    obtain ⟨s,_,t,_,st⟩ := fiso.function.1 p pf
    obtain ⟨q,sq,qg⟩ := same s t ⟨p,st,pf⟩
    exact kpair_unique_l M Z.1 sq st ▸ qg
  have cY₀ := (y C).mpr ⟨cy,cK⟩
  obtain ⟨D,dN,cd⟩ := giso.function.2.1 C cY₀
  have eq : D = A := Z.1.eq_of_same_members D A fun t => by
    constructor
    · intro td
      obtain ⟨a,ag⟩ := giso.onto t (trN D dN t td)
      have ac := (giso.member a C t D ag cd).mpr td
      have aX := (x a).mpr ⟨(trace a ac).mp ((y a).mp (giso.function.bound_l ag).1).1,ac⟩
      obtain ⟨b,bA,ab⟩ := fiso.function.2.1 a aX
      exact (fn0_function_l kp giso.function).1.2 a b t (same a b ab) ag ▸ bA
    · intro tA
      obtain ⟨a,af⟩ := fiso.onto t tA
      exact (giso.member a C t D (same a t af) cd).mp ((x a).mp (fiso.function.bound_l af).1).2
  obtain ⟨i,ii⟩ := ZF.exists_inclusionInjection Z I (fun a ha => ((x a).mp ha).1)
  obtain ⟨h,hi⟩ := bc
  obtain ⟨k,ki⟩ := ZF.exists_compositionInjection Z I ii hi
  have aω := ZF.exists_compositionInjection Z I ji.1 ki
  -- 先固定传递集 ω∪{ω}，再由逆初等图固定每个实际旧实数。
  have wX := selem_omega_subset_l I low.2 trC Z hw subX EX sCX
  obtain ⟨E,ins⟩ := KP.exists_insert kp ω ω
  have trE : M.TransitiveSet E := fun a ha b hb => (ins b).mpr (.inl
    (((ins a).mp ha).elim (fun h => hw.transitive kp a h b hb) (fun eq => eq ▸ hb)))
  have subE : M.MemberSubset E X := fun a ha => ((ins a).mp ha).elim (wX a) (fun eq => eq.symm ▸ sCX)
  obtain ⟨w,_,ow⟩ := fiso.function.2.1 ω sCX
  have eqw := mc_fixed_transitive_l (ZF.models_kpi_l Z) trE subE ((ins ω).mpr (.inr rfl))
    (fiso.toMc_map_d.canonical_l (ZF.models_kpi_l Z) trA ow)
  have wl := (il ω ω).mpr (same ω ω (eqw.symm ▸ ow))
  have wn := e₁.1.1.input_mem_of_pairMember wl
  have nat := e₁.natural_l Z hw trN trK src₁ high wn
  have real x (xy : M.mem x Y₀) (fx : Fn0_d ω ω x) : Rd_entry_d x x g := by
    obtain ⟨t,tn,xt⟩ := giso.function.2.1 x xy
    have tx := (il x t).mpr xt
    have ft := (e₁.function_l Z hw trN trK src₁ high wl wl tx).mpr fx
    have fix := e₁.fixed_function_l Z hw trN trK src₁ high wl nat wn tn ft
      (fun _ n hn => nat n (ft.bound_l hn).2)
    exact e₁.1.1.1.2 t t x fix tx ▸ xt
  have law s t (st : Rd_entry_d s t g) (rs : ∀ x, M.mem x s → Fn0_d ω ω x) x :
      M.mem x t ↔ M.mem x s ∧ M.mem x N := by
    have tn := (giso.function.bound_l st).2
    have read {y} (yx : Rd_entry_d y x g) (ys : M.mem y s) : y = x :=
      (fn0_function_l kp giso.function).1.2 y y x (real y (giso.function.bound_l yx).1 (rs y ys)) yx
    constructor
    · intro xt
      have xn := trN t tn x xt
      obtain ⟨y,yx⟩ := giso.onto x xn
      have ys := (giso.member y s x t yx st).mpr xt
      exact ⟨read yx ys ▸ ys,xn⟩
    · rintro ⟨xs,xn⟩
      obtain ⟨y,yx⟩ := giso.onto x xn
      have fy := (e₁.function_l Z hw trN trK src₁ high wl wl ((il y x).mpr yx)).mp (rs x xs)
      have h := (fn0_function_l kp giso.function).1.2 y y x (real y (giso.function.bound_l yx).1 fy) yx
      exact (giso.member y s x t yx st).mp (h.symm ▸ xs)
  have law₀ s t (st : Rd_entry_d s t f) (rs : ∀ x, M.mem x s → Fn0_d ω ω x) x :
      M.mem x t ↔ M.mem x s ∧ M.mem x A := by
    have ta := (fiso.function.bound_l st).2
    have large := law s t (same s t st) rs x
    exact ⟨fun xt => ⟨(large.mp xt).1,trA t ta x xt⟩,fun ⟨xs,xa⟩ =>
      large.mpr ⟨xs,trN D dN x (eq.symm ▸ xa)⟩⟩
  exact ⟨X,Y₀,A,N,f,g,j,l,c₀,R₀,c₁,R₁,x,y,trA,trN,aω,fiso,giso,graph,eq ▸ cd,eq ▸ dN,
    fun t ht => trN D dN t (eq.symm ▸ ht),src₀,src₁,e₀,e₁,ij,il,(ij ω ω).mpr (eqw.symm ▸ ow),wl,real,law,law₀⟩

end YesMetaZFC.SetTheory.Pmax
