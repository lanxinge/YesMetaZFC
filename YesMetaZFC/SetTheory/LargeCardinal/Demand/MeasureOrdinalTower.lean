import YesMetaZFC.SetTheory.LargeCardinal.Demand.MarkedTagThread
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureOrdinalQuotient

/-! # 集中塔的实际前缀图与序数商投影 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate Rq_words_d / rq_words_m (n P X) in M :=
  ⟪∀ x, x ∈ X ↔ Fn0_d(n,P,x)⟫

theoremₛ rq_words_l {n P X} :
    Rq_words_d n P X ↔ M.IsFunctionSpace I X n P := by
  let kp := ZF.modelsKP Z
  exact ⟨fun h x => (h x).trans ⟨fn0_function_l kp,fn0_of_function_l kp⟩,
    fun h x => (h x).trans ⟨fn0_of_function_l kp,fn0_function_l kp⟩⟩

set_predicate Rq_project_at_d / rq_project_at_m (P n m U V) in M :=
  ⟪∃ X Y, Rq_words_d(n,P,X) ∧ Rq_words_d(m,P,Y) ∧ ∀ D, D ⊆ X →
    ∃ E, (∀ y, y ∈ E ↔ y ∈ Y ∧ ∃ r ∈ D, r ⊆ y) ∧ (D ∈ U ↔ E ∈ V)⟫

/-- 两层词域之间的实际前缀图只取决于支撑和维数。 -/
theoremₛ rq_prefix_map_l {n m P X Y}
    (nm : M.MemberSubset n m) (short : M.IsFunctionSpace I X n P) (long : M.IsFunctionSpace I Y m P) :
    ∃ t, Fn0_d Y X t ∧ ∀ a b, Rd_entry_d a b t ↔ M.mem a Y ∧ M.mem b X ∧ M.MemberSubset b a := by
  let kp := ZF.modelsKP Z
  obtainₛ t, fn, graph := ⟪a ∈ Y ↦ b ∈ X | Fn0_d(n, P, b) ∧ b ⊆ a⟫ using I
  case total =>
    intro a ha
    obtain_dep ⟨b,cut⟩ := ZF.exists_restriction Z I a n
    have fa := (long a).mp ha
    have fb := cut.isSetFunctionFromTo fa nm
    exact ⟨b,⟨fn0_of_function_l kp fb,(ds_restrict_iff_l I fb fa.1).mp cut⟩⟩
  case unique =>
    intro a ha b c hb hc
    obtain_dep ⟨fb,ba⟩ := hb
    obtain_dep ⟨fc,ca⟩ := hc
    have fa := (long a).mp ha
    exact ((ds_restrict_iff_l I (fn0_function_l kp fb) fa.1).mpr ba).eq Z.1
      ((ds_restrict_iff_l I (fn0_function_l kp fc) fa.1).mpr ca)
  case bound => exact fun a b _ hb => (short b).mpr (fn0_function_l kp hb.1)
  have law a b : Rd_entry_d a b t ↔ M.mem a Y ∧ M.mem b X ∧ M.MemberSubset b a :=
    (graph a b).trans (and_congr_right fun _ => 
      (and_congr_left fun _ => ⟨fun f => (short b).mpr (fn0_function_l kp f),
        fun h => fn0_of_function_l kp ((short b).mp h)⟩))
  exact ⟨t,fn0_of_function_l kp fn,law⟩

/-- 在任一实际前缀图上，集中候选的投影检验等价于超滤推前。 -/
theoremₛ rq_project_iff_push_l {n m P X Y U V t}
    (short long)
    (u : FilterZF.IsFilter_d (ℳ := M) X U)
    (law : ∀ a b, Rd_entry_d a b t ↔ M.mem a Y ∧ M.mem b X ∧ M.MemberSubset b a) :
    Rq_project_at_d P n m U V ↔ Ed_push_d Y X V t U := by
  let kp := ZF.modelsKP Z
  have inverse {D E : M.Domain} (sub : M.MemberSubset D X) :
      (∀ a, M.mem a E ↔ M.mem a Y ∧ ∃ b, M.mem b D ∧ M.MemberSubset b a) ↔
        FilterZF.Pull_d Y t D E := by
    have read a : (M.mem a Y ∧ ∃ b, M.mem b D ∧ M.MemberSubset b a) ↔
        M.mem a Y ∧ ∃ b, M.mem b D ∧ Rd_entry_d a b t :=
      and_congr_right fun aY => exists_congr fun b => and_congr_right fun bD =>
        ⟨fun ba => (law a b).mpr ⟨aY,sub b bD,ba⟩,fun ab => ((law a b).mp ab).2.2⟩
    exact ⟨fun h a => (h a).trans (read a),fun h a => (h a).trans (read a).symm⟩
  constructor
  · rintro ⟨X',Y',xs,ys,project⟩
    have ex := Z.1.eq_of_same_members X' X fun f => (xs f).trans
      ⟨fun h => (short f).mpr (fn0_function_l kp h),fun h => fn0_of_function_l kp ((short f).mp h)⟩
    have ey := Z.1.eq_of_same_members Y' Y fun f => (ys f).trans
      ⟨fun h => (long f).mpr (fn0_function_l kp h),fun h => fn0_of_function_l kp ((long f).mp h)⟩
    subst X' Y'
    intro D
    constructor
    · intro dU
      have sub := u.1 D dU
      obtain_dep ⟨E,read,meas⟩ := project D sub
      exact ⟨sub,E,meas.mp dU,(inverse sub).mp read⟩
    · rintro ⟨sub,E,eV,pull⟩
      obtain_dep ⟨E',read,meas⟩ := project D sub
      have same := Z.1.eq_of_same_members E E' fun a => (pull a).trans (((inverse sub).mp read) a).symm
      exact meas.mpr (same ▸ eV)
  · intro push
    refine ⟨X,Y,fun a => (short a).trans ⟨fn0_of_function_l kp,fn0_function_l kp⟩,
      fun a => (long a).trans ⟨fn0_of_function_l kp,fn0_function_l kp⟩,fun D sub => ?_⟩
    obtain_dep ⟨E,pull⟩ := ed_pull_l Z Y t D
    exact ⟨E,(inverse sub).mpr pull,push.member_l Z.1 sub pull⟩

/-- 由集中塔的投影检验读取实际前缀图和推前关系。 -/
theoremₛ rq_prefix_push_l {n m P X Y U V}
    (nm short long u)
    (project : ∀ D, M.MemberSubset D X → ∃ E,
      (∀ y, M.mem y E ↔ M.mem y Y ∧ ∃ r, M.mem r D ∧ M.MemberSubset r y) ∧
      (M.mem D U ↔ M.mem E V)) :
    ∃ t, Fn0_d Y X t ∧ Ed_push_d Y X V t U ∧
      ∀ a b, Rd_entry_d a b t ↔ M.mem a Y ∧ M.mem b X ∧ M.MemberSubset b a := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨t,ft,law⟩ := rq_prefix_map_l Z nm short long
  exact ⟨t,ft,(rq_project_iff_push_l Z short long u law).mp
    ⟨X,Y,fun a => (short a).trans ⟨fn0_of_function_l kp,fn0_function_l kp⟩,
      fun a => (long a).trans ⟨fn0_of_function_l kp,fn0_function_l kp⟩,project⟩,law⟩

/-- 实际完备塔的前缀协调直接下降为两维序数商之间的实际序嵌入。 -/
theoremₛ Td_coherent_tower_d.ordinal_prefix_l
    {N P n m U V X Y θ G H α β q r}
    (tower : Td_coherent_tower_d P N) (nU : Rd_entry_d n U N) (mV : Rd_entry_d m V N)
    (nm short long u) (v : FilterZF.IsFilter_d (ℳ := M) Y V)
    (a : Rq_ordinal_quotient_d Z X θ U G α q) (b : Rq_ordinal_quotient_d Z Y θ V H β r) :
    ∃ t j, Fn0_d Y X t ∧
      (∀ f g, Rd_entry_d f g t ↔ M.mem f Y ∧ M.mem g X ∧ M.MemberSubset g f) ∧
      M.IsSetInjectionFromTo I j α β ∧
      (∀ x y, Rd_entry_d x y j ↔ Rq_lift_value_d Y X θ t q r x y) ∧
      ∀ x y z w, Rd_entry_d x z j → Rd_entry_d y w j → (M.mem x y ↔ M.mem z w) := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨X',Y',xs,ys,project⟩ := tower n m U V nU mV nm
  have ex := Z.1.eq_of_same_members X' X fun f => (xs f).trans
    ⟨fun hf => (short f).mpr (fn0_function_l kp hf),fun hf => fn0_of_function_l kp ((short f).mp hf)⟩
  have ey := Z.1.eq_of_same_members Y' Y fun f => (ys f).trans
    ⟨fun hf => (long f).mpr (fn0_function_l kp hf),fun hf => fn0_of_function_l kp ((long f).mp hf)⟩
  subst X' Y'
  obtain_dep ⟨t,ft,push,law⟩ := rq_prefix_push_l Z nm short long u project
  obtain_dep ⟨j,inj,graph,order⟩ := a.project_l Z b u v push ft
  exact_pack ⟨t,j,ft,law,inj,graph,order⟩

end YesMetaZFC.SetTheory.LargeCardinal
