import YesMetaZFC.SetTheory.Stationary.CountableSharpMeasured
import YesMetaZFC.Model.Forcing.Ground.Ordinals

/-! # 原蓝图在共同外扩张的任意实际序数长度上外部良基 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal
universe u v w
variable {M : Structure.{u}} {E : Structure.{v}}

/-- 外层序数的完整检查坐标。实际强迫扩张由无新序数定理供应此条件。 -/
def Cr_ordinal_cover_d (e : M.Domain → E.Domain) : Prop :=
  ∀ α, E.IsOrdinal α → ∃ β, M.IsOrdinal β ∧ e β = α

theorem cr_ordinal_cover_l (z : M.Models ZF) {B T b : M.Domain} (O : Cond_order_d M B T b)
    {G : M.Domain → Prop} (g : Generic_d M B T b G)
    (e : M.Domain → (extension_l M z B T b G).Domain) (eg : ∀ a, Gval_d M B T b G a (e a)) :
    Cr_ordinal_cover_d e := by
  obtain ⟨p,hp⟩ := g.inhabited
  obtain ⟨k,ck,_,_,ord⟩ := check_map_ordinals_l O z g hp
  have eq : k = e := funext fun a => (gval_check_map_l O z g hp k ck a (e a)).mp (eg a)
  exact eq ▸ fun α ha => (ord α).mp ha

variable {U : Structure.{w}} {F : Structure} (z : U.Models ZFC)
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l z))

/-- 指标 α 的全部成员通过满成员图与外部长度逐字对应；原子由外层实际蓝图成员读取。 -/
def Cr_outer_long_d (ω A : U.Domain) (l : U.Domain → F.Domain) (D : F.Domain) : Prop :=
  ∃ C T, Scode_d I ω C ∧ U.IsCartesianProduct I T C ω ∧
    ∀ γ, F.IsOrdinal γ → ∃ α, U.IsOrdinal α ∧ l α = γ ∧
      (∀ x, F.mem x γ ↔ ∃ a, U.mem a α ∧ l a = x) ∧
      Bl_wf_d (ZFC.models_zf_l z) ω A α T (fun a => F.mem (l a) D)

def Cr_sharp_external_d (e : M.Domain → E.Domain) (ω A : U.Domain) (l : U.Domain → F.Domain)
    (D : F.Domain) : Prop :=
  Cr_ordinal_cover_d e → (∀ a, M.IsOrdinal a → Acc M.mem a) → Cr_outer_long_d z ω A l D

/-- 同一个 SH32 蓝图的秩界在 V[H] 内产生。地面序数的外部可达性已足够，不要求
    整个共同外扩张外部良基，外层也不必保留原可测基数的不可数性。 -/
theorem cr_long_outer_l (zM : M.Models ZF) (zE : E.Models ZF)
    {B T b : M.Domain} (O : Cond_order_d M B T b) {g : M.Domain → Prop}
    (gen : Generic_d M B T b g) (zU : (extension_l M zM B T b g).Models ZFC)
    {S V c : E.Domain} (OE : Cond_order_d E S V c) {s : E.Domain → Prop}
    (outer : Generic_d E S V c s)
    (e : M.Domain → E.Domain) (j : E.Domain → (extension_l E zE S V c s).Domain)
    (jg : ∀ a, Gval_d E S V c s a (j a))
    (k : M.Domain → (extension_l M zM B T b g).Domain)
    (kg : ∀ a, Gval_d M B T b g a (k a)) (ki : Function.Injective k)
    (kf : ∀ a x, (extension_l M zM B T b g).mem x (k a) ↔ ∃ b, M.mem b a ∧ k b = x)
    (l : (extension_l M zM B T b g).Domain → (extension_l E zE S V c s).Domain)
    (lf : ∀ a x, (extension_l E zE S V c s).mem x (l a) ↔
      ∃ y, (extension_l M zM B T b g).mem y a ∧ l y = x)
    (fix : ∀ a, Acc M.mem a → l (k a) = j (e a))
    (cover : Cr_ordinal_cover_d e) (wf : ∀ a, M.IsOrdinal a → Acc M.mem a)
    {ω A : (extension_l M zM B T b g).Domain} {D : (extension_l E zE S V c s).Domain}
    (long : Cr_long_d zU ω A (fun a => (extension_l E zE S V c s).mem (l a) D)) :
    Cr_outer_long_d zU ω A l D := by
  let U := extension_l M zM B T b g
  have ordK := cr_ordinal_cover_l zM O gen k kg
  have ordJ := cr_ordinal_cover_l zE OE outer j jg
  have accK (a : M.Domain) (ha : Acc M.mem a) : Acc U.mem (k a) := by
    induction ha with
    | intro a _ ih =>
      refine .intro _ (fun x hx => ?_)
      obtain ⟨b,hb,rfl⟩ := (kf a x).mp hx
      exact ih b hb
  have restrict (β : U.Domain) (hβ : U.IsOrdinal β) :
      _root_.WellFounded (fun x y : {a // U.mem a β} => U.mem x.val y.val) := by
    obtain ⟨b,ob,rfl⟩ := ordK β hβ
    have lift (x : U.Domain) (hx : Acc U.mem x) :
        ∀ a : U.mem x (k b), Acc (fun p q : {a // U.mem a (k b)} => U.mem p.val q.val) ⟨x,a⟩ := by
      induction hx with
      | intro x _ ih =>
        exact fun _ => .intro _ (fun y hy => ih y.val hy y.property)
    exact ⟨fun x => lift x.val ((accK b (wf b ob)).inv x.property) x.property⟩
  obtain ⟨C,T,codes,labels,ranks⟩ := long
  refine ⟨C,T,codes,labels,fun γ og => ?_⟩
  obtain ⟨a,oa,rfl⟩ := ordJ γ og
  obtain ⟨b,ob,rfl⟩ := cover a oa
  have o := image_ordinal_l k ki kf zM.1 (fun _ => KP.mem_minimal_exists_d (ZF.modelsKP (ZFC.models_zf_l zU))) ob
  obtain ⟨types,β,oβ,r,down⟩ := ranks (k b) o
  have eq := fix b (wf b ob)
  exact ⟨k b,o,eq,fun x => eq ▸ lf (k b) x,types.wf_l _
    (Subrelation.wf (fun h => down _ _ h) (InvImage.wf r (restrict β oβ)))⟩

end YesMetaZFC.SetTheory.Stationary
