import YesMetaZFC.Model.Forcing.Applications.Cohen.SparseReal

/-! # 同一旧窗口上的可实现记录与不可共存记录 -/
namespace YesMetaZFC.Model.Forcing.Internal.SparseCohen
open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Internal YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Multiverse.SparseTrace
universe u

open YesMetaZFC.SetTheory.Multiverse
variable {M : Structure.{u}} {ω b Y B R o l : M.Domain} {U : M.Domain → Prop}

namespace Coin
variable {Z : M.Models ZF} (c : Coin M Z ω Y B R o l)
include c

/-- 预先指定任意一个内部初段的全部真位。 -/
theoremₛ prescribe_l
    (G : Generic_d M B R B U) (bw : M.mem b ω) (P : M.Domain) :
    ∃ V, Generic_d M B R B V ∧ ∀ i, M.mem i b → (Bit_l M l V i ↔ M.mem i P) := by
  obtain ⟨X,read⟩ := c.local_bits_l G b bw
  letₛ T := ⟪i ∈ b | ¬(i ∈ X ↔ i ∈ P)⟫
  refine ⟨_,c.old_l G T,?_⟩
  intro i ib
  have iw := c.nat.transitive (ZF.modelsKP Z) _ bw _ ib
  rw [c.read_turn_l G (c.old_l G T) iw, Diff_l, hT i, and_iff_right ib,read _ ib]
  by_cases h : Bit_l M l U i <;> simp [h]

end Coin

/-- 同一棵 Cohen 偏序上的真泛型读数。地模型中的窗口和扩张中的
位值由同一个外部谓词记录，并保留原规范嵌入。 -/
defₛ Added_l (M : Structure.{u}) (Z : M.Models ZFC) (ω B R l : M.Domain)
    (x : M.Domain → Prop) : Prop :=
  let z := ZFC.models_zf_l Z
  Local_l M ω x ∧ ¬ Coded_l M ω x ∧
  ∃ U, Generic_d M B R B U ∧ (∀ i, M.mem i ω → (Bit_l M l U i ↔ x i)) ∧
    let E := extension_l M z B R B U
    E.Models ZFC ∧ (∀ S, Mv_ssy_d M S ↔ Mv_ssy_d E S) ∧
      ∃ e : M.Domain → E.Domain, Function.Injective e ∧
        (∀ a y, E.mem y (e a) ↔ ∃ i, M.mem i a ∧ e i = y) ∧
        E.IsOmega (e ω) ∧ Realized_l (N := E) ω e x

theoremₛ Coin.added_l (Z : M.Models ZFC)
    (c : Coin M (ZFC.models_zf_l Z) ω Y B R o l)
    (ns : ¬ Omega_std_d ω) (G : Generic_d M B R B U)
    {x : M.Domain → Prop} (read : ∀ i, M.mem i ω → (Bit_l M l U i ↔ x i)) :
    Added_l M Z ω B R l x := by
  let z := ZFC.models_zf_l Z
  have ext := preserves_zf_l c.order z G
  obtain ⟨p,g⟩ := G.inhabited
  obtain ⟨e,ck,full,ei⟩ := check_map_l c.order z G g
  refine ⟨?_,?_,U,G,read,preserves_zfc_l c.order Z G,ssy_forcing_l z c.nat ns c.order G,
    e,ei,full,image_omega_kp_l e ei full z (ZF.modelsKP ext) c.nat,?_⟩
  · intro a aw
    obtain ⟨D,code⟩ := c.local_bits_l G a aw
    exact ⟨D,fun i ia => (code i ia).trans (read i (c.nat.transitive (ZF.modelsKP z) _ aw _ ia))⟩
  · rintro ⟨D,code⟩
    exact c.new_l G ⟨D,fun i iw => (code i iw).trans (read i iw).symm⟩
  · obtain ⟨X,w⟩ := c.read_l G g e ck ei
    exact ⟨X,fun i iw => (w i iw).trans (read i iw)⟩

/-- 任何指定的旧初段之上都有整族新实数，全部有界截断仍旧。
这些实数各自有实际泛型扩张。两条记录能否共处由外部尾相等完全刻画。 -/
theoremₛ family_l (Z : M.Models ZFC) (count : ∃ d : Nat → M.Domain, Function.Surjective d)
    (hw : M.IsOmega ω) (ns : ¬ Omega_std_d ω) (bw : M.mem b ω) (P : M.Domain) :
    ∃ Y B R o l, Coin M (ZFC.models_zf_l Z) ω Y B R o l ∧
      ∃ h x, Marks_l M ω h ∧ (∀ n, M.mem b (h n)) ∧
        ∀ r : Nat → Prop, Agree_l M b (Twist_l h x r) (fun i => M.mem i P) ∧
          Added_l M Z ω B R l (Twist_l h x r) := by
  let z := ZFC.models_zf_l Z
  obtain ⟨Y,B,R,o,l,c,ob⟩ := coin_exists_l z hw
  obtain ⟨d,onto⟩ := count
  have ne : o ≠ B := fun e => KP.mem_irrefl_d (ZF.modelsKP z) _ (e ▸ ob)
  obtain ⟨_,G,_⟩ := internal_generic_l c.order d onto ob ne
  obtain ⟨U,u,read⟩ := c.prescribe_l G bw P
  obtain ⟨h,marks,high,all⟩ := c.all_turns_l ⟨d,onto⟩ u b
  refine ⟨Y,B,R,o,l,c,h,Bit_l M l U,marks,fun n => high n bw,?_⟩
  intro r
  obtain ⟨V,g,w⟩ := all r
  refine ⟨?_,c.added_l Z ns g w⟩
  intro i ib
  have none : ¬ MarksOn_l h r i := by
    rintro ⟨n,_,rfl⟩
    exact KP.mem_irrefl_d (ZF.modelsKP z) _ (((hw.isOrdinal (ZF.modelsKP z)).mem bw).transitive _ ib _ (high n bw))
  simp [Twist_l,Diff_l,none,read i ib]

/-- 存在一个 ZFC 世界，通过同一份自然数序的识别同时容纳两个读数。
其余对象不需要与地模型互相识别。 -/
defₛ Together_l (M : Structure.{u}) (ω : M.Domain) (x y : M.Domain → Prop) : Prop :=
  ∃ N : Structure.{u}, N.Models ZFC ∧ ∃ ν, N.IsOmega ν ∧ ∃ e : M.Domain → N.Domain,
    (∀ i j, M.mem i ω → M.mem j ω → (N.mem (e i) (e j) ↔ M.mem i j)) ∧
    (∀ v, N.mem v ν ↔ ∃ i, M.mem i ω ∧ e i = v) ∧
    Realized_l (N := N) ω e x ∧ Realized_l (N := N) ω e y

variable {Z : M.Models ZFC} {h : Nat → M.Domain} {x : M.Domain → Prop}

theoremₛ together_iff_l (hw : M.IsOmega ω) (ns : ¬ Omega_std_d ω)
    (marks : Marks_l M ω h) {r : Nat → Prop}
    (first : Added_l M Z ω B R l (Twist_l h x r)) (t : Nat → Prop) :
    Together_l M ω (Twist_l h x r) (Twist_l h x t) ↔ TailEq_l r t := by
  have z := ZFC.models_zf_l Z
  constructor
  · rintro ⟨N,W,ν,hn,e,mem,onto,a,b⟩
    exact (marks.coexist_iff_l z hw (ZFC.models_zf_l W) hn e mem onto ns a t).mp b
  · intro same
    obtain ⟨_,_,U,_,_,ext,_,e,inj,full,ow,a⟩ := first
    let E := extension_l M z B R B U
    have mem i j (_ : M.mem i ω) (_ : M.mem j ω) :
        E.mem (e i) (e j) ↔ M.mem i j := image_member_l e inj full
    exact ⟨E,ext,e ω,ow,e,mem,full ω,a,(marks.coexist_iff_l z hw (ZFC.models_zf_l ext)
      ow e mem (full ω) ns a t).mpr same⟩

/-- 同一指定旧窗口上，全部外部消息均给出新实数。任意一对共同可实现
当且仅当消息从某个标准下标起相同。 -/
theoremₛ tail_family_l (Z : M.Models ZFC) (count : ∃ d : Nat → M.Domain, Function.Surjective d)
    (hw : M.IsOmega ω) (ns : ¬ Omega_std_d ω) (bw : M.mem b ω) (P : M.Domain) :
    ∃ Y B R o l, Coin M (ZFC.models_zf_l Z) ω Y B R o l ∧
      ∃ h x, Marks_l M ω h ∧ (∀ n, M.mem b (h n)) ∧
      (∀ r : Nat → Prop, Agree_l M b (Twist_l h x r) (fun i => M.mem i P) ∧
        Added_l M Z ω B R l (Twist_l h x r)) ∧
      ∀ r t, Together_l M ω (Twist_l h x r) (Twist_l h x t) ↔ TailEq_l r t := by
  obtain ⟨Y,B,R,o,l,c,h,x,marks,high,ans⟩ := family_l Z count hw ns bw P
  exact ⟨Y,B,R,o,l,c,h,x,marks,high,ans,fun r => together_iff_l hw ns marks (ans r).2⟩

/-- 重复每个消息位，就把外部二进制序列的相等精确变成可共存性。 -/
theoremₛ incompatible_l (Z : M.Models ZFC) (count : ∃ d : Nat → M.Domain, Function.Surjective d)
    (hw : M.IsOmega ω) (ns : ¬ Omega_std_d ω) (bw : M.mem b ω) (P : M.Domain) :
    ∃ Y B R o l, Coin M (ZFC.models_zf_l Z) ω Y B R o l ∧
      ∃ f : (Nat → Prop) → M.Domain → Prop, Function.Injective f ∧
        (∀ r, Agree_l M b (f r) (fun i => M.mem i P) ∧ Added_l M Z ω B R l (f r)) ∧
        ∀ r t, Together_l M ω (f r) (f t) ↔ r = t := by
  obtain ⟨Y,B,R,o,l,c,h,x,_,_,ans,link⟩ := tail_family_l Z count hw ns bw P
  let f := fun r => Twist_l h x (repeat_l r)
  have law (r t) : Together_l M ω (f r) (f t) ↔ r = t :=
    (link _ _).trans (repeat_iff_l r t)
  refine ⟨Y,B,R,o,l,c,f,?_,fun r => ans _,law⟩
  intro r t eq
  exact (law r t).mp (eq ▸ (law r r).mpr rfl)

end YesMetaZFC.Model.Forcing.Internal.SparseCohen
