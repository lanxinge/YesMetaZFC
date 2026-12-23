import YesMetaZFC.SetTheory.LargeCardinal.Extender.ReflectionCode
import YesMetaZFC.SetTheory.LargeCardinal.Extender.TableRecovery
import YesMetaZFC.SetTheory.LargeCardinal.Extender.TableHeight

/-! # 经过超幂的有界枚举图
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X e S j d f g P i x y a b r δ A n t h H D D' : M.Domain}
variable {q p u v μ E B C s T U N C' m : M.Domain}

/-- 把短列的读法限在函数空间 D 和取值界 T 里。谓词只用截面 p。 -/
private set_predicate Ek_picture_d / ek_picture_m (D i r C d h T p) in M using (Extensional M) :=
  ⟪∀ t ∈ D, ∀ a ∈ d, ∀ b ∈ d, rd_entry0_sat_l(i,a,t) → rd_entry0_sat_l(r,b,t) →
    ∀ x ∈ T, ∀ y ∈ T, rd_entry0_sat_l(a,x,h) → rd_entry0_sat_l(b,y,h) →
      (t ∈ C ↔ x ∈ y ∨ (Formula.satisfies_extensionalEq_iff_eq(a,b) ∧ x ∈ p))⟫

private theoremₛ ek_picture_delta_l {l} (D i r C d h T p : Term l) :
    (ek_picture_m D i r C d h T p).IsDelta0 :=
  .forallMem _ (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..)
    (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..)
      (.iff (.mem ..) (.disj (.mem ..) (.conj (.atom ..) (.mem ..))))))))))))

/-- 长列只需传递一个方向，目标不能在界外多出成员。 -/
private set_predicate Ek_cover_d / ek_cover_m (D i r C d h T) in M :=
  ⟪∀ t ∈ D, t ∈ C → ∀ a ∈ d, ∀ b ∈ d, rd_entry0_sat_l(i,a,t) → rd_entry0_sat_l(r,b,t) →
    ∀ x ∈ T, rd_entry0_sat_l(a,x,h) → ∀ y ∈ x, ∃ u ∈ b, rd_entry0_sat_l(u,y,h)⟫

private theoremₛ ek_cover_delta_l {l} (D i r C d h T : Term l) :
    (ek_cover_m D i r C d h T).IsDelta0 :=
  .forallMem _ (.imp (.mem ..) (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..)
    (.imp (rd_entry0_delta_l ..) (.forallMem _ (.imp (rd_entry0_delta_l ..)
      (.forallMem _ (.existsMem _ (rd_entry0_delta_l ..))))))))))

/-- 两张枚举图在 μ 以下的比较。只有被标记过的成员界才要求在右侧也成立。 -/
structure Ek_match_d (μ e P g B : M.Domain) : Prop where
  pair : ∀ {a b x y u v}, M.mem a μ → M.mem b μ → Rd_entry_d a x e → Rd_entry_d b y e →
    Rd_entry_d a u g → Rd_entry_d b v g →
    ((M.mem x y ∨ a = b ∧ M.mem x P) ↔ (M.mem u v ∨ a = b ∧ M.mem u B))
  cover : ∀ {a b x u}, M.mem a μ → M.mem b μ → Rd_entry_d a x e → Rd_entry_d a u g →
    (∀ y, M.mem y x → ∃ s, M.mem s b ∧ Rd_entry_d s y e) →
      ∀ v, M.mem v u → ∃ s, M.mem s b ∧ Rd_entry_d s v g

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

/-- 取 g = j(e ↾ d)。在 μ 以下读 j(C)，恰好读到原关系 A，所以用 e 和 g
解释的两张图逐项相同。取值界 T 可以比 e 的值域大。 -/
theoremₛ Ek_lift_d.match_l (reg : M.IsRegularCardinal I δ) (rank : V_d I δ X)
    (hered : H_d I δ X) (wd : M.mem ω δ) (md : M.mem μ δ) (row : Ek_reflect_d ω A d μ X X E)
    (lift : Ek_lift_d k ω d μ X E N j) (fin : Ra_fin_map_d k X P N B j)
    (fn : M.IsSetFunctionFromTo I e δ X) (code : Ek_code_d ω δ e P A i r n m) :
    ∃ g, M.IsSetFunction I g ∧ (∀ a, M.mem a μ → ∃ u, M.mem u N ∧ Rd_entry_d a u g) ∧
      Ek_match_d μ e P g B := by
  haveₛ⟨_,_,_,_,_,_,src,_,_,_,edge,_⟩ := lift.data
  haveₛ⟨l,crit,low⟩ := edge.critical
  have hw := src.omega
  have map := edge.map
  have sub := reg.isCardinal.1.transitive μ md
  have dd := sub _ row.1
  obtainₛ h,res := ⟪e ↾ d⟫ using I
  have fh := res.isSetFunctionFromTo fn (reg.isCardinal.1.transitive d dd)
  have hx := ZFC.h_function_l CM hw reg wd hered (ZF.v_ordinal_mem_l I Z rank dd) fh
  haveₛ⟨_,T,tx,ft⟩ := src.function_l Z hx (fn0_of_function_l k fh)
  haveₛ⟨p,cut⟩ := ra_cut_exists_l k P T
  have px := v_subset_mem_l I rank tx (B := p) fun _ h => (cut.1 _ h).1
  haveₛ⟨g,_,hg⟩ := map.inject.1.2.2 _ hx
  haveₛ⟨U,un,tu⟩ := map.inject.1.2.2 _ tx
  haveₛ⟨q,_,pq⟩ := map.inject.1.2.2 _ px
  have cap := fin.cut tu pq cut
  have fg : Fn0_d l U g := by
    transferₛ from ft via map.delta using [crit.image,tu,hg,fn0_delta_l] reading fn0_sat_l
  haveₛ⟨S,space⟩ := ZF.fseq_space_exists_l I Z hw μ
  have recover := lift.recover_l Z row space
  haveₛ⟨_,_,_,_,_,_,_,_,_,_,_,⟨C,H,ch,left,right⟩,_⟩ := row
  haveₛ⟨C',cc,trace⟩ := recover _ _ ch
  have same {b t} (bw : M.mem b ω) (f : Fn0_d b μ t) : M.mem t C' ↔ M.mem t A :=
    (and_iff_right ((space _).mpr ⟨b,bw,fn0_function_l k f⟩)).symm.trans
      ((trace t).symm.trans ((right t).trans (and_iff_right ⟨b,bw,f⟩)))
  have ii := crit.fixed _ (src.below _ (hw.transitive k _ code.short _ code.left))
  have rr := crit.fixed _ (src.below _ (hw.transitive k _ code.short _ code.right))
  refine ⟨g,(fn0_function_l k fg).1,?_,?_,?_⟩
  · intro a am
    haveₛ⟨u,uu,au⟩ := fg.2.1 _ (low _ am)
    exact ⟨u,edge.target _ un _ uu,au⟩
  · haveₛ⟨D,D',_,sp,dd',sp'⟩ := edge.src.spaces_l Z hw map crit.image code.short
    have orig : Ek_picture_d D i r C d h T p := by
      intro t td a _ b _ ia rb x xt y _ ax by'
      have f := (sp _).mp td
      rw [left,and_iff_right (show Eg_tuple_d ω d t from ⟨n,code.short,f⟩),
        code.pair (f.mono_target_l (reg.isCardinal.1.transitive _ dd)) ia rb
          (((res.2 _ _).mp ax).2) (((res.2 _ _).mp by').2),ra_cut_iff_l.mp cut,and_iff_right xt]
    have dest : Ek_picture_d D' i r C' l g U q := by
      transferₛ from orig via map.delta using [dd',ii,rr,cc,crit.image,hg,tu,pq,ek_picture_delta_l]
        reading ek_picture_sat_l
    intro a b x y u v am bm ax by' au bv
    haveₛ⟨t,f,ia,rb⟩ := ep_two_values_l Z code.ne code.left code.right am bm
    have uu := (fg.bound_l au).2
    have dv := dest _ ((sp' _).mpr (f.mono_target_l low)) _ (low _ am) _ (low _ bm) ia rb
      _ uu _ (fg.bound_l bv).2 au bv
    rw [same code.short f,code.pair (f.mono_target_l sub) ia rb ax by',
      ra_cut_iff_l.mp cap,and_iff_right uu] at dv
    exact dv
  haveₛ⟨D,D',_,sp,dd',sp'⟩ := edge.src.spaces_l Z hw map crit.image code.long
  have orig : Ek_cover_d D i r C d h T := by
    intro t td tc a _ b bd ia rb x _ ax y yx
    have f := ((sp _).mp td).mono_target_l (reg.isCardinal.1.transitive _ dd)
    have all := (code.cover f ia rb ((res.2 _ _).mp ax).2).mp ((left _).mp tc).2
    haveₛ⟨s,sb,sy⟩ := all _ yx
    exact ⟨s,sb,(res.2 _ _).mpr ⟨crit.ordinal.transitive _ bd _ sb,sy⟩⟩
  have dest : Ek_cover_d D' i r C' l g U := by
    transferₛ from orig via map.delta using [dd',ii,rr,cc,crit.image,hg,tu,ek_cover_delta_l]
      reading ek_cover_sat_l
  intro a b x u am bm ax au all
  haveₛ⟨t,f,ia,rb⟩ := ep_two_values_l Z code.ne (code.sub _ code.left) (code.sub _ code.right) am bm
  have ta := (code.cover (f.mono_target_l sub) ia rb ax).mpr all
  exact dest _ ((sp' _).mpr (f.mono_target_l low)) ((same code.long f).mpr ta)
    _ (low _ am) _ (low _ bm) ia rb _ (fg.bound_l au).2 au

end YesMetaZFC.SetTheory.LargeCardinal
