import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreProjectedUnion
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreWindowExclusion

/-! # 两张长扩张相容时的可数遗漏

若前一张图的统一支撑界不高于后一张图的临界点，后者的可数记录就
不可能逐项落入中间图的值域。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ μ δ H Y q r s G T B b A : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "e" => (Subtype.val : D.Domain → M.Domain)
local_alias "o" => (⟨ω,dj_core_ordinal_l Z ω (hw.isOrdinal k)⟩ : D.Domain)
include hw
variable {t P F V d S v : D.Domain}
  (w : Dj_window_model_d l o t P F V d S)
  (inf : M.IsInfiniteCardinal I ω μ) (hd : M.IsHartogsNumber I δ μ)
  (right : Dj_frame_d k v.val H δ Y s) (fix : ∀ i, M.mem i v.val → Rd_entry_d i i s)
  (ov : M.IsOrdinal v.val) (vd : M.mem v.val δ)
  (desc : Dj_long_chain_d k ω v.val s δ t.val G T)
  (rows : ∀ i f, Rd_entry_d i f G → M.mem f F.val)
include w inf hd right fix ov vd desc rows

theoremₛ Dj_window_hit_d.exclude_l {a E : D.Domain}
    (reg : D.IsRegularCardinal J a) (wa : M.mem ω a.val) (hh : H_d J a E)
    (left : Dj_frame_d k κ E.val δ Y r) (ok : M.IsOrdinal κ) (wk : M.mem ω κ)
    (lower : Dj_support_bound_d k ω κ r P.val δ b) (bv : M.MemberSubset b v.val)
    (h : Dj_embedding_d k ω E.val H q) (kv : Rd_entry_d κ v.val q)
    (point : ∀ x, M.mem x κ → Rd_entry_d x x q) (rel : Dj_compatible_d k v.val r s q)
    (chain : Dj_window_chain_d k ω v.val t.val P.val d.val V.val S.val G B) :
    ¬ Dj_window_hit_d k ω t.val P.val G B q := by
  intro hit
  have im := dj_core_inner_l Z ω
  have tv : M.TransitiveSet V.val := image_transitive_l e im.full w.trans
  have dst := image_smem_l e im.inj im.full l k w.model
  obtain_dep ⟨L,fn⟩ := desc.2.1
  obtain_dep ⟨U,u,R,sub,elem,small,vu,tu,pu,cut,gu,rh⟩ :=
    hit.union_l C hw reg wa hh h chain tv dst kv point ov.transitive fn inf ((hd.2 _ ov).mp vd)
  obtain_dep ⟨N,p,j,c,Q,tr,iso,bij,inv,src,map⟩ := selem_collapse_l Z hw tv dst sub elem
  have mem x y a b (xa : Rd_entry_d x a j) (yb : Rd_entry_d y b j) : M.mem x y ↔ M.mem a b :=
    (iso.member a b x y ((inv a x).mp xa) ((inv b y).mp yb)).symm
  obtain_dep ⟨_,fixed⟩ := mem_embedding_fixed_l Z tr bij.1 mem ok.transitive
    (fun x xk => (bij.2 x ((cut x).mp xk).1).imp fun _ h => h.2)
  obtain_dep ⟨k',kn,move⟩ := bij.2 v.val vu
  have eq : k' = κ := by
    apply Z.1.eq_of_same_members
    intro x
    constructor
    · intro xk
      obtain_dep ⟨y,yu,xy⟩ := bij.1.1.2.2 x (tr k' kn x xk)
      have yk := (cut y).mpr ⟨yu,(mem _ _ _ _ xy move).mp xk⟩
      exact (bij.1.2 x y y xy (fixed y yk)).symm ▸ yk
    · intro xk
      exact (mem _ _ _ _ (fixed x xk) move).mpr ((cut x).mp xk).2
  subst k'
  obtain_dep ⟨a',_,at'⟩ := bij.2 t.val tu
  obtain_dep ⟨P',_,pp⟩ := bij.2 P.val pu
  obtain_dep ⟨_,index⟩ := small
  apply w.exclude_l C hw left right fix (hd.1.transitive _ vd) lower bv desc rows hd src map tr
    (ZF.exists_compositionInjection Z I bij.1 index) move wk at' pp
    (fun i f edge => (bij.2 f (gu i f edge)).imp fun _ h => h.2)
  intro R'₀ S' rs relation
  obtain_dep ⟨R',rq⟩ := rh S' (bij.1.1.output_mem_of_pairMember rs) relation
  have j' : Dj_embedding_d k ω N V.val j := ⟨tr,tv,c,Q,d.val,S.val,src,dst,map⟩
  have eq := Z.1.eq_of_same_members R'₀ R' (fun x => (j'.matrix_l Z hw move fixed rs relation x).trans
    (h.matrix_l Z hw kv point rq relation x).symm)
  exact rel (eq.symm ▸ rq) relation

end YesMetaZFC.SetTheory.InnerModel
