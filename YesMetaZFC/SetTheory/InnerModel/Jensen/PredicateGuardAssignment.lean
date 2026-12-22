import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGuardTruth

/-! # 从译码后的高槽恢复原赋值

存在前缀只绑定低槽。将任一原见证在 b 以上的部分换成目标赋值的尾部，
矩阵读取的槽位保持不变，译码约束也随之成立。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}
variable {C E L N d f g h l : M.Domain}

def Sbc_match_d (o : Bool) (b V d f g : M.Domain) : Prop :=
  ∀ ⦃i j y u⦄, M.mem i b → Rd_entry_d i j V → Rd_entry_d j y g → Rd_entry_d d u g →
    ∀ x, Rd_entry_d i x f ↔ Sbc_decode_d o x y u

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable {o : Bool}

theoremₛ Sbc_match_d.keep_l (hw : M.IsOmega ω) (bw : M.mem b ω) (dw : M.mem d ω)
    (slots : Sbc_slots_d b d V) (match' : Sbc_match_d o b V d f g)
    (fn : M.IsSetFunctionFromTo I f ω X) (gn : M.IsSetFunctionFromTo I g ω X)
    (hn : M.IsSetFunctionFromTo I h ω X) (tail : Senv_tail_d I ω b g h) :
    Sbc_inputs_d o D V d b h ↔ Sbc_keep_d b D f h := by
  have ow := hw.isOrdinal k
  have db : ¬ M.mem d b := fun x => KP.mem_irrefl_d k _ (slots.1 d x)
  constructor
  · intro check i ib no x
    obtain_dep ⟨j,jd,ij⟩ := ((co_inj0_iff_l k).mp slots.2.1).1.2.2 i ib
    have jw := ow.transitive _ dw _ jd
    obtain_dep ⟨y,_,jy⟩ := gn.2.2 j jw
    obtain_dep ⟨u,_,du⟩ := gn.2.2 d dw
    obtain_dep ⟨w,_,iw⟩ := hn.2.2 i (ow.transitive _ bw i ib)
    have good := check i ib no j jd ij w y u iw
      ((tail j jw (slots.fresh_l ij).2.2 y).mp jy) ((tail d dw db u).mp du)
    have out := (match' ib ij jy du w).mpr good
    exact ⟨fun ix => fn.1.2 _ w x out ix ▸ iw,fun ix => hn.1.2 _ w x iw ix ▸ out⟩
  · intro keep i ib no j jd ij x y u ix jy du
    have read := match' ib ij ((tail j (ow.transitive _ dw _ jd) (slots.fresh_l ij).2.2 y).mpr jy)
      ((tail d dw db u).mpr du)
    exact (read x).mp ((keep i ib no x).mpr ix)

/-- 两个前缀分别在原程序和扩展程序中解释，根行可以不同。 -/
theoremₛ sbc_path_translate_l {φ : Sb_src 3}
    (hw : M.IsOmega ω) (tr : M.TransitiveSet X) (hs : Spred_d I c X A R)
    (tu : M.TransitiveSet U) (wu : M.MemberSubset ω U)
    (sheet : Sbc_sheet_d k U C φ) (spec : Sbc_reader_d φ X A o)
    (bw : M.mem b ω) (dw : M.mem d ω) (slots : Sbc_slots_d b d V)
    (form : Sfm_d I ω m F) (bound : Sbound_d I F b) (fu : M.mem F U)
    (path : Sbc_path_d k U b m F q H) (edge : Rd_entry_d r D H) (qm : M.mem q m)
    (add : Sbuild_d I ω m F n G l) (gu : M.mem G U)
    (trace : Sbc_trace_d k U ω C D V d n G q P) (row : Rd_entry_d b a P)
    (bind : Sg_bind_d I b n G W a l)
    (space : M.IsFunctionSpace I E ω X) (fe : M.mem f E) (ge : M.mem g E)
    (match' : Sbc_match_d o b V d f g) :
    Ssat_d I X R E F m r f ↔ Ssat_d I X R E G n l g := by
  have fn := (space f).mp fe
  have gn := (space g).mp ge
  have read {h} (he : M.mem h E) (tail : Senv_tail_d I ω b g h) :
      Ssat_d I X R E G n a h ↔ Ssat_d I X R E F m q h ∧ Sbc_keep_d b D f h := by
    exact (trace.read_l Z tr hs hw tu wu sheet spec dw slots add.program gu space he bw row).trans
      (and_congr (add.sat_l I Z form qm X R E h).symm
        (match'.keep_l Z hw bw dw slots fn gn ((space h).mp he) tail))
  rw [path.read_l Z tu fu form bound space edge fe,bind.read_l I Z hw bw add.program space ge]
  constructor
  · rintro ⟨h,he,keep,yes⟩
    obtain_dep ⟨y,yn,agree,tail⟩ := senv_patch_l I Z gn ((space h).mp he) ((hw.isOrdinal k).transitive _ bw)
    have ye := (space y).mpr yn
    refine ⟨y,ye,tail,(read ye tail).mpr ⟨?_,?_⟩⟩
    · exact (ssat_agree_l I Z form bound space qm he ye agree).mp yes
    · exact fun i ib no x => (keep i ib no x).trans (agree i x ib)
  · rintro ⟨h,he,tail,yes⟩
    obtain ⟨hit,keep⟩ := (read he tail).mp yes
    exact ⟨h,he,keep,hit⟩

end YesMetaZFC.SetTheory.InnerModel
