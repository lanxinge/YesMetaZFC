import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSequenceQueryReader
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateStageMatrix

/-! # 带低理论见证的查询反向翻译
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R j a r δ A V z t H D q p u v w α β m B : M.Domain}
variable {s T ρ K C l : M.Domain}

variable (l : M.Models KP) in
/-- 只询问单个条目，不要求关于中间参数的整张表在层内。 -/
set_predicate Rz_bit_d / rz_bit_m (ω c X D ρ a p z) in M using l,l.1 :=
  ⟪∃ w ∈ X, Rg_input_d(X,D,ρ,w) ∧ Rst_ask_d(ω,c,X,a,p,w,z)⟫

/-- 每次向参数增加资料，等价于把原查询反向翻译一次。
编译出的条目也在低层 V 中，后续代入仍可使用同一个界。 -/
def Rz_change_d (l : M.Models KP) (ω c X D ρ a V C : M.Domain) (o : Bool) : Prop :=
  ∀ p q δ, M.mem p X → M.mem q X → M.mem δ a → Rz_op_d o p q δ →
    ∀ z, Rz_bit_d l ω c X D ρ a p z ↔
      ∃ r, M.mem r V ∧ Rp_move_d l V V ω C a δ z r ∧ Rz_bit_d l ω c X D ρ a q r

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

theoremₛ Rth_positive_d.bit_l (cl : Rd_closed_d X) (low : M.MemberSubset ρ X)
    (px : M.mem p X) (tab : Rth_positive_d k ω c X D ρ a p T) :
    M.mem z T ↔ Rz_bit_d k ω c X D ρ a p z :=
  (tab.ask_l Z cl low px).trans ⟨fun ⟨w,hit,ok⟩ => ⟨w,hit.mem_l Z cl low,hit,ok⟩,
    fun ⟨w,_,hit,ok⟩ => ⟨w,hit,ok⟩⟩

/-- 低容器只要覆盖 a 以下各点，包括 a 恰为容器高度的情形。 -/
theoremₛ rz_change_bound_l (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) (ob : M.IsOrdinal β) (lv : Ja_value_d H β V) (vx : M.mem V X)
    (ord : M.IsOrdinal a) (av : M.MemberSubset a V) (o : Bool) :
    ∃ C, M.mem C X ∧ Rz_change_d k ω c X D ρ a V C o := by
  have tr := ja_value_trans_l K lx
  have tv := ja_value_trans_l K lv
  have cl := (ja_value_closed_l K oa lx).1
  have cv := (ja_value_closed_l K ob lv).1
  have ax : M.MemberSubset a X := fun _ h => tr _ vx _ (av _ h)
  haveₛ⟨φ,spec⟩ := rz_reader_l Z tr hs o
  haveₛ⟨C,cx,sheet⟩ := ja_src_table_l Z oa lx vx tv cv φ
  refine ⟨C,cx,fun p q δ px qx da op z => ?_⟩
  have dv := av _ da
  have wv := ja_nat_subset_l Z hw lv dv
  have seq m s (mw : M.mem m ω) (fs : M.IsSetFunctionFromTo I s m a) :=
    rd_finite_seq_mem_l Z hw cv dv mw (fs.mono_target_l I av)
  have law {r u v w} (move : Rp_move_d k V V ω C a δ z r)
      (ux : M.mem u X) (vy : M.mem v X) (pw : KPair_d M u p w) (qw : KPair_d M v q w) :=
    move.read_l Z hw wv sheet tv tr hs spec ax da ux vy (op.shift_l k ord pw qw)
  constructor
  · rintro ⟨w,wx,hit,u,ux,pw,yes⟩
    haveₛ⟨v,vy,qw⟩ := cl.pair_l k qx wx
    haveₛ⟨r,move⟩ := rp_move_l Z hw wv sheet ob lv seq δ yes
    have val := (law move ux vy pw qw).mp yes
    haveₛ⟨_,_,_,_,_,_,_,_,j,jw,t,tu,_,_,_,_,_,_,_,_,_,_,_,key,_⟩ := id move
    have rv := cv .triple δ j t dv (wv _ jw) tu r (rd_triple_value_l Z.1 key)
    exact ⟨r,rv,move,w,wx,hit,v,vy,qw,val⟩
  rintro ⟨r,_,move,w,wx,hit,v,vy,qw,yes⟩
  haveₛ⟨u,ux,pw⟩ := cl.pair_l k px wx
  exact ⟨w,wx,hit,u,ux,pw,(law move ux vy pw qw).mpr yes⟩

theoremₛ rz_change_l (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) (ob : M.IsOrdinal β) (lv : Ja_value_d H β V) (vx : M.mem V X)
    (ord : M.IsOrdinal a) (av : M.mem a V) (o : Bool) :
    ∃ C, M.mem C X ∧ Rz_change_d k ω c X D ρ a V C o :=
  rz_change_bound_l Z hw oa lx hs ob lv vx ord (ja_value_trans_l K lv _ av) o

end YesMetaZFC.SetTheory.InnerModel
