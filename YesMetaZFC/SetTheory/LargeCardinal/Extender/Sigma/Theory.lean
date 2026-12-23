import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.TableNames
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.TableTransfer
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaReflection

/-! # 有界变参数理论与常值图
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d P i x y a b r δ n z t h H F : M.Domain}
variable {q p E B J L Q s T U G T' a' x' ρ σ θ δ' K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
section
variable {kind : Ru_kind M}
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j kind)
include Z act

/-- 一张已经属于源层的完整理论表，取像以后仍是整张理论表。
实参既可取常值像，也可取任意新的序数列。 -/
theoremₛ Eu_action_d.table_iff_l (aa : Rd_entry_d a a' j) (xx : Rd_entry_d x x' j)
    (tt : Rd_entry_d T T' j) : Ra_mc_d k ω c X a x T ↔ Ra_mc_d k ω b Y a' x' T' := by
  constructor
  · intro tab
    haveₛ⟨p,pa,cp⟩ := act.diagonal aa
    haveₛ⟨q,qx,cq⟩ := act.diagonal xx
    haveₛ⟨r,rt,cr⟩ := act.diagonal tt
    have node {h z} (hz : Rd_entry_d h z J) := (act.quot.raw.node h).mp (act.quot.collapse.function.bound_l hz).1
    refine act.quot.table_l Z pa qx rt (act.quot.measures.all_l Z act.quot.source.omega fun e fe i y t pi qy rt' => ?_)
    obtain rfl := (node pa).unique_l k fe pi (cp e fe)
    obtain rfl := (node qx).unique_l k fe qy (cq e fe)
    obtain rfl := (node rt).unique_l k fe rt' (cr e fe)
    exact tab
  haveₛ⟨⟨_,_,⟨_,oa,lx⟩,_,_,_,ob,ly⟩,cy⟩ := act.quot.level_l Z
  exact act.elementary.mc_preimage_l Z act.quot.source.omega oa lx ob ly act.quot.source.model act.quot.target
    act.quot.source.amenable cy aa xx tt

/-- 任意正次数下，被投射以下常值像界住的查询有零次理论代表。 -/
theoremₛ Eu_action_d.table_rep_l (top : Ru_top_d k ω c X θ d n E ρ kind)
    (ds : M.mem δ ρ) (dd : Rd_entry_d δ δ' j) (bound : M.mem a δ' ∨ a = δ')
    (pa : Rd_entry_d p a J) (qx : Rd_entry_d q x J) :
    ∃ r T, Eg_word_d ω X d L X r ∧ Rd_entry_d r T J ∧ Eu_hit_d ω d L F E ρ p q r := by
  have uq := act.quot
  have hw := uq.source.omega
  haveₛ⟨_,_,oa,lx,old⟩ := uq.order
  haveₛ⟨z,zx⟩ := uq.source.model.1.2.1
  have ot := (top.height.nonempty_limit_l Z oa lx zx).1
  have ord := top.layer.theory.unfold_l.2.1.ordinal_l ot
  have sep := uq.source.separates_l Z uq.measures oa lx old
  haveₛ⟨s,sd,cs⟩ := act.diagonal dd
  have large : Ew_big_d ω d L F (fun e => ∀ i, Ew_value_d d L p e i → M.mem i δ ∨ i = δ) := by
    rcases bound with lt | eq
    · have hit := (ew_cmp_iff_l false).mp ((uq.raw.member_l Z hw uq.measures sep uq.collapse pa sd).mp lt)
      exact hit.mono_l fun e fe h i pi => .inl (h _ _ pi (cs e fe))
    have hit := (ew_cmp_iff_l true).mp ((uq.raw.equal_l Z hw uq.measures sep uq.collapse pa sd).mp eq)
    exact hit.mono_l fun e fe h i pi => .inr (h _ _ pi (cs e fe))
  have node {h z} (hz : Rd_entry_d h z J) := (uq.raw.node h).mp (uq.collapse.function.bound_l hz).1
  haveₛ⟨r,nr,read⟩ := uq.table_name_l Z top ds (node pa) (node qx)
  have rg := (uq.raw.node r).mpr (nr.enlarge_l (uq.source.internal_l Z) (fun _ h => h))
  haveₛ⟨T,_,rt⟩ := uq.collapse.function.2.1 _ rg
  refine ⟨r,T,nr,rt,eu_hit_l.mpr (large.mono_l fun e fe h i y t pi qy rt' => ?_)⟩
  exact ⟨(h _ pi).elim (ord.transitive _ ds i) (fun eq => eq.symm ▸ ds),read e fe i y t pi qy rt' (h _ pi)⟩

end

variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j .one)
include Z act

/-- 临界点是非零极限序数，第一投射又严格越过临界点。 -/
theoremₛ Eu_action_d.above_l (pr : Ra_pr1_d k ω c X σ) : M.mem d σ ∧ M.mem ω σ := by
  have u1 := act.quot
  haveₛ⟨_,_,_,lx,_⟩ := u1.order
  haveₛ⟨_,pr',below⟩ := u1.source.ready
  have low : M.mem d σ := pr'.unique_l k pr ▸ below
  haveₛ⟨_,crit,_⟩ := act.critical
  have el : Spred_s1_emb_d I X B Y U j := ⟨c,R,b,S,u1.source.model,u1.target,act.elementary⟩
  have map := el.bounded_l k (ja_value_trans_l K lx) u1.collapse.transitive
  have hw := u1.source.omega
  exact ⟨low,KP.ordinal_mem_transitive_of_subset_l k (hw.isOrdinal k) crit.ordinal
    (hw.subset_limitOrdinal k (crit.limit_l Z map)) pr.1.transitive low⟩

theoremₛ Eu_action_d.one_l (pr : Ra_pr1_d k ω c X σ) :
    ∃ θ n E, Num_d 0 n ∧ Ru_top_d k ω c X θ d n E σ .one := by
  have uq := act.quot
  haveₛ⟨_,_,oa,lx,old⟩ := uq.order
  haveₛ⟨θ,_,ht⟩ := KP.ordinal_part_l k (ja_value_trans_l K lx)
  haveₛ⟨ds,ws⟩ := act.above_l Z pr
  exact ⟨θ,pr.top_l Z uq.source.omega oa lx uq.source.model uq.source.amenable ht old ws ds⟩

/-- 一级情形直接把有界代表读成目标主码。 -/
theoremₛ Eu_action_d.bounded_table_l (pr : Ra_pr1_d k ω c X σ) (ds : M.mem δ σ)
    (dd : Rd_entry_d δ δ' j) (bound : M.mem a δ' ∨ a = δ')
    (pa : Rd_entry_d p a J) (qx : Rd_entry_d q x J) :
    ∃ r T, Eg_word_d ω X d L X r ∧ Rd_entry_d r T J ∧ Ra_mc_d k ω b Y a x T ∧
      Ew_big_d ω d L F (fun e => ∀ i y t,
        Ew_value_d d L p e i → Ew_value_d d L q e y → Ew_value_d d L r e t →
          M.mem i σ ∧ Ra_mc_d k ω c X i y t) := by
  haveₛ⟨_,_,_,zero,top⟩ := act.one_l Z pr
  haveₛ⟨r,T,nr,rt,hit⟩ := act.table_rep_l Z top ds dd bound pa qx
  have base := top.layer.theory.zero_l zero
  have good := (eu_hit_l.mp hit).mono_l (ψ := fun e => ∀ i y t, Ew_value_d d L p e i →
      Ew_value_d d L q e y → Ew_value_d d L r e t → M.mem i σ ∧ Ra_mc_d k ω c X i y t)
    fun _ _ h i y t pi qy rt' =>
      ⟨(h _ _ _ pi qy rt').1,(base.read_l.mp (h _ _ _ pi qy rt').2).2.2.2⟩
  exact ⟨r,T,nr,rt,act.quot.table_l Z pa qx rt (good.mono_l fun _ _ h i y t pi qy rt' =>
    (h i y t pi qy rt').2),good⟩

end YesMetaZFC.SetTheory.LargeCardinal
