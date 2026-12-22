import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateInputTranslation

/-! # 把一次原生查询编成低序数实参串

单射 f 的定义域包含 α 及一个额外坐标 α。e=f(α) 留给默认值。
已更新的槽在高位存 f(x)，其余有实参的槽存各自的编号，剩下的槽存 e。
这张输入串只依赖原来的序数实参，与可能很大的默认参数无关。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}
variable {C E L N d f g h l : M.Domain}
variable {e e' x' y' f' g' u' v' p' q' t' r' : M.Domain}

variable (o : Extensional M) in
set_predicate Sbc_symbol_d / sbc_symbol_m (α f e l s i x j y) in M using o :=
  ⟪(Formula.satisfies_extensionalEq_iff_eq(j,i) ∧ rd_entry0_sat_l(x,y,f)) ∨
    (¬ Formula.satisfies_extensionalEq_iff_eq(j,i) ∧
      ((∃ z ∈ α, rd_entry0_sat_l(j,z,s) ∧ rd_entry0_sat_l(z,y,f)) ∨
        (j ∉ l ∧ Formula.satisfies_extensionalEq_iff_eq(y,e))))⟫

variable (o : Extensional M) in
set_predicate Sbc_word_d / sbc_word_m (α κ f e l s i x b V d t) in M using o :=
  ⟪fn0_sat_l(d,κ,t) ∧ ∀ j ∈ b, ∀ h ∈ d, rd_entry0_sat_l(j,h,V) →
    ∀ y ∈ κ, rd_entry0_sat_l(h,y,t) → Sbc_symbol_d(α,f,e,l,s,i,x,j,y)⟫

theoremₛ sbc_symbol_delta_l {n} (α f e l s i x j y : Term n) :
    (sbc_symbol_m α f e l s i x j y).IsDelta0 :=
  .disj (.conj (.atom ..) (rd_entry0_delta_l ..)) (.conj (.neg (.atom ..))
    (.disj (.existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))
      (.conj (.neg (.mem ..)) (.atom ..))))

theoremₛ sbc_word_delta_l {n} (α κ f e l s i x b V d t : Term n) :
    (sbc_word_m α κ f e l s i x b V d t).IsDelta0 :=
  .conj (fn0_delta_l ..) (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..)
    (.forallMem _ (.imp (rd_entry0_delta_l ..) (sbc_symbol_delta_l ..))))))

variable {𝕜 : M.Models KP}

private theoremₛ Sbc_symbol_d.unique_l (fn : M.IsSetFunction (kp_pair_l 𝕜) f)
    (sn : M.IsSetFunctionFromTo (kp_pair_l 𝕜) s l α)
    (a : Sbc_symbol_d α f e l s i x j y) (c : Sbc_symbol_d α f e l s i x j z) : y = z := by
  rcases a with ⟨eq,xy⟩ | ⟨ne,h⟩ <;> rcases c with ⟨eq',xz⟩ | ⟨ne',g⟩
  · exact fn.2 _ _ _ xy xz
  · exact (ne' eq).elim
  · exact (ne eq').elim
  rcases h with ⟨v,_,jv,vy⟩ | ⟨no,ye⟩ <;> rcases g with ⟨w,_,jw,wz⟩ | ⟨bad,ze⟩
  · chaseₛ
  · exact (bad (sn.input_mem_of_pairMember jv)).elim
  · exact (no (sn.input_mem_of_pairMember jw)).elim
  · exact ye.trans ze.symm

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

theoremₛ sbc_word_l (ab : M.SuccessorOf β α) (fn : M.IsSetFunctionFromTo I f β κ)
    (mark : Rd_entry_d α e f) (sn : M.IsSetFunctionFromTo I s l α) (xa : M.mem x α)
    (slots : Sbc_slots_d b d V) (i : M.Domain) : ∃ t, Sbc_word_d α κ f e l s i x b V d t := by
  have vin := (co_inj0_iff_l k).mp slots.2.1
  have ek := fn.output_mem_of_pairMember mark
  have one j : ∃ y, M.mem y κ ∧ Sbc_symbol_d α f e l s i x j y := by
    by_cases eq : j = i
    · obtain_dep ⟨y,yk,xy⟩ := fn.2.2 x ((ab x).mpr (.inl xa))
      exact ⟨y,yk,.inl ⟨eq,xy⟩⟩
    by_cases jl : M.mem j l
    · obtain_dep ⟨z,za,jz⟩ := sn.2.2 j jl
      obtain_dep ⟨y,yk,zy⟩ := fn.2.2 z ((ab z).mpr (.inl za))
      exact ⟨y,yk,.inr ⟨eq,.inl ⟨z,za,jz,zy⟩⟩⟩
    · exact ⟨e,ek,.inr ⟨eq,.inr ⟨jl,rfl⟩⟩⟩
  obtainₛ (point) t,tf,read := ⟪h ∈ d ↦ y ∈ κ |
    (∃ j ∈ b, rd_entry0_sat_l(j,h,V) ∧ Sbc_symbol_d(α,f,e,l,s,i,x,j,y)) ∨
    (¬ (∃ j ∈ b, rd_entry0_sat_l(j,h,V)) ∧ y = e)⟫ using I
  case value =>
    intro h _
    by_cases hit : ∃ j, M.mem j b ∧ Rd_entry_d j h V
    · obtain_dep ⟨j,jb,jh⟩ := hit
      obtain_dep ⟨y,yk,yes⟩ := one j
      refine ⟨y,yk,.inl ⟨j,jb,jh,yes⟩,?_⟩
      rintro z (⟨a,_,ah,g⟩ | no)
      · obtain rfl := vin.2 j a h jh ah
        exact yes.unique_l fn.1 sn g
      · exact (no.1 ⟨j,jb,jh⟩).elim
    · refine ⟨e,ek,.inr ⟨hit,rfl⟩,?_⟩
      rintro z (⟨j,jb,jh,_⟩ | h)
      · exact (hit ⟨j,jb,jh⟩).elim
      · exact h.2.symm
  refine ⟨t,fn0_of_function_l k tf,?_⟩
  intro j jb h _ jh y _ hy
  rcases ((read h y).mp hy).2 with ⟨a,_,ah,yes⟩ | no
  · exact (vin.2 a j h ah jh) ▸ yes
  · exact (no.1 ⟨j,jb,jh⟩).elim

variable {o : Bool} {a' P' Q' : M.Domain}

private theoremₛ Sbc_symbol_d.value_l (fn : M.IsSetInjectionFromTo (kp_pair_l 𝕜) f β κ)
    (mark : Rd_entry_d α e f) (sn : M.IsSetFunctionFromTo (kp_pair_l 𝕜) s l α)
    (xa : M.mem x α) (fill : Senv_fill_d (kp_pair_l 𝕜) ω u l s F)
    (up : Senv_update_d (kp_pair_l 𝕜) F i x G)
    (sym : Sbc_symbol_d α f e l s i x j y) (jz : Rd_entry_d j z G) :
    (y = e ∧ z = u) ∨ (y ≠ e ∧ Rd_entry_d z y f) := by
  have low {a} (aa : M.mem a α) (ay : Rd_entry_d a y f) : y ≠ e :=
    fun eq => KP.mem_irrefl_d 𝕜 α (fn.2 a α y ay (eq.symm ▸ mark) ▸ aa)
  rcases sym with ⟨eq,xy⟩ | ⟨ne,h⟩
  · have zx := ((up.2 j z).mp jz).elim And.right (fun g => (g.1 eq).elim)
    exact .inr ⟨low xa xy,zx.symm ▸ xy⟩
  have jF := (((up.2 j z).mp jz).resolve_left (fun h => ne h.1)).2
  have val := ((fill.2 j z).mp jF).2
  rcases h with ⟨w,wa,jw,wy⟩ | ⟨jl,eq⟩
  · have jn := sn.input_mem_of_pairMember jw
    have jv := (val.resolve_right (fun h => h.1 jn)).2
    exact .inr ⟨low wa wy,sn.1.2 j w z jw jv ▸ wy⟩
  · exact .inl ⟨eq,(val.resolve_left (fun h => jl h.1)).2⟩

theoremₛ Sbc_word_d.match_l (hw : M.IsOmega ω) (dw : M.mem d ω)
    (fn : M.IsSetInjectionFromTo I f β κ) (mark : Rd_entry_d α e f)
    (sn : M.IsSetFunctionFromTo I s l α) (xa : M.mem x α)
    (slots : Sbc_slots_d b d V) (ib : M.mem i b)
    (word : Sbc_word_d α κ f e l s i x b V d t) (param : Sbc_param_d o u v f e)
    (fill : Senv_fill_d I ω u l s F) (up : Senv_update_d I F i x G)
    (all : M.IsSetFunctionFromTo I G ω X)
    (fill' : Senv_fill_d I ω v d t P) (up' : Senv_update_d I P i e Q) :
    Sbc_match_d o b V d G Q := by
  intro j h y w jb jh hy dw'
  have ⟨_,hd,hb⟩ := slots.fresh_l jh
  have hi : h ≠ i := fun eq => hb (eq.symm ▸ ib)
  have di : d ≠ i := fun eq => KP.mem_irrefl_d k d (eq.symm ▸ slots.1 i ib)
  have hp := (((up'.2 h y).mp hy).resolve_left (fun h => hi h.1)).2
  have dp := (((up'.2 d w).mp dw').resolve_left (fun h => di h.1)).2
  have ht := ((((fill'.2 h y).mp hp).2).resolve_right (fun h => h.1 hd)).2
  have wv := ((((fill'.2 d w).mp dp).2).resolve_left (fun h => KP.mem_irrefl_d k d h.1)).2
  subst w
  have sym := word.2 j jb h hd jh y (word.1.bound_l ht).2 ht
  have jw := (hw.isOrdinal k).transitive _ dw j (slots.1 j jb)
  intro z
  rw [param.read_l Z.1]
  refine ⟨sym.value_l fn mark sn xa fill up,?_⟩
  obtain_dep ⟨a,_,ja⟩ := all.2.2 j jw
  have val := sym.value_l fn mark sn xa fill up ja
  rintro (⟨eq,zu⟩ | ⟨ne,zy⟩)
  · have au := (val.resolve_right (fun h => h.1 eq)).2
    exact au.trans zu.symm ▸ ja
  · have ay := (val.resolve_left (fun h => ne h.1)).2
    exact fn.2 a z y ay zy ▸ ja

/-- 同一条低实参串在每一种默认参数上精确重现原来的内部 Σ₁ 问题。 -/
theoremₛ Sbc_translation_d.witness_l {φ : Sb_src 3}
    (hw : M.IsOmega ω) (tr : M.TransitiveSet X) (hs : Spred_d I c X A R)
    (tu : M.TransitiveSet U) (wu : M.MemberSubset ω U)
    (sheet : Sbc_sheet_d k U C φ) (spec : Sbc_reader_d φ X A o)
    (ax : M.MemberSubset α X) (kx : M.MemberSubset κ X)
    (fn : M.IsSetInjectionFromTo I f β κ) (mark : Rd_entry_d α e f) (xa : M.mem x α)
    (ha : Sformula_d I ω a m F r) (ha' : Sformula_d I ω a' n G r')
    (fu : M.mem F U) (gu : M.mem G U) (dw : M.mem d ω) (slots : Sbc_slots_d b d V)
    (ib : M.mem i b) (trans : Sbc_translation_d k U ω C b V d m F r n G r')
    (lw : M.mem l ω) (sn : M.IsSetFunctionFromTo I s l α)
    (word : Sbc_word_d α κ f e l s i x b V d t)
    (ux : M.mem u X) (vx : M.mem v X) (param : Sbc_param_d o u v f e) :
    Ssk_wit_d I ω c X u a i s x ↔ Ssk_wit_d I ω c X v a' i t e := by
  have iw := (hw.isOrdinal k).transitive _ dw i (slots.1 i ib)
  have ex := kx _ (fn.1.output_mem_of_pairMember mark)
  have sn' := sn.mono_target_l I ax
  have tn' := (fn0_function_l k word.1).mono_target_l I kx
  obtain_dep ⟨P,fill,pf⟩ := senv_fill_exists_l I Z (ω := ω) sn' ux
  obtain_dep ⟨P',fill',pf'⟩ := senv_fill_exists_l I Z (ω := ω) tn' vx
  obtain_dep ⟨Q,up,qf⟩ := senv_update_exists_l I Z pf iw (ax x xa)
  obtain_dep ⟨Q',up',qf'⟩ := senv_update_exists_l I Z pf' iw ex
  obtainₛ E,space := ⟪ω ⟶ X⟫ using I
  rw [ssk_wit_decode_l I Z.1 lw sn' fill up,ssk_wit_decode_l I Z.1 dw tn' fill' up',
    satisfies_decode_l I Z.1 hs.1 ha space,satisfies_decode_l I Z.1 hs.1 ha' space]
  exact trans.read_l Z hw tu wu sheet dw slots tr hs spec fu gu ha'.2.1 ha'.2.2 space
    ((space Q).mpr qf) ((space Q').mpr qf') (word.match_l Z hw dw fn mark sn xa slots ib param fill up qf fill' up')

end YesMetaZFC.SetTheory.InnerModel
