import YesMetaZFC.SetTheory.LargeCardinal.Extender.ReflectionGraph

/-! # 任意枚举的成员关系与覆盖界编码
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω e P i x y a b r δ A n t h D u m : M.Domain}

/-- 同一个有限元关系同时记录三类数据。短列用对角线记录谓词，其余位置
记录成员关系。长列记录编号 b 已经列全 e(a) 的成员，末坐标只用于区分元数。 -/
structure Ek_code_d (ω δ e P A i r n m : M.Domain) : Prop where
  short : M.mem n ω
  long : M.mem m ω
  left : M.mem i n
  right : M.mem r n
  sub : M.MemberSubset n m
  ne : i ≠ r
  words : ∀ t, M.mem t A → Eg_tuple_d ω δ t
  pair : ∀ {t a b x y}, Fn0_d n δ t → Rd_entry_d i a t → Rd_entry_d r b t →
    Rd_entry_d a x e → Rd_entry_d b y e → (M.mem t A ↔ M.mem x y ∨ a = b ∧ M.mem x P)
  cover : ∀ {t a b x}, Fn0_d m δ t → Rd_entry_d i a t → Rd_entry_d r b t →
    Rd_entry_d a x e → (M.mem t A ↔ ∀ y, M.mem y x → ∃ u, M.mem u b ∧ Rd_entry_d u y e)

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

/-- 只需 e 单值。取内部的二元列与三元列，允许 e 的枚举次序和秩次序无关。 -/
theoremₛ ek_code_l (hw : M.IsOmega ω) (δ P : M.Domain) (fn : M.IsSetFunction I e) :
    ∃ A i r n m, Ek_code_d ω δ e P A i r n m := by
  haveₛ⟨i,zero,iw⟩ := hw.1.1
  haveₛ⟨r,sr,rw⟩ := hw.1.2 _ iw
  haveₛ⟨n,sn,nw⟩ := hw.1.2 _ rw
  haveₛ⟨m,sm,mw⟩ := hw.1.2 _ nw
  have nn : n ≠ m := fun eq => KP.mem_irrefl_d k n (eq.symm ▸ sm.predecessor_mem)
  haveₛ⟨D,space⟩ := ZF.fseq_space_exists_l I Z hw δ
  obtainₛ A,read := ⟪t ∈ D |
    (Fn0_d(n,δ,t) ∧ ∃ a b x y, rd_entry0_sat_l(i,a,t) ∧ rd_entry0_sat_l(r,b,t) ∧
      rd_entry0_sat_l(a,x,e) ∧ rd_entry0_sat_l(b,y,e) ∧ (x ∈ y ∨ (a = b ∧ x ∈ P))) ∨
    (Fn0_d(m,δ,t) ∧ ∃ a b x, rd_entry0_sat_l(i,a,t) ∧ rd_entry0_sat_l(r,b,t) ∧
      rd_entry0_sat_l(a,x,e) ∧ ∀ y ∈ x, ∃ u ∈ b, rd_entry0_sat_l(u,y,e))⟫
  refine ⟨A,i,r,n,m,nw,mw,(sn _).mpr (.inl sr.predecessor_mem),sn.predecessor_mem,
    fun _ h => (sm _).mpr (.inl h),fun eq => zero _ (eq.symm ▸ sr.predecessor_mem),?_,?_,?_⟩
  · intro t ta
    haveₛ⟨l,lw,ft⟩ := (space _).mp ((read _).mp ta).1
    exact ⟨l,lw,fn0_of_function_l k ft⟩
  · intro t a b x y ft ia rb ax by'
    rw [read,and_iff_right ((space t).mpr ⟨n,nw,fn0_function_l k ft⟩)]
    refine ⟨?_,fun h => .inl ⟨ft,a,b,x,y,ia,rb,ax,by',h⟩⟩
    rintro (⟨_,_,_,_,_,ia',rb',ax',by'',h⟩ | ⟨fm,_⟩)
    · have val := (fn0_function_l k ft).1.2
      obtain rfl := val _ _ _ ia ia'
      obtain rfl := val _ _ _ rb rb'
      obtain rfl := fn.2 _ _ _ ax ax'
      obtain rfl := fn.2 _ _ _ by' by''
      exact h
    exact (nn (ft.domain_eq_l Z.1 fm)).elim
  intro t a b x ft ia rb ax
  rw [read,and_iff_right ((space t).mpr ⟨m,mw,fn0_function_l k ft⟩)]
  refine ⟨?_,fun h => .inr ⟨ft,a,b,x,ia,rb,ax,h⟩⟩
  rintro (⟨ff,_⟩ | ⟨_,_,_,_,ia',rb',ax',h⟩)
  · exact (nn (ff.domain_eq_l Z.1 ft)).elim
  have val := (fn0_function_l k ft).1.2
  obtain rfl := val _ _ _ ia ia'
  obtain rfl := val _ _ _ rb rb'
  obtain rfl := fn.2 _ _ _ ax ax'
  exact h

end YesMetaZFC.SetTheory.LargeCardinal
