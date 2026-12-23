import YesMetaZFC.SetTheory.LargeCardinal.Extender.ValueBound
import YesMetaZFC.SetTheory.LargeCardinal.Extender.UltraSupport

/-! # 实际超幂中有限幂子集的同支撑有界代表

将代表限制到临界点像的有限幂上。限制前后的超幂值相同，
限制后的函数图可以通过有限幂子集的一致性搬到所属模型。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

theoremₛ ep_bounded_repr_l {ω κ K L X R F J O Z₀ A p T V q c C W d N S e m E B}
    (source : Ep_source_d I ω κ K X R) (family : Em_source_d ω κ L X F)
    (coherent : Ec_source_d I ω κ L X F) (h : Ep_system_d I ω κ L X R F J O Z₀ A p T V)
    (limit : Di_limit_d A p T V q C W) (model : Smdl_d I c C W) (hN : M.TransitiveSet N)
    (target : Smem_d I d N S) (he : Smap_d I ω c d C N e) (range : M.IsRangeOf I N e)
    (fixed : ∀ α H, Ep_seed_d κ L q α H → Rd_entry_d H α e)
    (hm : M.mem m ω) (hE : Ep_space_d κ m E) (hB : M.mem B N)
    (bound : ∀ t, M.mem t B → Fn0_d m L t) :
    M.mem ω N ∧ ∃ n a D g, M.mem n ω ∧ M.mem a J ∧ Fn0_d n L a ∧ Ep_space_d κ n D ∧
      M.mem g X ∧ Fn0_d D X g ∧ (∀ s x, Rd_entry_d s x g → M.MemberSubset x E) ∧
      Ep_value_d q e a g B := by
  haveₛ⟨H,hb⟩ := (range B).mp hB
  haveₛ⟨n,a,D,f,hn,haJ,ha,hD,hfX,hf,fh⟩ :=
    ep_repr_surjective_l Z family h limit (he.1.1.input_mem_of_pairMember hb)
  haveₛ⟨_,j,mx,hj,constants⟩ := ep_value_constants_l CM source family coherent h limit model he haJ ha hD
  haveₛ⟨ν,_,kv⟩ := hj.1.1.2.2 κ source.cardinal_mem
  haveₛ⟨u,huX,hu,uc,uv⟩ := constants κ ν kv
  have cover := ep_value_support_l Z source family h limit model target he fixed haJ hn ha hD huX hu uc uv
  haveₛ⟨g,hgX,hg,gb,gv⟩ := ep_value_bound_l CM source family coherent h limit model hN target he
    haJ hn hm ha hD hE hfX hf ⟨H,fh,hb⟩ hu (fun s x sx => by
      have eq := (fn0_function_l k hu).1.2 s x κ sx (uc s (hu.bound_l sx).1)
      balance [eq]) uv (fun t ht => (bound t ht).mono_target_l cover)
  have ww := hj.omega_l I Z source.omega source.transitive hN mx target source.omega_mem
  exact ⟨hj.1.1.output_mem_of_pairMember ww,n,a,D,g,hn,haJ,ha,hD,hgX,hg,gb,gv⟩

end YesMetaZFC.SetTheory.LargeCardinal
