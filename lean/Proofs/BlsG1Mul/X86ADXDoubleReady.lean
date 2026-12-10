import Proofs.BlsG1Mul.X86ADXDoubleInvocation
import Proofs.BlsG1Mul.X86ChildMemory

namespace Crypto.BlsG1Mul.Standard.X86_64.ADX.DoubleChild
open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.BlsG1Double (pointRegion pointValue coordinates)
open Crypto.BlsG1Mul.Standard.X86_64 (Workspace callSlot childWorkspace workspace_regions_valid workspace_regions_inside
  workspace_regions_disjoint link_write_frame loaded_from_cells pool_words_from_cells pool_inverse_from_cells
  canonical_point_coordinates)
open Crypto.ChaCha20.X86_64 (execute)
open EthLib.Cryptography.Bls (G1 Fp)
set_option maxRecDepth 18000
set_option maxHeartbeats 600000

theorem call_frame (base : Val) (s : Cpu) (live : s.ms = none)
    (valid : (childWorkspace (s.regs.get .rsp)).Valid) (p : Val)
    (away : ¬(callSlot (s.regs.get .rsp)).Contains p) :
    (byteView (doubleEntry base s).mem).cells p = (byteView s.mem).cells p := by
  have args := double_args_effect s live
  simp only [doubleEntry,called,args.memory,args.stack]
  exact link_write_frame (workspace_regions_valid _ valid).2.2.1 p away

theorem ready (base : Val) (outer : Authority) (s : Cpu) (live : s.ms = none) (p : G1 Fp)
    (work : Workspace outer (s.regs.get .rsp)) (image : ImageResources base outer s)
    (pool : PoolResources base outer s s) (returnPC : canonical (base+213#64) = true)
    (value : pointValue (byteView s.mem) (s.regs.get .rsp) = coordinates p) :
    ∃ c : Crypto.BlsG1Double.Standard.X86_64.ADX.Invocation (doubleBase base),
      c.cpu = doubleEntry base s ∧ Crypto.BlsFp6Mul.X86_64.Subset c.authority outer ∧
      pointValue (byteView c.cpu.mem) (Crypto.BlsG1Double.Standard.X86_64.ADX.layout c.cpu).source = coordinates p := by
  let t := doubleEntry base s
  have slotInside := (workspace_regions_inside (s.regs.get .rsp) work.valid).2.2.1
  have code : ∀ r : Crypto.BlsG1Double.Standard.X86_64.ADX.Image,
      Crypto.X86_64.FieldReplay.loaded r.bytes (r.address (doubleBase base)) t := by
    intro r
    exact loaded_from_cells (image.loaded r) (image.extent r)
      (fun addr hit => call_frame base s live work.valid addr (fun slot => image.outside r addr hit (slotInside addr slot)))
  have poolFrame (op : Crypto.BlsG1Double.Operation) (addr : Val)
      (inPool : (Crypto.BlsG1Double.Standard.X86_64.ADX.poolRegion (doubleBase base) op).Contains addr) :
      (byteView t.mem).cells addr = (byteView s.mem).cells addr :=
    call_frame base s live work.valid addr (fun slot => pool.outside op addr inPool (slotInside addr slot))
  have pool' : PoolResources base outer s t :=
    ⟨pool.valid, pool.outside, pool.read,
     fun op => (pool_words_from_cells (pool.valid op) (by cases op <;> first | exact (by decide : 48 ≤ 48) | exact (by decide : 48 ≤ 56)) (poolFrame op)).trans (pool.modulus op),
     (pool_inverse_from_cells (pool.valid .mul) rfl (poolFrame .mul)).trans pool.inverse⟩
  have src := (child_layouts base s live).2.2.1
  have raw : pointValue (byteView t.mem) (Crypto.BlsG1Double.Standard.X86_64.ADX.layout t).source = coordinates p := by
    rw [src]
    refine (Crypto.BlsG1Add.Standard.X86_64.point_agrees _ _ _ (workspace_regions_valid _ work.valid).2.2.2.1 ?_).trans value
    intro a h
    exact call_frame base s live work.valid a (fun slot => (workspace_regions_disjoint _ work.valid).2.2.2.2.2.2.2.1 a ⟨slot,h⟩)
  obtain ⟨c,eq,held⟩ := invocation base outer s live work image code pool' returnPC (canonical_point_coordinates raw)
  refine ⟨c,eq,held,?_⟩
  rw [eq]
  exact raw

#print axioms ready
end Crypto.BlsG1Mul.Standard.X86_64.ADX.DoubleChild
