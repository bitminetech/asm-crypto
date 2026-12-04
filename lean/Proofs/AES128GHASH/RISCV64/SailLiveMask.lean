import Proofs.AES128GHASH.RISCV64.Inner
import Models.RISCV64SailDecodeProof
import Proofs.RISCV64.SailChunkFetch
import Proofs.RISCV64.SailExtensions

namespace AES128GHASH.RV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Crypto.RISCV64 (CPU Addr Memory)
open Crypto.RISCV64.SailPort

def maskAST : instruction := .Make_instruction_S (.SHIFTIOP (63#6, .Regidx 14#5, .Regidx 30#5, .SRAI))

private theorem pause_decoder_enabled (s : RegisterMachine) :
    (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
  simp only [currentlyEnabled, hartSupports, run_pure]

private theorem from_register_bits (word : BitVec 5) (s : RegisterMachine) :
    (encdec_reg_backwards word).run s =
      .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 10000000 in
theorem run_mask_decoder (s : Machine)
    (priv : s.regs.get? .cur_privilege = some .Machine)
    (sec : s.regs.get? .mseccfg = some 0) :
    (encdec_backwards 0x43f75f13#32).run s = .ok maskAST s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    pause_decoder_enabled, from_register_bits, run_currentlyEnabled_zicfilp s priv sec, if_false, if_true]
  rfl

theorem linked_mask_decode (m : Machine) (s : CPU)
    (priv : m.regs.get? .cur_privilege = some .Machine)
    (sec : m.regs.get? .mseccfg = some 0)
    (loaded : ∀ j < maskBytes.size,
      s.mem.read8 (s.pc + BitVec.ofNat 64 j) = maskBytes[j]!.toBitVec) :
    decodeFetched m (instructionBits s.mem s.pc) = some (4, .ok maskAST m) := by
  refine decodeFetched_of_chunk loaded ?_
  change (some (4, (encdec_backwards 0x43f75f13#32).run m)) = _
  rw [run_mask_decoder m priv sec]

theorem mask_retires (m : Machine) (s : CPU) (view : StateAgrees m s) :
    RetiresTo m 4 maskAST (execMask s) :=
  retireGpr_to m s view 4 _ 30#5 _ (run_SHIFTIOP _ s (view.regs.next _) 30#5 14#5 63#6 .SRAI)

#print axioms linked_mask_decode
#print axioms mask_retires
end AES128GHASH.RV64
