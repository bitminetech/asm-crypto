import Proofs.BlsEthAggregatePubkeys.RISCVCapture
import Proofs.BlsEthAggregatePubkeys.RISCVFrame
import Proofs.Secp256k1PointMul.RISCVBoundaryGrants

namespace Crypto.BlsEthAggregatePubkeys.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute observations DataGrants)
open Crypto.Poly1305.RISCV64 (savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.Secp256k1.PointMul.RISCV64 (grants_liftPoly)

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

theorem save_grants (s : CPU) (canWrite : ∀ j : Fin 13,
    (Access.write (s.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * j.val)) .double).permitted s.mem = true) :
    DataGrants saveCode s := by
  apply grants_liftPoly
  apply Crypto.Poly1305.RISCV64.data_grants_of_events
  rw [Crypto.Poly1305.RISCV64.caller_enter_data]
  intro access present
  obtain ⟨slot, inside, rfl⟩ := List.mem_map.mp present
  have bounds : ∀ slot ∈ frameSlots, slot.index < 13 := by decide +kernel
  have addr : Crypto.Poly1305.RISCV64.reservedStack s 144 + Crypto.Poly1305.RISCV64.savedOffset 144 slot =
      s.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * slot.index) := by
    unfold Crypto.Poly1305.RISCV64.savedOffset
    rw [BitVec.ofNat_add]
    change s.reg 2#5 - 256#64 + (144#64 + BitVec.ofNat 64 (8 * slot.index)) = _
    bv_omega
  rw [addr]
  exact canWrite ⟨slot.index, bounds _ inside⟩

theorem capture_prologue_explicit :
    saveCode = scalar (.addi 2 2 (-256#64)) 2 ::
      frameSlots.map (fun slot => scalar (.store .double slot.register 2 (savedOffset 144 slot))
        (if (savedOffset 144 slot).toNat < 512 then 2 else 4)) := by decide +kernel

theorem capture_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    observations (saveCode) s ++ observations pointers (execute (saveCode) s) =
      observations (saveCode) t ++ observations pointers (execute (saveCode) t) := by
  have stack : s.regs[2] = t.regs[2] := sp
  simp (config := {decide := true}) [capture_prologue_explicit, frameSlots, savedOffset,
    pointers, execute, observations, Op.accesses, Op.step, scalar, Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.accesses, Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.write, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.reg,
    pc, stack]

end Crypto.BlsEthAggregatePubkeys.RISCV64
