import Proofs.BlsAggregateKeys.RISCVLaunch
namespace Crypto.BlsAggregateKeys.RISCV64

set_option maxRecDepth 18000
set_option maxHeartbeats 3400000
open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Invert.RISCV64 (execute observations)
open Crypto.RISCV64.Linked (Replay Loaded fragment_replay)

open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.BlsG1Mul.Standard.RISCV64 (linkedCall)

theorem gate_events (s t : CPU) (pc : s.pc = t.pc) :
    observations gate s = observations gate t := by
  rw [gate_bytes]
  change [[Crypto.RISCV64.Access.fetch s.pc 2]] = [[Crypto.RISCV64.Access.fetch t.pc 2]]
  rw [pc]

theorem validate_public (s t : CPU) (pc : s.pc = t.pc) :
    validateTrace s = validateTrace t ∧ (validateTrace s).length = 3 := by
  simp (config := {decide := true}) [validateTrace,validateArgs_bytes,Child.events,linkedCall,execute,
    observations,Op.accesses,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,pc]

theorem add_public (s t : CPU) (pc : s.pc = t.pc) :
    addTrace s = addTrace t ∧ (addTrace s).length = 4 := by
  simp (config := {decide := true}) [addTrace,addArgs_bytes,Child.events,linkedCall,execute,
    observations,Op.accesses,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,pc]

end Crypto.BlsAggregateKeys.RISCV64
