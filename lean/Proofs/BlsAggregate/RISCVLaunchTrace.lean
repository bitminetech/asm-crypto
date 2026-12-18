import Proofs.BlsAggregate.RISCVGate
import Proofs.BlsAggregate.RISCVLaunch
namespace Crypto.BlsAggregate.RISCV64

set_option maxRecDepth 18000
set_option maxHeartbeats 3400000
open Crypto.RISCV64 (CPU Addr)
open Crypto.AES128CTR.RISCV64 (Op observations)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

theorem gate_events (s t : CPU) (pc : s.pc = t.pc) :
    observations gate s = observations gate t := by
  rw [gate_bytes]
  change [[Crypto.RISCV64.Access.fetch s.pc 2]] = [[Crypto.RISCV64.Access.fetch t.pc 2]]
  rw [pc]

theorem parse_public (s t : CPU) (pc : s.pc = t.pc) :
    parseTrace s = parseTrace t ∧ (parseTrace s).length = 3 := by
  simp (config := {decide := true}) [parseTrace,parseArgs_bytes,Child.events,callAt,execute,
    observations,Op.accesses,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,pc]

theorem add_public (s t : CPU) (pc : s.pc = t.pc) :
    addTrace s = addTrace t ∧ (addTrace s).length = 4 := by
  simp (config := {decide := true}) [addTrace,addArgs_bytes,Child.events,callAt,execute,
    observations,Op.accesses,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,pc]

theorem compress_public (s t : CPU) (pc : s.pc = t.pc) :
    compressTrace s = compressTrace t ∧ (compressTrace s).length = 3 := by
  simp (config := {decide := true}) [compressTrace,compressArgs_bytes,Child.events,callAt,execute,
    observations,Op.accesses,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,pc]

#print axioms gate_events
#print axioms parse_public
#print axioms add_public
#print axioms compress_public

end Crypto.BlsAggregate.RISCV64
