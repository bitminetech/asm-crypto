import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVDigestArgs
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 30000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Instruction reg_advance reg_put pc_advance reg_zero)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.Kzg.FrInverse.RISCV64 (run)

open Crypto.Baseline (Address Region Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.RISCV64.Linked (Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.RISCV64 (MemorySchedule)
open Crypto.RISCV64.SailPort

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Baseline (AccessEvent EnvironmentAccess)
open Crypto.KzgValidateG1.RISCV64 (Event)

variable {base : Address} {s u v w : CPU} {b : Buffers} {q : Request}
    {fixed : Region → Prop} {stk : Region} {j : Iteration} {k : Nat}
variable {r d : Runtime base b q fixed} {tick : Nat} {es : Trace}

open Crypto.Reference.KzgCellIndices (check)
variable {x y z t : Point}

open Iteration (Record record)
variable {f g : Record} {n m ta tb : Nat}

variable {entries : Array CellChallenge.Entry}
open Crypto.RISCV64 (Access Width memoryEvent)
open Crypto.X25519.Invert.RISCV64 (observations DataGrants)

namespace DigestArgs

def events (pc _sp : Address) (b : Buffers) (q : Request) : Trace :=
  [[.fetch (pc) 2],
   [.fetch (pc+2#64) 2],
   [.fetch (pc+4#64) 4],
   [.fetch (pc+8#64) 4],
   [.fetch (pc+12#64) 4],
   [.fetch (pc+16#64) 2],
   [.fetch (pc+18#64) 4],
   [.fetch (pc+22#64) 4,.read (b.request.base) .double],
   [.fetch (pc+26#64) 4,.read (b.request.base+16#64) .double],
   [.fetch (pc+30#64) 4],
   [.fetch (pc+34#64) 4],
   [.fetch (pc+38#64) 2],
   [.fetch (pc+40#64) 4],
   [.fetch (pc+44#64) 4],
   [.fetch (pc+48#64) 2],
   [.fetch (pc+50#64) 4],
   [.fetch (pc+54#64) 4,.write ((b.work q.m q.n).base) .double]]

theorem observed (h : Working s b q q.m) :
    Block.hashArgs.trace s = events s.pc (s.reg 2#5) b q := by
  have place := h.dest
  have count := h.m
  have work := b.shifted_work q.m q.n
  rw [BitVec.add_assoc] at work
  rw [Block.trace,Block.code,hashArgs_bytes]
  simp (config := {decide := true}) [events,hashArgsOps,observations,Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.accesses,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses,Crypto.X25519.Invert.RISCV64.scalar,Op.step,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.Poly1305.RISCV64.scalar,Instruction.step,
    reg_advance,pc_advance,reg_put,
    show s.reg 0#5 = 0 from reg_zero s,BitVec.add_assoc,place,count,work]

#print axioms observed
end DigestArgs
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
