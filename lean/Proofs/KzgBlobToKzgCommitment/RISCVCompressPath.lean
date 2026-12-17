import Proofs.KzgBlobToKzgCommitment.RISCVEdges
import Proofs.KzgBlobToKzgCommitment.RISCVArguments
import Proofs.KzgBlobToKzgCommitment.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.BlobToKzgCommitment.RISCV64

variable {rom : Crypto.Baseline.Region → Prop}

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.RISCV64 (Access memoryEvent)
open Crypto.RISCV64.Linked (Replay fragment_replay)
open Crypto.X25519.Invert.RISCV64 (observations execute)
open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (runCode)
variable {base : Addr} {s u : CPU} {size : Nat} {c : Invocation rom base s size}

def compressTrace (base : Addr) : Trace := [[.fetch (base + 124#64) 2], [.fetch (base + 126#64) 2], [.fetch (base + 128#64) 4]]

theorem compress_trace (pc : u.pc = base + 124#64) : observations compressFragment u = compressTrace base := by
  change [[Access.fetch u.pc 2], [Access.fetch (u.pc + 2#64) 2], [Access.fetch (u.pc + 2#64 + 2#64) 4]] = _
  simp only [pc,BitVec.add_assoc]
  rfl

theorem compress_path (h : Intact c u) (pc : u.pc = base + 124#64) :
    Replay (images base) u (compressTrace base) (runCode (prepareCompress ++ [compressCall]) u) ∧
    Allowed rom base s size (compressTrace base) := by
  constructor
  · obtain ⟨loaded,rights⟩ := c.reload (u := u) h.code
    have steps : execute compressFragment u = runCode (prepareCompress ++ [compressCall]) u := by rw [lifted_execute,compress_lift]
    rw [← compress_trace pc,← steps]
    exact fragment_replay (r := ()) (compress_checked base) pc loaded rights ⟨rfl, rfl, rfl, trivial⟩
  · intro e mem b hb
    simp only [compressTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl <;> obtain rfl := List.mem_singleton.mp hb
    · exact c.wrapper_fetch 124 2 (by decide +kernel)
    · exact c.wrapper_fetch 126 2 (by decide +kernel)
    · exact c.wrapper_fetch 128 4 (by decide +kernel)

#print axioms compress_path
end Crypto.Kzg.BlobToKzgCommitment.RISCV64
