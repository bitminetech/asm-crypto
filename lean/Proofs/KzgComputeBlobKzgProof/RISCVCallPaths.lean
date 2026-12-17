import Proofs.KzgComputeBlobKzgProof.RISCVEdges
import Proofs.KzgComputeBlobKzgProof.RISCVArguments
import Proofs.KzgComputeBlobKzgProof.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeBlobKzgProof.RISCV64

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

def openingTrace (base : Addr) : Trace := [[.fetch (base + 118#64) 2], [.fetch (base + 120#64) 2], [.fetch (base + 122#64) 2], [.fetch (base + 124#64) 4], [.fetch (base + 128#64) 4], [.fetch (base + 132#64) 4], [.fetch (base + 136#64) 4]]

theorem opening_trace (pc : u.pc = base + 118#64) : observations openingFragment u = openingTrace base := by
  change [[Access.fetch (u.pc) 2], [Access.fetch (u.pc + 2#64) 2], [Access.fetch (u.pc + 2#64 + 2#64) 2], [Access.fetch (u.pc + 2#64 + 2#64 + 2#64) 4], [Access.fetch (u.pc + 2#64 + 2#64 + 2#64 + 4#64) 4], [Access.fetch (u.pc + 2#64 + 2#64 + 2#64 + 4#64 + 4#64) 4], [Access.fetch (u.pc + 2#64 + 2#64 + 2#64 + 4#64 + 4#64 + 4#64) 4]] = _
  simp only [pc,BitVec.add_assoc]
  rfl

theorem opening_path (h : Intact c u) (pc : u.pc = base + 118#64) :
    Replay (images base) u (openingTrace base) (runCode (prepareOpening ++ [openingCall]) u) ∧
    Allowed rom base s size (openingTrace base) := by
  constructor
  · obtain ⟨loaded,rights⟩ := c.reload (u := u) h.code
    have steps : execute openingFragment u = runCode (prepareOpening ++ [openingCall]) u := by rw [lifted_execute,opening_lift]
    rw [← opening_trace pc,← steps]
    exact fragment_replay (r := ()) (opening_checked base) pc loaded rights ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  · intro e mem b hb
    simp only [openingTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> obtain rfl := List.mem_singleton.mp hb
    · exact c.wrapper_fetch 118 2 (by decide +kernel)
    · exact c.wrapper_fetch 120 2 (by decide +kernel)
    · exact c.wrapper_fetch 122 2 (by decide +kernel)
    · exact c.wrapper_fetch 124 4 (by decide +kernel)
    · exact c.wrapper_fetch 128 4 (by decide +kernel)
    · exact c.wrapper_fetch 132 4 (by decide +kernel)
    · exact c.wrapper_fetch 136 4 (by decide +kernel)

#print axioms opening_path

def compressTrace (base : Addr) : Trace := [[.fetch (base + 140#64) 4], [.fetch (base + 144#64) 2], [.fetch (base + 146#64) 4]]

theorem compress_trace (pc : u.pc = base + 140#64) : observations compressFragment u = compressTrace base := by
  change [[Access.fetch (u.pc) 4], [Access.fetch (u.pc + 4#64) 2], [Access.fetch (u.pc + 4#64 + 2#64) 4]] = _
  simp only [pc,BitVec.add_assoc]
  rfl

theorem compress_path (h : Intact c u) (pc : u.pc = base + 140#64) :
    Replay (images base) u (compressTrace base) (runCode (prepareCompress ++ [compressCall]) u) ∧
    Allowed rom base s size (compressTrace base) := by
  constructor
  · obtain ⟨loaded,rights⟩ := c.reload (u := u) h.code
    have steps : execute compressFragment u = runCode (prepareCompress ++ [compressCall]) u := by rw [lifted_execute,compress_lift]
    rw [← compress_trace pc,← steps]
    exact fragment_replay (r := ()) (compress_checked base) pc loaded rights ⟨rfl,rfl,rfl,trivial⟩
  · intro e mem b hb
    simp only [compressTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl <;> obtain rfl := List.mem_singleton.mp hb
    · exact c.wrapper_fetch 140 4 (by decide +kernel)
    · exact c.wrapper_fetch 144 2 (by decide +kernel)
    · exact c.wrapper_fetch 146 4 (by decide +kernel)

#print axioms compress_path


end Crypto.Kzg.ComputeBlobKzgProof.RISCV64
