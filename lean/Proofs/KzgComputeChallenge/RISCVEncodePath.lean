import Proofs.KzgComputeChallenge.RISCVEncodeArgs
import Proofs.KzgComputeChallenge.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeChallenge.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Crypto.Baseline.Region → Prop}

open Crypto.RISCV64 (Access memoryEvent)
open Crypto.RISCV64.Linked (Replay fragment_replay)
open Crypto.X25519.Invert.RISCV64 (observations execute)
open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (runCode)
variable {base : Addr} {s u : CPU} {size : Nat} {c : Invocation rom base s size}

def encodeTrace (base : Addr) : Trace :=
  [[.fetch (base + 130#64) 4],[.fetch (base + 134#64) 4],[.fetch (base + 138#64) 4],
   [.fetch (base + 142#64) 2],[.fetch (base + 144#64) 4]]

theorem encode_trace (pc : u.pc = base + 130#64) : observations encodeFragment u = encodeTrace base := by
  change [[Access.fetch u.pc 4],[Access.fetch (u.pc + 4#64) 4],
    [Access.fetch (u.pc + 4#64 + 4#64) 4],[Access.fetch (u.pc + 4#64 + 4#64 + 4#64) 2],
    [Access.fetch (u.pc + 4#64 + 4#64 + 4#64 + 2#64) 4]] = _
  simp only [pc,BitVec.add_assoc]
  rfl

theorem encode_path (h : Intact c u) (pc : u.pc = base + 130#64) :
    Replay (images base) u (encodeTrace base) (runCode (prepareEncode ++ [encodeCall]) u) ∧
    Allowed rom base s size (encodeTrace base) := by
  constructor
  · obtain ⟨loaded,rights⟩ := c.reload (u := u) h.code
    have steps : execute encodeFragment u = runCode (prepareEncode ++ [encodeCall]) u := by rw [lifted_execute,encode_lift]
    rw [← encode_trace pc,← steps]
    exact fragment_replay (r := ()) (encode_checked base) pc loaded rights ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩
  · intro e mem b hb
    simp only [encodeTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl <;> obtain rfl := List.mem_singleton.mp hb
    · exact c.wrapper_fetch 130 4 (by decide +kernel)
    · exact c.wrapper_fetch 134 4 (by decide +kernel)
    · exact c.wrapper_fetch 138 4 (by decide +kernel)
    · exact c.wrapper_fetch 142 2 (by decide +kernel)
    · exact c.wrapper_fetch 144 4 (by decide +kernel)

end Crypto.Kzg.ComputeChallenge.RISCV64
