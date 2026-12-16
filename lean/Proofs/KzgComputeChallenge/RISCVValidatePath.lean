import Proofs.KzgComputeChallenge.RISCVValidateArgs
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

def validateTrace (base : Addr) : Trace :=
  [[.fetch (base + 70#64) 2],[.fetch (base + 72#64) 4],[.fetch (base + 76#64) 4],[.fetch (base + 80#64) 4]]

theorem validate_trace (pc : u.pc = base + 70#64) : observations validateFragment u = validateTrace base := by
  change [[Access.fetch u.pc 2],[Access.fetch (u.pc + 2#64) 4],
    [Access.fetch (u.pc + 2#64 + 4#64) 4],[Access.fetch (u.pc + 2#64 + 4#64 + 4#64) 4]] = _
  simp only [pc,BitVec.add_assoc]
  rfl

theorem validate_path (h : Intact c u) (pc : u.pc = base + 70#64) :
    Replay (images base) u (validateTrace base) (runCode (prepareValidate ++ [validateCall]) u) ∧
    Allowed rom base s size (validateTrace base) := by
  constructor
  · obtain ⟨loaded,rights⟩ := c.reload (u := u) h.code
    have steps : execute validateFragment u = runCode (prepareValidate ++ [validateCall]) u := by rw [lifted_execute,validate_lift]
    rw [← validate_trace pc,← steps]
    exact fragment_replay (r := ()) (validate_checked base) pc loaded rights ⟨rfl, rfl, rfl, rfl, trivial⟩
  · intro e mem b hb
    simp only [validateTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;> obtain rfl := List.mem_singleton.mp hb
    · exact c.wrapper_fetch 70 2 (by decide +kernel)
    · exact c.wrapper_fetch 72 4 (by decide +kernel)
    · exact c.wrapper_fetch 76 4 (by decide +kernel)
    · exact c.wrapper_fetch 80 4 (by decide +kernel)

end Crypto.Kzg.ComputeChallenge.RISCV64
