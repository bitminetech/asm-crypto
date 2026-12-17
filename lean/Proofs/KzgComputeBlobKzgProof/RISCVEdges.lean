import Proofs.KzgComputeBlobKzgProof.RISCVStart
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

theorem Intact.code (h : Intact c u) (p : Addr) (hit : fixedRegion base s p) :
    u.mem.cells p = s.mem.cells p := h.shared p (.inr (.inr (.inr ⟨_,.inl rfl,hit⟩)))

def tiny := shortCode.take 1
def tinyFragment := tiny.filterMap projectWrapper
theorem tiny_checked (base : Addr) :
    Crypto.RISCV64.Linked.checkFragment (images base) () 182 tinyFragment = true := by
  change Crypto.RISCV64.Linked.checkFragment (images 0) () 182 tinyFragment = true
  decide +kernel
theorem tiny_lift : tinyFragment.map Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.Op.core = tiny := by decide +kernel

def reject := invalidCode.take 1
def rejectFragment := reject.filterMap projectWrapper
theorem reject_checked (base : Addr) :
    Crypto.RISCV64.Linked.checkFragment (images base) () 214 rejectFragment = true := by
  change Crypto.RISCV64.Linked.checkFragment (images 0) () 214 rejectFragment = true
  decide +kernel
theorem reject_lift : rejectFragment.map Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.Op.core = reject := by decide +kernel

def parseTrace (base : Addr) : Trace := [[.fetch (base + 74#64) 2], [.fetch (base + 76#64) 2], [.fetch (base + 78#64) 4], [.fetch (base + 82#64) 4], [.fetch (base + 86#64) 4]]

theorem parse_trace (pc : u.pc = base + 74#64) : observations parseFragment u = parseTrace base := by
  change [[Access.fetch u.pc 2], [Access.fetch (u.pc + 2#64) 2],
    [Access.fetch (u.pc + 2#64 + 2#64) 4], [Access.fetch (u.pc + 2#64 + 2#64 + 4#64) 4],
    [Access.fetch (u.pc + 2#64 + 2#64 + 4#64 + 4#64) 4]] = _
  simp only [pc,BitVec.add_assoc]
  rfl

theorem parse_path (h : Intact c u) (pc : u.pc = base + 74#64) :
    Replay (images base) u (parseTrace base) (runCode (prepareParse ++ [parseCall]) u) ∧
    Allowed rom base s size (parseTrace base) := by
  constructor
  · obtain ⟨loaded,rights⟩ := c.reload (u := u) h.code
    have steps : execute parseFragment u = runCode (prepareParse ++ [parseCall]) u := by rw [lifted_execute,parse_lift]
    rw [← parse_trace pc,← steps]
    exact fragment_replay (r := ()) (parse_checked base) pc loaded rights ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩
  · intro e mem b hb
    simp only [parseTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl <;> obtain rfl := List.mem_singleton.mp hb
    · exact c.wrapper_fetch 74 2 (by decide +kernel)
    · exact c.wrapper_fetch 76 2 (by decide +kernel)
    · exact c.wrapper_fetch 78 4 (by decide +kernel)
    · exact c.wrapper_fetch 82 4 (by decide +kernel)
    · exact c.wrapper_fetch 86 4 (by decide +kernel)

def statusTrace (base : Addr) : Trace := [[.fetch (base + 90#64) 2]]

theorem status_trace (pc : u.pc = base + 90#64) : observations statusFragment u = statusTrace base := by
  change [[Access.fetch (u.pc) 2]] = _
  simp only [pc,BitVec.add_assoc]
  rfl

theorem status_path (h : Intact c u) (pc : u.pc = base + 90#64) :
    Replay (images base) u (statusTrace base) (runCode [statusBranch] u) ∧
    Allowed rom base s size (statusTrace base) := by
  constructor
  · obtain ⟨loaded,rights⟩ := c.reload (u := u) h.code
    have steps : execute statusFragment u = runCode [statusBranch] u := by rw [lifted_execute,status_lift]
    rw [← status_trace pc,← steps]
    exact fragment_replay (r := ()) (status_checked base) pc loaded rights ⟨rfl, trivial⟩
  · intro e mem b hb
    simp only [statusTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl <;> obtain rfl := List.mem_singleton.mp hb
    · exact c.wrapper_fetch 90 2 (by decide +kernel)

def successTrace (base : Addr) : Trace := [[.fetch (base + 150#64) 2]]

theorem success_trace (pc : u.pc = base + 150#64) : observations successFragment u = successTrace base := by
  change [[Access.fetch (u.pc) 2]] = _
  simp only [pc,BitVec.add_assoc]
  rfl

theorem success_path (h : Intact c u) (pc : u.pc = base + 150#64) :
    Replay (images base) u (successTrace base) (runCode success u) ∧
    Allowed rom base s size (successTrace base) := by
  constructor
  · obtain ⟨loaded,rights⟩ := c.reload (u := u) h.code
    have steps : execute successFragment u = runCode success u := by rw [lifted_execute,success_lift]
    rw [← success_trace pc,← steps]
    exact fragment_replay (r := ()) (success_checked base) pc loaded rights ⟨rfl, trivial⟩
  · intro e mem b hb
    simp only [successTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl <;> obtain rfl := List.mem_singleton.mp hb
    · exact c.wrapper_fetch 150 2 (by decide +kernel)

def tinyTrace (base : Addr) : Trace := [[.fetch (base + 182#64) 2]]

theorem tiny_trace (pc : u.pc = base + 182#64) : observations tinyFragment u = tinyTrace base := by
  change [[Access.fetch (u.pc) 2]] = _
  simp only [pc,BitVec.add_assoc]
  rfl

theorem tiny_path (h : Intact c u) (pc : u.pc = base + 182#64) :
    Replay (images base) u (tinyTrace base) (runCode tiny u) ∧
    Allowed rom base s size (tinyTrace base) := by
  constructor
  · obtain ⟨loaded,rights⟩ := c.reload (u := u) h.code
    have steps : execute tinyFragment u = runCode tiny u := by rw [lifted_execute,tiny_lift]
    rw [← tiny_trace pc,← steps]
    exact fragment_replay (r := ()) (tiny_checked base) pc loaded rights ⟨rfl, trivial⟩
  · intro e mem b hb
    simp only [tinyTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl <;> obtain rfl := List.mem_singleton.mp hb
    · exact c.wrapper_fetch 182 2 (by decide +kernel)

def rejectTrace (base : Addr) : Trace := [[.fetch (base + 214#64) 2]]

theorem reject_trace (pc : u.pc = base + 214#64) : observations rejectFragment u = rejectTrace base := by
  change [[Access.fetch (u.pc) 2]] = _
  simp only [pc,BitVec.add_assoc]
  rfl

theorem reject_path (h : Intact c u) (pc : u.pc = base + 214#64) :
    Replay (images base) u (rejectTrace base) (runCode reject u) ∧
    Allowed rom base s size (rejectTrace base) := by
  constructor
  · obtain ⟨loaded,rights⟩ := c.reload (u := u) h.code
    have steps : execute rejectFragment u = runCode reject u := by rw [lifted_execute,reject_lift]
    rw [← reject_trace pc,← steps]
    exact fragment_replay (r := ()) (reject_checked base) pc loaded rights ⟨rfl, trivial⟩
  · intro e mem b hb
    simp only [rejectTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl <;> obtain rfl := List.mem_singleton.mp hb
    · exact c.wrapper_fetch 214 2 (by decide +kernel)

#print axioms status_path

end Crypto.Kzg.ComputeBlobKzgProof.RISCV64
