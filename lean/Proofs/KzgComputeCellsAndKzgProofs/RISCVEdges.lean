import Proofs.KzgComputeCellsAndKzgProofs.RISCVStart
import Proofs.KzgComputeCellsAndKzgProofs.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCellsAndKzgProofs.RISCV64

variable {rom : Crypto.Baseline.Region → Prop}
open Crypto.Kzg.ComputeCells (Delegated stack_child stack_separate)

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
    u.mem.cells p = s.mem.cells p := h.shared p (.inr (.inr ⟨_,.inl rfl,hit⟩))

def tiny := shortCode.take 1
def tinyFragment := tiny.filterMap projectWrapper
theorem tiny_checked (base : Addr) :
    Crypto.RISCV64.Linked.checkFragment (images base) () 138 tinyFragment = true := by
  change Crypto.RISCV64.Linked.checkFragment (images 0) () 138 tinyFragment = true
  decide +kernel
theorem tiny_lift : tinyFragment.map Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.Op.core = tiny := by decide +kernel

def parseTrace (base : Addr) : Trace := [[.fetch (base + 50#64) 4], [.fetch (base + 54#64) 2], [.fetch (base + 56#64) 2], [.fetch (base + 58#64) 4], [.fetch (base + 62#64) 4], [.fetch (base + 66#64) 4]]

theorem parse_trace (pc : u.pc = base + 50#64) : observations parseFragment u = parseTrace base := by
  change [[Access.fetch (u.pc) 4], [Access.fetch (u.pc + 4#64) 2], [Access.fetch (u.pc + 4#64 + 2#64) 2], [Access.fetch (u.pc + 4#64 + 2#64 + 2#64) 4], [Access.fetch (u.pc + 4#64 + 2#64 + 2#64 + 4#64) 4], [Access.fetch (u.pc + 4#64 + 2#64 + 2#64 + 4#64 + 4#64) 4]] = _
  simp only [pc,BitVec.add_assoc]
  rfl

theorem parse_path (h : Intact c u) (pc : u.pc = base + 50#64) :
    Replay (images base) u (parseTrace base) (runCode (prepareParse ++ [parseCall]) u) ∧
    Allowed rom base s size (parseTrace base) := by
  constructor
  · obtain ⟨loaded,rights⟩ := c.reload (u := u) h.code
    have steps : execute parseFragment u = runCode (prepareParse ++ [parseCall]) u := by rw [lifted_execute,parse_lift]
    rw [← parse_trace pc,← steps]
    exact fragment_replay (r := ()) (parse_checked base) pc loaded rights ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
  · intro e mem b hb
    simp only [parseTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> obtain rfl := List.mem_singleton.mp hb
    · exact c.wrapper_fetch 50 4 (by decide +kernel)
    · exact c.wrapper_fetch 54 2 (by decide +kernel)
    · exact c.wrapper_fetch 56 2 (by decide +kernel)
    · exact c.wrapper_fetch 58 4 (by decide +kernel)
    · exact c.wrapper_fetch 62 4 (by decide +kernel)
    · exact c.wrapper_fetch 66 4 (by decide +kernel)

def coeffTrace (base : Addr) : Trace := [[.fetch (base + 72#64) 2], [.fetch (base + 74#64) 4], [.fetch (base + 78#64) 4], [.fetch (base + 82#64) 4]]

theorem coeff_trace (pc : u.pc = base + 72#64) : observations coeffFragment u = coeffTrace base := by
  change [[Access.fetch (u.pc) 2], [Access.fetch (u.pc + 2#64) 4], [Access.fetch (u.pc + 2#64 + 4#64) 4], [Access.fetch (u.pc + 2#64 + 4#64 + 4#64) 4]] = _
  simp only [pc,BitVec.add_assoc]
  rfl

theorem coeff_path (h : Intact c u) (pc : u.pc = base + 72#64) :
    Replay (images base) u (coeffTrace base) (runCode (prepareCoeff ++ [coeffCall]) u) ∧
    Allowed rom base s size (coeffTrace base) := by
  constructor
  · obtain ⟨loaded,rights⟩ := c.reload (u := u) h.code
    have steps : execute coeffFragment u = runCode (prepareCoeff ++ [coeffCall]) u := by rw [lifted_execute,coeff_lift]
    rw [← coeff_trace pc,← steps]
    exact fragment_replay (r := ()) (coeff_checked base) pc loaded rights ⟨rfl, rfl, rfl, rfl, trivial⟩
  · intro e mem b hb
    simp only [coeffTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;> obtain rfl := List.mem_singleton.mp hb
    · exact c.wrapper_fetch 72 2 (by decide +kernel)
    · exact c.wrapper_fetch 74 4 (by decide +kernel)
    · exact c.wrapper_fetch 78 4 (by decide +kernel)
    · exact c.wrapper_fetch 82 4 (by decide +kernel)

def fk20Trace (base : Addr) : Trace := [[.fetch (base + 86#64) 2], [.fetch (base + 88#64) 2], [.fetch (base + 90#64) 4], [.fetch (base + 94#64) 4], [.fetch (base + 98#64) 2], [.fetch (base + 100#64) 2], [.fetch (base + 102#64) 4]]

theorem fk20_trace (pc : u.pc = base + 86#64) : observations fk20Fragment u = fk20Trace base := by
  change [[Access.fetch (u.pc) 2], [Access.fetch (u.pc + 2#64) 2], [Access.fetch (u.pc + 2#64 + 2#64) 4], [Access.fetch (u.pc + 2#64 + 2#64 + 4#64) 4], [Access.fetch (u.pc + 2#64 + 2#64 + 4#64 + 4#64) 2], [Access.fetch (u.pc + 2#64 + 2#64 + 4#64 + 4#64 + 2#64) 2], [Access.fetch (u.pc + 2#64 + 2#64 + 4#64 + 4#64 + 2#64 + 2#64) 4]] = _
  simp only [pc,BitVec.add_assoc]
  rfl

theorem fk20_path (h : Intact c u) (pc : u.pc = base + 86#64) :
    Replay (images base) u (fk20Trace base) (runCode (prepareFk20 ++ [fk20Call]) u) ∧
    Allowed rom base s size (fk20Trace base) := by
  constructor
  · obtain ⟨loaded,rights⟩ := c.reload (u := u) h.code
    have steps : execute fk20Fragment u = runCode (prepareFk20 ++ [fk20Call]) u := by rw [lifted_execute,fk20_lift]
    rw [← fk20_trace pc,← steps]
    exact fragment_replay (r := ()) (fk20_checked base) pc loaded rights ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
  · intro e mem b hb
    simp only [fk20Trace,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> obtain rfl := List.mem_singleton.mp hb
    · exact c.wrapper_fetch 86 2 (by decide +kernel)
    · exact c.wrapper_fetch 88 2 (by decide +kernel)
    · exact c.wrapper_fetch 90 4 (by decide +kernel)
    · exact c.wrapper_fetch 94 4 (by decide +kernel)
    · exact c.wrapper_fetch 98 2 (by decide +kernel)
    · exact c.wrapper_fetch 100 2 (by decide +kernel)
    · exact c.wrapper_fetch 102 4 (by decide +kernel)

def statusTrace (base : Addr) : Trace := [[.fetch (base + 70#64) 2]]

theorem status_trace (pc : u.pc = base + 70#64) : observations statusFragment u = statusTrace base := by
  change [[Access.fetch (u.pc) 2]] = _
  simp only [pc,BitVec.add_assoc]
  rfl

theorem status_path (h : Intact c u) (pc : u.pc = base + 70#64) :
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
    · exact c.wrapper_fetch 70 2 (by decide +kernel)

def successTrace (base : Addr) : Trace := [[.fetch (base + 106#64) 2]]

theorem success_trace (pc : u.pc = base + 106#64) : observations successFragment u = successTrace base := by
  change [[Access.fetch (u.pc) 2]] = _
  simp only [pc,BitVec.add_assoc]
  rfl

theorem success_path (h : Intact c u) (pc : u.pc = base + 106#64) :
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
    · exact c.wrapper_fetch 106 2 (by decide +kernel)

def tinyTrace (base : Addr) : Trace := [[.fetch (base + 138#64) 2]]

theorem tiny_trace (pc : u.pc = base + 138#64) : observations tinyFragment u = tinyTrace base := by
  change [[Access.fetch (u.pc) 2]] = _
  simp only [pc,BitVec.add_assoc]
  rfl

theorem tiny_path (h : Intact c u) (pc : u.pc = base + 138#64) :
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
    · exact c.wrapper_fetch 138 2 (by decide +kernel)

#print axioms fk20_path

end Crypto.Kzg.ComputeCellsAndKzgProofs.RISCV64
