import Proofs.KzgComputeCells.RISCVStart
import Proofs.KzgComputeCells.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCells.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.RISCV64 (Access memoryEvent)
open Crypto.RISCV64.Linked (Replay fragment_replay)
open Crypto.X25519.Invert.RISCV64 (observations execute)
open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (runCode)
variable {base : Addr} {s u : CPU} {size : Nat} {c : Invocation base s size}

theorem Intact.code (h : Intact c u) (p : Addr) (hit : fixedRegion base s p) :
    u.mem.cells p = s.mem.cells p := h.shared p (.inr ⟨_,.inl rfl,hit⟩)

def tiny := shortCode.take 1
def tinyFragment := tiny.filterMap projectWrapper
theorem tiny_checked (base : Addr) :
    Crypto.RISCV64.Linked.checkFragment (images base) () 132 tinyFragment = true := by
  change Crypto.RISCV64.Linked.checkFragment (images 0) () 132 tinyFragment = true
  decide +kernel
theorem tiny_lift : tinyFragment.map Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.Op.core = tiny := by decide +kernel

def parseTrace (base : Addr) : Trace := [[.fetch (base + 46#64) 4], [.fetch (base + 50#64) 2], [.fetch (base + 52#64) 2], [.fetch (base + 54#64) 4], [.fetch (base + 58#64) 4], [.fetch (base + 62#64) 4]]

theorem parse_trace (pc : u.pc = base + 46#64) : observations parseFragment u = parseTrace base := by
  change [[Access.fetch (u.pc) 4], [Access.fetch (u.pc + 4#64) 2], [Access.fetch (u.pc + 4#64 + 2#64) 2], [Access.fetch (u.pc + 4#64 + 2#64 + 2#64) 4], [Access.fetch (u.pc + 4#64 + 2#64 + 2#64 + 4#64) 4], [Access.fetch (u.pc + 4#64 + 2#64 + 2#64 + 4#64 + 4#64) 4]] = _
  simp only [pc,BitVec.add_assoc]
  rfl

theorem parse_path (h : Intact c u) (pc : u.pc = base + 46#64) :
    Replay (images base) u (parseTrace base) (runCode (prepareParse ++ [parseCall]) u) ∧
    Allowed base s size (parseTrace base) := by
  constructor
  · obtain ⟨loaded,rights⟩ := c.reload (u := u) h.code
    have steps : execute parseFragment u = runCode (prepareParse ++ [parseCall]) u := by rw [lifted_execute,parse_lift]
    rw [← parse_trace pc,← steps]
    exact fragment_replay (r := ()) (parse_checked base) pc loaded rights ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
  · intro e mem b hb
    simp only [parseTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> obtain rfl := List.mem_singleton.mp hb
    · exact c.wrapper_fetch 46 4 (by decide +kernel)
    · exact c.wrapper_fetch 50 2 (by decide +kernel)
    · exact c.wrapper_fetch 52 2 (by decide +kernel)
    · exact c.wrapper_fetch 54 4 (by decide +kernel)
    · exact c.wrapper_fetch 58 4 (by decide +kernel)
    · exact c.wrapper_fetch 62 4 (by decide +kernel)

def coeffTrace (base : Addr) : Trace := [[.fetch (base + 68#64) 4], [.fetch (base + 72#64) 4], [.fetch (base + 76#64) 2], [.fetch (base + 78#64) 2], [.fetch (base + 80#64) 4]]

theorem coeff_trace (pc : u.pc = base + 68#64) : observations coeffFragment u = coeffTrace base := by
  change [[Access.fetch (u.pc) 4], [Access.fetch (u.pc + 4#64) 4], [Access.fetch (u.pc + 4#64 + 4#64) 2], [Access.fetch (u.pc + 4#64 + 4#64 + 2#64) 2], [Access.fetch (u.pc + 4#64 + 4#64 + 2#64 + 2#64) 4]] = _
  simp only [pc,BitVec.add_assoc]
  rfl

theorem coeff_path (h : Intact c u) (pc : u.pc = base + 68#64) :
    Replay (images base) u (coeffTrace base) (runCode (prepareCoeff ++ [coeffCall]) u) ∧
    Allowed base s size (coeffTrace base) := by
  constructor
  · obtain ⟨loaded,rights⟩ := c.reload (u := u) h.code
    have steps : execute coeffFragment u = runCode (prepareCoeff ++ [coeffCall]) u := by rw [lifted_execute,coeff_lift]
    rw [← coeff_trace pc,← steps]
    exact fragment_replay (r := ()) (coeff_checked base) pc loaded rights ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩
  · intro e mem b hb
    simp only [coeffTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl <;> obtain rfl := List.mem_singleton.mp hb
    · exact c.wrapper_fetch 68 4 (by decide +kernel)
    · exact c.wrapper_fetch 72 4 (by decide +kernel)
    · exact c.wrapper_fetch 76 2 (by decide +kernel)
    · exact c.wrapper_fetch 78 2 (by decide +kernel)
    · exact c.wrapper_fetch 80 4 (by decide +kernel)

def extendTrace (base : Addr) : Trace := [[.fetch (base + 84#64) 2], [.fetch (base + 86#64) 2], [.fetch (base + 88#64) 4], [.fetch (base + 92#64) 2], [.fetch (base + 94#64) 2], [.fetch (base + 96#64) 4]]

theorem extend_trace (pc : u.pc = base + 84#64) : observations extendFragment u = extendTrace base := by
  change [[Access.fetch (u.pc) 2], [Access.fetch (u.pc + 2#64) 2], [Access.fetch (u.pc + 2#64 + 2#64) 4], [Access.fetch (u.pc + 2#64 + 2#64 + 4#64) 2], [Access.fetch (u.pc + 2#64 + 2#64 + 4#64 + 2#64) 2], [Access.fetch (u.pc + 2#64 + 2#64 + 4#64 + 2#64 + 2#64) 4]] = _
  simp only [pc,BitVec.add_assoc]
  rfl

theorem extend_path (h : Intact c u) (pc : u.pc = base + 84#64) :
    Replay (images base) u (extendTrace base) (runCode (prepareExtend ++ [extendCall]) u) ∧
    Allowed base s size (extendTrace base) := by
  constructor
  · obtain ⟨loaded,rights⟩ := c.reload (u := u) h.code
    have steps : execute extendFragment u = runCode (prepareExtend ++ [extendCall]) u := by rw [lifted_execute,extend_lift]
    rw [← extend_trace pc,← steps]
    exact fragment_replay (r := ()) (extend_checked base) pc loaded rights ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
  · intro e mem b hb
    simp only [extendTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> obtain rfl := List.mem_singleton.mp hb
    · exact c.wrapper_fetch 84 2 (by decide +kernel)
    · exact c.wrapper_fetch 86 2 (by decide +kernel)
    · exact c.wrapper_fetch 88 4 (by decide +kernel)
    · exact c.wrapper_fetch 92 2 (by decide +kernel)
    · exact c.wrapper_fetch 94 2 (by decide +kernel)
    · exact c.wrapper_fetch 96 4 (by decide +kernel)

def statusTrace (base : Addr) : Trace := [[.fetch (base + 66#64) 2]]

theorem status_trace (pc : u.pc = base + 66#64) : observations statusFragment u = statusTrace base := by
  change [[Access.fetch (u.pc) 2]] = _
  simp only [pc,BitVec.add_assoc]
  rfl

theorem status_path (h : Intact c u) (pc : u.pc = base + 66#64) :
    Replay (images base) u (statusTrace base) (runCode [statusBranch] u) ∧
    Allowed base s size (statusTrace base) := by
  constructor
  · obtain ⟨loaded,rights⟩ := c.reload (u := u) h.code
    have steps : execute statusFragment u = runCode [statusBranch] u := by rw [lifted_execute,status_lift]
    rw [← status_trace pc,← steps]
    exact fragment_replay (r := ()) (status_checked base) pc loaded rights ⟨rfl, trivial⟩
  · intro e mem b hb
    simp only [statusTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl <;> obtain rfl := List.mem_singleton.mp hb
    · exact c.wrapper_fetch 66 2 (by decide +kernel)

def successTrace (base : Addr) : Trace := [[.fetch (base + 100#64) 2]]

theorem success_trace (pc : u.pc = base + 100#64) : observations successFragment u = successTrace base := by
  change [[Access.fetch (u.pc) 2]] = _
  simp only [pc,BitVec.add_assoc]
  rfl

theorem success_path (h : Intact c u) (pc : u.pc = base + 100#64) :
    Replay (images base) u (successTrace base) (runCode success u) ∧
    Allowed base s size (successTrace base) := by
  constructor
  · obtain ⟨loaded,rights⟩ := c.reload (u := u) h.code
    have steps : execute successFragment u = runCode success u := by rw [lifted_execute,success_lift]
    rw [← success_trace pc,← steps]
    exact fragment_replay (r := ()) (success_checked base) pc loaded rights ⟨rfl, trivial⟩
  · intro e mem b hb
    simp only [successTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl <;> obtain rfl := List.mem_singleton.mp hb
    · exact c.wrapper_fetch 100 2 (by decide +kernel)

def tinyTrace (base : Addr) : Trace := [[.fetch (base + 132#64) 2]]

theorem tiny_trace (pc : u.pc = base + 132#64) : observations tinyFragment u = tinyTrace base := by
  change [[Access.fetch (u.pc) 2]] = _
  simp only [pc,BitVec.add_assoc]
  rfl

theorem tiny_path (h : Intact c u) (pc : u.pc = base + 132#64) :
    Replay (images base) u (tinyTrace base) (runCode tiny u) ∧
    Allowed base s size (tinyTrace base) := by
  constructor
  · obtain ⟨loaded,rights⟩ := c.reload (u := u) h.code
    have steps : execute tinyFragment u = runCode tiny u := by rw [lifted_execute,tiny_lift]
    rw [← tiny_trace pc,← steps]
    exact fragment_replay (r := ()) (tiny_checked base) pc loaded rights ⟨rfl, trivial⟩
  · intro e mem b hb
    simp only [tinyTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl <;> obtain rfl := List.mem_singleton.mp hb
    · exact c.wrapper_fetch 132 2 (by decide +kernel)

#print axioms extend_path

end Crypto.Kzg.ComputeCells.RISCV64
