import Proofs.KzgComputeKzgProof.RISCVEdges
import Proofs.KzgComputeKzgProof.RISCVArguments
import Proofs.KzgComputeKzgProof.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeKzgProof.RISCV64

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

def decodeTrace (base : Addr) : Trace := [[.fetch (base + 74#64) 4], [.fetch (base + 78#64) 4], [.fetch (base + 82#64) 2], [.fetch (base + 84#64) 2], [.fetch (base + 86#64) 4]]

theorem decode_trace (pc : u.pc = base + 74#64) : observations decodeFragment u = decodeTrace base := by
  change [[Access.fetch (u.pc) 4], [Access.fetch (u.pc + 4#64) 4], [Access.fetch (u.pc + 4#64 + 4#64) 2], [Access.fetch (u.pc + 4#64 + 4#64 + 2#64) 2], [Access.fetch (u.pc + 4#64 + 4#64 + 2#64 + 2#64) 4]] = _
  simp only [pc,BitVec.add_assoc]
  rfl

theorem decode_path (h : Intact c u) (pc : u.pc = base + 74#64) :
    Replay (images base) u (decodeTrace base) (runCode (prepareDecode ++ [decodeCall]) u) ∧
    Allowed rom base s size (decodeTrace base) := by
  constructor
  · obtain ⟨loaded,rights⟩ := c.reload (u := u) h.code
    have steps : execute decodeFragment u = runCode (prepareDecode ++ [decodeCall]) u := by rw [lifted_execute,decode_lift]
    rw [← decode_trace pc,← steps]
    exact fragment_replay (r := ()) (decode_checked base) pc loaded rights ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩
  · intro e mem b hb
    simp only [decodeTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl <;> obtain rfl := List.mem_singleton.mp hb
    · exact c.wrapper_fetch 74 4 (by decide +kernel)
    · exact c.wrapper_fetch 78 4 (by decide +kernel)
    · exact c.wrapper_fetch 82 2 (by decide +kernel)
    · exact c.wrapper_fetch 84 2 (by decide +kernel)
    · exact c.wrapper_fetch 86 4 (by decide +kernel)

#print axioms decode_path

def openingTrace (base : Addr) : Trace := [[.fetch (base + 92#64) 2], [.fetch (base + 94#64) 2], [.fetch (base + 96#64) 2], [.fetch (base + 98#64) 4], [.fetch (base + 102#64) 4], [.fetch (base + 106#64) 4], [.fetch (base + 110#64) 4]]

theorem opening_trace (pc : u.pc = base + 92#64) : observations openingFragment u = openingTrace base := by
  change [[Access.fetch (u.pc) 2], [Access.fetch (u.pc + 2#64) 2], [Access.fetch (u.pc + 2#64 + 2#64) 2], [Access.fetch (u.pc + 2#64 + 2#64 + 2#64) 4], [Access.fetch (u.pc + 2#64 + 2#64 + 2#64 + 4#64) 4], [Access.fetch (u.pc + 2#64 + 2#64 + 2#64 + 4#64 + 4#64) 4], [Access.fetch (u.pc + 2#64 + 2#64 + 2#64 + 4#64 + 4#64 + 4#64) 4]] = _
  simp only [pc,BitVec.add_assoc]
  rfl

theorem opening_path (h : Intact c u) (pc : u.pc = base + 92#64) :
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
    · exact c.wrapper_fetch 92 2 (by decide +kernel)
    · exact c.wrapper_fetch 94 2 (by decide +kernel)
    · exact c.wrapper_fetch 96 2 (by decide +kernel)
    · exact c.wrapper_fetch 98 4 (by decide +kernel)
    · exact c.wrapper_fetch 102 4 (by decide +kernel)
    · exact c.wrapper_fetch 106 4 (by decide +kernel)
    · exact c.wrapper_fetch 110 4 (by decide +kernel)

#print axioms opening_path

def compressTrace (base : Addr) : Trace := [[.fetch (base + 114#64) 4], [.fetch (base + 118#64) 2], [.fetch (base + 120#64) 4]]

theorem compress_trace (pc : u.pc = base + 114#64) : observations compressFragment u = compressTrace base := by
  change [[Access.fetch (u.pc) 4], [Access.fetch (u.pc + 4#64) 2], [Access.fetch (u.pc + 4#64 + 2#64) 4]] = _
  simp only [pc,BitVec.add_assoc]
  rfl

theorem compress_path (h : Intact c u) (pc : u.pc = base + 114#64) :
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
    · exact c.wrapper_fetch 114 4 (by decide +kernel)
    · exact c.wrapper_fetch 118 2 (by decide +kernel)
    · exact c.wrapper_fetch 120 4 (by decide +kernel)

#print axioms compress_path

def encodeTrace (base : Addr) : Trace := [[.fetch (base + 124#64) 4], [.fetch (base + 128#64) 2], [.fetch (base + 130#64) 4]]

theorem encode_trace (pc : u.pc = base + 124#64) : observations encodeFragment u = encodeTrace base := by
  change [[Access.fetch (u.pc) 4], [Access.fetch (u.pc + 4#64) 2], [Access.fetch (u.pc + 4#64 + 2#64) 4]] = _
  simp only [pc,BitVec.add_assoc]
  rfl

theorem encode_path (h : Intact c u) (pc : u.pc = base + 124#64) :
    Replay (images base) u (encodeTrace base) (runCode (prepareEncode ++ [encodeCall]) u) ∧
    Allowed rom base s size (encodeTrace base) := by
  constructor
  · obtain ⟨loaded,rights⟩ := c.reload (u := u) h.code
    have steps : execute encodeFragment u = runCode (prepareEncode ++ [encodeCall]) u := by rw [lifted_execute,encode_lift]
    rw [← encode_trace pc,← steps]
    exact fragment_replay (r := ()) (encode_checked base) pc loaded rights ⟨rfl,rfl,rfl,trivial⟩
  · intro e mem b hb
    simp only [encodeTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl <;> obtain rfl := List.mem_singleton.mp hb
    · exact c.wrapper_fetch 124 4 (by decide +kernel)
    · exact c.wrapper_fetch 128 2 (by decide +kernel)
    · exact c.wrapper_fetch 130 4 (by decide +kernel)

#print axioms encode_path


end Crypto.Kzg.ComputeKzgProof.RISCV64
