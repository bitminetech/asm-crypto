import Proofs.BlsAggregate.X86Capture
import Proofs.BlsAggregate.X86Restore

set_option maxRecDepth 19000
set_option maxHeartbeats 3800000

namespace Crypto.BlsAggregate.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.X86_64 (pushedMemory)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)

def header (s : Cpu) := Header.read (byteView s.mem) (listBase s)
def afterCapture (s : Cpu) := execute capture s

structure Captured (s t : Cpu) : Prop where
  stack : t.regs.get .rsp = s.regs.get .rsp - 920#64
  source : t.regs.get .rbx = listBase s
  output : t.regs.get .rbp = (output s).base
  offset : t.regs.get .r12 = BitVec.ofNat 64 (header s).offset
  count : t.regs.get .r13 = (header s).remaining 0
  memory : t.mem = pushedMemory s 6
  pc : t.rip = s.rip + if (header s).count = 0 then 426#64 else 40#64
  live : t.ms = none

theorem capture_effect (s : Cpu)
    (intact : Header.read (byteView (pushedMemory s 6)) (listBase s) = header s)
    (live : s.ms = none) (target : canonical (s.rip + 426#64) = true) :
    Captured s (afterCapture s) := by
  let u := execute initial s
  have h : Initialized s u := initial_effect s live
  have g := empty_branch u h.live (by rw [h.pc,BitVec.add_assoc];exact target)
  have off : u.regs.get .r12 = (byteView (pushedMemory s 6)).read64 (listBase s + 8#64) :=
    h.offset.trans (byteView_read64 _ _)
  have count : u.regs.get .r13 = (byteView (pushedMemory s 6)).read64 (listBase s + 16#64) :=
    h.count.trans (byteView_read64 _ _)
  rw [afterCapture,capture_bytes,execute_append]
  change Captured s (execute emptyGate u)
  refine ⟨?_,?_,?_,?_,?_,g.mem.trans h.memory,?_,g.live⟩
  · rw [g.regs];exact h.stack
  · rw [g.regs];exact h.source
  · rw [g.regs];exact h.outputSaved
  · rw [g.regs,off,Header.offset_eq,intact]
  · rw [g.regs,count,Header.remaining_eq,intact,Header.remaining_zero]
  · rw [g.pc,h.pc,count]
    simp only [Header.is_empty,intact]
    split <;> rw [BitVec.add_assoc] <;> rfl

#print axioms capture_effect

end Crypto.BlsAggregate.X86_64
