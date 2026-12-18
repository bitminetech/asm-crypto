import Proofs.BlsAggregate.ARMCapture
import Proofs.BlsAggregate.ARMRestore

set_option maxRecDepth 19000
set_option maxHeartbeats 3800000

namespace Crypto.BlsAggregate.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (frameMem)
open Crypto.Poly1305.ARM64 (run_append)

def header (s : State) := Header.read (s.mem) (listBase s)
def afterCapture (s : State) := runDecoded capture s

structure Captured (s t : State) : Prop where
  stack : t.sp = s.sp - 960#64
  source : t.readReg64 .x19 = listBase s
  output : t.readReg64 .x20 = (output s).base
  offset : t.readReg64 .x21 = BitVec.ofNat 64 (header s).offset
  count : t.readReg64 .x22 = (header s).remaining 0
  memory : t.mem = frameMem s 96#64
  pc : t.pc = s.pc + if (header s).count = 0 then 264#64 else 48#64
  live : t.status = s.status

private theorem packed (s u : State)
    (intact : Header.read (frameMem s 96#64) (listBase s) = header s)
    (h : Initialized s u) :
    Captured s ((headerState u).setPC ((headerState u).pc +
      if (headerState u).readReg64 .x22 = 0#64 then 220#64 else 4#64)) := by
  have src : u.regs.regs 19#5 = listBase s := h.source
  constructor <;> simp (config := {decide := true}) [headerState, State.readReg64, State.writeReg64,
    State.advancePC, State.setPC, Arm64.RegFile.read, Arm64.RegFile.write]

  · exact h.stack
  · exact src
  · exact h.output
  · rw [src,h.memory,Header.offset_eq,intact]
  · rw [src,h.memory,Header.remaining_eq,intact,Header.remaining_zero]
  · exact h.memory
  · rw [src,h.memory,h.pc]
    simp only [Header.is_empty,intact]
    split <;> rw [BitVec.add_assoc,BitVec.add_assoc] <;> rfl
  · exact h.live

theorem capture_effect (s : State)
    (intact : Header.read (frameMem s 96#64) (listBase s) = header s)
    (aligned : s.spAligned = true)
    (fa : (s.sp - 96#64) &&& 15#64 = 0#64)
    (w : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (lo : (frameMem s 96#64).canRead (listBase s + 8#64) 8 = true)
    (hi : (frameMem s 96#64).canRead (listBase s + 16#64) 8 = true) :
    Captured s (afterCapture s) := by
  let u := runDecoded initial s
  have h : Initialized s u := initial_effect s aligned fa w
  have src : u.readReg64 .x19 = listBase s := h.source
  have ld := load_header u (by rw [src,h.memory]; exact lo) (by rw [src,h.memory]; exact hi)
  have eq : afterCapture s = execute emptyGate (execute loadHeader u) := by
    rw [afterCapture,capture_bytes,run_append]; rfl
  rw [eq,ld,empty_step]
  exact packed s u intact h

#print axioms capture_effect

end Crypto.BlsAggregate.ARM64
