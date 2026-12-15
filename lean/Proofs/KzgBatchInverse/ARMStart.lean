import Proofs.KzgBatchInverse.ARMReserve

namespace Crypto.Kzg.BatchInverse.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000



open Arm64
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)



open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.FrInverse (encodeValue)


open Crypto.Poly1305.ARM64 (run_append)

def Live (s : State) := s.status = .Running

structure Begun (c : Context) (s : State) : Prop where
  live : Live s
  stack : s.sp = c.frame.low
  dest : s.readReg64 .x19 = c.req.dest.base
  source : s.readReg64 .x20 = c.req.source.base
  count : s.readReg64 .x21 = BitVec.ofNat 64 c.req.count
  pc : s.pc = c.base + 44#64
  memory : view s = savedMemory c.entry

variable {c : Context} {s t : State}

theorem setup_ok : checkStraightLine wrapper 44 setup = true := by
  decide +kernel

theorem Initialized.begun (h : Ready c c.entry) (live : Live c.entry) (e : Initialized c.entry s) :
    Begun c (runDecoded loadSize s) := by
  have cnt := Layout.length_read (c := c) h.layout
  rw [size_effect _ (by rw [e.memory,e.countPtr];exact h.countRead)]
  refine ⟨e.live.trans live,e.stack,e.dest,e.source,?_,?_,e.memory⟩
  · change s.mem.read64 (s.readReg64 .x1) = _
    rw [e.memory,e.countPtr]
    exact cnt
  · change s.pc + 4#64 = _
    rw [e.pc,BitVec.add_assoc];rfl

theorem Ready.beginning (h : Ready c c.entry) (live : Live c.entry) :
    Begun c (reserved c.entry) := by
  rw [reserved,capture,run_append]
  exact (initial_effect _ h.stackAligned h.frameAligned h.saveWrite).begun h live

theorem Ready.reserve (h : Ready c c.entry) (live : Live c.entry) :
    c.Path c.entry (decodedEvents capture c.entry) (reserved c.entry) ∧
    Active c (reserved c.entry) ∧ Begun c (reserved c.entry) := by
  have b := h.beginning live
  have path : c.Path c.entry (decodedEvents capture c.entry) (reserved c.entry) :=
    segment capture_ok (by simp [Context.base]) h.code b.live
  have away : Outside c.frame.area (view c.entry) (view (reserved c.entry)) := by
    rw [b.memory];exact saved_outside c.entry h.layout.good
  refine ⟨path,⟨h.next path (.stack away),?_⟩,b⟩
  intro p _
  exact congrArg (fun m : Arm64.Memory => m.cells p) b.memory

end Crypto.Kzg.BatchInverse.ARM64
