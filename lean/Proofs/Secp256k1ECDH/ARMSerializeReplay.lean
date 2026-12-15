import Proofs.Secp256k1ECDH.ARMEncodedOutput

namespace Crypto.Secp256k1.ECDH.ARM64
open Crypto.Secp256k1.PublicKey (valid generator encode)

open Arm64
open Crypto.ARM64.Imported (InstructionObservation runDecoded)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (routineImage checkStraightLine)

set_option maxRecDepth 22000
set_option maxHeartbeats 1400000

structure Serialized (base : BitVec 64) (s t : State) (xy : Nat × Nat) : Prop where
  pc : t.pc = base + 236#64
  sp : t.sp = s.sp - 384#64
  status : t.readReg64 .x0 = 0#64
  live : t.status = .Running
  bytes : ∀ i : Fin 33, t.mem.read8 (s.readReg64 .x2 + BitVec.ofNat 64 i.val) = ((encode xy).get i).toBitVec
  outside : ∀ p, ¬(output s).Contains p → t.mem.cells p = s.mem.cells p ∨ (frame s).Contains p
  spills : ∀ p, (Crypto.Secp256k1.ECDH.ARM64.spills s).Contains p → t.mem.cells p = (framed s).mem.cells p

theorem serialize_result {base : BitVec 64} {s t : State} {xy : Nat × Nat} {prior : List InstructionObservation}
    [Prefix s] (c : Entry base s) (path : LinkedExecution (imagesAt base) s prior t) (ready : AffineReady base s t xy) :
    LinkedExecution (imagesAt base) t (decodedEvents successCode t) (serialized t) ∧ Serialized base s (serialized t) xy := by
  let g := serializer_grants c path ready
  have tag := output_tagged t g.align g.parity g.tagWrite
  have x := coordinate_emitted _ _ _ g.xRead g.xWrite
  have st : serialized t = ((xState t).writeReg64 .x0 0).advancePC := status_done _
  have live : (serialized t).status = .Running := by
    rw [st]
    exact (x.live.trans (tag.live.trans ready.live))
  have check : checkStraightLine (routineImage ECDHImage.ARM64.instructions) 176 successCode = true := by
    decide +kernel
  have replay := fragment check ready.pc (path.keeps_code (c.loaded .main))
    (by rw [serialize_shape]; exact live)
  rw [serialize_shape] at replay
  refine ⟨replay, ⟨?_, ?_, ?_, live, encoded_output c ready g, ?_, ?_⟩⟩
  · rw [st]
    change (xState t).pc + 4#64 = _
    rw [show (xState t).pc = (tagState t).pc + 40#64 from x.pc,
      show (tagState t).pc = t.pc + 16#64 from tag.pc, ready.pc]
    bv_omega
  · rw [st]
    exact (x.stack.trans (tag.stack.trans ready.sp))
  · rw [st]
    rfl
  · intro p away
    by_cases inFrame : (frame s).Contains p
    · exact Or.inr inFrame
    · exact Or.inl (by rw [serialized_memory, no_serial_write_outside c ready g p away, ready.outside p inFrame])
  · intro p inside
    have onFrame : (frame s).Contains p :=
      Crypto.HMACSHA256.regionSlice_inside _ 1216 96 c.frameRead.valid (by change 1312 ≤ 1312; decide) p inside
    have away : ¬(output s).Contains p := fun hit => c.frameOutput p ⟨onFrame, hit⟩
    rw [serialized_memory, no_serial_write_outside c ready g p away, ready.spills p inside]

end Crypto.Secp256k1.ECDH.ARM64
