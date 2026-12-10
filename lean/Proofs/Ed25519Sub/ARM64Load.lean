import Proofs.Ed25519Sub.ARM64Arithmetic
import Proofs.X25519Add.ARM64Serial

namespace Crypto.Ed25519.Sub.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.X25519.Add (Words)
open Crypto.X25519.Add.ARM64 (leftWords rightWords)

def readWords (m : Arm64.Memory) (base : BitVec 64) : Words :=
  ⟨m.read64 base, m.read64 (base + 8), m.read64 (base + 16), m.read64 (base + 24)⟩

def storeWords (m : Arm64.Memory) (base : BitVec 64) (w : Words) : Arm64.Memory :=
  (((m.write64 base w.low).write64 (base + 8) w.midLow).write64 (base + 16) w.midHigh).write64
    (base + 24) w.high

structure Operands (s : Arm64.State) : Prop where
  left : ∀ i : Fin 4, s.mem.canRead (s.readReg64 .x0 + BitVec.ofNat 64 (i.val * 8)) 8 = true
  right : ∀ i : Fin 4, s.mem.canRead (s.readReg64 .x1 + BitVec.ofNat 64 (i.val * 8)) 8 = true
  writable : ∀ i : Fin 4, s.mem.canWrite (s.readReg64 .x2 + BitVec.ofNat 64 (i.val * 8)) 8 = true

structure Frame (s t : Arm64.State) : Prop where
  mem : t.mem = s.mem
  output : t.readReg64 .x2 = s.readReg64 .x2
  link : t.readReg64 .lr = s.readReg64 .lr
  stack : t.sp = s.sp
  status : t.status = s.status

theorem Frame.trans {a b c : Arm64.State} (ab : Frame a b) (bc : Frame b c) : Frame a c :=
  ⟨bc.mem.trans ab.mem, bc.output.trans ab.output, bc.link.trans ab.link,
    bc.stack.trans ab.stack, bc.status.trans ab.status⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem load_effect (s : Arm64.State) (ops : Operands s) :
    let out := runDecoded loads s
    Frame s out ∧ leftWords out = readWords s.mem (s.readReg64 .x0) ∧
      rightWords out = readWords s.mem (s.readReg64 .x1) := by
  have a0 := ops.left 0
  have a1 := ops.left 1
  have a2 := ops.left 2
  have a3 := ops.left 3
  have b0 := ops.right 0
  have b1 := ops.right 1
  have b2 := ops.right 2
  have b3 := ops.right 3
  simp (config := {decide := true}) [Arm64.Reg.x0, Arm64.Reg.x1] at a0 a1 a2 a3 b0 b1 b2 b3
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [loads, runDecoded, leftWords, rightWords, readWords,
      Arm64.execInstWithSvc, Arm64.execLdp, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
      Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.State.writeReg, Arm64.Memory.readSized,
      Arm64.Reg.x2, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6,
      Arm64.Reg.x7, Arm64.Reg.x8, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.lr, BitVec.add_assoc,
      a0, a1, a2, a3, b0, b1, b2, b3]

end Crypto.Ed25519.Sub.ARM64
