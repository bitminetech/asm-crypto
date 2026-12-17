import Proofs.KzgG1Lincomb.Buffers
import Proofs.KzgG1Lincomb.ARMAdvance

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Lincomb.ARM64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.G1Fft (Frame)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

variable {s t : State} {r : Request} {f : Stack} {base : Address} {c : Cursor} {d m j : Nat}


open Crypto.Kzg.G1Fft (wordAt Copied HasPoint same_point)
open Crypto.Kzg.BatchInverse (Outside slot)
open Crypto.ARM64.Imported (read8_of_cell caller_region_contains_offset)
open EthLib.Cryptography.Bls (G1)

namespace Session
variable {w : Session} {b b' : Bool} {i l off k : Nat} {S T U : States} {a : Family w}

structure ScanDigitStep (w : Session) (b : Bool) (s t : State) (off : Nat) : Prop
    extends w.Quiet b s t off where
  path : w.Parent b s (decodedEvents scanDigit s) t
  memory : t.mem = s.mem
  cursor : t.readReg64 .x24 = s.readReg64 .x24
  win : t.readReg64 .x25 = s.readReg64 .x25
  dest : t.readReg64 .x26 = s.readReg64 .x26
  scalars : t.readReg64 .x27 = s.readReg64 .x27
  digit : t.readReg64 .x10 = (s.mem.read8 (s.readReg64 .x22 + ((s.readReg64 .x24 <<< 5) + s.readReg64 .x25))).zeroExtend 64

theorem Here.scanDigit_step (h : w.Here b s 156) (z : w.Shared)
    (direct : w.base + 156#64 + (if s.mem.read8 (s.readReg64 .x22 + ((s.readReg64 .x24 <<< 5) + s.readReg64 .x25)) ≠ 0#8 then 32#64 else 12#64) = w.base + word off)
    (grant : s.mem.canRead (s.readReg64 .x22 + ((s.readReg64 .x24 <<< 5) + s.readReg64 .x25)) 1 = true) :
    w.ScanDigitStep b s (runDecoded scanDigit s) off := by
  obtain ⟨live,memory,pos,stack,result,points,count,buf,temp,cursor,win,dest,scalars,digit⟩ := scanDigit_effect s grant
  have path := h.active.ready.path fragments.scanDigitOK h.pc (live.trans h.live)
  have active := h.active.same path memory
  have location : (runDecoded scanDigit s).pc = w.base + word off := by
    rw [pos,h.pc];exact direct
  exact ⟨⟨⟨⟨active,live.trans h.live,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,by intro p hp; unfold view;rw [memory]⟩,path,
    memory,
    cursor,
    win,
    dest,
    scalars,
    digit⟩

structure BucketDigitStep (w : Session) (b : Bool) (s t : State) (off : Nat) : Prop
    extends w.Quiet b s t off where
  path : w.Parent b s (decodedEvents bucketDigit s) t
  memory : t.mem = s.mem
  cursor : t.readReg64 .x24 = s.readReg64 .x24
  win : t.readReg64 .x25 = s.readReg64 .x25
  dest : t.readReg64 .x26 = s.readReg64 .x26
  scalars : t.readReg64 .x27 = s.readReg64 .x27
  digit : t.readReg64 .x10 = (s.mem.read8 (s.readReg64 .x22 + ((s.readReg64 .x24 <<< 5) + s.readReg64 .x25))).zeroExtend 64

theorem Here.bucketDigit_step (h : w.Here b s 244) (z : w.Shared)
    (direct : w.base + 244#64 + (if s.mem.read8 (s.readReg64 .x22 + ((s.readReg64 .x24 <<< 5) + s.readReg64 .x25)) = 0#8 then 60#64 else 12#64) = w.base + word off)
    (grant : s.mem.canRead (s.readReg64 .x22 + ((s.readReg64 .x24 <<< 5) + s.readReg64 .x25)) 1 = true) :
    w.BucketDigitStep b s (runDecoded bucketDigit s) off := by
  obtain ⟨live,memory,pos,stack,result,points,count,buf,temp,cursor,win,dest,scalars,digit⟩ := bucketDigit_effect s grant
  have path := h.active.ready.path fragments.bucketDigitOK h.pc (live.trans h.live)
  have active := h.active.same path memory
  have location : (runDecoded bucketDigit s).pc = w.base + word off := by
    rw [pos,h.pc];exact direct
  exact ⟨⟨⟨⟨active,live.trans h.live,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,by intro p hp; unfold view;rw [memory]⟩,path,
    memory,
    cursor,
    win,
    dest,
    scalars,
    digit⟩

end Session
end Crypto.Kzg.G1Lincomb.ARM64
