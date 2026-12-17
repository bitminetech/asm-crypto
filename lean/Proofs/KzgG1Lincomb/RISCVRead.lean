import Proofs.KzgG1Lincomb.Buffers
import Proofs.KzgG1Lincomb.RISCVAdvance

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Lincomb.RISCV64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.G1Fft (Frame)
open Crypto.RISCV64 (CPU Access)
open Crypto.X25519.Invert.RISCV64 (execute observations)

variable {s t : CPU} {r : Request} {f : Stack} {base : Address} {c : Cursor} {d m j : Nat}


open Crypto.Kzg.G1Fft (wordAt Copied HasPoint same_point)
open Crypto.Kzg.BatchInverse (Outside slot)
open Crypto.ARM64.Imported (read8_of_cell caller_region_contains_offset)
open EthLib.Cryptography.Bls (G1)

namespace Session
variable {w : Session} {b b' : Bool} {i l off k : Nat} {S T U : States} {a : Family w}

structure ScanDigitStep (w : Session) (b : Bool) (s t : CPU) (off : Nat) : Prop
    extends w.Quiet b s t off where
  path : w.Parent b s (observations scanDigit s) t
  memory : t.mem = s.mem
  cursor : t.reg 22#5 = s.reg 22#5
  win : t.reg 23#5 = s.reg 23#5
  dest : t.reg 24#5 = s.reg 24#5
  scalars : t.reg 25#5 = s.reg 25#5
  digit : t.reg 6#5 = (s.mem.read8 ((s.reg 22#5 <<< 5) + (s.reg 20#5 + s.reg 23#5))).zeroExtend 64

theorem Here.scanDigit_step (h : w.Here b s 144) (z : w.Shared)
    (direct : w.base + 144#64 + (if s.mem.read8 ((s.reg 22#5 <<< 5) + (s.reg 20#5 + s.reg 23#5)) ≠ 0#8 then 28#64 else 16#64) = w.base + word off)
    (grant : s.mem.canRead ((s.reg 22#5 <<< 5) + (s.reg 20#5 + s.reg 23#5)) 1 = true) :
    w.ScanDigitStep b s (execute scanDigit s) off := by
  obtain ⟨memory,pos,stack,result,points,count,buf,temp,cursor,win,dest,scalars,digit⟩ := scanDigit_effect s
  have path := h.active.ready.path fragments.scanDigitOK h.pc (scanDigit_grants grant)
  have active := h.active.same path memory
  have location : (execute scanDigit s).pc = w.base + word off := by
    rw [pos,h.pc];exact direct
  exact ⟨⟨⟨⟨active,trivial,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,by intro p hp; unfold view;rw [memory]⟩,path,
    memory,
    cursor,
    win,
    dest,
    scalars,
    digit⟩

structure BucketDigitStep (w : Session) (b : Bool) (s t : CPU) (off : Nat) : Prop
    extends w.Quiet b s t off where
  path : w.Parent b s (observations bucketDigit s) t
  memory : t.mem = s.mem
  cursor : t.reg 22#5 = s.reg 22#5
  win : t.reg 23#5 = s.reg 23#5
  dest : t.reg 24#5 = s.reg 24#5
  scalars : t.reg 25#5 = s.reg 25#5
  digit : t.reg 6#5 = (s.mem.read8 ((s.reg 22#5 <<< 5) + (s.reg 20#5 + s.reg 23#5))).zeroExtend 64

theorem Here.bucketDigit_step (h : w.Here b s 232) (z : w.Shared)
    (direct : w.base + 232#64 + (if s.mem.read8 ((s.reg 22#5 <<< 5) + (s.reg 20#5 + s.reg 23#5)) = 0#8 then 68#64 else 16#64) = w.base + word off)
    (grant : s.mem.canRead ((s.reg 22#5 <<< 5) + (s.reg 20#5 + s.reg 23#5)) 1 = true) :
    w.BucketDigitStep b s (execute bucketDigit s) off := by
  obtain ⟨memory,pos,stack,result,points,count,buf,temp,cursor,win,dest,scalars,digit⟩ := bucketDigit_effect s
  have path := h.active.ready.path fragments.bucketDigitOK h.pc (bucketDigit_grants grant)
  have active := h.active.same path memory
  have location : (execute bucketDigit s).pc = w.base + word off := by
    rw [pos,h.pc];exact direct
  exact ⟨⟨⟨⟨active,trivial,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,by intro p hp; unfold view;rw [memory]⟩,path,
    memory,
    cursor,
    win,
    dest,
    scalars,
    digit⟩

end Session
end Crypto.Kzg.G1Lincomb.RISCV64
