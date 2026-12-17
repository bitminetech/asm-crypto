import Proofs.KzgG1Lincomb.Buffers
import Proofs.KzgG1Lincomb.X86Advance

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Lincomb.X86_64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.G1Fft (Frame)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)

variable {s t : Cpu} {r : Request} {f : Stack} {base : Address} {c : Cursor} {d m j : Nat}


open Crypto.Kzg.G1Fft (wordAt Copied HasPoint same_point)
open Crypto.Kzg.BatchInverse (Outside slot)
open Crypto.ARM64.Imported (read8_of_cell caller_region_contains_offset)
open EthLib.Cryptography.Bls (G1)

namespace Session
variable {w : Session} {b b' : Bool} {i l off k : Nat} {S T U : States} {a : Family w}

structure ScanDigitStep (w : Session) (b : Bool) (s t : Cpu) (off : Nat) : Prop
    extends w.Quiet b s t off where
  path : w.Parent b s (parentTrace scanDigit s) t
  memory : t.mem = s.mem
  cursor : t.regs.get .r15 = s.regs.get .r15
  digit : t.regs.get .r10 = (s.mem.read ((s.regs.get .r15 <<< 5) + (s.regs.get .r13 + s.regs.get .r8))).zeroExtend 64
  win : t.regs.get .r8 = s.regs.get .r8
  sameWin : window t = window s

theorem Here.scanDigit_step (h : w.Here b s 156) (z : w.Shared)
    (direct : w.base + 156#64 + (if s.mem.read ((s.regs.get .r15 <<< 5) + (s.regs.get .r13 + s.regs.get .r8)) ≠ 0#8 then 39#64 else 20#64) = w.base + word off)
    (grant : canonical ((s.regs.get .r15 <<< 5) + (s.regs.get .r13 + s.regs.get .r8)) = true ∧ (w.auth b).readable ((s.regs.get .r15 <<< 5) + (s.regs.get .r13 + s.regs.get .r8))) :
    w.ScanDigitStep b s (execute scanDigit s) off := by
  have can : canonical (s.rip + 39#64) = true := by
    rw [h.pc,BitVec.add_assoc]
    exact h.active.ready.canonicalAt (i := 195) (by decide)
  obtain ⟨live,memory,pos,stack,result,points,count,buf,temp,cursor,digit,win⟩ := scanDigit_effect s h.live can
  have path := h.active.ready.path (fragments w.adx).scanDigitOK h.pc (scanDigit_grants h.live grant) live
  have active := h.active.same path memory
  have location : (execute scanDigit s).rip = w.base + word off := by
    rw [pos,h.pc];exact direct
  exact ⟨⟨⟨⟨active,live,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,by intro p hp; unfold view;rw [memory]⟩,path,
    memory,
    cursor,
    digit,
    win,
    by rw [window,window,stack,memory]⟩

structure BucketDigitStep (w : Session) (b : Bool) (s t : Cpu) (off : Nat) : Prop
    extends w.Quiet b s t off where
  path : w.Parent b s (parentTrace bucketDigit s) t
  memory : t.mem = s.mem
  cursor : t.regs.get .r15 = s.regs.get .r15
  digit : t.regs.get .rdi = (s.mem.read ((s.regs.get .r15 <<< 5) + (s.regs.get .r13 + s.mem.readSize .q (s.regs.get .rsp + 8#64)))).zeroExtend 64
  sameWin : window t = window s

theorem Here.bucketDigit_step (h : w.Here b s 265) (z : w.Shared)
    (direct : w.base + 265#64 + (if s.mem.read ((s.regs.get .r15 <<< 5) + (s.regs.get .r13 + s.mem.readSize .q (s.regs.get .rsp + 8#64))) = 0#8 then 86#64 else 25#64) = w.base + word off)
    (grant : canonical ((s.regs.get .r15 <<< 5) + (s.regs.get .r13 + s.mem.readSize .q (s.regs.get .rsp + 8#64))) = true ∧ (w.auth b).readable ((s.regs.get .r15 <<< 5) + (s.regs.get .r13 + s.mem.readSize .q (s.regs.get .rsp + 8#64)))) :
    w.BucketDigitStep b s (execute bucketDigit s) off := by
  have can : canonical (s.rip + 86#64) = true := by
    rw [h.pc,BitVec.add_assoc]
    exact h.active.ready.canonicalAt (i := 351) (by decide)
  obtain ⟨live,memory,pos,stack,result,points,count,buf,temp,cursor,digit⟩ := bucketDigit_effect s h.live can
  have perm := (h.toCore.grants z (i := 8) (by decide)).1
  have path := h.active.ready.path (fragments w.adx).bucketDigitOK h.pc (bucketDigit_grants h.live perm grant) live
  have active := h.active.same path memory
  have location : (execute bucketDigit s).rip = w.base + word off := by
    rw [pos,h.pc];exact direct
  exact ⟨⟨⟨⟨active,live,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,by intro p hp; unfold view;rw [memory]⟩,path,
    memory,
    cursor,
    digit,
    by rw [window,window,stack,memory]⟩

end Session
end Crypto.Kzg.G1Lincomb.X86_64
