import Proofs.KzgFrPow.X86CopySquare
import Proofs.KzgFrPow.X86ProductPath

namespace Crypto.Kzg.FrPow.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)
open Crypto.Poly1305.X86_64 (loaded CodeAuthority)
open Crypto.Baseline (Authority)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside read64_eq_of_cells)
open Crypto.P256.ModAdd.X86_64 (readLimbs)

private theorem mem128_parts (s : Cpu) (p : Val) :
    (s.readMem128 p).setWidth 64 = s.mem.readSize .q p ∧
    ((s.readMem128 p) >>> 64).setWidth 64 = s.mem.readSize .q (p + 8#64) := by
  unfold Cpu.readMem128
  constructor <;> bv_kernel

private theorem lower_written (s : Cpu) :
    byteView (lowerCopy s).mem = writeWords (byteView s.mem) (s.regs.get .rsp)
      (fun i => (byteView s.mem).read64 (s.regs.get .rsp + 64#64 + BitVec.ofNat 64 (8 * i))) 2 := by
  let p := s.regs.get .rsp
  have ⟨low, high⟩ := mem128_parts s (p + 64#64)
  change byteView ((s.mem.writeSize .q p ((s.readMem128 (p + 64#64)).setWidth 64)).writeSize .q
    (p + 8#64) (((s.readMem128 (p + 64#64)) >>> 64).setWidth 64)) = _
  rw [low, high, byteView_write64, byteView_write64, byteView_read64, byteView_read64]
  simp [writeWords, p]

private theorem upper_unchanged (s : Cpu) (n : Nat) (fit : n = 80 ∨ n = 88) :
    (byteView (lowerCopy s).mem).read64 (s.regs.get .rsp + BitVec.ofNat 64 n) =
      (byteView s.mem).read64 (s.regs.get .rsp + BitVec.ofNat 64 n) := by
  rw [lower_written]
  apply read64_eq_of_cells
  intro i
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply writeWords_outside
  rw [Crypto.ARM64.Imported.address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
    rcases fit with e | e <;> have := i.isLt <;> omega)]
  rcases fit with e | e <;> omega

theorem square_written (s : Cpu) :
    byteView (squareCopied s).mem = writeWords (byteView s.mem) (s.regs.get .rsp)
      (fun i => (byteView s.mem).read64 (s.regs.get .rsp + 64#64 + BitVec.ofNat 64 (8 * i))) 4 := by
  let p := s.regs.get .rsp
  let t := lowerCopy s
  have ⟨low, high⟩ := mem128_parts t (p + 80#64)
  change byteView ((t.mem.writeSize .q (p + 16#64) ((t.readMem128 (p + 80#64)).setWidth 64)).writeSize .q
    (p + 16#64 + 8#64) (((t.readMem128 (p + 80#64)) >>> 64).setWidth 64)) = _
  rw [low, high, byteView_write64, byteView_write64, byteView_read64, byteView_read64]
  have l : (byteView t.mem).read64 (p + 80#64) = (byteView s.mem).read64 (p + 80#64) :=
    upper_unchanged s 80 (.inl rfl)
  have h : (byteView t.mem).read64 (p + 80#64 + 8#64) = (byteView s.mem).read64 (p + 80#64 + 8#64) := by
    rw [BitVec.add_assoc]
    exact upper_unchanged s 88 (.inr rfl)
  rw [l, h, show byteView t.mem = _ from lower_written s]
  simp [writeWords, p, BitVec.add_assoc]

theorem square_copy_path {base : Val} {s : Cpu} {a : Authority} (atCopy : s.rip = base + 0xde#64)
    (code : loaded Wrapper.power.bytes base s) (exec : CodeAuthority Wrapper.power.bytes base a)
    (live : s.ms = none) (data : PowGrants a copySquare s) :
    LinkedReplay base a s (powEvents copySquare s) (squareCopied s) := by
  have checked : Wrapper.power.checkFragment 0xde copySquare = true := by decide +kernel
  have effect := copy_square_effect s live
  have active : (execute copySquare s).ms = none := (congrArg Cpu.ms effect).trans live
  have ran := fragment_replay checked atCopy code exec data active
  rwa [effect] at ran

end Crypto.Kzg.FrPow.X86_64
