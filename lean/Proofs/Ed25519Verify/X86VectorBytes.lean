import Proofs.Ed25519Verify.X86VectorBlocks
import Proofs.HMACSHA256.X86FrameMemory
import Proofs.ARM64.ImportedPaddingFinish

namespace Crypto.Ed25519.Verify.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (MemoryEffect byteView byteView_read byteView_read64 byteView_write64)
open Crypto.HMACSHA256.X86_64 (store64_outside)
open Crypto.HMACSHA256.ARM64 (read64_byte)
open Crypto.ARM64.Imported (write64_byte)
open Native (VecOp vectorRun)

def storeVector (m : Mem) (address : Val) (value : BitVec 128) : Mem :=
  (m.writeSize .q address (value.setWidth 64)).writeSize .q (address + 8#64) ((value >>> 64).setWidth 64)

theorem storeVector_outside (m : Mem) (a : Val) (v : BitVec 128) (p : Val)
    (outside : ¬ ∃ j < 16, p = a + BitVec.ofNat 64 j) :
    (storeVector m a v).read p = m.read p := by
  let l : MemoryEffect := .write .q a (v.setWidth 64)
  let h : MemoryEffect := .write .q (a + 8#64) ((v >>> 64).setWidth 64)
  change (h.apply (l.apply m)).read p = m.read p
  rw [h.frame, l.frame]
  · rintro ⟨j, fit, eq⟩
    change j < 8 at fit
    exact outside ⟨j, by omega, eq⟩
  · rintro ⟨j, fit, eq⟩
    change j < 8 at fit
    exact outside ⟨8+j, by omega, by simpa only [BitVec.ofNat_add, BitVec.add_assoc] using eq⟩

theorem qword_written_byte (m : Mem) (a v : Val) (j : Fin 8) :
    (m.writeSize .q a v).read (a + BitVec.ofNat 64 j.val) = v.extractLsb' (8*j.val) 8 := by
  rw [← byteView_read, byteView_write64]
  exact write64_byte (byteView m) a v j

theorem qword_read_byte (m : Mem) (a : Val) (j : Fin 8) :
    (m.readSize .q a).extractLsb' (8*j.val) 8 = m.read (a + BitVec.ofNat 64 j.val) := by
  rw [byteView_read64]
  exact read64_byte (byteView m) a j

private theorem split16 (s : Cpu) (a : Val) :
    (s.readMem128 a).setWidth 64 = s.mem.readSize .q a ∧
    ((s.readMem128 a >>> 64).setWidth 64) = s.mem.readSize .q (a + 8#64) := by
  unfold Cpu.readMem128 Cpu.readMem
  constructor <;> bv_kernel

theorem storeVector_copy (s : Cpu) (m : Mem) (src dst : Val) (j : Fin 16) :
    (storeVector m dst (s.readMem128 src)).read (dst + BitVec.ofNat 64 j.val) =
      s.mem.read (src + BitVec.ofNat 64 j.val) := by
  unfold storeVector
  rw [(split16 s src).1, (split16 s src).2]
  by_cases low : j.val < 8
  · let k : Fin 8 := ⟨j, low⟩
    have outside : 8 ≤ ((dst + BitVec.ofNat 64 j.val) - (dst + 8#64)).toNat := by
      have same : (dst + BitVec.ofNat 64 j.val) - (dst + 8#64) = BitVec.ofNat 64 j.val - 8#64 := by bv_omega
      rw [same, BitVec.toNat_sub]
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have h := j.isLt; omega : j.val < 2^64),
        Nat.mod_eq_of_lt (by decide : 8 < 2^64)]
      omega
    rw [store64_outside _ _ _ _ outside]
    exact (qword_written_byte m dst (s.mem.readSize .q src) k).trans (qword_read_byte s.mem src k)
  · let k : Fin 8 := ⟨j.val - 8, by have h := j.isLt; omega⟩
    have split (a : Val) : a + BitVec.ofNat 64 j.val = a + 8#64 + BitVec.ofNat 64 k.val := by
      have n : j.val = 8 + (j.val - 8) := by omega
      change a + BitVec.ofNat 64 j.val = a + 8#64 + BitVec.ofNat 64 (j.val - 8)
      conv_lhs => rw [n, BitVec.ofNat_add, ← BitVec.add_assoc]
    rw [split dst, split src]
    exact (qword_written_byte _ _ _ k).trans (qword_read_byte _ _ k)

theorem zeroed_mem (s : Cpu) :
    (vectorRun VectorBlock.zero.code s).mem =
      storeVector (storeVector s.mem (s.regs.get .rsp + 576#64) 0) (s.regs.get .rsp + 592#64) 0 := by
  simp [vectorRun, VectorBlock.code, VecOp.apply, Cpu.setRip, Cpu.writeMem128, Cpu.writeMem,
    Cpu.setXmm, Cpu.getXmm, Xmms.get_set_same, storeVector]

deriving instance DecidableEq for VectorBlock

theorem copied_mem (s : Cpu) (b : VectorBlock) (selected : b = .copyX ∨ b = .copyT) :
    let off : Val := if b = .copyX then 256 else 352
    (vectorRun b.code s).mem =
      storeVector (storeVector s.mem (s.regs.get .rsp + off) (s.readMem128 (s.regs.get .rsp)))
        (s.regs.get .rsp + off + 16#64) (s.readMem128 (s.regs.get .rsp + 16#64)) := by
  have h (a : Val) : a + 256#64 + 16#64 = a + 272#64 := by rw [BitVec.add_assoc]; rfl
  have k (a : Val) : a + 352#64 + 16#64 = a + 368#64 := by rw [BitVec.add_assoc]; rfl
  rcases selected with rfl | rfl <;>
    simp (config := {decide := true}) [vectorRun, VectorBlock.code, VecOp.apply, Cpu.setRip, Cpu.writeMem128,
      Cpu.writeMem, Cpu.setXmm, Cpu.getXmm, Xmms.get_set_same, Xmms.get_set_ne, storeVector, h, k,
      Cpu.readMem128, Cpu.readMem]

theorem prefix_mem (s : Cpu) :
    let sp := s.regs.get .rsp
    let r := s.regs.get .r12
    let a := s.regs.get .rbx
    let sig := storeVector (storeVector s.mem (sp + 480#64) (s.readMem128 r))
      (sp + 496#64) (s.readMem128 (r + 16#64))
    let tmp : Cpu := {s with mem := sig}
    (vectorRun VectorBlock.prefix.code s).mem =
      storeVector (storeVector sig (sp + 512#64) (tmp.readMem128 a))
        (sp + 528#64) (tmp.readMem128 (a + 16#64)) := by
  simp (config := {decide := true}) [vectorRun, VectorBlock.code, VecOp.apply, Cpu.setRip, Cpu.writeMem128,
    Cpu.writeMem, Cpu.setXmm, Cpu.getXmm, Xmms.get_set_same, Xmms.get_set_ne, storeVector,
    Cpu.readMem128, Cpu.readMem]

theorem copyBytes {s : Cpu} {m : Mem} {src dst : Val} (j : Fin 32) :
    (storeVector (storeVector m dst (s.readMem128 src)) (dst + 16#64) (s.readMem128 (src + 16#64))).read
        (dst + BitVec.ofNat 64 j.val) = s.mem.read (src + BitVec.ofNat 64 j.val) := by
  by_cases low : j.val < 16
  · rw [storeVector_outside]
    · exact storeVector_copy s m src dst ⟨j, low⟩
    · rintro ⟨k, fit, eq⟩
      have same : BitVec.ofNat 64 j.val = 16#64 + BitVec.ofNat 64 k := by bv_omega
      have number := congrArg BitVec.toNat same
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j.val < 2^64),
        Nat.mod_eq_of_lt (by omega : k < 2^64), Nat.mod_eq_of_lt (by omega : 16+k < 2^64)] at number
      change j.val = 16+k at number
      omega
  · let k : Fin 16 := ⟨j.val - 16, by have n := j.isLt; omega⟩
    have split (p : Val) : p + BitVec.ofNat 64 j.val = p + 16#64 + BitVec.ofNat 64 k.val := by
      have n : j.val = 16 + (j.val - 16) := by omega
      change p + BitVec.ofNat 64 j.val = p + 16#64 + BitVec.ofNat 64 (j.val - 16)
      conv_lhs => rw [n, BitVec.ofNat_add, ← BitVec.add_assoc]
    rw [split dst, split src]
    exact storeVector_copy s _ _ _ k

#print axioms storeVector_copy

end Crypto.Ed25519.Verify.X86_64
