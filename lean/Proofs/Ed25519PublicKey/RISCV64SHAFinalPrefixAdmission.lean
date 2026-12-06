import Proofs.Ed25519PublicKey.RISCV64CallerSHAFinalDispatch

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Access Width)
open Crypto.Poly1305.RISCV64
open Crypto.RISCV64.SailPort
open Crypto.SHA512Block.RISCV64

private abbrev image := Crypto.SHA512SeedImage.RISCV64.final

set_option maxRecDepth 8192 in
theorem seedFinalPrefix_dataEvents (s : CPU) (count : s.mem.read64 (s.reg 10#5 + 64#64) = 32#64) :
    dataEvents seedFinalPrefix s =
      [.read (s.reg 10#5 + 64#64) .double, .write (seedBuffer s + 32#64) .byte] := by
  have word : s.mem.read64 (s.regs[10] + 64#64) = 32#64 := by simpa [CPU.reg] using count
  simp (config := {decide := true}) [seedFinalPrefix, dataEvents, seedBuffer, Crypto.SHA512Block.RISCV64.scalar,
    Op.step, Op.accesses, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Width.load, Width.store, CPU.advance, CPU.put, CPU.reg, word,
    BitVec.add_assoc]

structure SHAFinalPrefixMemory (base : Addr) (s : CPU) : Prop where
  text : CallerText image base 310 s
  pc : s.pc = base + 28#64
  even : s.pc.toNat % 2 = 0
  count : s.mem.read64 (s.reg 10#5 + 64#64) = 32#64
  read : (Access.read (s.reg 10#5 + 64#64) .double).permitted s.mem = true
  write : (Access.write (seedBuffer s + 32#64) .byte).permitted s.mem = true
  countRAM : RAMWindow (s.reg 10#5 + 64#64) 8
  padRAM : RAMWindow (seedBuffer s + 32#64) 1

set_option maxRecDepth 8192 in
theorem seedFinalPrefix_fromMemory {base : Addr} {s : CPU} (entry : SHAFinalPrefixMemory base s) :
    SegmentAccess seedFinalPrefixImage seedFinalPrefix s (execute seedFinalPrefix s) := by
  have split : image.take 14 ++ seedFinalPrefixImage ++ image.drop 24 = image := by decide +kernel
  have grant (a : Access) (h : a ∈ dataEvents seedFinalPrefix s) :
      a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
    rw [seedFinalPrefix_dataEvents s entry.count] at h
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with rfl | rfl
    · exact ⟨entry.read, entry.countRAM⟩
    · exact ⟨entry.write, entry.padRAM⟩
  exact segmentFromLoadedText base (image.take 14) seedFinalPrefixImage (image.drop 24) seedFinalPrefix
    entry.pc entry.even (by rw [split]; exact entry.text.loaded) 310 entry.text.ram entry.text.exec
    (by decide +kernel) (by unfold ChunkPacked; decide +kernel) (fun a h => (grant a h).1) (fun a h => (grant a h).2)

end Crypto.Ed25519.PublicKey.RISCV64
