import Proofs.SHA512Block.RISCV64SeedInitCall
import Proofs.Poly1305.RISCV64AeadGatePath
import Proofs.Ed25519PublicKey.RISCV64CallerText

namespace Crypto.SHA512Block.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512.RISCV64 (start_effect startCode middleCode endCode copies copyWord zeroCount pool buffer)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText segmentFromLoadedText)
open Crypto.ARM64.Imported (allPerm_true_iff caller_read_of_bytes)
open Crypto.Keccak256 (byteLength)

private def copyAccess (src dst : Addr) (i : Nat) : List Access :=
  [.read (src + BitVec.ofNat 64 (8 * i)) .double, .write (dst + BitVec.ofNat 64 (8 * i)) .double]

private theorem copyAccess_eq (s : CPU) (i : Nat) :
    dataEvents (copyWord i) s = copyAccess (s.reg 5#5) (s.reg 10#5) i := by
  simp (config := {decide := true}) [copyWord, copyAccess, dataEvents, Op.step, Op.accesses,
    Crypto.SHA512.RISCV64.scalar, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses, CPU.advance, CPU.put, CPU.reg]

private theorem copies_access (s : CPU) (n : Nat) :
    dataEvents (copies n) s = (List.range n).flatMap (copyAccess (s.reg 5#5) (s.reg 10#5)) ∧
      (execute (copies n) s).reg 5#5 = s.reg 5#5 ∧ (execute (copies n) s).reg 10#5 = s.reg 10#5 := by
  induction n with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ n ih =>
    rw [copies, dataEvents_append, execute_append, copyAccess_eq, ih.1, ih.2.1, ih.2.2]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    · exact (execute_keeps_register (copyWord n) _ 5#5 rfl).trans ih.2.1
    · exact (execute_keeps_register (copyWord n) _ 10#5 rfl).trans ih.2.2

theorem seedInit_dataEvents (s : CPU) :
    dataEvents Crypto.SHA512.rvOps s = (List.range 8).flatMap (copyAccess (pool s) (buffer s)) ++
      [.write (buffer s + 64#64) .double] := by
  let entry := execute startCode s
  let copied := execute (copies 8) entry
  have contents := copies_access entry 8
  have ptr : entry.reg 5#5 = pool s := by rw [show entry = _ from start_effect s]; simp
  have dst : entry.reg 10#5 = buffer s := by rw [show entry = _ from start_effect s]; simp [buffer]
  have counter (t : CPU) : dataEvents [zeroCount] t = [.write (t.reg 10#5 + 64#64) .double] := rfl
  have terminal (t : CPU) : dataEvents endCode t = [] := rfl
  rw [Crypto.SHA512.RISCV64.code_parts, List.append_assoc, dataEvents_append,
    show dataEvents startCode s = [] from rfl, List.nil_append]
  change dataEvents (middleCode ++ endCode) entry = _
  rw [dataEvents_append, terminal, List.append_nil, middleCode, dataEvents_append, contents.1, counter, contents.2.2, ptr, dst]

structure SeedInitAdmission (s : CPU) : Prop where
  code : CallerText Crypto.SHA512SeedImage.RISCV64.init s.pc 82 s
  pcAligned : s.pc.toNat % 2 = 0
  stateAligned : (buffer s).toNat % 8 = 0
  ivAligned : (pool s).toNat % 8 = 0
  stateRAM : RAMWindow (buffer s) 72
  ivRAM : RAMWindow (pool s) 64
  writable : s.mem.canWrite (buffer s) 72 = true
  readable : ∀ j < 64, s.mem.canRead (pool s + BitVec.ofNat 64 j) 1 = true

private theorem initPacked : ∀ c ∈ Crypto.SHA512SeedImage.RISCV64.init, ChunkPacked c := by
  unfold ChunkPacked
  decide +kernel

private theorem wordAligned (p : Addr) (aligned : p.toNat % 8 = 0) (j : Nat) :
    (p + BitVec.ofNat 64 (8 * j)).toNat % 8 = 0 := by
  apply aligned_add _ _ aligned
  rw [BitVec.toNat_ofNat]
  omega

private theorem initWrite (s : CPU) (entry : SeedInitAdmission s) (j : Nat) (small : j < 9) :
    let a := Access.write (buffer s + BitVec.ofNat 64 (8 * j)) .double
    a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
  simp only [Access.permitted, Crypto.RISCV64.Width.bytes, Bool.and_eq_true, beq_iff_eq]
  refine ⟨⟨wordAligned _ entry.stateAligned j, ?_⟩, entry.stateRAM.offset (size := 8) (by omega) (by decide)⟩
  apply (allPerm_true_iff _ _ _ _).mpr
  intro k inside
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact (allPerm_true_iff _ _ _ _).mp entry.writable _ (by omega)

private theorem initRead (s : CPU) (entry : SeedInitAdmission s) (j : Nat) (small : j < 8) :
    let a := Access.read (pool s + BitVec.ofNat 64 (8 * j)) .double
    a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
  simp only [Access.permitted, Crypto.RISCV64.Width.bytes, Bool.and_eq_true, beq_iff_eq]
  refine ⟨⟨wordAligned _ entry.ivAligned j, ?_⟩, entry.ivRAM.offset (size := 8) (by omega) (by decide)⟩
  apply caller_read_of_bytes
  intro k inside
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact entry.readable _ (by omega)

private theorem initAdmitted (s : CPU) (entry : SeedInitAdmission s) (a : Access)
    (inside : a ∈ dataEvents Crypto.SHA512.rvOps s) :
    a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
  rw [seedInit_dataEvents] at inside
  rcases List.mem_append.mp inside with copies | endPart
  · obtain ⟨i, hi, one⟩ := List.mem_flatMap.mp copies
    have bound := List.mem_range.mp hi
    simp only [copyAccess, List.mem_cons, List.not_mem_nil, or_false] at one
    rcases one with rfl | rfl
    · exact initRead s entry i bound
    · exact initWrite s entry i (by omega)
  · rw [List.mem_singleton] at endPart
    subst a
    exact initWrite s entry 8 (by decide)

set_option maxRecDepth 8192 in
theorem seedInit_fromCaller (s : CPU) (entry : SeedInitAdmission s) :
    SegmentAccess Crypto.SHA512SeedImage.RISCV64.init Crypto.SHA512.rvOps s (Crypto.SHA512.RISCV64.rvRun s) := by
  have bytes : loaded ([] ++ Crypto.SHA512SeedImage.RISCV64.init ++ []) s.pc s := by simpa using entry.code.loaded
  exact segmentFromLoadedText s.pc [] Crypto.SHA512SeedImage.RISCV64.init [] Crypto.SHA512.rvOps
    (by simp [byteLength]) entry.pcAligned bytes 82 entry.code.ram entry.code.exec (by decide +kernel)
    initPacked (fun a h => (initAdmitted s entry a h).1) (fun a h => (initAdmitted s entry a h).2)

end Crypto.SHA512Block.RISCV64
