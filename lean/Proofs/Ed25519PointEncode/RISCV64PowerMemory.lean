import Proofs.Ed25519PointEncode.RISCV64PowerAreas

namespace Crypto.Ed25519.PointEncode.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.Baseline
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedPhase CallerText PermittedNativeTrace)
open Crypto.Ed25519.FePow.RISCV64 (ByteArea)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.X25519.Add.RISCV64 (memoryWords)

theorem powerText {base address : Addr} (c : Invocation base) {image : List (Array UInt8)} {bytes : Nat}
    (text : CallerText image address bytes c.cpu) : CallerText image address bytes (powerEntry c.cpu) := by
  have savedText := text.segment (saved_placement c) (by decide +kernel) rfl
  exact savedText.segment (powerPlacement c) (by decide +kernel) rfl

open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canRead)
open Crypto.HMACSHA256.RISCV64 (frameSlot)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3500000 in
theorem memoryAtPower {base : Addr} (c : Invocation base) :
    (powerEntry c.cpu).mem =
      writeWords c.cpu.mem (savedBase c.cpu) (fun i => c.cpu.reg (frameSlot i).register) 13 := by
  rw [powerEntry, (powerArguments _).memory]
  unfold saved encodeEntryCode
  rw [execute_append]
  have effect (t : CPU) :
      (execute [Crypto.Poly1305.RISCV64.scalar (.add 8 0 11) 2,
        Crypto.Poly1305.RISCV64.scalar (.add 9 0 10) 2] t).mem = t.mem := by
    simp [execute, Crypto.Poly1305.RISCV64.scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, CPU.put, CPU.advance]
  exact (effect _).trans (caller_enter_execution c.cpu 96).2.2

theorem powerCanRead {base addr : Addr} (c : Invocation base) {n : Nat}
    (h : c.cpu.mem.canRead addr n = true) : (powerEntry c.cpu).mem.canRead addr n = true := by
  rw [memoryAtPower c]
  exact writeWords_canRead _ _ _ _ _ _ h

theorem powerCanWrite {base addr : Addr} (c : Invocation base) {n : Nat}
    (h : c.cpu.mem.canWrite addr n = true) : (powerEntry c.cpu).mem.canWrite addr n = true := by
  unfold Arm64.Memory.canWrite at h ⊢
  rw [allPerm_eq_of_perm (power_path c).permissions]
  exact h

theorem powerArea {base address : Addr} (c : Invocation base) {n : Nat}
    (h : ByteArea c.cpu address n) : ByteArea (powerEntry c.cpu) address n :=
  ⟨h.ram, h.aligned, fun i hi => powerCanRead c (h.read i hi),
    fun i hi => powerCanWrite c (h.write i hi)⟩

theorem powerOutside {base : Addr} (c : Invocation base) (p : Addr) (outside : ¬(stackRegion c.cpu).Contains p)
    (readOnly : readFootprint base c.cpu p) :
    (powerEntry c.cpu).mem.cells p = c.cpu.mem.cells p := by
  have notWritable : ((c.cpu.mem.perm p).w && !(c.cpu.mem.perm p).x) = false := by
    cases h : (c.cpu.mem.perm p).w && !(c.cpu.mem.perm p).x
    · rfl
    · rcases c.permissions.write p h with stack | output
      · exact False.elim (outside stack)
      · exact False.elim (c.outputShared p output readOnly)
  obtain ⟨events, path⟩ := power_path c
  have permitted {s t : CPU} {events : List (List Crypto.RISCV64.Access)}
      (trace : Crypto.Ed25519.PublicKey.RISCV64.BorrowedSailTrace (borrow base c.cpu).protected s events t) :
      PermittedNativeTrace s events t := by
    induction trace with
    | nil => exact .nil _
    | step h _ tail => exact .step _ h.permitted.permitted tail
  exact (permitted path).readOnly p notWritable

private theorem powerWord {base : Addr} (c : Invocation base) {region : Region}
    (valid : region.Valid) (footprint : ∀ p, region.Contains p → readFootprint base c.cpu p)
    (off : Nat) (fits : off + 8 ≤ region.bytes) :
    (powerEntry c.cpu).mem.read64 (region.base + BitVec.ofNat 64 off) =
      c.cpu.mem.read64 (region.base + BitVec.ofNat 64 off) := by
  apply read64_eq_of_cells
  intro i
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have within := caller_region_contains_offset _ valid (off + i.val)
    (by have := i.isLt; omega)
  have read := footprint _ within
  exact powerOutside c _ (fun inside => c.stackShared _ inside read) read

theorem powerExponentWords {base : Addr} (c : Invocation base) :
    memoryWords (powerEntry c.cpu) (exponentRegion base).base =
      memoryWords c.cpu (exponentRegion base).base := by
  have footprint (p : Addr) (h : (exponentRegion base).Contains p) : readFootprint base c.cpu p :=
    .inr (.inr (.inr (.inr (.inl h))))
  have word (off : Nat) (fits : off + 8 ≤ 32) := powerWord c c.exponentRAM.noWrap footprint off fits
  have w0 := word 0 (by decide)
  simp only [BitVec.add_zero] at w0
  have w8 : (powerEntry c.cpu).mem.read64 ((exponentRegion base).base + 8) =
      c.cpu.mem.read64 ((exponentRegion base).base + 8) := word 8 (by decide)
  have w16 : (powerEntry c.cpu).mem.read64 ((exponentRegion base).base + 16) =
      c.cpu.mem.read64 ((exponentRegion base).base + 16) := word 16 (by decide)
  have w24 : (powerEntry c.cpu).mem.read64 ((exponentRegion base).base + 24) =
      c.cpu.mem.read64 ((exponentRegion base).base + 24) := word 24 (by decide)
  unfold memoryWords
  rw [w0, w8, w16, w24]

end Crypto.Ed25519.PointEncode.RISCV64
