import Models.SHA512BlocksImage
import Proofs.Ed25519PublicKey.RISCV64SHARoundEntryAdmission

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Access Width)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64

private abbrev image := Crypto.SHA512Blocks.Image.RISCV64

theorem groups_exec (n : Nat) (s : CPU) : execute (iterateGroups n) s = runGroups n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [iterateGroups, execute_append, execute_append, ih, runGroups]

structure SHARoundsMemory (base : Addr) (s : CPU) : Prop where
  text : CallerText image base 1540 s
  pc : s.pc = base + 250#64
  even : s.pc.toNat % 2 = 0
  count : s.reg 26#5 = 10#64
  tableRAM : RAMWindow (s.reg 24#5) 640
  messageRAM : RAMWindow (s.reg 25#5) 640
  tableAligned : (s.reg 24#5).toNat % 8 = 0
  messageAligned : (s.reg 25#5).toNat % 8 = 0
  tableRead : ∀ j < 80, s.mem.canRead (s.reg 24#5 + wordOffset j) 8 = true
  messageRead : ∀ j < 80, s.mem.canRead (s.reg 25#5 + wordOffset j) 8 = true

set_option maxRecDepth 8192 in
theorem seedSHARounds_fromMemory {base : Addr} {s : CPU} (entry : SHARoundsMemory base s) :
    SegmentAccess roundLoopImage (iterateGroups 10) s (runGroups 10 s) := by
  have split : image.take 72 ++ roundLoopImage ++ image.drop 394 = image := by decide +kernel
  have read (p : Addr) (window : RAMWindow p 640) (alignment : p.toNat % 8 = 0)
      (grant : ∀ j < 80, s.mem.canRead (p + wordOffset j) 8 = true)
      (i : Nat) (fit : i < 80) :
      let a : Access := .read (p + wordOffset i) .double
      a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
    have even : (wordOffset i).toNat % 8 = 0 := by
      rw [wordOffset, BitVec.toNat_ofNat]
      omega
    simp only [Access.permitted, Width.bytes, Access.span, Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨aligned_add _ _ alignment even, grant i fit⟩,
      window.offset (k := 8 * i) (size := 8) (by omega) (by decide)⟩
  have grants (a : Access) (present : a ∈ dataEvents (iterateGroups 10) s) :
      a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
    obtain ⟨j, fit, tbl | sched⟩ := shaRounds_dataBounds s 10 (by decide) entry.count a present
    · rw [tbl]
      exact read _ entry.tableRAM entry.tableAligned entry.tableRead j fit
    · rw [sched]
      exact read _ entry.messageRAM entry.messageAligned entry.messageRead j fit
  have placed := segmentFromLoadedText base (image.take 72) roundLoopImage (image.drop 394) (iterateGroups 10)
    entry.pc entry.even (by rw [split]; exact entry.text.loaded) 1540 entry.text.ram entry.text.exec
    (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
    (fun a h => (grants a h).1) (fun a h => (grants a h).2)
  rw [groups_exec] at placed
  exact placed

end Crypto.Ed25519.PublicKey.RISCV64
