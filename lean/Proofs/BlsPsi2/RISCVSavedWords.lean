import Proofs.BlsPsi2.RISCVPlatform

namespace Crypto.BlsPsi2.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word read64_eq_of_cells)
open Crypto.BlsPsi2.RISCVScalar (savedSlots writeSaves)

def savedArea (s : CPU) : Region := regionSlice (frame s) 1840 104

theorem saved_area_base (s : CPU) : (savedArea s).base = s.reg 2 - 112#64 := by
  change s.reg 2 - 1952#64 + 1840#64 = _
  bv_omega

private theorem write_saved (s : CPU) :
    writeSaves s (s.reg 2-304#64) savedSlots =
    writeWords s.mem (s.reg 2-112#64) (fun i => s.reg (frameSlot i).register) 13 := by
  let slot := fun i : Nat => (BitVec.ofNat 64 (192 + 8 * i), (frameSlot i).register)
  have pattern : savedSlots = (List.range 13).map slot := by decide +kernel
  have addr (i : Nat) :
      s.reg 2-304#64+(slot i).1 = s.reg 2-112#64+BitVec.ofNat 64 (8 * i) := by
    change s.reg 2-304#64+BitVec.ofNat 64 (192 + 8 * i) = _
    rw [BitVec.ofNat_add,← BitVec.add_assoc]
    congr 1
    bv_omega
  rw [pattern]
  unfold writeSaves
  generalize 13 = n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.foldl_append, ih, writeWords]
    change (writeWords s.mem (s.reg 2-112#64) (fun i => s.reg (frameSlot i).register) n).write64
        (s.reg 2-304#64+(slot n).1) (s.reg (slot n).2) = _
    rw [addr]

attribute [local irreducible] scannedCPU scanCPU savedCPU affineCPU in
set_option maxRecDepth 14000 in
set_option maxHeartbeats 4000000 in
theorem affine_entry_words {base : Addr} (c : Invocation base) :
    StackWords c.cpu (affineCPU c.cpu) := by
  have scan := scan_entry c.cpu
  have scanned := scan_many (scanCPU c.cpu) scan.count 12 (by decide)
  have memory : (scannedCPU c.cpu).mem = (scanCPU c.cpu).mem := by
    rw [scannedCPU]
    exact scanned.mem
  have saved : (savedCPU c.cpu).mem = writeSaves c.cpu (c.cpu.reg 2-304#64) savedSlots :=
    by rw [savedCPU]; exact (frame_effect c.cpu).mem
  have initial (i : Fin 13) :
      (affineCPU c.cpu).mem.read64 (savedAddress c.cpu i) = c.cpu.reg (frameSlot i.val).register := by
    have mem : (affineCPU c.cpu).mem =
        writeWords c.cpu.mem (c.cpu.reg 2-112#64) (fun j => c.cpu.reg (frameSlot j).register) 13 :=
      (affine_entry c).scanMemory.trans (memory.trans (scan.memory.trans (saved.trans (write_saved c.cpu))))
    exact (congrArg (fun m : Arm64.Memory => m.read64 (savedAddress c.cpu i)) mem).trans
      (writeWords_word _ _ _ 13 i.val i.isLt (by decide))
  exact ⟨initial 0,initial⟩

theorem preserve_words {base : Addr} (c : Invocation base) {s t : CPU}
    (saved : StackWords c.cpu s) (same : ∀ p, (savedArea c.cpu).Contains p → t.mem.cells p = s.mem.cells p) :
    StackWords c.cpu t := by
  have equal (i : Fin 13) : t.mem.read64 (savedAddress c.cpu i) = s.mem.read64 (savedAddress c.cpu i) := by
    apply read64_eq_of_cells
    intro j
    apply same
    have valid : (savedArea c.cpu).Valid :=
      Crypto.HMACSHA256.regionSlice_valid _ _ _ (frame_valid c) (by change 1840 + 104 ≤ 1952; decide)
    have low : 8 * i.val + j.val < (savedArea c.cpu).bytes := by
      change 8 * i.val + j.val < 104
      have hi := i.isLt
      have hj := j.isLt
      omega
    have h := Crypto.ARM64.Imported.caller_region_contains_offset _ valid (8 * i.val + j.val) low
    simpa only [savedAddress, saved_area_base, BitVec.ofNat_add, BitVec.add_assoc] using h
  exact ⟨(equal 0).trans saved.link,fun i => (equal i).trans (saved.registers i)⟩

end Crypto.BlsPsi2.RISCV64
