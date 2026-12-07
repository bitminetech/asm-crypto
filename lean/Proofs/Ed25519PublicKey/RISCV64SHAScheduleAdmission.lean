import Models.SHA512BlocksImage
import Proofs.Ed25519PublicKey.RISCV64SHAScheduleFootprint
import Proofs.SHA512Block.RISCV64BlockStartImages

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Access Width Memory)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.ARM64.Imported (allPerm_true_iff)

private abbrev image := Crypto.SHA512Blocks.Image.RISCV64

structure SHAScheduleMemory (base window : Addr) (s : CPU) : Prop where
  text : CallerText image base 1540 s
  pc : s.pc = base + 104#64
  even : s.pc.toNat % 2 = 0
  count : s.reg 28#5 = 64#64
  pointer : s.reg 25#5 = window + 128#64
  ram : RAMWindow window 640
  aligned : window.toNat % 8 = 0
  read : ∀ j < 640, s.mem.canRead (window + BitVec.ofNat 64 j) 1 = true
  write : ∀ j < 640, s.mem.canWrite (window + BitVec.ofNat 64 j) 1 = true

theorem shaReadFromBytes (m : Memory) (p : Addr) (n : Nat)
    (each : ∀ i < n, m.canRead (p + BitVec.ofNat 64 i) 1 = true) : m.canRead p n = true := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have first : m.canRead p 1 = true := by simpa using each 0 (by omega)
    have rest : m.canRead (p + 1#64) n = true := by
      apply ih
      intro i fit
      change m.canRead (p + BitVec.ofNat 64 1 + BitVec.ofNat 64 i) 1 = true
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact each (1 + i) (by omega)
    simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
      Bool.and_true, Bool.and_eq_true] at first
    simp only [Arm64.Memory.canRead, Bool.and_eq_true] at rest
    simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree, Bool.and_eq_true]
    exact ⟨⟨first.1, rest.1⟩, ⟨first.2, rest.2⟩⟩

set_option maxRecDepth 8192 in
theorem seedSHASchedule_fromMemory {base window : Addr} {s : CPU} (entry : SHAScheduleMemory base window s) :
    SegmentAccess scheduleIterationImage (scheduleIterations 64) s (runSchedule 64 s) := by
  have split : image.take 31 ++ scheduleIterationImage ++ image.drop 60 = image := by decide +kernel
  have atSchedule : s.reg 25#5 = window + wordOffset 16 := entry.pointer
  have ram (i : Nat) (fit : i < 80) : RAMWindow (window + wordOffset i) 8 :=
    entry.ram.offset (k := 8 * i) (size := 8) (by omega) (by decide)
  have offsetAligned (i : Nat) (fit : i < 80) : (wordOffset i).toNat % 8 = 0 := by
    rw [wordOffset, BitVec.toNat_ofNat]
    omega
  have grants (a : Access) (present : a ∈ dataEvents (scheduleIterations 64) s) :
      a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
    rcases shaSchedule_dataBounds s 64 16 (by decide) (by decide) window atSchedule entry.count a present with read | write
    · obtain ⟨i, fit, rfl⟩ := read
      simp only [Access.permitted, Width.bytes, Access.span, Bool.and_eq_true, beq_iff_eq]
      refine ⟨⟨aligned_add _ _ entry.aligned (offsetAligned i fit), ?_⟩, ram i fit⟩
      apply shaReadFromBytes
      intro k small
      rw [wordOffset, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact entry.read _ (by omega)
    · obtain ⟨i, _, fit, rfl⟩ := write
      simp only [Access.permitted, Width.bytes, Access.span, Bool.and_eq_true, beq_iff_eq]
      refine ⟨⟨aligned_add _ _ entry.aligned (offsetAligned i fit), ?_⟩, ram i fit⟩
      apply (allPerm_true_iff _ _ _ _).mpr
      intro k small
      rw [wordOffset, BitVec.add_assoc, ← BitVec.ofNat_add]
      have byte := (allPerm_true_iff _ _ _ _).mp (entry.write (8 * i + k) (by omega)) 0 (by decide)
      simpa using byte
  have placed := segmentFromLoadedText base (image.take 31) scheduleIterationImage (image.drop 60)
    (scheduleIterations 64) entry.pc entry.even (by rw [split]; exact entry.text.loaded) 1540 entry.text.ram entry.text.exec
    (by decide +kernel) (by unfold ChunkPacked; decide +kernel) (fun a h => (grants a h).1) (fun a h => (grants a h).2)
  rw [schedule_exec] at placed
  exact placed

end Crypto.Ed25519.PublicKey.RISCV64
