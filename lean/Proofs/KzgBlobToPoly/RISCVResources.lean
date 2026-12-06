import Proofs.KzgBlobToPoly.RISCVIterationEntry

set_option autoImplicit false

namespace Crypto.Kzg.BlobToPoly.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access Width)
open Crypto.ARM64.Imported (caller_region_contains_offset allPerm_true_iff)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Poly1305.RISCV64 (CodeGrants Replay Op)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Keccak256 (byteLength)

private theorem replay_permitted {bytes : List (Array UInt8)} {base : Addr} {s t : CPU}
    {ops : List Op} {events : List (List Access)} (run : Replay bytes base s ops events t)
    (access : Access) (good : access.permitted s.mem = true) : access.permitted t.mem = true := by
  induction run with
  | nil => exact good
  | step _ _ _ ih => exact ih (Crypto.AES128CTR.RISCV64.Op.permitted_after (.core _) _ access good)

theorem Path.permitted {base : Addr} {s t : CPU} {events : List (List Access)}
    (ran : Path base s events t) (access : Access) (good : access.permitted s.mem = true) :
    access.permitted t.mem = true := by
  induction ran with
  | nil => exact good
  | cons _ run _ ih => exact ih (replay_permitted run access good)

private theorem replay_perm {bytes : List (Array UInt8)} {base : Addr} {s t : CPU}
    {ops : List Op} {events : List (List Access)} (run : Replay bytes base s ops events t)
    (p : Addr) : t.mem.perm p = s.mem.perm p := by
  induction run with
  | nil => rfl
  | step _ _ _ ih => exact ih.trans (Op.permissions _ _ _)

theorem Path.perm {base : Addr} {s t : CPU} {events : List (List Access)}
    (ran : Path base s events t) (p : Addr) : t.mem.perm p = s.mem.perm p := by
  induction ran with
  | nil => rfl
  | cons _ run _ ih => exact ih.trans (replay_perm run p)

theorem ParserResources.code {base : Addr} {c : Invocation base} {s : CPU}
    (resources : ParserResources c s) (image : Image) : CodeGrants image.bytes (image.address base) s := by
  refine ⟨c.codeAlign image, (allPerm_true_iff _ _ _ _).mpr ?_⟩
  intro off within
  exact (allPerm_true_iff _ _ _ _).mp (resources.executable image) off (by
    change off < byteLength image.bytes + 2
    omega)

theorem read_limbs_same {m n : Arm64.Memory} {r : Region} (valid : r.Valid) (size : 32 ≤ r.bytes)
    (frame : ∀ p, r.Contains p → m.cells p = n.cells p) :
    readLimbs m r.base = readLimbs n r.base := by
  have limb (off : Nat) (fits : off + 8 ≤ 32) :
      m.read64 (r.base + BitVec.ofNat 64 off) = n.read64 (r.base + BitVec.ofNat 64 off) := by
    apply read64_eq_of_cells
    intro i
    apply frame
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset r valid _ (by have := i.isLt; omega)
  have low := limb 0 (by decide)
  simp only [BitVec.add_zero] at low
  unfold readLimbs
  rw [low, limb 8 (by decide), limb 16 (by decide), limb 24 (by decide)]

theorem ParserResources.advance {base : Addr} {c : Invocation base} {s t : CPU}
    {events : List (List Access)} (resources : ParserResources c s) (run : Path base s events t)
    (pool : ∀ p, (poolArea base).Contains p → t.mem.cells p = s.mem.cells p)
    (radix : ∀ p, (radixArea base).Contains p → t.mem.cells p = s.mem.cells p) : ParserResources c t := by
  have read (p : Addr) (allowed : s.mem.canRead p 1 = true) : t.mem.canRead p 1 = true := by
    have safe : (Access.read p .byte).permitted s.mem = true := by simpa [Access.permitted, Width.bytes, Nat.mod_one] using allowed
    simpa [Access.permitted, Width.bytes, Nat.mod_one] using run.permitted (.read p .byte) safe
  have write (p : Addr) (allowed : s.mem.canWrite p 1 = true) : t.mem.canWrite p 1 = true := by
    have safe : (Access.write p .byte).permitted s.mem = true := by simpa [Access.permitted, Width.bytes, Nat.mod_one] using allowed
    simpa [Access.permitted, Width.bytes, Nat.mod_one] using run.permitted (.write p .byte) safe
  refine ⟨fun tag => (run.keeps_code (resources.code tag) (resources.loaded tag)).2, ?_,
    fun p hit => read p (resources.stackRead p hit), fun p hit => write p (resources.stackWrite p hit),
    fun p hit => write p (resources.outputWrite p hit), fun p hit => read p (resources.inputRead p hit),
    fun p hit => read p (resources.poolRead p hit), fun p hit => read p (resources.radixRead p hit), ?_, ?_, ?_⟩
  · intro img
    apply (allPerm_true_iff _ _ _ _).mpr
    intro i within
    rw [run.perm]
    exact (allPerm_true_iff _ _ _ _).mp (resources.executable img) i within
  · rw [read_limbs_same c.radixValid (by change 32 ≤ 32; decide) radix]
    exact resources.radix
  · rw [read_limbs_same c.poolValid (by change 32 ≤ 40; decide) pool]
    exact resources.constants
  · rw [← resources.inverse]
    apply read64_eq_of_cells
    intro j
    apply pool
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ c.poolValid _ (by change 32 + j.val < 40; have := j.isLt; omega)

theorem ParserResources.same_memory {base : Addr} {c : Invocation base} {s t : CPU}
    (resources : ParserResources c s) (same : t.mem = s.mem) : ParserResources c t := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Crypto.Poly1305.RISCV64.loaded, same]
  · exact resources.loaded
  · exact resources.executable
  · exact resources.stackRead
  · exact resources.stackWrite
  · exact resources.outputWrite
  · exact resources.inputRead
  · exact resources.poolRead
  · exact resources.radixRead
  · exact resources.radix
  · exact resources.constants
  · exact resources.inverse

end Crypto.Kzg.BlobToPoly.RISCV64
