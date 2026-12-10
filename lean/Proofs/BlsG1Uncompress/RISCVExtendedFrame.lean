import Proofs.BlsG1Uncompress.RISCVExtendedReplay
import Proofs.BlsG1Uncompress.RISCVStandardMixedFrame

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr Access)

private theorem poly_readonly {bytes : List (Array UInt8)} {base : Addr} {s t : CPU}
    {ops : List Crypto.Poly1305.RISCV64.Op} {events : List (List Access)}
    (run : Crypto.Poly1305.RISCV64.Replay bytes base s ops events t) (p : Addr)
    (readonly : let perm := s.mem.perm p; (perm.w && !perm.x) = false) : t.mem.cells p = s.mem.cells p := by
  induction run with
  | nil => rfl
  | @step s t op ops events fetched grants tail ih =>
    have first := op.protected_cell s p grants readonly
    have next : let perm := (op.step s).mem.perm p; (perm.w && !perm.x) = false := by
      simpa only [op.permissions s] using readonly
    exact (ih next).trans first

private theorem pow_serial_readonly {base : Addr} {s t : CPU} {events : List (List Access)}
    (run : Crypto.BlsFpPow.RISCV64.Standard.Serial base s events t) (p : Addr)
    (readonly : let perm := s.mem.perm p; (perm.w && !perm.x) = false) : t.mem.cells p = s.mem.cells p := by
  induction run with
  | nil => rfl
  | @step s t op off events decoded pc loaded placed grants tail ih =>
    have first := op.protected_cell s p grants.permitted readonly
    have next : let perm := (op.step s).mem.perm p; (perm.w && !perm.x) = false := by
      simpa only [op.permissions s] using readonly
    exact (ih next).trans first

private theorem pow_readonly {base : Addr} {s t : CPU} {events : List (List Access)}
    (run : Crypto.BlsFpPow.RISCV64.Standard.Native base s events t) (p : Addr)
    (readonly : let perm := s.mem.perm p; (perm.w && !perm.x) = false) : t.mem.cells p = s.mem.cells p := by
  induction run with
  | done => rfl
  | @wrapper s mid out a b front tail ih =>
    have next : let perm := mid.mem.perm p; (perm.w && !perm.x) = false := by
      simpa only [front.keeps_permission p] using readonly
    exact (ih next).trans (pow_serial_readonly front p readonly)
  | @product s mid out a b image placement front tail ih =>
    have next : let perm := mid.mem.perm p; (perm.w && !perm.x) = false := by
      simpa only [Crypto.BlsFpPow.RISCV64.Standard.Replay.keeps_perm front p] using readonly
    exact (ih next).trans (poly_readonly front p readonly)

private theorem sqrt_readonly {base : Addr} {s t : CPU} {events : List (List Access)}
    (run : Crypto.BlsFpSqrt.RISCV64.Standard.Native base s events t) (p : Addr)
    (readonly : let perm := s.mem.perm p; (perm.w && !perm.x) = false) : t.mem.cells p = s.mem.cells p := by
  induction run with
  | done => rfl
  | @block s mid out a b ops image loaded placement front tail ih =>
    have next : let perm := mid.mem.perm p; (perm.w && !perm.x) = false := by
      simpa only [Crypto.BlsFpPow.RISCV64.Standard.Replay.keeps_perm front p] using readonly
    exact (ih next).trans (poly_readonly front p readonly)
  | @power s mid out a b front tail ih =>
    have next : let perm := mid.mem.perm p; (perm.w && !perm.x) = false := by
      simpa only [front.perm p] using readonly
    exact (ih next).trans (pow_readonly front p readonly)

theorem ExtendedReplay.perm {base : Addr} {polyChildren scalarChildren : List (List (Array UInt8) × Addr)}
    {s t : CPU} {events : List (List Access)} (run : ExtendedReplay base polyChildren scalarChildren s events t) (p : Addr) :
    t.mem.perm p = s.mem.perm p := by
  induction run with
  | nil => rfl
  | mixed front tail ih => exact ih.trans (front.perm p)
  | sqrt front tail ih => exact ih.trans (front.perm p)

theorem ExtendedReplay.readonly_cell {base : Addr} {polyChildren scalarChildren : List (List (Array UInt8) × Addr)}
    {s t : CPU} {events : List (List Access)} (run : ExtendedReplay base polyChildren scalarChildren s events t) (p : Addr)
    (readonly : let perm := s.mem.perm p; (perm.w && !perm.x) = false) : t.mem.cells p = s.mem.cells p := by
  induction run with
  | nil => rfl
  | @mixed s mid out a b front tail ih =>
    have next : let perm := mid.mem.perm p; (perm.w && !perm.x) = false := by
      simpa only [front.perm p] using readonly
    exact (ih next).trans (front.readonly_cell p readonly)
  | @sqrt s mid out a b front tail ih =>
    have next : let perm := mid.mem.perm p; (perm.w && !perm.x) = false := by
      simpa only [front.perm p] using readonly
    exact (ih next).trans (sqrt_readonly front p readonly)

theorem ExtendedReplay.keeps_wrapper {base : Addr} {polyChildren scalarChildren : List (List (Array UInt8) × Addr)}
    {s t : CPU} {events : List (List Access)} (run : ExtendedReplay base polyChildren scalarChildren s events t)
    (image : CodeLoadedAt base s) (entry : Crypto.Poly1305.RISCV64.CodeGrants riscvInstructions base s) :
    CodeLoadedAt base t ∧ Crypto.Poly1305.RISCV64.CodeGrants riscvInstructions base t := by
  have same := Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm run.perm (·.x) base (Crypto.Keccak256.byteLength riscvInstructions)
  refine ⟨?_, ⟨entry.align, ?_⟩⟩
  · constructor
    · intro i inside
      have cell := run.readonly_cell (base + BitVec.ofNat 64 i) (image.readOnly i inside)
      exact (congrArg UInt8.ofBitVec (Crypto.ARM64.Imported.read8_of_cell _ cell)).trans (image.bytes i inside)
    · intro i inside
      simpa only [run.perm] using image.readOnly i inside
  · simpa only [Arm64.Memory.canExec, same] using entry.executable

end Crypto.BlsG1Uncompress.RISCV64
