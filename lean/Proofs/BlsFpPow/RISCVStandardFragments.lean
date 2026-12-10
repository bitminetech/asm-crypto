import Proofs.BlsFpPow.RISCVStandardAuthority

namespace Crypto.BlsFpPow.RISCV64.Standard

open Crypto.BlsFpPow.RISCV64 (Op)

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.SailPort (ChunkCodePlacement OperandMemory RAMWindow)
open Crypto.Keccak256 (DecodedBytes CodeLoaded instructionAt decodedBytes byteLength)
open Crypto.ARM64.Imported (allPerm_true_iff read8_of_cell)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)

theorem parsed_site {off : Nat} {op : Op} (decoded : parse off = some op) :
    Nonempty (DecodedBytes decodeChunk Op.width Crypto.BlsFpPow.Standard.riscvInstructions 0 off op) := by
  unfold parse instructionAt at decoded
  obtain ⟨sites, scanned, found⟩ := Option.bind_eq_some_iff.mp decoded
  obtain ⟨entry, selected, shape⟩ := Option.bind_eq_some_iff.mp found
  have exactEntry : entry = (off, op) :=
    Prod.ext (by simpa using List.find?_some selected) (Option.some.inj shape)
  have member := List.mem_of_find?_eq_some selected
  rw [exactEntry] at member
  exact decodedBytes scanned member

theorem Serial.single {base : Addr} {s : CPU} {off : Nat} {op : Op}
    (decoded : parse off = some op) (pc : s.pc = base + BitVec.ofNat 64 off)
    (code : Code base s) (placement : ChunkCodePlacement Crypto.BlsFpPow.Standard.riscvInstructions base s.mem)
    (operands : OperandMemory s (op.accesses s)) :
    Serial base s [op.accesses s] (op.step s) := by
  obtain ⟨site⟩ := parsed_site decoded
  exact .step site pc code placement operands (.nil _)

theorem Serial.keeps_placement {base addr : Addr} {s t : CPU} {events : List (List Access)}
    (run : Serial base s events t) {bytes : List (Array UInt8)}
    (placement : ChunkCodePlacement bytes addr s.mem) :
    ChunkCodePlacement bytes addr t.mem := by
  refine ⟨placement.window, ?_, placement.packed⟩
  simp only [Arm64.Memory.canExec, allPerm_eq_of_perm run.keeps_permission (·.x)]
  exact placement.executable

set_option maxRecDepth 18000 in
theorem Serial.keeps_own_code {base : Addr} {s t : CPU} {events : List (List Access)}
    (run : Serial base s events t) (code : Code base s) (placement : ChunkCodePlacement Crypto.BlsFpPow.Standard.riscvInstructions base s.mem) :
    Code base t := by
  apply run.keeps_code code
  intro i fits
  exact (allPerm_true_iff s.mem (·.x) base (byteLength Crypto.BlsFpPow.Standard.riscvInstructions + 2)).mp placement.executable i
    (fits.trans_le (Nat.le_add_right _ _))

def addresses : List Op → Nat → List Nat
  | [], _ => []
  | op :: tail, off => off :: addresses tail (off + op.width)

def operandsAllowed (base : Addr) : List Op → Nat → CPU → Prop
  | [], _, _ => True
  | op :: tail, off, s => s.pc = base + BitVec.ofNat 64 off ∧ OperandMemory s (op.accesses s) ∧
      operandsAllowed base tail (off + op.width) (op.step s)

def observations : List Op → CPU → List (List Access)
  | [], _ => []
  | op :: tail, s => op.accesses s :: observations tail (op.step s)

theorem checked_fragment {base : Addr} {s : CPU} {off : Nat} {ops : List Op}
    (checked : (addresses ops off).map parse = ops.map some)
    (code : Code base s) (placement : ChunkCodePlacement Crypto.BlsFpPow.Standard.riscvInstructions base s.mem)
    (grants : operandsAllowed base ops off s) :
    Serial base s (observations ops s) (execute ops s) := by
  induction ops generalizing s off with
  | nil => exact .nil _
  | cons op ops ih =>
    simp only [addresses, List.map_cons, List.cons.injEq] at checked
    obtain ⟨position, here, later⟩ := grants
    have instructions := Serial.single checked.1 position code placement here
    have rest := ih checked.2 (instructions.keeps_own_code code placement)
      (instructions.keeps_placement placement) later
    exact instructions.append rest

end Crypto.BlsFpPow.RISCV64.Standard
