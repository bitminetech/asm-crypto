import Proofs.KzgBlobToPoly.RISCVParser

set_option autoImplicit false

namespace Crypto.Kzg.BlobToPoly.RISCV64.Parser

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.Baseline (BorrowScope)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restrictPerm restricted_read8)
open Crypto.Kzg.FrFromBytes (parse status)
open Crypto.Kzg.FrFromBytes.RISCV64 (encode stackRegion outputRegion)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.Kzg.FrFromDigest.RISCV64 (savedReg)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)

theorem digest_view (region : BorrowScope) (m : Arm64.Memory) (p : Addr) :
    digestAt (restrictMem region m) p = digestAt m p := by
  simp only [digestAt, AES128GHASH.RV64.octets, restricted_read8]

theorem cells_view_exclusive (sc : BorrowScope) (mem : Arm64.Memory) (p : Addr)
    (held : sc.exclusive p) : (restrictMem sc mem).cells p = mem.cells p := by
  have inScope : sc.protected p := .inr held
  unfold restrictMem restrictPerm
  simp only [inScope, held, if_true, decide_true, Bool.and_true]
  cases shape : mem.cells p with
  | none => rfl
  | some pair =>
    obtain ⟨perm, byte⟩ := pair
    cases perm with
    | none => rfl
    | some flags => cases flags; rfl

structure Effect (s out : CPU) : Prop where
  status : out.reg 10#5 = status (digestAt s.mem (s.reg 10#5))
  bytes : match parse (digestAt s.mem (s.reg 10#5)) with
    | some expected => encode (readLimbs out.mem (outputRegion s).base) = expected
    | none => ∀ p, (outputRegion s).Contains p → out.mem.cells p = s.mem.cells p
  returned : out.pc = s.reg 1#5
  sp : out.reg 2#5 = s.reg 2#5
  saved : ∀ i : Fin 13, out.reg (savedReg i) = s.reg (savedReg i)
  fixed : ∀ r ∈ ([3#5, 4#5] : List Reg), out.reg r = s.reg r
  frame : ∀ p, ¬(stackRegion s).Contains p → ¬(outputRegion s).Contains p →
    out.mem.cells p = s.mem.cells p

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem Execution.effect {base : Addr} {s out : CPU} {events : List (List Access)}
    {h : Passing (parserBase base) s} (run : Execution h events out) : Effect s out := by
  let region := childScope (parserBase base) s
  have result := run.result
  have memory := result.bytes
  change (match parse (digestAt (restrictMem region s.mem) (s.reg 10#5)) with
    | some expected =>
      encode (readLimbs (restrictMem region out.mem) (outputRegion s).base) = expected
    | none => ∀ p, (outputRegion s).Contains p →
      (restrictMem region out.mem).cells p = (restrictMem region s.mem).cells p) at memory
  rw [digest_view] at memory
  refine ⟨?_, ?_, result.pc, result.sp, result.calleeSaved, result.fixed, ?_⟩
  · have supplied := result.status
    change out.reg 10#5 = status (digestAt (restrictMem region s.mem) (s.reg 10#5)) at supplied
    rwa [digest_view] at supplied
  · cases parsed : parse (digestAt s.mem (s.reg 10#5)) with
    | some expected =>
      rw [parsed, read_limbs_view] at memory
      exact memory
    | none =>
      rw [parsed] at memory
      intro p held
      have wrote : region.exclusive p := .inl held
      simpa only [cells_view_exclusive _ _ _ wrote] using memory p held
  · intro p awayStack awayOutput
    exact run.frame p (fun seen => seen.elim awayOutput awayStack)

end Crypto.Kzg.BlobToPoly.RISCV64.Parser
