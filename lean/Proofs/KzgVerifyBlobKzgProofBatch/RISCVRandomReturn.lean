import Proofs.KzgVerifyBlobKzgProofBatch.RISCVRandomDispatch
import Proofs.KzgVerifyBlobKzgProofBatch.RandomValue


set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 4600000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.NativeHash

open Crypto.Baseline (Region Address Authority)
open Crypto.Reference (ByteList)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.HMACSHA256.RISCV64 (ShaResources establish_sha_entry ShaCode)
open Crypto.RISCV64
open Crypto.HMACSHA256.RISCV64 (shaInstructionEvents ProgramExecution)

open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)
open Transcript (Writes digest)
open Crypto.Kzg.BatchImages.Workspace (blobData)

def stackArea (s : CPU) : Region :=
  callerStack s

structure Returned (s u : CPU) : Prop where
  pc : u.pc = s.reg 1
  stack : u.reg 2 = s.reg 2
  saved : savedRegisters u = savedRegisters s
  cursor : u.reg 24 = s.reg 24
  frame : ∀ p, ¬(stackArea s).Contains p → ¬(callerOutput s).Contains p →
    u.mem.cells p = s.mem.cells p

variable {base : Address} {s u : CPU} {m : ByteList} {l : Log}
  {r : Region} {n : Nat}

theorem Run.returns (h : Run base m s u l) : Returned s u := by
  exact ⟨h.result.returned,h.result.stack,h.result.saved,h.result.untouched _ (by decide),h.result.frame⟩

theorem Returned.writes (h : Returned s u)
    (ptr : s.reg 11 = (digest r n).base)
    (sep : (stackArea s).Disjoint r) :
    Writes r (blobData n + (56 + 160*n)) 32 s.mem u.mem := by
  have eq : callerOutput s = digest r n :=
    congrArg (fun p => (⟨p,32⟩ : Region)) ptr
  intro p hit out
  exact h.frame p (fun bad => sep p ⟨bad,hit⟩) (by rw [eq]; exact out)

#print axioms Run.returns
#print axioms Returned.writes
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.NativeHash
