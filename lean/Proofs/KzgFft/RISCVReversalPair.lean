import Proofs.KzgFft.RISCVResume

namespace Crypto.KzgBitReversal.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg Access MemorySchedule BorrowAgreement memoryEvent)
open Crypto.Poly1305.RISCV64 (Op execute Replay ScheduledExecution CodeGrants loaded PublicFlow decodeChunk observations observations_append)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions within_scope)
open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_region_contains_offset read8_of_cell)

open Crypto.BlsFp6Mul.RISCV64 (view restrictMem restricted_scope restricted_read8 restricted_read64
  restricted_read restricted_exec poly_restore_replay)
open Crypto.X25519.Add.RISCV64 (execute_append)

theorem paired_at {base other : Addr} (a : Invocation base) (b : Invocation other) (eq : base = other)
    (same : a.cpu.reg 1#5 = b.cpu.reg 1#5 ∧ a.cpu.reg 10#5 = b.cpu.reg 10#5 ∧
      a.bits = b.bits ∧ a.stride = b.stride ∧ a.cpu.reg 11#5 = b.cpu.reg 11#5 ∧ a.cpu.reg 12#5 = b.cpu.reg 12#5) :
    ∃ s t events, Replay riscvInstructions base a.cpu (callCode a.bits a.stride) events s ∧
      Replay riscvInstructions other b.cpu (callCode b.bits b.stride) events t ∧
      events.length ≤ 2 + stepBound a.bits a.stride ∧ NativeResult a s ∧ NativeResult b t := by
  subst other
  exact reversal_pair a b same

end Crypto.KzgBitReversal.RISCV64
set_option autoImplicit false
namespace Crypto.Kzg.Fft.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Crypto.RISCV64 (CPU Access)
open Crypto.Kzg.Fft.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 4200000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (Op runCode observations DataGrants scalar)
set_option linter.unusedSimpArgs false


set_option maxHeartbeats 3200000
variable {c : Context} {s t : CPU}

open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.Kzg.BatchInverse (Stored stored_limbs)

open Crypto.KzgBitReversal (arena)
open Crypto.KzgBitReversal.RISCV64 (Invocation codeRegion inputRegion)

def reversalCost (k : Nat) := 2 + Crypto.KzgBitReversal.RISCV64.stepBound k 32

theorem reverse_pair {d : Context} (same : Public c d)
    (a : Dispatched c s) (b : Dispatched d t) (r : ReversalImage c) (q : ReversalImage d) :
    ∃ u v events, c.Path s events u ∧ d.Path t events v ∧
      events.length ≤ reversalCost c.req.k ∧ StageEntry c u ∧ StageEntry d v := by
  have addr : revAt c = revAt d := by rw [revAt,revAt,same.base]
  have state : s.reg 10#5 = t.reg 10#5 := by rw [a.state,b.state,same.req]
  have count : s.reg 11#5 = t.reg 11#5 := by rw [a.count,b.count,same.req]
  have stride : s.reg 12#5 = t.reg 12#5 := by rw [a.stride,b.stride,strideAt,strideAt,same.base]
  have bits : c.req.k = d.req.k := congrArg Request.k same.req
  have ret : s.reg 1#5 = t.reg 1#5 := by rw [a.ret,b.ret,same.base]
  obtain ⟨u,v,es,x,y,le,lft,rgt⟩ := Crypto.KzgBitReversal.RISCV64.paired_at
    (a.invocation r) (b.invocation q) addr ⟨ret,state,bits,rfl,count,stride⟩
  have left : c.Path s es u := embed_scalar (r := .reversal) rfl x
  have right : d.Path t es v := embed_scalar (r := .reversal) rfl y
  exact ⟨u,v,es,left,right,le,a.resume r left lft,b.resume q right rgt⟩

#print axioms reverse_pair
end Crypto.Kzg.Fft.RISCV64
