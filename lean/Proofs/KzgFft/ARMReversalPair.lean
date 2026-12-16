import Proofs.KzgFft.ARMResume

namespace Crypto.KzgBitReversal.ARM64

open Crypto.Baseline
open Crypto.ARM64.Imported
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.AES128CTR.ARM64 (RegisterFrame nativeSaved)
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.KzgCellIndices.ARM64 (replay_observations)

open Crypto.BlsFp12Mul.ARM64 (view view_scoped code_view restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)
open Crypto.KzgCellIndices.ARM64 (observations_append)

open Crypto.ARM64.Linked (LinkedExecution Operation PureOperation)
open Crypto.Kzg.BatchInverse (Outside)

theorem paired_at {base other : Address} (a : Invocation base) (b : Invocation other) (eq : base = other)
    {Image : Type} {imageAt : Image → Arm64.Program} {r : Image} (entry : imageAt r = image base)
    (stack : a.cpu.sp = b.cpu.sp) (state : a.cpu.readReg64 .x0 = b.cpu.readReg64 .x0)
    (order : a.cpu.readReg64 .x1 = b.cpu.readReg64 .x1) (stride : a.cpu.readReg64 .x2 = b.cpu.readReg64 .x2)
    (link : a.cpu.readReg64 .lr = b.cpu.readReg64 .lr) (bits : a.bits = b.bits) (size : a.stride = b.stride) :
    ∃ s t events, LinkedExecution imageAt a.cpu events s ∧ LinkedExecution imageAt b.cpu events t ∧
      events.length ≤ stepBound a.bits a.stride ∧ NativeResult a s ∧ NativeResult b t := by
  subst other
  exact reversal_pair a b entry stack state order stride link bits size

end Crypto.KzgBitReversal.ARM64
set_option autoImplicit false
namespace Crypto.Kzg.Fft.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 4200000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
set_option linter.unusedSimpArgs false


set_option maxHeartbeats 3200000
variable {c : Context} {s t : State}

open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.Kzg.BatchInverse (Stored stored_limbs)

open Crypto.KzgBitReversal (arena)
open Crypto.KzgBitReversal.ARM64 (Invocation codeRegion inputRegion)

def reversalCost (k : Nat) := Crypto.KzgBitReversal.ARM64.stepBound k 32

theorem reverse_pair {d : Context} (same : Public c d)
    (a : Dispatched c s) (b : Dispatched d t) (r : ReversalImage c) (q : ReversalImage d) :
    ∃ u v events, c.Path s events u ∧ d.Path t events v ∧
      events.length ≤ reversalCost c.req.k ∧ StageEntry c u ∧ StageEntry d v := by
  have addr : revAt c = revAt d := by rw [revAt,revAt,same.base]
  have state : s.readReg64 .x0 = t.readReg64 .x0 := by rw [a.state,b.state,same.req]
  have count : s.readReg64 .x1 = t.readReg64 .x1 := by rw [a.count,b.count,same.req]
  have stride : s.readReg64 .x2 = t.readReg64 .x2 := by rw [a.stride,b.stride,strideAt,strideAt,same.base]
  have bits : c.req.k = d.req.k := congrArg Request.k same.req
  have stack : s.sp = t.sp := by rw [a.stack,b.stack,same.stack]
  have ret : s.readReg64 .lr = t.readReg64 .lr := by rw [a.ret,b.ret,same.base]
  obtain ⟨u,v,es,x,y,le,lft,rgt⟩ := Crypto.KzgBitReversal.ARM64.paired_at
    (a.invocation r) (b.invocation q) addr (imageAt := imageAt c.base) (r := .reversal)
    rfl stack state count stride ret bits rfl
  have left : c.Path s es u := x
  have right : d.Path t es v := by rw [Context.Path,← same.base];exact y
  exact ⟨u,v,es,left,right,le,a.resume r left lft,b.resume q right rgt⟩

#print axioms reverse_pair
end Crypto.Kzg.Fft.ARM64
