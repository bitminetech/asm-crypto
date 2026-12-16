import Proofs.KzgFft.X86Resume

namespace Crypto.KzgBitReversal.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority authorized_event)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Keccak256 (byteLength)
open Crypto.X86_64 (Event ReportedAccess platformState)

theorem paired_at {base other : Val} (a : Invocation base) (b : Invocation other) (eq : base = other)
    (bits : a.bits = b.bits) (stride : a.stride = b.stride)
    (array : a.cpu.regs.get .rdi = b.cpu.regs.get .rdi)
    (stack : a.cpu.regs.get .rsp = b.cpu.regs.get .rsp)
    (n : a.cpu.regs.get .rsi = b.cpu.regs.get .rsi)
    (size : a.cpu.regs.get .rdx = b.cpu.regs.get .rdx) :
    ∃ s t events, Replay x86Instructions base a.authority a.cpu (callCode a.bits a.stride) events s ∧
      Replay x86Instructions other b.authority b.cpu (callCode b.bits b.stride) events t ∧
      events.length ≤ stepBound a.bits a.stride ∧ NativeResult a s ∧ NativeResult b t := by
  subst other
  exact reversal_pair a b bits stride array stack n size

end Crypto.KzgBitReversal.X86_64
set_option autoImplicit false
namespace Crypto.Kzg.Fft.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 4200000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (step_add_operand DataGrants)
open Crypto.X86_64 (DataByte)
set_option linter.unusedSimpArgs false


set_option maxHeartbeats 3200000
variable {c : Context} {s t : Cpu}

open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.Kzg.BatchInverse (Stored stored_limbs)

open Crypto.KzgBitReversal (arena)
open Crypto.KzgBitReversal.X86_64 (Invocation codeRegion inputRegion)

def reversalCost (k : Nat) := Crypto.KzgBitReversal.X86_64.stepBound k 32

theorem reverse_pair {d : Context} (same : Public c d)
    (a : Dispatched c s) (b : Dispatched d t) (r : ReversalImage c) (q : ReversalImage d) :
    ∃ u v events, c.Path s events u ∧ d.Path t events v ∧
      events.length ≤ reversalCost c.req.k ∧ StageEntry c u ∧ StageEntry d v := by
  have addr : revAt c = revAt d := by rw [revAt,revAt,same.base,same.adx]
  have state : s.regs.get .rdi = t.regs.get .rdi := by rw [a.state,b.state,same.req]
  have count : s.regs.get .rsi = t.regs.get .rsi := by rw [a.count,b.count,same.req]
  have stride : s.regs.get .rdx = t.regs.get .rdx := by rw [a.stride,b.stride,strideAt,strideAt,same.base,same.adx]
  have bits : c.req.k = d.req.k := congrArg Request.k same.req
  have stack : s.regs.get .rsp = t.regs.get .rsp := by rw [a.stack,b.stack,same.stack]
  obtain ⟨u,v,es,x,y,le,lft,rgt⟩ := Crypto.KzgBitReversal.X86_64.paired_at
    (a.invocation r) (b.invocation q) addr bits rfl state stack count stride
  have left : c.Path s es u := .reversal x
  have right : d.Path t es v := .reversal y
  exact ⟨u,v,es,left,right,le,a.resume r left lft,b.resume q right rgt⟩

#print axioms reverse_pair
end Crypto.Kzg.Fft.X86_64
