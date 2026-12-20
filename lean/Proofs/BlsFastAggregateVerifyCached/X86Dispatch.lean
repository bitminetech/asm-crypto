import Proofs.BlsFastAggregateVerifyCached.X86Linked
import Proofs.BlsFastAggregateVerifyCached.X86HeaderReplay
import Proofs.BlsG1Uncompress.X86WrapperFamily
import Proofs.BlsG1Uncompress.X86HalfwordReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 16000000

namespace Crypto.BlsFastAggregateVerifyCached.X86_64
open Crypto.BlsFastAggregateVerifyCached.Image

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay Family)
open Crypto.X86_64.FieldReplay (Replay loaded decodeAt fetch_loaded)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.BlsG1Uncompress.X86_64 (wrapperFamily)


open Crypto.Poly1305.X86_64 (move leaWord loadWord)
inductive CallSite where
  | validate
  | add
  | core
  deriving DecidableEq

def CallSite.start : CallSite → Nat
  | .validate => 541
  | .add => 861
  | .core => 970

def CallSite.offset : CallSite → Nat
  | .validate => 552
  | .add => 877
  | .core => 1001

def CallSite.delta : CallSite → Bool → Int
  | .validate, adx => if adx then x86ADXValidateDelta else x86ValidateDelta
  | .add, adx => if adx then x86ADXAddDelta else x86AddDelta
  | .core, adx => if adx then x86ADXCoreDelta else x86CoreDelta

def CallSite.arguments : CallSite → List Instr
  | .validate => [move .rdi .r14,leaWord .rsi .rsp 144 8]
  | .add => [leaWord .rdi .rsp 0 4,leaWord .rsi .r15 56 4,leaWord .rdx .rsp 144 8]
  | .core => [leaWord .rdi .rsp 0 4,loadWord .rsi .rsp 288 8,loadWord .rdx .rsp 296 8,move .rcx .r13,loadWord .r8 .rsp 304 8]

theorem call_offsets : [CallSite.validate.offset,CallSite.add.offset,CallSite.core.offset] = x86Calls := rfl

def CallSite.call (site : CallSite) (adx : Bool) : Instr :=
  ⟨.call (.rel (BitVec.ofInt 64 (site.delta adx - site.offset - 5))), 5⟩

def CallSite.target (site : CallSite) (adx : Bool) (base : Val) :=
  base + BitVec.ofInt 64 (site.delta adx)

theorem call_decodes (adx : Bool) (site : CallSite) :
    decodeAt decodeChunk (bytes adx) site.offset = some (site.call adx) := by
  cases site <;> cases adx <;> decide +kernel

theorem call_effect {base : Val} (adx : Bool) (site : CallSite) (s : Cpu)
    (pc : s.rip = base + BitVec.ofNat 64 site.offset) (live : s.ms = none)
    (target : canonical (site.target adx base) = true) :
    step (site.call adx) s = { s with
      regs := s.regs.set .rsp (s.regs.get .rsp - 8#64)
      mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (base + BitVec.ofNat 64 (site.offset + 5))
      rip := site.target adx base } := by
  have resume : s.rip + 5#64 = base + BitVec.ofNat 64 (site.offset + 5) := by
    rw [pc, BitVec.ofNat_add, BitVec.add_assoc]
  have dest : s.rip + 5#64 + BitVec.ofInt 64 (site.delta adx - site.offset - 5) = site.target adx base := by
    rw [resume, CallSite.target, BitVec.add_assoc, ← BitVec.ofInt_natCast, ← BitVec.ofInt_add]
    congr 2
    omega
  unfold CallSite.call
  rw [step_call_rel _ live (by rw [dest]; exact target), dest, resume]
  rfl

def callPush (s : Cpu) : List DataAccess := [⟨true, s.regs.get .rsp - 8#64, 8⟩]

theorem call_replay {base : Val} {rights : Authority} (adx : Bool) (site : CallSite) (s : Cpu)
    (pc : s.rip = base + BitVec.ofNat 64 site.offset)
    (image : loaded (bytes adx) base s) (live : s.ms = none)
    (authority : PermittedAccesses rights s (site.call adx) (callPush s)) :
    LinkedReplay (profileWrapperFamily adx base) rights s
      [(s.rip, site.call adx, callPush s)] (step (site.call adx) s) := by
  have fit : site.offset < 2^64 := by cases site <;> decide +kernel
  have fetch := fetch_loaded image pc fit (call_decodes adx site)
  exact .step (family := profileWrapperFamily adx base) (r := ()) live fetch (.call _) rfl authority (.nil _)


theorem arguments_checked (adx : Bool) (site : CallSite) :
    checkFragment adx site.start site.arguments = true := by
  cases site <;> cases adx <;> decide +kernel

#print axioms call_offsets
#print axioms call_decodes
#print axioms call_effect
#print axioms call_replay
#print axioms arguments_checked

end Crypto.BlsFastAggregateVerifyCached.X86_64
