import Proofs.BlsEthFastAggregateVerify.X86Linked
import Proofs.BlsEthFastAggregateVerify.X86HeaderReplay
import Proofs.BlsG1Uncompress.X86WrapperFamily
import Proofs.BlsG1Uncompress.X86HalfwordReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 16000000

namespace Crypto.BlsEthFastAggregateVerify.X86_64
open Crypto.BlsEthFastAggregateVerify.Image

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay Family)
open Crypto.X86_64.FieldReplay (Replay loaded decodeAt fetch_loaded)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.BlsG1Uncompress.X86_64 (wrapperFamily)


inductive CallSite where
  | core

def CallSite.start (_ : CallSite) : Nat := 40
def CallSite.offset (_ : CallSite) : Nat := x86Call

def CallSite.delta (_ : CallSite) (adx : Bool) : Int := if adx then x86ADXCoreDelta else x86CoreDelta
def CallSite.call (site : CallSite) (adx : Bool) : Instr :=
  ⟨.call (.rel (BitVec.ofInt 64 (site.delta adx - site.offset - 5))), 5⟩

def CallSite.arguments (_ : CallSite) (_adx : Bool) : List Instr :=
  [⟨.bin .add .q (.reg .rcx) (.imm 8#64),4⟩]

def CallSite.target (site : CallSite) (adx : Bool) (base : Val) :=
  base + BitVec.ofInt 64 (site.delta adx)

theorem call_decodes (adx : Bool) (site : CallSite) :
    decodeAt decodeChunk (bytes adx) site.offset = some (site.call adx) := by
  cases site; cases adx <;> decide +kernel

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
  have fit : site.offset < 2^64 := by cases site; decide +kernel
  have fetch := fetch_loaded image pc fit (call_decodes adx site)
  exact .step (family := profileWrapperFamily adx base) (r := ()) live fetch (.call _) rfl authority (.nil _)

#print axioms call_decodes
#print axioms call_effect
#print axioms call_replay

end Crypto.BlsEthFastAggregateVerify.X86_64
