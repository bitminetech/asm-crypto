import Proofs.AES128GCMAD.X86HashGeometry
import Proofs.AES128GHASH.X86.ScheduledCall
import Proofs.AES128GHASH.X86.PublicCall

namespace Crypto.AES128GCMAD.X86_64

open X86 Crypto.Baseline
open Crypto.AES128GCMAE.X86_64 (wrapperStack)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open AES128GHASH (ethUpdate)
open AES128GHASH.X86_64 (yRegion hRegion inputRegion frameRegion linkRegion
  limbsAt message runCall callCode count replay_call run_call_correct PublicArguments)

structure HashResult {base : Val} (call : Invocation base) (entry out : Cpu) : Prop where
  returns : out.rip = entry.mem.readSize .q (entry.regs.get .rsp)
  rsp : out.regs.get .rsp = wrapperStack call.cpu
  live : out.ms = none
  work : WorkRegisters call out
  accum : (limbsAt out.mem (wrapperStack call.cpu + 768#64)).pack =
    ethUpdate (limbsAt entry.mem (wrapperStack call.cpu + 768#64)).pack
      (limbsAt entry.mem (wrapperStack call.cpu + 704#64)).pack
      (message entry.mem (inputRegion entry).base (inputRegion entry).bytes)
  frame : ∀ p, ¬(yRegion entry).Contains p → ¬(frameRegion entry).Contains p → out.mem.read p = entry.mem.read p

set_option maxRecDepth 10000 in
theorem run_hash {base : Val} (call : Invocation base) {s : Cpu} {prior : List Event}
    (start : LinkedReplay (family base) call.authority call.cpu prior s)
    (whereAt : HashWindow call s) (work : WorkRegisters call s) :
    ∃ events, LinkedReplay (family base) call.authority s events (runCall s) ∧
      AES128GHASH.X86_64.Replay (hashBase base) (hashInvocation call start whereAt).authority s
        (callCode (count s).toNat) events (runCall s) ∧
      events.length = (callCode (count s).toNat).length ∧ HashResult call s (runCall s) := by
  let child := hashInvocation call start whereAt
  have entry : child.cpu = s := rfl
  obtain ⟨events, native⟩ := replay_call child
  have actual := hash_path native
  have path := path_of_child actual
  have result := run_call_correct child
  have returned : (runCall s).rip = s.mem.readSize .q (s.regs.get .rsp) := result.returnPc
  have stack : (runCall s).regs.get .rsp = wrapperStack call.cpu := by
    have returnedStack : (runCall s).regs.get .rsp = s.regs.get .rsp + 8#64 := result.rsp
    rw [returnedStack, whereAt.stack, BitVec.sub_add_cancel]
  have accum := result.output
  change (limbsAt (runCall s).mem (s.regs.get .rdi)).pack =
    ethUpdate (limbsAt s.mem (s.regs.get .rdi)).pack (limbsAt s.mem (s.regs.get .rsi)).pack
      (message s.mem (inputRegion s).base (inputRegion s).bytes) at accum
  rw [whereAt.accum, whereAt.key] at accum
  refine ⟨events, path, native, native.count, ⟨returned, stack, result.live, work.saved result.saved, accum, ?_⟩⟩
  intro p awayAccum awayFrame
  exact actual.keeps_unwritable p (fun access => access.2.elim awayAccum awayFrame)

theorem hashes_public {base : Val} (a b : Invocation base) {s t : Cpu} {priorA priorB left right : List Event}
    (startA : LinkedReplay (family base) a.authority a.cpu priorA s)
    (startB : LinkedReplay (family base) b.authority b.cpu priorB t)
    (wa : HashWindow a s) (wb : HashWindow b t) (same : PublicArguments s t)
    (runA : AES128GHASH.X86_64.Replay (hashBase base) (hashInvocation a startA wa).authority s
      (callCode (count s).toNat) left (runCall s))
    (runB : AES128GHASH.X86_64.Replay (hashBase base) (hashInvocation b startB wb).authority t
      (callCode (count t).toNat) right (runCall t)) : left = right :=
  AES128GHASH.X86_64.call_public (hashInvocation a startA wa) (hashInvocation b startB wb) same runA runB

end Crypto.AES128GCMAD.X86_64
