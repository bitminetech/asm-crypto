import Proofs.Poly1305.X86MacTrace
import Proofs.HMACSHA256.BorrowedNative
import Proofs.X86_64.PlatformFrame

namespace Crypto.Poly1305.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event ReportedAccess byteView platformState scalar_platform_frame savedReg)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta read8_of_cell)
open Crypto.ChaCha20 (readBytes)
open Crypto.HMACSHA256 (BorrowedNative)
open EthLib.Cryptography.ChaCha20Poly1305 (poly1305)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5200000 in
private theorem linked_platform {i : Instr} (form : LinkedForm i) (s : Cpu) (live : s.ms = none) :
    platformState (step i s) = platformState s := by
  cases form with
  | localInstruction localForm =>
    cases localForm with
    | scalar shape => exact scalar_platform_frame i s shape
    | conditional d r n h =>
      subst i
      simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.getReg, Cpu.readOperand, Cpu.setReg, Cpu.setRip, platformState]
    | multiply r n h =>
      subst i
      simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.getReg, Cpu.readOperand, Cpu.setReg, Cpu.setFlags,
        Cpu.setRip, Cpu.undefBit, Cpu.setMdPair, Flags.mulFlags, platformState]
    | multiplyLow d r imm n h =>
      subst i
      cases imm <;>
        simp (config := {decide := true}) [step, Cpu.stopped, live, Op.lockIllegal, Cpu.getReg, Cpu.readOperand,
          Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, imulrEncodable, Flags.mulFlags, platformState]
    | multiplyMemory ea len unlocked same =>
      subst i
      change platformState (step (Crypto.X86_64.mulOperand (.mem ea) len) s) = platformState s
      rw [Crypto.X86_64.step_multiply_memory s ea len live unlocked]
      rfl
  | directCall d h =>
    subst i
    by_cases can : canonical (s.rip + 5#64 + d) = true
    · rw [step_call_rel _ live can]
      rfl
    · simp [step, Cpu.stopped, Cpu.halt, live, can, platformState]

theorem LinkedReplay.platform {routines base authority s t events}
    (run : LinkedReplay routines base authority s events t) : platformState t = platformState s := by
  induction run with
  | nil => rfl
  | step member live fetched form obs grants later ih => exact ih.trans (linked_platform form _ live)

private theorem LinkedSchedule.hardwareGrants {routines base} {scope : BorrowScope} {env : Environment scope}
    {restricted actual : Authority} {tick s events out}
    (run : LinkedSchedule routines base restricted env tick s events out)
    (read : ∀ p, restricted.readable p → actual.readable p)
    (write : ∀ p, restricted.writable p → actual.writable p)
    (fetch : ∀ p, restricted.executable p → actual.executable p) :
    LinkedSchedule routines base actual env tick s events out := by
  induction run with
  | nil n start => exact .nil n start
  | step member live fetched form observed grants _ ih =>
    refine .step member live fetched form observed ⟨?_, ?_⟩ ih
    · intro p hit
      exact ⟨(grants.1 p hit).1, fetch p (grants.1 p hit).2⟩
    · intro a ha p hp
      obtain ⟨canonical, granted⟩ := grants.2 a ha p hp
      refine ⟨canonical, ?_⟩
      cases eq : a.write <;> simp only [eq, Bool.false_eq_true, if_false, if_true] at granted ⊢
      · exact read p granted
      · exact write p granted

abbrev MacInvocation.Environment {base : Word} (call : MacInvocation base) :=
  Crypto.X86_64.Environment (macScope base call.cpu call.message)

structure MacResult {base : Word} (call : MacInvocation base) (out : Cpu) : Prop where
  status : out.regs.get .rax = 0#64
  returns : out.rip = call.cpu.mem.readSize .q (call.cpu.regs.get .rsp)
  stack : out.regs.get .rsp = call.cpu.regs.get .rsp + 8#64
  live : out.ms = none
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = call.cpu.regs.get (savedReg i)
  platform : platformState out = platformState call.cpu
  tag : readBytes (byteView out.mem) (macTagRegion call.cpu).base 16 = poly1305 call.key call.message.bytes
  frame : ∀ p, (macScope base call.cpu call.message).protected p → ¬(macStackRegion call.cpu).Contains p →
    ¬(macTagRegion call.cpu).Contains p → out.mem.read p = call.cpu.mem.read p

theorem mac_scheduled {base : Word} (call : MacInvocation base) (env : call.Environment) :
    ∃ out events, LinkedSchedule macRoutines base call.grants env 0 call.cpu events out ∧
      events.length ≤ 2784 + 160 * macFullLength call.message.bytes.size ∧ MacResult call out ∧ MacTrace call events ∧
      ∀ e ∈ events, CallAccess (macScope base call.cpu call.message) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨serial, events, run, bound, result, trace⟩ := mac_serial call
  have image (r : CallRoutine) (member : r ∈ macRoutines) (j : Nat) (hi : j < Crypto.Keccak256.byteLength (routineInstructions r)) :
      (macScope base call.cpu call.message).protected (routineAddress base r + BitVec.ofNat 64 j) :=
    .inl (.inr (.inr (.inr (.inr ⟨r, member, caller_region_contains_offset _ (call.codeExtent r member) j hi⟩))))
  obtain ⟨m, actual, keep⟩ := run.scheduled env call.permissionScope image 0 call.cpu.mem (KeepsBorrowed.refl _ _)
  have entry : {call.cpu with mem := call.cpu.mem} = call.cpu := by cases call.cpu; rfl
  rw [entry] at actual
  let out := {serial with mem := m}
  refine ⟨out, events, actual.hardwareGrants (fun _ h => h.1) (fun _ h => h.1) (fun _ h => h.1), bound, ⟨result.status, result.returns, result.stack, result.live, result.saved,
    run.platform, ?_, ?_⟩, trace, run.borrowed_accesses call.permissionScope⟩
  · rw [← result.tag]
    apply Vector.ext
    intro i hi
    have owned := caller_region_contains_offset _ call.tagExtent i hi
    have same := keep _ (.inr (.inr owned))
    simp only [readBytes, Vector.getElem_ofFn, Crypto.X86_64.byteView_read]
    exact congrArg UInt8.ofBitVec same
  · intro p owned apartTag apartStack
    have serialFrame := result.frame p (caller_outside_delta _ call.stackExtent p apartTag)
      (caller_outside_delta _ call.tagExtent p apartStack)
    have reads := read8_of_cell p serialFrame
    rw [Crypto.X86_64.byteView_read, Crypto.X86_64.byteView_read] at reads
    exact (keep p owned).trans reads

def macSpecification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := MacInvocation
  Environment := MacInvocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} call => macScope base call.cpu call.message
  accesses := fun e => [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess := fun env => env.event
  permittedEnvironment := fun env => env.permitted
  result := MacResult
  stepBound := fun call => 2784 + 160 * macFullLength call.message.bytes.size
  scheduled := fun {base} call env events out => LinkedSchedule macRoutines base call.grants env 0 call.cpu events out
  costed := fun {base} call env _ events out cost =>
    LinkedSchedule macRoutines base call.grants env 0 call.cpu events out ∧ cost = events.length
  samePublic := SameMacPublic

namespace poly1305_mac

def requirements : Stateless.Requirements := macSpecification.requirements

theorem equal : Stateless.Equal requirements := by
  refine macSpecification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base call env
    obtain ⟨out, events, native, bound, result, _, allowed⟩ := mac_scheduled call env
    exact ⟨out, events, native, bound, result, fun e he access ha =>
      (List.mem_singleton.mp ha).symm ▸ allowed e he⟩
  · intro base a b envA envB same _
    obtain ⟨outA, obsA, actualA, _, _, traceA, _⟩ := mac_scheduled a envA
    obtain ⟨outB, obsB, actualB, _, _, traceB, _⟩ := mac_scheduled b envB
    rw [← traceA.public same traceB] at actualB
    exact ⟨outA, outB, obsA, obsA.length, ⟨actualA, rfl⟩, ⟨actualB, rfl⟩⟩
  · intro base call env profile events out cost h
    exact h.1

end poly1305_mac
end Crypto.Poly1305.X86_64
