import Proofs.BlsG1InSubgroup.X86Complete
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsG1InSubgroup.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event ReportedAccess byteView platformState savedReg)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)
open EthLib.Cryptography.Bls (G1)

set_option maxRecDepth 20000

def Caller.Environment {base : Val} (c : Caller base) := c.invocation.Environment

def Scheduled {base : Val} (c : Caller base) (env : c.Environment) (events : List Event) (out : Cpu) : Prop :=
  let inv := c.invocation
  LinkedSchedule (linkedFamily c.adx base) inv.clipped env 0 inv.cpu events out ∧
    ∃ serial, LinkedReplay (linkedFamily c.adx base) inv.clipped inv.cpu events serial ∧
      ∀ p, ¬(scopeAt c.adx base inv.cpu).exclusive p → serial.mem.read p = inv.cpu.mem.read p

structure Result {base : Val} (c : Caller base) (out : Cpu) : Prop where
  reply : out.mem.readSize .q (c.invocation.cpu.regs.get .rsi) =
    boolWord (G1.inSubgroup (initialPoint c.invocation))
  status : out.regs.get .rax = 0#64
  returns : out.rip = c.invocation.cpu.mem.readSize .q (c.invocation.cpu.regs.get .rsp)
  stack : out.regs.get .rsp = c.invocation.cpu.regs.get .rsp + 8#64
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = c.invocation.cpu.regs.get (savedReg i)
  platform : platformState out = platformState c.invocation.cpu
  live : out.ms = none
  frame : ∀ p, (scopeAt c.adx base c.invocation.cpu).protected p →
    ¬(scopeAt c.adx base c.invocation.cpu).exclusive p → out.mem.read p = c.invocation.cpu.mem.read p

private theorem realize {base : Val} (c : Caller base) (env : c.Environment) {s : Cpu} {events : List Event}
    (run : LinkedReplay (linkedFamily c.adx base) c.invocation.clipped c.invocation.cpu events s)
    (serial : NativeResult c.invocation s) :
    ∃ out, Scheduled c env events out ∧ Result c out ∧
      ∀ e ∈ events, CallAccess (scopeAt c.adx base c.invocation.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  have image (r : LinkedImage) (j : Nat) (fits : j < byteLength ((linkedFamily c.adx base).bytes r)) :
      (scopeAt c.adx base c.invocation.cpu).protected ((linkedFamily c.adx base).address r + BitVec.ofNat 64 j) :=
    .inl (.inl (c.invocation.image_held r j fits))
  obtain ⟨m,walk,held⟩ := run.scheduled env c.invocation.scoped image 0 c.invocation.cpu.mem (fun _ _ => rfl)
  have initial : ({c.invocation.cpu with mem := c.invocation.cpu.mem} : Cpu) = c.invocation.cpu :=
    by cases c.invocation.cpu; rfl
  rw [initial] at walk
  refine ⟨_,⟨walk,s,run,fun p away => run.keeps_unwritable p (fun w => away w.2)⟩,
    ⟨?_,serial.status,serial.link,serial.stack,serial.saved,run.keeps_platform,serial.live,?_⟩,
    run.borrowed_accesses c.invocation.scoped⟩
  · have same := read_word_of_frame (before := s.mem) (after := m) c.invocation.outputValid (fun p inside => by
      have b := held p (.inr (.inl inside))
      simp only [byteView,Arm64.Memory.ofFn,b]) 0 (by change 8 ≤ 8; decide)
    change m.readSize .q (c.invocation.cpu.regs.get .rsi) = _
    change m.readSize .q (c.invocation.cpu.regs.get .rsi + 0#64) =
      s.mem.readSize .q (c.invocation.cpu.regs.get .rsi + 0#64) at same
    rw [BitVec.add_zero] at same
    exact same.trans serial.reply
  · intro p heldByte away
    exact (held p heldByte).trans (run.keeps_unwritable p (fun w => away w.2))

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Caller
  Environment := Caller.Environment
  Profile := fun _ => Event → Nat
  scope := fun {base} c => scopeAt c.adx base c.invocation.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick s := env.permitted tick s
  result := Result
  stepBound := fun c => instructionBound c.adx
  scheduled := Scheduled
  costed := fun c env profile events out cost =>
    Scheduled c env events out ∧ cost = (events.map profile).sum
  samePublic := SamePublic

namespace bls_g1_in_subgroup

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun p => p.1)
  · intro base c env
    obtain ⟨_,_,events,count,run,_,result,_⟩ := completed_pair c c ⟨rfl,rfl,rfl,rfl,rfl⟩
    obtain ⟨out,scheduled,checked,allowed⟩ := realize c env run result
    exact ⟨out,events,scheduled,count.le,checked,
      fun e hit ac included => (List.mem_singleton.mp included).symm ▸ allowed e hit⟩
  · intro base a b envA envB same profile
    obtain ⟨_,_,events,_,runA,runB,resA,resB⟩ := completed_pair a b same
    obtain ⟨outA,scheduledA,_,_⟩ := realize a envA runA resA
    obtain ⟨outB,scheduledB,_,_⟩ := realize b envB runB resB
    exact ⟨outA,outB,events,(events.map profile).sum,⟨scheduledA,rfl⟩,⟨scheduledB,rfl⟩⟩

#print axioms equal

end bls_g1_in_subgroup
end Crypto.BlsG1InSubgroup.X86_64
