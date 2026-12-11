import Proofs.Ed25519FePow.X86FreshAmbient
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Ed25519.FePow.X86_64

open X86
open Crypto.Baseline
open Crypto.X86_64 (Event ReportedAccess)
open Crypto.HMACSHA256 (BorrowedNative)

private theorem scheduled_public {base : Val} {c d : Call base} (same : SameCallerPublic c d)
    (envC : c.Environment) (envD : d.Environment) :
    ∃ outC outD events, LinkedSchedule base c.auth envC 0 c.cpu events outC ∧
      LinkedSchedule base d.auth envD 0 d.cpu events outD := by
  obtain ⟨events, _, a, b⟩ := serial_paired same
  obtain ⟨_, sa, _⟩ := schedule_path c envC a
  obtain ⟨_, sb, _⟩ := schedule_path d envD b
  exact ⟨_, _, events, sa, sb⟩

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)
open Crypto.X86_64.FieldReplay (loaded)

structure Caller (base : Val) where
  cpu : Cpu
  auth : Authority
  entry : cpu.rip = base
  live : cpu.ms = none
  wrapper : loaded instructions base cpu
  wrapperExec : ∀ p, (wrapperArea base).Contains p → auth.executable p
  multiplier : loaded childInstructions (multiplierArea base).base cpu
  multiplierExec : ∀ p, (multiplierArea base).Contains p → auth.executable p
  wrapperValid : (wrapperArea base).Valid
  multiplierValid : (multiplierArea base).Valid
  inputValid : (inputArea cpu).Valid
  exponentValid : (exponentArea cpu).Valid
  outputValid : (outputArea cpu).Valid
  returnValid : (returnArea cpu).Valid
  inputAligned : (inputArea cpu).base.toNat % 8 = 0
  exponentAligned : (exponentArea cpu).base.toNat % 8 = 0
  outputAligned : (outputArea cpu).base.toNat % 8 = 0
  stackAligned : (cpu.regs.get .rsp).toNat % 16 = 8
  stackFits : 232 ≤ (cpu.regs.get .rsp).toNat
  returnPC : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true
  codePC : ∀ p, (wrapperArea base).Contains p ∨ (multiplierArea base).Contains p → canonical p = true
  dataPC : ∀ p, (borrowScope base cpu).protected p → canonical p = true
  exponentFits : exponentValue cpu < 2 ^ 255
  stackInput : (stackArea cpu).Disjoint (inputArea cpu)
  stackExponent : (stackArea cpu).Disjoint (exponentArea cpu)
  stackOutput : (stackArea cpu).Disjoint (outputArea cpu)
  stackReturn : (stackArea cpu).Disjoint (returnArea cpu)
  stackCode : (stackArea cpu).Disjoint (wrapperArea base)
  stackMultiplier : (stackArea cpu).Disjoint (multiplierArea base)
  outputInput : (outputArea cpu).Disjoint (inputArea cpu)
  outputExponent : (outputArea cpu).Disjoint (exponentArea cpu)
  outputReturn : (outputArea cpu).Disjoint (returnArea cpu)
  outputCode : (outputArea cpu).Disjoint (wrapperArea base)
  outputMultiplier : (outputArea cpu).Disjoint (multiplierArea base)
  stackRead : ∀ p, (stackArea cpu).Contains p → auth.readable p
  stackWrite : ∀ p, (stackArea cpu).Contains p → auth.writable p
  returnRead : ∀ p, (returnArea cpu).Contains p → auth.readable p
  inputRead : ∀ p, (inputArea cpu).Contains p → auth.readable p
  exponentRead : ∀ p, (exponentArea cpu).Contains p → auth.readable p
  outputWrite : ∀ p, (outputArea cpu).Contains p → auth.writable p

def callAuthority {base : Val} (c : Caller base) : Authority :=
  ⟨fun p => c.auth.readable p ∧ (borrowScope base c.cpu).protected p,
    fun p => c.auth.writable p ∧ (borrowScope base c.cpu).exclusive p,
    fun p => c.auth.executable p ∧ ((wrapperArea base).Contains p ∨ (multiplierArea base).Contains p)⟩

def Caller.clipped {base : Val} (c : Caller base) : Call base := by
  have separate (p : Val) (x : (callAuthority c).executable p) (w : (callAuthority c).writable p) : False := by
    rcases x.2 with wrapper | child <;> rcases w.2 with stack | output
    · exact c.stackCode p ⟨stack, wrapper⟩
    · exact c.outputCode p ⟨output, wrapper⟩
    · exact c.stackMultiplier p ⟨stack, child⟩
    · exact c.outputMultiplier p ⟨output, child⟩
  refine {
    auth := callAuthority c
    cpu := c.cpu
    entry := c.entry
    live := c.live
    wrapper := c.wrapper
    multiplier := c.multiplier
    wrapperValid := c.wrapperValid
    multiplierValid := c.multiplierValid
    inputValid := c.inputValid
    exponentValid := c.exponentValid
    outputValid := c.outputValid
    returnValid := c.returnValid
    inputAligned := c.inputAligned
    exponentAligned := c.exponentAligned
    outputAligned := c.outputAligned
    stackFits := c.stackFits
    returnPC := c.returnPC
    codePC := c.codePC
    dataPC := c.dataPC
    exponentFits := c.exponentFits
    stackInput := c.stackInput
    stackExponent := c.stackExponent
    stackOutput := c.stackOutput
    stackReturn := c.stackReturn
    stackCode := c.stackCode
    stackMultiplier := c.stackMultiplier
    outputInput := c.outputInput
    outputExponent := c.outputExponent
    outputReturn := c.outputReturn
    outputCode := c.outputCode
    outputMultiplier := c.outputMultiplier
    wrapperCode := ⟨?_, separate⟩
    multiplierCode := ⟨?_, separate⟩
    permissions := ⟨fun _ h => h.2, fun _ h => h.2,
      fun _ h => .inl (h.2.elim Or.inl (fun m => .inr (.inl m)))⟩
    stackRead := fun p h => ⟨c.stackRead p h, .inr (.inl h)⟩
    stackWrite := fun p h => ⟨c.stackWrite p h, .inl h⟩
    returnRead := fun p h => ⟨c.returnRead p h, .inl (.inr (.inr (.inl h)))⟩
    inputRead := fun p h => ⟨c.inputRead p h, .inl (.inr (.inr (.inr (.inl h))))⟩
    exponentRead := fun p h => ⟨c.exponentRead p h, .inl (.inr (.inr (.inr (.inr h))))⟩
    outputWrite := fun p h => ⟨c.outputWrite p h, .inr h⟩ }
  · intro i hi
    have held := caller_region_contains_offset _ c.wrapperValid i hi
    exact ⟨c.codePC _ (.inl held), c.wrapperExec _ held, .inl held⟩
  · intro i hi
    have held := caller_region_contains_offset _ c.multiplierValid i hi
    exact ⟨c.codePC _ (.inr held), c.multiplierExec _ held, .inr held⟩

def Caller.Environment {base : Val} (c : Caller base) := Crypto.X86_64.Environment (borrowScope base c.cpu)

abbrev Caller.Result {base : Val} (c : Caller base) (out : Cpu) := ScheduledResult c.clipped out

structure Caller.PubliclyAgrees {base : Val} (c d : Caller base) : Prop where
  stack : c.cpu.regs.get .rsp = d.cpu.regs.get .rsp
  input : c.cpu.regs.get .rdi = d.cpu.regs.get .rdi
  exponentAddress : c.cpu.regs.get .rsi = d.cpu.regs.get .rsi
  output : c.cpu.regs.get .rdx = d.cpu.regs.get .rdx
  returnAddress : c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) = d.cpu.mem.readSize .q (d.cpu.regs.get .rsp)
  exponent : exponentValue c.cpu = exponentValue d.cpu

theorem Caller.PubliclyAgrees.clipped {base : Val} {c d : Caller base} (same : c.PubliclyAgrees d) :
    SameCallerPublic c.clipped d.clipped :=
  ⟨same.stack, same.input, same.exponentAddress, same.output, same.returnAddress, same.exponent⟩

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Caller
  Environment := Caller.Environment
  Profile := fun _ => Event → Nat
  scope := fun {base} c => borrowScope base c.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := Caller.Result
  stepBound := fun _ => instructionBound
  scheduled := fun {base} c env events out => LinkedSchedule base (callAuthority c) env 0 c.cpu events out
  costed := fun {base} c env profile events out cost =>
    LinkedSchedule base (callAuthority c) env 0 c.cpu events out ∧ cost = (events.map profile).sum
  samePublic := Caller.PubliclyAgrees

namespace ed25519_fe_pow

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) ?_
  · intro base c env
    obtain ⟨out, events, run, count, value, grants⟩ := ambient_result c.clipped env
    exact ⟨out, events, run, count, value, fun e seen a ha => (List.mem_singleton.mp ha).symm ▸ grants e seen⟩
  · intro base c d envC envD same profile
    obtain ⟨outC, outD, events, runC, runD⟩ := scheduled_public (Caller.PubliclyAgrees.clipped same) envC envD
    exact ⟨outC, outD, events, (events.map profile).sum, ⟨runC, rfl⟩, ⟨runD, rfl⟩⟩
  · intro base c env profile events out cost proof
    exact proof.1

#print axioms equal

end ed25519_fe_pow

end Crypto.Ed25519.FePow.X86_64