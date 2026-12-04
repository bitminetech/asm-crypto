import Proofs.ModularAdd.X86Call
import Proofs.ModularSub.X86Effects
import Proofs.HMACSHA256.BorrowedNative
import Proofs.X86_64.PlatformFrame

namespace Crypto.P256.ModSub.X86_64

open Crypto.P256.ModSub (referenceDifference)

open X86 Crypto.Baseline Crypto.P256.ModAdd
open Crypto.P256.ModAdd.X86_64 (LocalForm Replay ScheduledExecution fragment_replay checkFragment
  loaded Windows data_grants checkedPath addressRegisters coreClobbered readLimbs writeLimbs wordAt)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta read8_of_cell)
open Crypto.AES128CTR.X86_64 (PublicRegisters)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (writeWords_word writeWords_outside)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (Event Environment ReportedAccess byteView byteView_read byteView_read64 platformState
  scalar_platform_frame)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.X86_64 (CodeAuthority DataPermitted)
open EthLib.Base.ByteOrder (ofLE toLE)

open Crypto.P256.ModAdd.X86_64 (encodeLimbs encoded_value result_from_replay)
local notation "Invocation" => Crypto.P256.ModAdd.X86_64.Invocation instructions
local notation "scopeAt" => Crypto.P256.ModAdd.X86_64.scopeAt instructions

private def expected (s : Cpu) : NumberBytes := referenceDifference (encodeLimbs (readLimbs s.mem (s.regs.get .rsi)))
  (encodeLimbs (readLimbs s.mem (s.regs.get .rdx))) (encodeLimbs (readLimbs s.mem (s.regs.get .rcx)))

abbrev serial (s : Cpu) := execute code s

private def serialEffect {size : Nat} {base : Val} (c : Invocation size base) :=
  serial_effect c.cpu c.live
    (fun j => c.outside _ c.modulus.extent c.resultModulus j (Nat.lt_of_lt_of_le j.isLt c.modulusLength))
    (fun j => c.outside _ c.link.extent c.resultLink j j.isLt) c.returnCanonical

set_option maxRecDepth 8192 in
private theorem image_checked : checkFragment instructions 0 code = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem operands_checked : checkedPath code = true := by decide +kernel

private theorem machine_path {size : Nat} {base : Val} (c : Invocation size base) :
    ∃ events, Replay instructions base c.authority c.cpu code events (serial c.cpu) := by
  have pc : c.cpu.rip = base + BitVec.ofNat 64 0 := by simpa using c.pc
  have running := (serialEffect c).2.1
  exact fragment_replay image_checked pc c.image c.codeAuthority (data_grants c.windows operands_checked running) running

private theorem scheduled {size : Nat} {base : Val} (c : Invocation size base) (env : c.Environment) :
    ∃ out events, Replay instructions base c.authority c.cpu code events (serial c.cpu) ∧
      ScheduledExecution instructions base c.authority env 0 c.cpu events out ∧ events.length ≤ 27 ∧
      Crypto.P256.ModAdd.X86_64.Result c (expected c.cpu) out ∧ ∀ e ∈ events, CallAccess (scopeAt size base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨events, machine⟩ := machine_path c
  obtain ⟨memory, live, ret, stack, regs⟩ := (serialEffect c)
  let a := readLimbs c.cpu.mem (c.cpu.regs.get .rsi)
  let b := readLimbs c.cpu.mem (c.cpu.regs.get .rdx)
  let m := readLimbs c.cpu.mem (c.cpu.regs.get .rcx)
  have reference : encodeLimbs (subtractResidues a b m) = expected c.cpu := by
    rw [expected, referenceDifference]
    simp only [encoded_value]
    exact congrArg (toLE 32) (subtractResidues_value _ _ _ c.leftBound c.rightBound)
  obtain ⟨out, run, result⟩ := result_from_replay c env _ machine _ _ _ reference memory live ret stack regs
  refine ⟨out, events, machine, run, ?_, result, machine.borrowed_accesses c.permissions⟩
  rw [machine.event_count]
  decide +kernel

def specification (size : Nat) : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Invocation size
  Environment := Crypto.P256.ModAdd.X86_64.Invocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => scopeAt size base c.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result c := Crypto.P256.ModAdd.X86_64.Result c (expected c.cpu)
  stepBound := fun _ => 27
  scheduled := fun {base} c env events out => ScheduledExecution instructions base c.authority env 0 c.cpu events out
  costed := fun {base} c env _ events out cost =>
    ScheduledExecution instructions base c.authority env 0 c.cpu events out ∧ cost = events.length
  samePublic a b := PublicRegisters addressRegisters a.cpu b.cpu

theorem equal_for (size : Nat) : Stateless.Equal (specification size).requirements := by
  refine (specification size).equal ?_ ?_ (fun _ => ()) ?_
  · intro base call env
    obtain ⟨out, events, _, native, bound, result, allowed⟩ := scheduled call env
    exact ⟨out, events, native, bound, result, fun e he a ha => (List.mem_singleton.mp ha).symm ▸ allowed e he⟩
  · intro base a b envA envB same _
    obtain ⟨outA, eventsA, runA, scheduledA, _, _, _⟩ := scheduled a envA
    obtain ⟨outB, eventsB, runB, scheduledB, _, _, _⟩ := scheduled b envB
    have trace := runA.public_trace runB operands_checked same
    rw [← trace] at scheduledB
    exact ⟨outA, outB, eventsA, _, ⟨scheduledA, rfl⟩, ⟨scheduledB, rfl⟩⟩
  · intro base call env profile events out cost h
    exact h.1

end Crypto.P256.ModSub.X86_64

namespace Crypto.P256.ModSub.X86_64.p256_mod_sub

def requirements := (Crypto.P256.ModSub.X86_64.specification 104).requirements
theorem equal : Crypto.Baseline.Stateless.Equal requirements := Crypto.P256.ModSub.X86_64.equal_for 104

end Crypto.P256.ModSub.X86_64.p256_mod_sub


namespace Crypto.Secp256k1.ModSub.X86_64.secp256k1_mod_sub

def requirements := (Crypto.P256.ModSub.X86_64.specification 104).requirements
theorem equal : Crypto.Baseline.Stateless.Equal requirements := Crypto.P256.ModSub.X86_64.equal_for 104

end Crypto.Secp256k1.ModSub.X86_64.secp256k1_mod_sub
