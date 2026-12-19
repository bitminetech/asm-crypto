import Proofs.BlsEthFastAggregateVerify.X86ArgumentReplay
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsEthFastAggregateVerify.X86_64.Stages

open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (leaWord move move_effect)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Keccak256 (byteLength)
open Crypto.X86_64 (DataByte)

variable {fast : Bool} {base : Val} {r : Authority} {s : Cpu}

def LinkAccess (r : Authority) (s : Cpu) : Prop :=
  ∀ p, DataByte ⟨true, s.regs.get .rsp - 8#64, 8⟩ p → X86.canonical p = true ∧ r.writable p

theorem LinkAccess.invoke (site : CallSite) (link : LinkAccess r s)
    (pc : s.rip = base + BitVec.ofNat 64 site.start) (live : s.ms = none)
    (code : CodeAuthority (bytes fast) base r) : CanInvoke fast site r s := by
  have args := prepare_effect fast site s live
  constructor
  · rintro _ ⟨j, hj, rfl⟩
    change j < 5 at hj
    change X86.canonical ((execute (site.arguments fast) s).rip + BitVec.ofNat 64 j) = true ∧
      r.executable ((execute (site.arguments fast) s).rip + BitVec.ofNat 64 j)
    rw [args.at_call pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have fits : site.offset + 5 ≤ byteLength (bytes fast) := by
      cases site; cases fast <;> decide +kernel
    exact code.code _ (by omega)
  · intro a hit p within
    have eq := List.mem_singleton.mp hit
    subst a
    rw [args.stack] at within
    exact link p within

structure Entered (fast : Bool) (base : Val) (site : CallSite) (s t : Cpu) : Prop where
  pc : t.rip = site.target fast base
  live : t.ms = none
  first : t.regs.get .rdi = s.regs.get .rdi
  second : t.regs.get .rsi = s.regs.get .rsi
  third : t.regs.get .rdx = s.regs.get .rdx
  fourth : t.regs.get .rcx = s.regs.get .rcx + 8#64
  slot : t.regs.get .r8 = s.regs.get .r8
  stack : t.regs.get .rsp = s.regs.get .rsp - 8#64
  memory : t.mem = s.mem.writeSize .q (s.regs.get .rsp - 8#64) (base + BitVec.ofNat 64 (site.offset + 5))

theorem entered_effect (site : CallSite) (pc : s.rip = base + BitVec.ofNat 64 site.start) (live : s.ms = none)
    (target : X86.canonical (site.target fast base) = true) :
    Entered fast base site s (entered fast site s) := by
  have a := prepare_effect fast site s live
  rw [entered, call_effect fast site _ (a.at_call pc) a.live target]
  constructor <;> simp (config := {decide := true}) [Regs.get_set_same, Regs.get_set_ne, a.live,
    a.first, a.second, a.third, a.fourth, a.slot, a.stack, a.memory]

theorem Entered.link {t : Cpu} {site : CallSite} (e : Entered fast base site s t) :
    t.mem.readSize .q (t.regs.get .rsp) = base + BitVec.ofNat 64 (site.offset + 5) := by
  rw [e.stack, e.memory, Crypto.X86_64.read64_write64]

#print axioms LinkAccess.invoke
#print axioms entered_effect
#print axioms Entered.link

end Crypto.BlsEthFastAggregateVerify.X86_64.Stages
