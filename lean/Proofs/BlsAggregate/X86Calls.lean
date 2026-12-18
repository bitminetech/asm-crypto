import Proofs.BlsAggregate.X86Linked

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4500000

namespace Crypto.BlsAggregate.X86_64
open Crypto.BlsAggregate.Image
open X86 Crypto.Baseline
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.BlsG1Mul.Standard.X86_64 (callAt called call_effect)

inductive Child where | parse | add | compress deriving DecidableEq

def Child.site : Child → Nat
  | .parse => 365
  | .add => 389
  | .compress => 414

def Child.delta : Child → Int
  | .parse => x86UncompressDelta
  | .add => x86AddDelta
  | .compress => x86CompressDelta

def Child.receiver (c : Child) (base : Val) := base + BitVec.ofInt 64 c.delta
def Child.link (c : Child) (base : Val) := base + BitVec.ofNat 64 (c.site + 5)

def Child.entered (c : Child) (base : Val) (s : Cpu) := called base c.site c.delta s
def Child.events (c : Child) (s : Cpu) : List Event :=
  [(s.rip,callAt c.site c.delta,[⟨true,s.regs.get .rsp-8#64,8⟩])]

theorem Child.effect (c : Child) (base : Val) (s : Cpu) :
    let t := c.entered base s
    t.rip = c.receiver base ∧ t.regs.get .rsp = s.regs.get .rsp - 8#64 ∧
    t.regs.get .rdi = s.regs.get .rdi ∧ t.regs.get .rsi = s.regs.get .rsi ∧
    t.regs.get .rdx = s.regs.get .rdx ∧ t.regs.get .rbp = s.regs.get .rbp ∧
    t.regs.get .r12 = s.regs.get .r12 ∧ t.regs.get .r13 = s.regs.get .r13 ∧
    t.regs.get .r14 = s.regs.get .r14 ∧ t.regs.get .r15 = s.regs.get .r15 ∧
    t.mem = s.mem.writeSize .q (s.regs.get .rsp-8#64) (c.link base) ∧ t.ms = s.ms := by
  simp (config := {decide := true}) [entered,called,receiver,link,Regs.get_set_same,Regs.get_set_ne]

theorem Child.replay (c : Child) {base : Val} {a : Authority} {s : Cpu}
    (pc : s.rip = base + BitVec.ofNat 64 c.site) (live : s.ms = none)
    (target : canonical (c.receiver base) = true)
    (code : loaded instructions base s) (rights : CodeAuthority instructions base a)
    (write : ∀ p, DataByte ⟨true,s.regs.get .rsp-8#64,8⟩ p → canonical p = true ∧ a.writable p) :
    LinkedReplay (mainFamily base) a s (c.events s) (c.entered base s) := by
  exact child_call_replay s c.site c.delta pc live target code rights
    (by cases c <;> decide +kernel) (by cases c <;> decide +kernel) (by cases c <;> decide) write

#print axioms Child.effect
#print axioms Child.replay

end Crypto.BlsAggregate.X86_64
