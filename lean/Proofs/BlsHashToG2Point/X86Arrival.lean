import Proofs.BlsHashToG2Point.X86Positions
import Proofs.BlsHashToG2Point.X86ArgumentReplay

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.X86_64.Stages

open X86 Crypto.Baseline
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Keccak256 (byteLength)
open Crypto.X86_64 (DataByte)

variable {fast : Bool} {base : Val} {r : Authority} {s : Cpu}

def LinkAccess (r : Authority) (s : Cpu) : Prop :=
  ∀ p, DataByte ⟨true, s.regs.get .rsp - 8#64, 8⟩ p → X86.canonical p = true ∧ r.writable p

theorem LinkAccess.invoke (site : CallSite) (link : LinkAccess r s)
    (pc : s.rip = base + BitVec.ofNat 64 site.start) (live : s.ms = none)
    (code : CodeAuthority (instructions fast) base r) : CanInvoke fast site r s := by
  have args := prepare_effect fast site s live
  constructor
  · rintro _ ⟨j, hj, rfl⟩
    change j < 5 at hj
    change X86.canonical ((execute (site.arguments fast) s).rip + BitVec.ofNat 64 j) = true ∧
      r.executable ((execute (site.arguments fast) s).rip + BitVec.ofNat 64 j)
    rw [args.at_call pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have fits : site.offset + 5 ≤ byteLength (instructions fast) := by
      cases fast <;> cases site <;> decide +kernel
    exact code.code _ (by omega)
  · intro a hit p within
    have eq := List.mem_singleton.mp hit
    subst a
    rw [args.stack] at within
    exact link p within

structure Entered (fast : Bool) (base : Val) (site : CallSite) (s t : Cpu) : Prop where
  pc : t.rip = site.target fast base
  live : t.ms = none
  first : t.regs.get .rdi = site.first s
  second : t.regs.get .rsi = site.second s
  third : t.regs.get .rdx = site.third s
  work : t.regs.get .rbx = s.regs.get .rbx
  point : t.regs.get .rbp = s.regs.get .rbp
  stack : t.regs.get .rsp = s.regs.get .rsp - 8#64
  memory : t.mem = s.mem.writeSize .q (s.regs.get .rsp - 8#64) (base + BitVec.ofNat 64 (site.offset + 5))

theorem entered_effect (site : CallSite) (pc : s.rip = base + BitVec.ofNat 64 site.start) (live : s.ms = none)
    (target : X86.canonical (site.target fast base) = true) :
    Entered fast base site s (entered fast site s) := by
  have a := prepare_effect fast site s live
  rw [entered, call_effect fast site _ (a.at_call pc) a.live target]
  constructor <;> simp (config := {decide := true}) [Regs.get_set_same, Regs.get_set_ne, a.live,
    a.first, a.second, a.third, a.point, a.work, a.stack, a.memory]

theorem Entered.link {t : Cpu} {site : CallSite} (e : Entered fast base site s t) :
    t.mem.readSize .q (t.regs.get .rsp) = base + BitVec.ofNat 64 (site.offset + 5) := by
  rw [e.stack, e.memory, Crypto.X86_64.read64_write64]


theorem entered_operands {l : Layout} {i : Phase} {t : Cpu}
    (live : 0 < i.remaining) (args : Entered fast base (site i live) s t)
    (work : s.regs.get .rbx = l.work.base) (point : s.regs.get .rbp = l.point) :
    i.Operands l (t.regs.get .rdi) (t.regs.get .rsi) (t.regs.get .rdx) := by
  rw [args.first,args.second,args.third]
  cases i <;> try exact False.elim ((Nat.lt_irrefl 0) live)
  all_goals
    simp only [site,CallSite.first,CallSite.second,CallSite.third,Phase.Operands,work]
    exact ⟨rfl,by first | rfl | exact ⟨rfl,rfl⟩ | exact ⟨rfl,point⟩⟩

#print axioms LinkAccess.invoke
#print axioms entered_effect
#print axioms Entered.link
#print axioms entered_operands

end Crypto.BlsHashToG2Point.X86_64.Stages
