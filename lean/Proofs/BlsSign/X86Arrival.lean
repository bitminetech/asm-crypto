import Proofs.BlsSign.Result
import Proofs.BlsSign.X86Saved
import Proofs.BlsSign.X86ArgumentReplay

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsSign.X86_64.Stages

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
  fourth : t.regs.get .rcx = site.fourth s
  slot : t.regs.get .r14 = site.slot s
  point : t.regs.get .r13 = s.regs.get .r13
  stack : t.regs.get .rsp = s.regs.get .rsp - 8#64
  memory : t.mem = s.mem.writeSize .q (s.regs.get .rsp - 8#64) (base + BitVec.ofNat 64 (site.offset + 5))

theorem entered_effect (site : CallSite) (pc : s.rip = base + BitVec.ofNat 64 site.start) (live : s.ms = none)
    (target : X86.canonical (site.target fast base) = true) :
    Entered fast base site s (entered fast site s) := by
  have a := prepare_effect fast site s live
  rw [entered, call_effect fast site _ (a.at_call pc) a.live target]
  constructor <;> simp (config := {decide := true}) [Regs.get_set_same, Regs.get_set_ne, a.live,
    a.first, a.second, a.third, a.point, a.fourth, a.slot, a.stack, a.memory]

theorem Entered.link {t : Cpu} {site : CallSite} (e : Entered fast base site s t) :
    t.mem.readSize .q (t.regs.get .rsp) = base + BitVec.ofNat 64 (site.offset + 5) := by
  rw [e.stack, e.memory, Crypto.X86_64.read64_write64]



theorem parser_args (pc : s.rip = base + 26#64) (live : s.ms = none)
    (target : X86.canonical (CallSite.secret.target fast base) = true) :
    (entered fast .secret s).regs.get .rbp = s.regs.get .rbp ∧
    (entered fast .secret s).regs.get .r12 = s.regs.get .r12 := by
  have a := prepare_effect fast .secret s live
  rw [entered, call_effect fast .secret _ (a.at_call pc) a.live target]
  simp (disch := exact live) only [CallSite.arguments, execute,
    List.foldl_cons, List.foldl_nil, Crypto.Poly1305.X86_64.lea_word_effect, move_effect]
  simp (config := {decide := true}) [Regs.get_set_ne]

open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
open Crypto.ARM64.Imported (caller_outside_delta write64_cells_outside)
open Crypto.BlsXmd.ARM64 (Same)
open Crypto.X86_64 (byteView)
variable {l : Layout} {a t : Cpu}

theorem push_frame {site : CallSite} (e : Entered fast base site s t)
    (room : Space l (a.regs.get .rsp) 2904) (stack : s.regs.get .rsp = a.regs.get .rsp - 88#64)
    (q : Val) (away : ¬(stackRegion (a.regs.get .rsp) 2904).Contains q) :
    (byteView t.mem).cells q = (byteView s.mem).cells q := by
  rw [e.memory,Crypto.X86_64.byteView_write64,stack]
  apply write64_cells_outside
  have bound := room.available
  have valid : (stackRegion (a.regs.get .rsp - 88#64) 8).Valid := by
    apply stackRegion_valid
    have h := Crypto.HMACSHA256.frame_base_end (a.regs.get .rsp) 88 (by omega)
    change (a.regs.get .rsp - 88#64).toNat + 88 = _ at h
    omega
  apply caller_outside_delta _ valid q
  exact fun hit => away (room.below (by decide : 88 + 8 ≤ 2904) hit)

theorem push_keep {site : CallSite} (e : Entered fast base site s t)
    (room : Space l (a.regs.get .rsp) 2904) (stack : s.regs.get .rsp = a.regs.get .rsp - 88#64) :
    Same (byteView s.mem) (byteView t.mem) (stackRegion (a.regs.get .rsp) 88) := by
  intro p hp
  rw [e.memory,Crypto.X86_64.byteView_write64,stack]
  apply write64_cells_outside
  have valid : (stackRegion (a.regs.get .rsp - 88#64) 8).Valid := by
    apply Crypto.HMACSHA256.stackRegion_valid
    have h := Crypto.HMACSHA256.frame_base_end (a.regs.get .rsp) 88
      (Nat.le_trans (by decide) room.available)
    change (a.regs.get .rsp - 88#64).toNat + 88 = _ at h
    have := room.available
    omega
  apply caller_outside_delta _ valid p
  exact fun hit => room.slots (by decide : 88+8 ≤ 2904) p ⟨hp,hit⟩

#print axioms LinkAccess.invoke
#print axioms entered_effect
#print axioms Entered.link
#print axioms parser_args
#print axioms push_frame
#print axioms push_keep

end Crypto.BlsSign.X86_64.Stages
