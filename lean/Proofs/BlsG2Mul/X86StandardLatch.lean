import Proofs.BlsG2Mul.X86StandardSelectPrepared
import Proofs.X25519Invert.X86Latch

namespace Crypto.BlsG2Mul.Standard.X86_64
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X25519.Invert.X86_64 (decrement decrement_effect)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 3500000

open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (CodeAuthority)

structure Site (base : Val) (auth : Authority) (s : Cpu) (offset : Val) : Prop where
  pc : s.rip = base+offset
  live : s.ms = none
  code : loaded instructions base s
  access : CodeAuthority instructions base auth

def roundBranch : Instr := ⟨.jcc .ns (-423#64),6⟩

theorem latch_image : latch = [decrement,roundBranch] := by decide +kernel

private theorem counter_flag (i : Fin 256) (flags : Flags) :
    Cc.ns.eval (Flags.sub .q (BitVec.ofNat 64 i.val) 1#64 flags) = decide (0 < i.val) := by
  have checked : ∀ j : Fin 256, Cc.ns.eval (Flags.sub .q (BitVec.ofNat 64 j.val) 1#64 default) =
      decide (0 < j.val) := by decide +kernel
  exact checked i

structure LatchFacts (base : Val) (i : Fin 256) (s t : Cpu) : Prop where
  pc : t.rip = if 0 < i.val then base+332#64 else base+755#64
  counter : t.regs.get .r12 = BitVec.ofNat 64 i.val - 1#64
  stable : ∀ r : GPR, r ≠ .r12 → t.regs.get r = s.regs.get r
  mem : t.mem = s.mem
  live : t.ms = none

theorem latch_effect {base : Val} (s : Cpu) (i : Fin 256)
    (pc : s.rip = base+745#64) (live : s.ms = none) (counter : s.regs.get .r12 = BitVec.ofNat 64 i.val)
    (target : canonical (base+332#64) = true) :
    LatchFacts base i s (execute latch s) := by
  let next := step decrement s
  have effect := decrement_effect s live
  have nextPC : next.rip = s.rip+4#64 := congrArg Cpu.rip effect
  have nextLive : next.ms = none := (congrArg Cpu.ms effect).trans live
  have jump : next.rip+6#64+(-423#64) = base+332#64 := by rw [nextPC,pc]; bv_omega
  have fall : next.rip+6#64 = base+755#64 := by rw [nextPC,pc]; bv_omega
  have sign : Cc.ns.eval next.flags = decide (0 < i.val) := by
    change Cc.ns.eval (step decrement s).flags = _
    rw [effect]
    change Cc.ns.eval (Flags.sub .q (s.regs.get .r12) 1#64 s.flags) = _
    rw [counter]
    exact counter_flag i s.flags
  rw [latch_image]
  change LatchFacts base i s (step roundBranch next)
  rw [roundBranch,step_jcc _ _ nextLive (by intro _; rwa [jump])]
  refine ⟨?_,?_,?_,?_,nextLive⟩
  · change (if Cc.ns.eval next.flags then next.rip+6#64+(-423#64) else next.rip+6#64) = _
    rw [sign,jump,fall]
    by_cases more : 0 < i.val <;> simp [more]
  · change (step decrement s).regs.get .r12 = _
    rw [effect,Regs.get_set_same,counter]
  · intro r different
    change (step decrement s).regs.get r = _
    rw [effect,Regs.get_set_ne _ _ _ _ different.symm]
  · change (step decrement s).mem = _
    rw [effect]

theorem latch_replay {base : Val} {auth : Authority} (s : Cpu) (i : Fin 256)
    (entry : Site base auth s 745#64) (counter : s.regs.get .r12 = BitVec.ofNat 64 i.val)
    (target : canonical (base+332#64) = true) :
    LinkedReplay (family base) auth s (parentTrace latch s) (execute latch s) ∧
      LatchFacts base i s (execute latch s) := by
  have facts := latch_effect s i entry.pc entry.live counter target
  refine ⟨fragment_replay checked_blocks.2.2.2.2.2.1 entry.pc entry.code entry.access ?_ facts.live,facts⟩
  rw [latch_image]
  exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩

theorem latch_public {s t : Cpu} (pc : s.rip = t.rip) (ls : s.ms = none) (lt : t.ms = none) :
    parentTrace latch s = parentTrace latch t := by
  have head (u : Cpu) (live : u.ms = none) :
      parentTrace latch u = [(u.rip,decrement,[]),(u.rip+4#64,roundBranch,[])] := by
    rw [latch_image]
    change [(u.rip,decrement,[]),((step decrement u).rip,roundBranch,[])] = _
    rw [decrement_effect _ live]
  rw [head s ls,head t lt,pc]

#print axioms latch_replay
#print axioms latch_public
end Crypto.BlsG2Mul.Standard.X86_64
