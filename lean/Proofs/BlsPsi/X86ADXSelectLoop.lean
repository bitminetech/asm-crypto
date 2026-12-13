import Proofs.BlsPsi.X86ADXSelect

namespace Crypto.BlsPsi.X86_64.ADX

open X86
open Crypto.BlsPsi2 (finiteMask)
open Crypto.ChaCha20.X86_64 (execute)

structure Selection (s t : Cpu) (finite : Bool) (left : Nat) : Prop where
  memory : t.mem = s.mem.writeSize .q (s.regs.get .r8)
    (s.mem.readSize .q (if finite then s.regs.get .rdi else s.regs.get .rsi))
  pc : t.rip = if left = 0 then s.rip+34#64 else s.rip
  live : t.ms = none
  dst : t.regs.get .r8 = s.regs.get .r8+8#64
  old : t.regs.get .rsi = s.regs.get .rsi+8#64
  src : t.regs.get .rdi = s.regs.get .rdi+8#64
  mask : t.regs.get .r13 = s.regs.get .r13
  count : t.regs.get .rcx = BitVec.ofNat 64 left
  stack : t.regs.get .rsp = s.regs.get .rsp
  point : t.regs.get .rbx = s.regs.get .rbx

def decreased (s : Cpu) : Cpu := step decrement s

theorem dec_effect (s : Cpu) (live : s.ms = none) :
    decreased s = ((s.setFlags (Flags.dec .d (Value.trunc .d (s.regs.get .rcx)) s.flags)).setReg .d .rcx
      (Flags.subResult .d (Value.trunc .d (s.regs.get .rcx)) 1)).setRip (s.rip+2#64) :=
  step_dec_reg .d .rcx live

private theorem count_value : ∀ i : Fin 36,
    Value.trunc .d (Flags.subResult .d (Value.trunc .d (BitVec.ofNat 64 (i.val+1))) 1) =
      BitVec.ofNat 64 i.val := by decide +kernel

private theorem count_zero (i : Fin 36) (f : Flags) :
    (Flags.dec .d (Value.trunc .d (BitVec.ofNat 64 (i.val+1))) f).zf = decide (i.val = 0) := by
  have checked : ∀ j : Fin 36,
      (Flags.dec .d (Value.trunc .d (BitVec.ofNat 64 (j.val+1))) default).zf =
        decide (j.val = 0) := by decide +kernel
  exact checked i

def iteration (s : Cpu) : Cpu := step loopBack (decreased (execute selectWordCode s))

private theorem cycle_end {s b : Cpu} {finite : Bool} (p : WordSelected s b finite) (left : Fin 36)
    (counter : b.regs.get .rcx = BitVec.ofNat 64 (left.val+1)) (entry : canonical s.rip = true) :
    Selection s (step loopBack (decreased b)) finite left.val := by
  have dec := dec_effect b p.live
  have atJump : (decreased b).rip = s.rip+32#64 := by
    rw [dec]
    change b.rip+2#64 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have down : (decreased b).regs.get .rcx = BitVec.ofNat 64 left.val := by
    rw [dec,Cpu.setRip,Cpu.setReg,Regs.get_set_same,Cpu.setFlags,counter]
    exact count_value left
  have zero : (decreased b).flags.zf = decide (left.val = 0) := by
    rw [dec]
    change (Flags.dec .d (Value.trunc .d (b.regs.get .rcx)) b.flags).zf = _
    rw [counter]
    exact count_zero left b.flags
  have target : (decreased b).rip+2#64+(-34#64) = s.rip := by
    rw [atJump,BitVec.add_assoc,BitVec.add_assoc]; exact BitVec.add_zero _
  have active : (decreased b).ms = none := (congrArg Cpu.ms dec).trans p.live
  have jump : step loopBack (decreased b) = (decreased b).setRip
      (if left.val = 0 then s.rip+34#64 else s.rip) := by
    rw [loopBack,step_jcc (len := 2) .ne (-34#64) active (fun _ => by rw [target]; exact entry),
      target,atJump,BitVec.add_assoc,show ∀ f : Flags, Cc.ne.eval f = !f.zf from fun _ => rfl,zero]
    by_cases h : left.val = 0 <;> simp [h,Cpu.setRip]
  have keep (r : GPR) (apart : .rcx ≠ r) : (decreased b).regs.get r = b.regs.get r := by
    rw [dec]
    exact Regs.get_set_ne _ _ _ _ apart
  rw [jump]
  exact ⟨(congrArg Cpu.mem dec).trans p.memory,rfl,active,(keep _ (by decide)).trans p.dst,
    (keep _ (by decide)).trans p.old,(keep _ (by decide)).trans p.src,(keep _ (by decide)).trans p.mask,down,
    (keep _ (by decide)).trans p.stack,(keep _ (by decide)).trans p.point⟩

theorem iteration_effect (s : Cpu) (finite : Bool) (left : Fin 36)
    (mask : s.regs.get .r13 = finiteMask finite) (live : s.ms = none)
    (counter : s.regs.get .rcx = BitVec.ofNat 64 (left.val+1)) (entry : canonical s.rip = true) :
    Selection s (iteration s) finite left.val :=
  let packet := select_word_code s finite mask live
  cycle_end packet left (packet.cnt.trans counter) entry

end Crypto.BlsPsi.X86_64.ADX
