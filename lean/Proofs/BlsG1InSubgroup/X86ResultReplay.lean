import Proofs.BlsG1InSubgroup.X86ComparisonFields

namespace Crypto.BlsG1InSubgroup.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsG1Compress.X86_64 (wrapperEvents wrapper_events_append)
open Crypto.ChaCha20.X86_64 (execute fromReg)

set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

private theorem result_slice {s : Cpu} {p x y : Bool} (bits : WordEffect s (execute resultBits s) (p || x && y)) :
    let u := execute resultBits s
    let store : Instr := ⟨.mov .q (.mem (fromReg .rbp 0)) (.reg .rax),4⟩
    (step store u).rip = s.rip + 19#64 := by
  intro u store
  change (step ⟨.mov .q (.mem (fromReg .rbp 0)) (.reg .rax),4⟩ u).rip = _
  rw [step_mov_mem_reg (s := u) (len := 4) .q (fromReg .rbp 0) .rax bits.live rfl]
  change u.rip + 4#64 = _
  change (execute resultBits s).rip + 4#64 = _
  rw [bits.pc]
  bv_omega

theorem result_data {adx : Bool} {base : Val} (c : Invocation adx base)
    {s : Cpu} {p x y : Bool} (bits : WordEffect s (execute resultBits s) (p || x && y))
    (destination : s.regs.get .rbp = c.cpu.regs.get .rsi) :
    WrapperData c.clipped resultCode s := by
  have storeAddr : (execute resultBits s).regs.get .rbp = c.cpu.regs.get .rsi :=
    bits.destination.trans destination
  have write : ∀ j < 8,
      canonical ((execute resultBits s).regs.get .rbp + BitVec.ofNat 64 j) = true ∧
        c.clipped.writable ((execute resultBits s).regs.get .rbp + BitVec.ofNat 64 j) := by
    intro j fits
    rw [storeAddr]
    have within := caller_region_contains_offset _ c.outputValid j fits
    have granted := c.writeOutput _ within
    exact ⟨granted.1,granted.2,.inl within⟩
  change WrapperData c.clipped
    (resultBits ++ [⟨.mov .q (.mem (fromReg .rbp 0)) (.reg .rax),4⟩,⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩]) s
  refine ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,
    ⟨_,rfl,?_⟩,⟨[],rfl,by simp⟩,trivial⟩
  have grant := one_access c.clipped true ((execute resultBits s).regs.get .rbp) 8 write
  simpa [Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes] using grant

private theorem bit_events (s : Cpu) (live : s.ms = none) :
    wrapperEvents resultBits s =
      [(s.rip, resultBits[0]!, []),(s.rip+3#64, resultBits[1]!, []),
       (s.rip+6#64,resultBits[2]!, []),(s.rip+9#64,resultBits[3]!, []),(s.rip+12#64,resultBits[4]!, [])] := by
  simp [resultBits,wrapperEvents,Crypto.P256.ModAdd.X86_64.dataAccesses,Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess,step_test_reg_reg .q .rax .rax live,step_setcc_reg,
    step_and_reg_reg,step_or_reg_reg,live,BitVec.add_assoc]

theorem result_public {s t : Cpu} {p x y p' x' y' : Bool}
    (a : WordEffect s (execute resultBits s) (p || x && y))
    (b : WordEffect t (execute resultBits t) (p' || x' && y'))
    (pc : s.rip = t.rip) (dest : s.regs.get .rbp = t.regs.get .rbp) (ls : s.ms = none) (lt : t.ms = none) :
    wrapperEvents resultCode s = wrapperEvents resultCode t := by
  unfold resultCode
  rw [wrapper_events_append,wrapper_events_append,bit_events s ls,bit_events t lt,pc]
  have storePC := result_slice a
  have storePC' := result_slice b
  simp [wrapperEvents,Crypto.P256.ModAdd.X86_64.dataAccesses,Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,a.pc,b.pc,
    a.destination,b.destination,pc,dest]
  exact storePC.trans ((congrArg (· + 19#64) pc).trans storePC'.symm)

#print axioms result_data
#print axioms result_public

end Crypto.BlsG1InSubgroup.X86_64
