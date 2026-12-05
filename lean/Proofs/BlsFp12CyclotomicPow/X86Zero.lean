import Proofs.BlsFp12CyclotomicPow.X86Seed

set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 5000000

namespace Crypto.BlsFp12CyclotomicPow.X86_64

open X86
open Crypto.X86_64 (byteView byteView_write64)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (saveWord execute_append)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords)

def zeroArgs : List Instr :=
  [⟨.lea .q .rcx {ripRel := true, disp := BitVec.ofInt 64 (x86OneDelta - x86OneOffset - 7)}, 7⟩, outAddress]

def zeroStart : List Instr :=
  [⟨.lea .q .rcx {base := some .rbx, disp := 48#64}, 4⟩, ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩]

def zeroWord : List Instr :=
  [saveWord .rcx 0 .rax 3, ⟨.lea .q .rcx {base := some .rcx, disp := 8#64}, 4⟩]

theorem zero_partition :
    initZero = zeroArgs ++ ((List.range 6).map copyOneWord).flatten ++ zeroStart ++
      (List.replicate 66 zeroWord).flatten := rfl

theorem zero_args (s : Cpu) (live : s.ms = none) :
    execute zeroArgs s =
      {s with
        regs := (s.regs.set .rcx (s.rip + 7#64 + BitVec.ofInt 64 (x86OneDelta - x86OneOffset - 7))).set .rdx (s.regs.get .rbx)
        rip := s.rip + 10#64} := by
  simp (config := {decide := true}) [zeroArgs, outAddress, execute, step, Cpu.stopped, live,
    Cpu.setReg, Cpu.setRip, Ea.addr, Ea.offset, Cpu.getReg, BitVec.add_assoc, Regs.get_set_ne]

theorem zero_start (s : Cpu) (live : s.ms = none) :
    let out := execute zeroStart s
    out.regs.get .rcx = s.regs.get .rbx + 48#64 ∧ out.regs.get .rax = 0#64 ∧
      out.mem = s.mem ∧ out.ms = none ∧ out.rip = s.rip + 6#64 := by
  let mid := {s with regs := s.regs.set .rcx (s.regs.get .rbx + 48#64), rip := s.rip + 4#64}
  have prepare : step ⟨.lea .q .rcx {base := some .rbx, disp := 48#64}, 4⟩ s = mid :=
    Crypto.BlsFp2Neg.X86_64.lea_reg s .rcx .rbx 48#64 4 live
  have ready : mid.ms = none := live
  simp only [zeroStart, execute, List.foldl_cons, List.foldl_nil, prepare,
    Crypto.HMACSHA256.X86_64.xor_accumulator _ ready]
  simp (config := {decide := true}) [Cpu.undefBit, mid, Regs.get_set_ne, BitVec.add_assoc, live]

theorem zero_word (s : Cpu) (live : s.ms = none) (zero : s.regs.get .rax = 0#64) :
    execute zeroWord s = {s with
      mem := s.mem.writeSize .q (s.regs.get .rcx) 0#64
      regs := s.regs.set .rcx (s.regs.get .rcx + 8#64)
      rip := s.rip + 7#64} := by
  let mid := {s with mem := s.mem.writeSize .q (s.regs.get .rcx) 0#64, rip := s.rip + 3#64}
  have store : step (saveWord .rcx 0 .rax 3) s = mid := by
    have shape := Crypto.HKDFSHA256.X86_64.store_reg s .rcx .rax 0#64 3 live
    simpa [mid, zero] using shape
  have ready : mid.ms = none := live
  change step ⟨.lea .q .rcx {base := some .rcx, disp := 8#64}, 4⟩ (step (saveWord .rcx 0 .rax 3) s) = _
  rw [store]
  have lea := Crypto.BlsFp2Neg.X86_64.lea_reg mid .rcx .rcx 8#64 4 ready
  change step ⟨.lea .q .rcx (Crypto.ChaCha20.X86_64.fromReg .rcx 8#64), 4⟩ mid = _
  rw [lea]
  simp [mid, BitVec.add_assoc]

theorem zero_prefix (s : Cpu) (live : s.ms = none) (zero : s.regs.get .rax = 0#64) (n : Nat) :
    let out := execute (List.replicate n zeroWord).flatten s
    byteView out.mem = writeWords (byteView s.mem) (s.regs.get .rcx) (fun _ => 0#64) n ∧
      out.regs.get .rcx = s.regs.get .rcx + BitVec.ofNat 64 (8 * n) ∧
      out.regs.get .rax = 0#64 ∧ out.ms = none ∧ out.rip = s.rip + BitVec.ofNat 64 (7 * n) := by
  induction n with
  | zero => exact ⟨rfl, by simp [execute], zero, live, by simp [execute]⟩
  | succ n ih =>
    let mid := execute (List.replicate n zeroWord).flatten s
    obtain ⟨mem, addr, val, running, pc⟩ := ih
    simp only [List.replicate_succ', List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, execute_append]
    change (byteView (execute zeroWord mid).mem = _) ∧ (execute zeroWord mid).regs.get .rcx = _ ∧
      (execute zeroWord mid).regs.get .rax = _ ∧ (execute zeroWord mid).ms = _ ∧ (execute zeroWord mid).rip = _
    rw [zero_word mid running val]
    refine ⟨?_, ?_, ?_, running, ?_⟩
    · rw [byteView_write64, addr, mem]
      rfl
    · change mid.regs.get .rcx + 8#64 = _
      rw [addr, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    · simpa (config := {decide := true}) [Regs.get_set_ne] using val
    · change mid.rip + 7#64 = _
      rw [pc, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]

end Crypto.BlsFp12CyclotomicPow.X86_64
