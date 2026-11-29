import Proofs.Keccak256.X86Entry
import Proofs.Keccak256.LaneBytes

namespace Crypto.Keccak256.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)
open Crypto.HMACSHA256.X86_64 (load_word returnCode return_run restoredState)
open Crypto.HKDFSHA256.X86_64 (store_reg)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside read64_eq_of_cells)

def outputWord (i : Nat) : List Instr :=
  let disp := BitVec.ofNat 64 (8 * i)
  [⟨.mov .q (.reg .rax) (.mem { base := some .rsp, disp }),
     if i = 0 then 4 else 5⟩,
   ⟨.mov .q (.mem { base := some .rdi, disp }) (.reg .rax),
     if i = 0 then 3 else 4⟩]

def copyOutput : Nat → List Instr
  | 0 => []
  | n + 1 => copyOutput n ++ outputWord n

def selectOutput : Instr :=
  ⟨.mov .q (.reg .rdi) (.mem { base := some .rsp, disp := 424#64 }), 8⟩

def success : Instr := ⟨.mov .d (.reg .rax) (.imm 0#64), 5⟩

def outputCode : List Instr := [selectOutput] ++ copyOutput 4 ++ [success]

def afterBlock : List Instr :=
  [⟨.bin .cmp .q (.mem { base := some .rsp, disp := 416#64 }) (.imm 0#64), 9⟩,
   ⟨.jcc .e 0xfffffffffffff98e#64, 6⟩]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem afterBlock_decoded : [1712, 1721].map decodeAt = afterBlock.map some := by decide +kernel

set_option maxRecDepth 8192 in
theorem afterBlock_effect (base : Val) (cpu : Cpu) (live : cpu.ms = none)
    (atBranch : cpu.rip = base + 0x6b0#64) (target : canonical (base + 77#64) = true) :
    let flag := cpu.mem.readSize .q (cpu.regs.get .rsp + 416#64)
    runRoundCode afterBlock cpu =
      { cpu with
        flags := Flags.sub .q flag 0#64 cpu.flags
        rip := base + (if flag = 0#64 then 77 else 1727) } := by
  let flag := cpu.mem.readSize .q (cpu.regs.get .rsp + 416#64)
  let mid := { cpu with flags := Flags.sub .q flag 0#64 cpu.flags, rip := cpu.rip + 9#64 }
  have compare : X86.step afterBlock[0] cpu = mid := by
    unfold afterBlock
    rw [List.getElem_cons_zero, X86.step_cmp_mem_imm _ _ _ live rfl]
    simp [mid, flag, Ea.addr, Ea.offset, Value.trunc]
  have back : mid.rip + 6#64 + 0xfffffffffffff98e#64 = base + 77#64 := by
    change cpu.rip + 9#64 + 6#64 + 0xfffffffffffff98e#64 = _
    rw [atBranch]
    simp only [BitVec.add_assoc]
    rfl
  have past : mid.rip + 6#64 = base + 1727#64 := by
    change cpu.rip + 9#64 + 6#64 = _
    rw [atBranch]
    simp only [BitVec.add_assoc]
    rfl
  have branch : Cc.e.eval mid.flags = decide (flag = 0#64) := by
    simp [mid, Cc.eval, Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero,
      Crypto.HMACSHA256.X86_64.q_trunc]
    by_cases eq : flag = 0#64 <;> simp [eq, flag] at eq ⊢
  change X86.step ⟨.jcc .e 0xfffffffffffff98e#64, 6⟩ (X86.step afterBlock[0] cpu) = _
  have midLive : mid.ms = none := live
  rw [compare, X86.step_jcc _ _ midLive (fun _ => by rw [back]; exact target), branch, back, past]
  change
    { cpu with
      flags := Flags.sub .q flag 0#64 cpu.flags
      rip := if decide (flag = 0#64) then base + 77#64 else base + 1727#64 } =
    { cpu with
      flags := Flags.sub .q flag 0#64 cpu.flags
      rip := base + (if flag = 0#64 then 77 else 1727) }
  by_cases last : flag = 0#64 <;> simp only [last, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;> rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 19000000 in
theorem output_decoded :
    [1727, 1735, 1739, 1742, 1747, 1751, 1756, 1760, 1765, 1769].map decodeAt =
      outputCode.map some := by decide +kernel

private theorem run_append (a b : List Instr) (cpu : Cpu) :
    runRoundCode (a ++ b) cpu = runRoundCode b (runRoundCode a cpu) := by
  simp [runRoundCode, List.foldl_append]

private theorem output_word_effect (cpu : Cpu) (i : Nat) (live : cpu.ms = none) :
    let source := wordAddress (cpu.regs.get .rsp) i
    let dest := wordAddress (cpu.regs.get .rdi) i
    let value := cpu.mem.readSize .q source
    runRoundCode (outputWord i) cpu =
      { cpu with
        regs := cpu.regs.set .rax value
        mem := cpu.mem.writeSize .q dest value
        rip := cpu.rip + (if i = 0 then 7#64 else 9#64) } := by
  by_cases first : i = 0 <;>
    simp (config := { decide := true }) [runRoundCode, outputWord, first, load_word, store_reg,
      wordAddress, live, Regs.get_set_ne, BitVec.add_assoc]

structure OutputCopy (cpu out : Cpu) (n : Nat) : Prop where
  stack : out.regs.get .rsp = cpu.regs.get .rsp
  output : out.regs.get .rdi = cpu.regs.get .rdi
  live : out.ms = none
  direction : out.flags.df = cpu.flags.df
  pc : out.rip = cpu.rip + BitVec.ofNat 64 (if n = 0 then 0 else 7 + 9 * (n - 1))
  memory : byteView out.mem = writeWords (byteView cpu.mem) (cpu.regs.get .rdi)
    (fun i => cpu.mem.readSize .q (wordAddress (cpu.regs.get .rsp) i)) n

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem copy_output (cpu : Cpu) (live : cpu.ms = none)
    (apart : ∀ i : Fin 4, ∀ k : Fin 8,
      32 ≤ (wordAddress (cpu.regs.get .rsp) i.val + BitVec.ofNat 64 k.val - cpu.regs.get .rdi).toNat)
    (n : Nat) (within : n ≤ 4) : OutputCopy cpu (runRoundCode (copyOutput n) cpu) n := by
  induction n with
  | zero => exact ⟨rfl, rfl, live, rfl, by simp [runRoundCode, copyOutput], rfl⟩
  | succ n ih =>
    let mid := runRoundCode (copyOutput n) cpu
    have before : OutputCopy cpu mid n := ih (by omega)
    have source : mid.mem.readSize .q (wordAddress (mid.regs.get .rsp) n) =
        cpu.mem.readSize .q (wordAddress (cpu.regs.get .rsp) n) := by
      rw [before.stack, byteView_read64, byteView_read64, before.memory]
      apply read64_eq_of_cells
      intro k
      exact writeWords_outside _ _ _ _ _ (Nat.le_trans (by omega : 8 * n ≤ 32) (apart ⟨n, by omega⟩ k))
    simp only [copyOutput, run_append]
    change OutputCopy cpu (runRoundCode (outputWord n) mid) (n + 1)
    rw [output_word_effect mid n before.live]
    simp only [before.stack, before.output]
    refine ⟨?_, ?_, before.live, before.direction, ?_, ?_⟩
    · simp (config := { decide := true }) [Regs.get_set_ne, before.stack]
    · simp (config := { decide := true }) [Regs.get_set_ne, before.output]
    · rw [before.pc, BitVec.add_assoc]
      by_cases first : n = 0
      · subst n; rfl
      · have arithmetic : 7 + 9 * (n - 1) + 9 = 7 + 9 * n := by omega
        simp [first, BitVec.ofNat_add, Nat.succ_ne_zero, ← arithmetic, BitVec.add_assoc]
    · have same := source
      rw [before.stack] at same
      rw [byteView_write64, before.memory, same]
      rfl

end Crypto.Keccak256.X86_64
