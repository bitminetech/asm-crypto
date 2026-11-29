import Proofs.HKDFSHA256.X86ExpandGuard
import Proofs.HMACSHA256.X86KeyTrace

namespace Crypto.HKDFSHA256.X86_64

open X86 Crypto.X86_64
open Crypto.Baseline (Authority)
open Crypto.HMACSHA256.X86_64 (routineAddress decodeRange LinkedExecution RangeReady rangeStates
  rangeAddresses rangeEvents range_ready_of_events linked_ready_range_executes localBodies localAccesses
  ReadWord word_rights move_reg load_argument_word)
open scoped Crypto.HMACSHA256.X86_64

set_option maxRecDepth 8192
set_option maxHeartbeats 4400000

def infoCode : List Instr := [
  ⟨.mov .q (.reg .rsi) (.mem {base := some .rbp, disp := 8#64}), 4⟩,
  ⟨.bin .add .q (.reg .rsi) (.reg .rbp), 3⟩,
  ⟨.lea .q .rdi {base := some .r12, disp := 128#64}, 8⟩,
  ⟨.mov .q (.reg .rcx) (.reg .rbx), 3⟩]

theorem info_decoded : decodeRange expand 0x6e 4 = some infoCode := by decide +kernel

theorem add_reg (s : Cpu) (dst src : GPR) (len : Nat) (live : s.ms = none) :
    step ⟨.bin .add .q (.reg dst) (.reg src), len⟩ s =
      {s with
        regs := s.regs.set dst (s.regs.get dst + s.regs.get src)
        flags := Flags.add .q (s.regs.get dst) (s.regs.get src) s.flags, rip := s.rip + BitVec.ofNat 64 len} := by
  simp [step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Flags.addResult, Value.writeView]

theorem lea_reg (s : Cpu) (dst src : GPR) (disp : Val) (len : Nat) (live : s.ms = none) :
    step ⟨.lea .q dst {base := some src, disp := disp}, len⟩ s =
      {s with regs := s.regs.set dst (s.regs.get src + disp), rip := s.rip + BitVec.ofNat 64 len} := by
  simp [step, Cpu.stopped, live, Ea.addr, Ea.offset, Cpu.setReg, Cpu.setRip, Value.writeView]

def infoCopyState (s : Cpu) : Cpu :=
  let base := s.regs.get .rbp
  let offset := s.mem.readSize .q (base + 8#64)
  let args := ((s.regs.set .rsi (offset + base)).set .rdi (s.regs.get .r12 + 128#64)).set .rcx (s.regs.get .rbx)
  {s with regs := args, flags := Flags.add .q offset base s.flags, rip := s.rip + 18#64}

theorem info_code_effect (s : Cpu) (live : s.ms = none) : X86.run infoCode s = infoCopyState s := by
  simp only [infoCode, X86.run, List.foldl_cons, List.foldl_nil]
  rw [load_argument_word _ .rsi]
  case live => exact live
  case unlocked => rfl
  rw [add_reg _ .rsi .rbp] <;> try exact live
  rw [lea_reg _ .rdi .r12] <;> try exact live
  rw [move_reg _ .rcx .rbx] <;> try exact live
  simp (config := {decide := true}) only [infoCopyState, Ea.addr, Ea.offset, if_false,
    show (0 : Val) = 0#64 from rfl, BitVec.zero_add, BitVec.add_zero, BitVec.add_assoc,
    Regs.get_set_same, Regs.get_set_ne] <;> rfl

theorem info_fetched {base : Val} {au : Authority} (s : Cpu)
    (pc : s.rip = routineAddress base expand + 0x6e#64) (live : s.ms = none) (df : s.flags.df = false)
    (image : expand.Loaded (routineAddress base expand) s.mem.read) (text : ExpandTextRights base au)
    (offset : ReadWord au (s.regs.get .rbp + 8#64)) :
    LinkedExecution base au s (rangeEvents infoCode s) (infoCopyState s) := by
  have ready : RangeReady expand base au 0x6e s infoCode := by
    refine range_ready_of_events info_decoded (by decide +kernel) (by decide +kernel) ?_
      (fun i hi => ⟨(text i hi).1, (text i hi).2.1⟩) ?_ ?_ ?_
    · unfold infoCode
      hmac_x86_known
    · simp only [infoCode, rangeStates, rangeAddresses, List.map_cons, List.map_nil, load_argument_word,
        add_reg, lea_reg, move_reg, live, pc, BitVec.add_assoc]
    · simp [infoCode, rangeStates, load_argument_word, add_reg, lea_reg, move_reg, live, df, Flags.add, Flags.fromResult]
    · intro e seen access reported p touched
      have observations := And.intro seen reported
      simp (config := {decide := true}) only [infoCode, rangeEvents, localAccesses, dataAccesses,
        operandAccess, Ea.addr, Ea.offset, live, load_argument_word, add_reg, lea_reg, move_reg,
        List.cons_append, List.nil_append, List.append_nil, Option.getD_some, List.mem_cons,
        List.not_mem_nil, Bool.false_eq_true, if_false, or_false, BitVec.add_zero, BitVec.zero_add] at observations
      rcases observations with ⟨seenAt | seenAt | seenAt | seenAt, reported⟩ <;> rw [seenAt] at reported
      all_goals try exact False.elim (List.not_mem_nil reported)
      obtain rfl := List.mem_singleton.mp reported
      apply word_rights au false _ offset p
      simpa only [Size.bytes, show (0 : Val) = 0#64 from rfl, BitVec.add_zero] using touched
  rw [← info_code_effect s live]
  exact linked_ready_range_executes expand base au 0x6e s infoCode (by simp [localBodies])
    image (fun i hi => (text i hi).2.2) ready

end Crypto.HKDFSHA256.X86_64
