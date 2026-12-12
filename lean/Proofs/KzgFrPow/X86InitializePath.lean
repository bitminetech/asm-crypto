import Proofs.KzgFrInverse.X86Copy
import Proofs.KzgFrPow.X86Fragments

namespace Crypto.Kzg.FrPow.X86_64

open X86
open Crypto.Kzg.FrInverse.X86_64 (copies)
open Crypto.Baseline (Authority)
open Crypto.Poly1305.X86_64 (CodeAuthority loaded)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append move move_effect)
open Crypto.HMACSHA256.X86_64 (saveSlots saveRegister run_save_registers lea_stack)

def powerFrame : List Instr :=
  (saveSlots.map (fun (r, len) => ⟨.push .q (.reg r), len⟩)) ++
    [⟨.bin .sub .q (.reg .rsp) (.imm 104), 4⟩]

def afterPowerFrame (s : Cpu) : Cpu :=
  let p := saveSlots.foldl saveRegister s
  {p with
    regs := p.regs.set .rsp (p.regs.get .rsp - 104#64)
    flags := Flags.sub .q (p.regs.get .rsp) 104#64 p.flags
    rip := p.rip + 4#64}

def copyInputCursors : List Instr :=
  [move .rbx .rdx, move .rbp .rsi,
   ⟨.lea .q .rcx { base := some .rdi }, 3⟩,
   ⟨.lea .q .rdx { base := some .rsp, disp := 32#64 }, 5⟩]

def locateOne : Instr := ⟨.lea .q .rcx { ripRel := true, disp := 0x54cd#64 }, 7⟩
def setAccumulator : Instr := ⟨.lea .q .rdx { base := some .rsp }, 4⟩

def copyOneWord (offset : Val) (length : Nat) : List Instr :=
  [⟨.mov .q (.reg .rax) (.mem { base := some .rcx, disp := offset }), length⟩,
   ⟨.mov .q (.mem { base := some .rdx, disp := offset }) (.reg .rax), length⟩]

def copyOne : List Instr := copyOneWord 0 3 ++ copyOneWord 8 4 ++ copyOneWord 16 4 ++ copyOneWord 24 4

def setBitIndex : Instr := ⟨.mov .d (.reg .r12) (.imm 255), 6⟩

def powerSetup : List Instr :=
  powerFrame ++ copyInputCursors ++ copies ++ [locateOne, setAccumulator] ++ copyOne ++ [setBitIndex]

set_option maxRecDepth 8192 in
theorem power_setup_decode :
    decoded.map (fun instructions =>
      (instructions.filter (fun item => item.1 < 0x83)).map Prod.snd) = some powerSetup := by
  decide +kernel

theorem power_frame_effect (s : Cpu) (live : s.ms = none) : execute powerFrame s = afterPowerFrame s := by
  have pushes := run_save_registers saveSlots s live
  change execute (saveSlots.map (fun (r, len) => ⟨.push .q (.reg r), len⟩)) s = _ at pushes
  rw [powerFrame, execute_append, pushes]
  let p := saveSlots.foldl saveRegister s
  have active : p.ms = none := live
  change step ⟨.bin .sub .q (.reg .rsp) (.imm 104), 4⟩ p = _
  rw [step_sub_reg_imm _ _ _ active, Value.writeView_q, Value.trunc_q]
  simp [Cpu.getReg, Flags.subResult, afterPowerFrame, p, Value.trunc_q]

theorem power_frame_stack (s : Cpu) : (afterPowerFrame s).regs.get .rsp = s.regs.get .rsp - 152#64 := by
  simp only [afterPowerFrame, saveSlots, List.foldl_cons, List.foldl_nil, saveRegister,
    Regs.get_set_same, BitVec.sub_sub]
  rfl

theorem locate_one_effect {base : Val} (s : Cpu) (live : s.ms = none)
    (pc : s.rip = base + 0x54#64) :
    step locateOne s = {s with
      regs := s.regs.set .rcx (base + BitVec.ofNat 64 x86OneOffset)
      rip := s.rip + 7#64} := by
  rw [locateOne, step_lea _ _ _ live rfl]
  have placement : 0x54#64 + (7#64 + 0x54cd#64) =
      BitVec.ofNat 64 x86OneOffset := by decide +kernel
  have address : s.rip + (7#64 + 0x54cd#64) = base + BitVec.ofNat 64 x86OneOffset := by
    rw [pc, BitVec.add_assoc, placement]
  simp only [Cpu.setReg, Cpu.setRip, Value.writeView_q, Ea.addr, Ea.offset,
    Option.isSome_none, Bool.false_and, Bool.true_eq, ite_true, BitVec.add_zero]
  rw [BitVec.add_assoc, address]

theorem set_bit_index_effect (s : Cpu) (live : s.ms = none) :
    step setBitIndex s = {s with regs := s.regs.set .r12 255#64, rip := s.rip + 6#64} := by
  rw [setBitIndex, step_mov_reg_imm _ _ _ live]
  rfl


set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem power_setup_checked : Wrapper.power.checkFragment 0 powerSetup = true := by
  decide +kernel

theorem power_setup_path {base : Val} {s : Cpu} {authority : Authority}
    (pc : s.rip = base) (code : loaded Wrapper.power.bytes base s)
    (entry : CodeAuthority Wrapper.power.bytes base authority)
    (data : PowGrants authority powerSetup s) (live : (execute powerSetup s).ms = none) :
    LinkedReplay base authority s (powEvents powerSetup s) (execute powerSetup s) := by
  exact fragment_replay power_setup_checked (by simpa using pc) code entry data live

end Crypto.Kzg.FrPow.X86_64
