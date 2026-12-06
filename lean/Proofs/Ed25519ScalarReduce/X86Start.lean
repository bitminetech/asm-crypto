import Proofs.Ed25519ScalarReduce.X86Arguments

namespace Crypto.Ed25519.ScalarReduce.X86_64

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (callerEnter enteredCaller callerStack entered_caller_state caller_enter_execution step_mov)
open Crypto.HMACSHA256.X86_64 (pushedMemory returnCode)

def capturePointers : List Instr :=
  [move .rbx .rsi, ⟨.lea .q .rbp {ripRel := true, disp := modulusDelta - 27}, 7⟩]

def snapshots : List Instr := (List.range 8).flatMap copyWord

theorem setup_shape : setup = callerEnter 136 7 ++ capturePointers ++ snapshots := rfl

def framed (s : Cpu) := enteredCaller s 136 7
def captured (s : Cpu) := execute capturePointers (framed s)

structure Captured (base : Val) (s out : Cpu) : Prop where
  cursor : out.rip = base + 27
  stack : out.regs.get .rsp = s.regs.get .rsp - 184
  input : out.regs.get .rdi = s.regs.get .rdi
  output : out.regs.get .rbx = s.regs.get .rsi
  pool : out.regs.get .rbp = base + modulusDelta
  memory : out.mem = pushedMemory s 6
  alive : out.ms = none

private theorem capture_effect (s : Cpu) (live : s.ms = none) :
    let out := execute capturePointers s
    out.rip = s.rip + 10 ∧ out.regs.get .rsp = s.regs.get .rsp ∧
      out.regs.get .rdi = s.regs.get .rdi ∧ out.regs.get .rbx = s.regs.get .rsi ∧
      out.regs.get .rbp = s.rip + modulusDelta - 17 ∧ out.mem = s.mem ∧ out.ms = none := by
  simp only [capturePointers, move, execute, run, List.foldl_cons, List.foldl_nil]
  rw [step_mov _ (.reg .rbx) (.reg .rsi) _ live rfl rfl]
  rw [step_lea .q .rbp _ (by exact live) rfl]
  simp (config := {decide := true}) [live, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg,
    Cpu.setRip, Value.writeView_q, Value.trunc_q, Ea.offset, Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc]
  bv_omega

theorem captured_fields (base : Val) (s : Cpu) (live : s.ms = none) (entry : s.rip = base) :
    Captured base s (captured s) := by
  let f := framed s
  have info := entered_caller_state s 136 7
  have fLive : f.ms = none := info.1.trans live
  have fPC : f.rip = base + 17 := by
    change f.rip = _
    rw [show f.rip = s.rip + (10#64 + BitVec.ofNat 64 7) from info.2.1, entry]
    rfl
  have fRegs : f.regs = s.regs.set .rsp (callerStack s 136) := info.2.2.1
  have fStack : f.regs.get .rsp = s.regs.get .rsp - 184 := by
    rw [fRegs, Regs.get_set_same, callerStack]
    bv_omega
  have fInput : f.regs.get .rdi = s.regs.get .rdi := by rw [fRegs, Regs.get_set_ne]; decide
  have fOutput : f.regs.get .rsi = s.regs.get .rsi := by rw [fRegs, Regs.get_set_ne]; decide
  obtain ⟨pc, stack, input, output, pool, mem, awake⟩ := capture_effect f fLive
  refine ⟨?_, stack.trans fStack, input.trans fInput, output.trans fOutput, ?_,
    mem.trans info.2.2.2, awake⟩
  · have cursor : (captured s).rip = f.rip + 10 := pc
    rw [cursor, fPC]
    bv_omega
  · have cursor : (captured s).regs.get .rbp = f.rip + modulusDelta - 17 := pool
    rw [cursor, fPC]
    bv_omega

theorem capture_prefix (s : Cpu) (live : s.ms = none) :
    execute (callerEnter 136 7 ++ capturePointers) s = captured s := by
  rw [Crypto.Poly1305.X86_64.execute_append, caller_enter_execution _ _ _ live]
  rfl

end Crypto.Ed25519.ScalarReduce.X86_64
