import Proofs.BlsFpSqrt.X86StandardSerial
import Proofs.BlsFpPow.X86StandardPublicBasics
namespace Crypto.BlsFpSqrt.X86_64.Standard
open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (callerEnter execute_append localAccesses)
open Crypto.HMACSHA256.X86_64 (saveSlots saveRegister)
open Crypto.Kzg.FrMul.X86_64 (push_observe pushInstruction)
open Crypto.X25519.Mul.X86_64 (publicEvents publicEvents_append pure_observe)
structure SamePublic {fast : Bool} {base : Val} (c d : Invocation fast base) : Prop where
  stack : c.cpu.regs.get .rsp = d.cpu.regs.get .rsp
  input : (inputArea c.cpu).base = (inputArea d.cpu).base
  output : (outputArea c.cpu).base = (outputArea d.cpu).base
  link : c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) = d.cpu.mem.readSize .q (d.cpu.regs.get .rsp)
  status : accepted c.cpu = accepted d.cpu

private theorem pushed_pc (slots : List (GPR × Nat)) (s : Cpu) (live : s.ms = none) :
    (execute (slots.map pushInstruction) s).rip = s.rip + BitVec.ofNat 64 (slots.map Prod.snd).sum := by
  induction slots generalizing s with
  | nil => simp [execute]
  | cons head rest ih =>
    change (execute (rest.map pushInstruction) (step (pushInstruction head) s)).rip =
      s.rip + BitVec.ofNat 64 (head.2 + (rest.map Prod.snd).sum)
    rw [Crypto.Kzg.FrMul.X86_64.call_push_step s head live, ih (saveRegister s head) live]
    change s.rip + BitVec.ofNat 64 head.2 + BitVec.ofNat 64 (rest.map Prod.snd).sum = _
    rw [BitVec.ofNat_add, BitVec.add_assoc]

theorem entry_public {fast : Bool} {base : Val} {c d : Invocation fast base} (same : SamePublic c d) :
    publicEvents entry c.cpu = publicEvents entry d.cpu := by
  let saves := saveSlots.map pushInstruction
  let tail := [⟨.bin .sub .q (.reg .rsp) (.imm 104#64), 4⟩] ++ arguments
  have shape : entry = saves ++ tail := by
    unfold entry callerEnter
    rw [List.append_assoc]
    rfl
  have pc : (execute saves c.cpu).rip = (execute saves d.cpu).rip := by
    change (execute (saveSlots.map pushInstruction) c.cpu).rip = _
    rw [pushed_pc _ c.cpu c.active, show (execute saves d.cpu).rip =
      d.cpu.rip + BitVec.ofNat 64 (saveSlots.map Prod.snd).sum from pushed_pc _ d.cpu d.active,
      c.pc, d.pc]
  have aliveC : (execute tail (execute saves c.cpu)).ms = none := by
    rw [← execute_append, ← shape]
    exact (prepare c.cpu c.active).live
  have aliveD : (execute tail (execute saves d.cpu)).ms = none := by
    rw [← execute_append, ← shape]
    exact (prepare d.cpu d.active).live
  have known : publicEvents saves c.cpu = publicEvents saves d.cpu :=
    push_observe saveSlots c.active d.active (c.pc.trans d.pc.symm) same.stack
  rw [shape, publicEvents_append, publicEvents_append, known]
  apply congrArg (publicEvents saves d.cpu ++ ·)
  apply pure_observe _ _ pc aliveC aliveD
  · intro i seen st
    simp only [tail, arguments, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at seen
    rcases seen with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · decide +kernel

theorem call_public (fast : Bool) (site : Site) {s t : Cpu} (pc : s.rip = t.rip)
    (stack : s.regs.get .rsp = t.regs.get .rsp) : callEvents fast site s = callEvents fast site t := by
  simp only [callEvents, innerStack, pc, stack]


theorem child_public {fast : Bool} {base : Val} {c d : Invocation fast base} (same : SamePublic c d) :
    Crypto.BlsFpPow.X86_64.Standard.SamePublic (checkedPowerInvocation c) (checkedPowerInvocation d) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (powerEntry c).regs.get .rsp = (powerEntry d).regs.get .rsp
    rw [(power_registers c).2.2.2.1, (power_registers d).2.2.2.1, same.stack]
  · change (Crypto.BlsFpPow.X86_64.Standard.baseArea (powerEntry c)).base = (Crypto.BlsFpPow.X86_64.Standard.baseArea (powerEntry d)).base
    rw [power_input c, power_input d, same.input]
  · change (Crypto.BlsFpPow.X86_64.Standard.outputArea (powerEntry c)).base = (Crypto.BlsFpPow.X86_64.Standard.outputArea (powerEntry d)).base
    rw [power_output c, power_output d, candidate_address, candidate_address, same.stack]
  · change (Crypto.BlsFpPow.X86_64.Standard.exponentArea (powerEntry c)).base = (Crypto.BlsFpPow.X86_64.Standard.exponentArea (powerEntry d)).base
    rw [power_exponent c, power_exponent d]
  · rw [child_exponent c, child_exponent d]
  · exact (power_return c).trans (power_return d).symm
end Crypto.BlsFpSqrt.X86_64.Standard
