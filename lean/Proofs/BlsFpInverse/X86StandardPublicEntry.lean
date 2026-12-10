import Proofs.BlsFpInverse.X86StandardPrelude
import Proofs.BlsFpInverse.X86StandardPowered
import Proofs.BlsFpPow.X86StandardPublicBasics

namespace Crypto.BlsFpInverse.X86_64.Standard

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (callerEnter execute_append localAccesses execute_live_before)
open Crypto.HMACSHA256.X86_64 (saveSlots saveRegister)
open Crypto.Kzg.FrMul.X86_64 (push_observe pushInstruction)
open Crypto.X25519.Mul.X86_64 (publicEvents publicEvents_append)

structure SamePublic {fast : Bool} {base : Val} (c d : Invocation fast base) : Prop where
  stack : c.cpu.regs.get .rsp = d.cpu.regs.get .rsp
  input : (inputArea c.cpu).base = (inputArea d.cpu).base
  output : (outputArea c.cpu).base = (outputArea d.cpu).base
  link : c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) = d.cpu.mem.readSize .q (d.cpu.regs.get .rsp)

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

private theorem pure_observe {ops : List Instr} {s t : Cpu}
    (pure : ∀ i ∈ ops, ∀ u, (localAccesses u i).getD [] = [])
    (ready : ∀ i ∈ ops, admitted i = true ∧ Crypto.X86_64.linear i = true)
    (pc : s.rip = t.rip) (liveS : (execute ops s).ms = none) (liveT : (execute ops t).ms = none) :
    publicEvents ops s = publicEvents ops t := by
  induction ops generalizing s t with
  | nil => rfl
  | cons i tail ih =>
    obtain ⟨form, straight⟩ := ready i List.mem_cons_self
    have next : (step i s).rip = (step i t).rip := by
      rw [fragment_next form (execute_live_before _ _ liveS) (execute_live_before tail _ liveS) straight,
        fragment_next form (execute_live_before _ _ liveT) (execute_live_before tail _ liveT) straight, pc]
    simp only [publicEvents, pc, pure i List.mem_cons_self]
    exact congrArg _ (ih (fun j h => pure j (List.mem_cons_of_mem _ h))
      (fun j h => ready j (List.mem_cons_of_mem _ h)) next liveS liveT)

theorem entry_public {fast : Bool} {base : Val} {c d : Invocation fast base} (same : SamePublic c d) :
    publicEvents entry c.cpu = publicEvents entry d.cpu := by
  let saves := saveSlots.map pushInstruction
  let tail := [⟨.bin .sub .q (.reg .rsp) (.imm 8#64), 4⟩] ++ arguments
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
    rcases seen with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro i seen
    simp only [tail, arguments, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at seen
    rcases seen with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem call_public (fast : Bool) (site : Site) {s t : Cpu} (pc : s.rip = t.rip)
    (stack : s.regs.get .rsp = t.regs.get .rsp) : callEvents fast site s = callEvents fast site t := by
  simp only [callEvents, innerStack, pc, stack]

theorem child_public {fast : Bool} {base : Val} {c d : Invocation fast base} (same : SamePublic c d)
    {front : List Event} (a : WrapperReplay fast base c.authority c.cpu front (powerEntry fast base c.cpu))
    (b : WrapperReplay fast base d.authority d.cpu front (powerEntry fast base d.cpu)) :
    Crypto.BlsFpPow.X86_64.Standard.SamePublic (powerInvocation c a) (powerInvocation d b) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (powerEntry fast base c.cpu).regs.get .rsp = (powerEntry fast base d.cpu).regs.get .rsp
    rw [power_stack c, power_stack d, same.stack]
  · change (Crypto.BlsFpPow.X86_64.Standard.baseArea (powerEntry fast base c.cpu)).base =
      (Crypto.BlsFpPow.X86_64.Standard.baseArea (powerEntry fast base d.cpu)).base
    rw [power_input c, power_input d, same.input]
  · change (Crypto.BlsFpPow.X86_64.Standard.outputArea (powerEntry fast base c.cpu)).base =
      (Crypto.BlsFpPow.X86_64.Standard.outputArea (powerEntry fast base d.cpu)).base
    rw [power_output c, power_output d, same.output]
  · change (Crypto.BlsFpPow.X86_64.Standard.exponentArea (powerEntry fast base c.cpu)).base =
      (Crypto.BlsFpPow.X86_64.Standard.exponentArea (powerEntry fast base d.cpu)).base
    rw [power_exponent c, power_exponent d]
  · rw [exponent_value c a, exponent_value d b]
  · exact (power_return c).trans (power_return d).symm

end Crypto.BlsFpInverse.X86_64.Standard
