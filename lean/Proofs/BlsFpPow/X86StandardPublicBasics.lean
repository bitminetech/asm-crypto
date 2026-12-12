import Proofs.BlsFpPow.X86StandardFunctional
import Proofs.KzgFrInverse.X86CopySupport

namespace Crypto.BlsFpPow.X86_64.Standard

open X86
open Crypto.BlsFpPow.X86_64 (localStack movingCopy)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (Event)
open Crypto.Poly1305.X86_64 (localAccesses operationChecked move)
open Crypto.HMACSHA256.X86_64 (saveSlots saveRegister)
open Crypto.X25519.Mul.X86_64 (publicEvents publicEvents_append pure_observe)
open Crypto.Kzg.FrMul.X86_64 (pushInstruction call_push_step)

structure SamePublic {accelerated : Bool} {base : Val} (a b : Invocation accelerated base) : Prop where
  stack : a.cpu.regs.get .rsp = b.cpu.regs.get .rsp
  input : (baseArea a.cpu).base = (baseArea b.cpu).base
  output : (outputArea a.cpu).base = (outputArea b.cpu).base
  exponent : (exponentArea a.cpu).base = (exponentArea b.cpu).base
  value : a.exponentWords.value = b.exponentWords.value
  link : a.cpu.mem.readSize .q (a.cpu.regs.get .rsp) = b.cpu.mem.readSize .q (b.cpu.regs.get .rsp)

theorem SamePublic.local_stack {accelerated : Bool} {base : Val} {a b : Invocation accelerated base} (same : SamePublic a b) :
    localStack a.cpu = localStack b.cpu := congrArg (fun sp : Val => sp - 48#64 - 824#64) same.stack

theorem SamePublic.slot {accelerated : Bool} {base : Val} {a b : Invocation accelerated base} (same : SamePublic a b) (i : Slot) :
    (slot a.cpu i).base = (slot b.cpu i).base := by
  rw [slot_address, slot_address, same.local_stack]

private theorem push_public (slots : List (GPR × Nat)) {s t : Cpu}
    (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    publicEvents (slots.map pushInstruction) s = publicEvents (slots.map pushInstruction) t := by
  induction slots generalizing s t with
  | nil => rfl
  | cons slot rest ih =>
    simp only [List.map_cons, publicEvents, call_push_step _ _ ls, call_push_step _ _ lt]
    have head : (s.rip, pushInstruction slot, (localAccesses s (pushInstruction slot)).getD []) =
        (t.rip, pushInstruction slot, (localAccesses t (pushInstruction slot)).getD []) := by
      change (s.rip, pushInstruction slot, [(⟨true, s.regs.get .rsp - 8#64, 8⟩ : Crypto.ARM64.Imported.DataAccess)]) = _
      change _ = (t.rip, pushInstruction slot, [(⟨true, t.regs.get .rsp - 8#64, 8⟩ : Crypto.ARM64.Imported.DataAccess)])
      rw [pc, sp]
    exact congrArg₂ List.cons head (ih (s := saveRegister s slot) (t := saveRegister t slot) ls lt
      (by simp only [saveRegister, pc]) (by simp only [saveRegister, Regs.get_set_same, sp]))

private theorem pushed_position (s : Cpu) (slots : List (GPR × Nat)) (active : s.ms = none) :
    (execute (slots.map pushInstruction) s).rip = s.rip + BitVec.ofNat 64 (slots.map Prod.snd).sum := by
  induction slots generalizing s with
  | nil => simp [execute]
  | cons head rest ih =>
    change (execute (rest.map pushInstruction) (step (pushInstruction head) s)).rip =
      s.rip + BitVec.ofNat 64 (head.2 + (rest.map Prod.snd).sum)
    rw [call_push_step s head active, ih (saveRegister s head) active]
    change s.rip + BitVec.ofNat 64 head.2 + BitVec.ofNat 64 (rest.map Prod.snd).sum = _
    rw [BitVec.ofNat_add, BitVec.add_assoc]

theorem capture_public {accelerated : Bool} {base : Val} {a b : Invocation accelerated base} (same : SamePublic a b) :
    publicEvents capture a.cpu = publicEvents capture b.cpu := by
  let writes := saveSlots.map pushInstruction
  let tail : List Instr := [⟨.bin .sub .q (.reg .rsp) (.imm 824#64), 7⟩, move .rbx .rdx, move .rbp .rsi]
  have shape : capture = writes ++ tail := rfl
  have nextS : (execute tail (execute writes a.cpu)).ms = none := by
    rw [← Crypto.Poly1305.X86_64.execute_append, ← shape, (capture_effect a.cpu a.active).1]
    exact (capture_effect a.cpu a.active).2.active
  have nextT : (execute tail (execute writes b.cpu)).ms = none := by
    rw [← Crypto.Poly1305.X86_64.execute_append, ← shape, (capture_effect b.cpu b.active).1]
    exact (capture_effect b.cpu b.active).2.active
  have pc : (execute writes a.cpu).rip = (execute writes b.cpu).rip := by
    rw [pushed_position a.cpu saveSlots a.active, pushed_position b.cpu saveSlots b.active, a.pc, b.pc]
  rw [shape, publicEvents_append, publicEvents_append, push_public saveSlots a.active b.active (a.pc.trans b.pc.symm) same.stack]
  apply congrArg (fun rest => publicEvents writes b.cpu ++ rest)
  apply pure_observe _ _ pc nextS nextT
  · intro i present u
    simp only [tail, List.mem_cons, List.not_mem_nil, or_false] at present
    rcases present with rfl | rfl | rfl <;> rfl
  · decide +kernel

theorem moving_copy_public (n : Nat) {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (src : s.regs.get .rcx = t.regs.get .rcx) (dst : s.regs.get .rdx = t.regs.get .rdx) :
    publicEvents (movingCopy n) s = publicEvents (movingCopy n) t := by
  change publicEvents (Crypto.BlsG1Neg.X86_64.copySequence n) s =
    publicEvents (Crypto.BlsG1Neg.X86_64.copySequence n) t
  rw [Crypto.Kzg.FrInverse.X86_64.copy_trace n s ls, Crypto.Kzg.FrInverse.X86_64.copy_trace n t lt, pc, src, dst]

theorem observation_count (ops : List Instr) (s : Cpu) : (publicEvents ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons i tail ih =>
    simp only [publicEvents, List.length_cons, ih]

end Crypto.BlsFpPow.X86_64.Standard
