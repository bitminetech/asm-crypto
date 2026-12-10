import Proofs.BlsFpPow.RISCVStandardOutput

namespace Crypto.BlsFpPow.RISCV64.Standard
open Crypto.RISCV64 (Addr CPU)
open Crypto.BlsFpPow.RISCV64 (Op)
open Crypto.Poly1305.RISCV64 (scalar)

def returnStatus : Op := .core (scalar (.addi 10 0 0) 2)

theorem status_site : parse 420 = some returnStatus := by decide +kernel

theorem status_effect (s : CPU) : returnStatus.step s = (s.advance 2).put 10#5 0#64 := by
  change (s.advance 2).put 10#5 (s.reg 0#5 + 0#64) = _
  have z : s.reg 0#5 = 0#64 := rfl
  rw [z]; rfl

theorem status_path {base : Addr} (c : Invocation base) {s : CPU} (ready : TailReady c s) (images : Images base s) :
    Serial base s [returnStatus.accesses s] (returnStatus.step s) := by
  have pc : s.pc = base + BitVec.ofNat 64 420 := ready.pc
  have fetch : FetchOnly returnStatus := ⟨fun _ => rfl, by decide⟩
  exact Serial.single status_site pc images.wrapper images.wrapPlacement
    (fetch_one c pc (by decide) (by decide +kernel) images.wrapPlacement fetch)

theorem status_fields (s : CPU) : (returnStatus.step s).reg 10#5 = 0#64 ∧
    (returnStatus.step s).reg 2#5 = s.reg 2#5 ∧ (returnStatus.step s).mem = s.mem ∧
    (returnStatus.step s).pc = s.pc + 2#64 := by
  rw [status_effect]
  simp [Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance]

structure StatusReady {base : Addr} (c : Invocation base) (s : CPU) : Prop where
  stack : s.reg 2#5 = localBase c.cpu
  reads : ∀ p, (fullStack c.cpu).Contains p → s.mem.canRead p 1 = true
  pc : s.pc = base + 422#64
  saved : ReadSame s.mem (savedImage c.cpu) (saveArea c.cpu)
  output : (Crypto.BlsFpMul.RISCV64.readLimbs s.mem (outputArea c.cpu).base).value = tableValue c c.exponentWords.value
  external : ∀ p, ¬(fullStack c.cpu).Contains p → ¬(outputArea c.cpu).Contains p → s.mem.cells p = c.cpu.mem.cells p
  status : s.reg 10#5 = 0#64

theorem status_ready {base : Addr} (c : Invocation base) {s : CPU} (ready : TailReady c s) :
    StatusReady c (returnStatus.step s) := by
  have ⟨result, stack, mem, pc⟩ := status_fields s
  refine ⟨stack.trans ready.stack, ?_, ?_, ?_, ?_, ?_, result⟩
  · rw [mem]; exact ready.reads
  · rw [pc, ready.pc, BitVec.add_assoc]; rfl
  · rw [mem]; exact ready.saved
  · rw [mem]; exact ready.output
  · rw [mem]; exact ready.external

end Crypto.BlsFpPow.RISCV64.Standard
