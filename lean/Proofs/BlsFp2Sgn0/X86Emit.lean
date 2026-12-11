import Proofs.BlsFp2Sgn0.X86Code
import Proofs.Poly1305.X86AeadEffects

namespace Crypto.BlsFp2Sgn0.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (loadWord saveWord load_word_effect save_word_effect)

structure Emitted (s t : Cpu) : Prop where
  memory : t.mem = s.mem.writeSize .q (s.regs.get .rbx)
    (s.regs.get .r12 ||| (s.mem.readSize .q (s.regs.get .rsp) &&& s.regs.get .r13))
  statusRegister : t.regs.get .rax = s.regs.get .rax
  stack : t.regs.get .rsp = s.regs.get .rsp
  live : t.ms = none
  pc : t.rip = s.rip + 13#64

set_option maxRecDepth 14000 in
theorem emit_effect (s : Cpu) (live : s.ms = none) : Emitted s (execute emit s) := by
  let load := step (loadWord .rcx .rsp 0 4) s
  have loadDone := load_word_effect s .rcx .rsp 0 4 live
  have loadLive : load.ms = none := (congrArg Cpu.ms loadDone).trans live
  let mask := step ⟨.bin .and .q (.reg .rcx) (.reg .r13), 3⟩ load
  have maskDone := step_and_reg_reg (s := load) (len := 3) .q .rcx .r13 loadLive
  have maskLive : mask.ms = none := (congrArg Cpu.ms maskDone).trans loadLive
  let joined := step ⟨.bin .or .q (.reg .rcx) (.reg .r12), 3⟩ mask
  have joinedDone := step_or_reg_reg (s := mask) (len := 3) .q .rcx .r12 maskLive
  have joinedLive : joined.ms = none := (congrArg Cpu.ms joinedDone).trans maskLive
  have write := save_word_effect joined .rbx 0 .rcx 3 joinedLive
  change Emitted s (step (saveWord .rbx 0 .rcx 3) joined)
  rw [write]
  dsimp only [joined]
  rw [joinedDone]
  dsimp only [mask]
  rw [maskDone]
  dsimp only [load]
  rw [loadDone]
  constructor <;>
    simp (config := {decide := true}) [Regs.get_set_same, Regs.get_set_ne, Cpu.getReg, Value.trunc_q,
      Value.writeView_q, live, BitVec.add_assoc, BitVec.or_comm]

end Crypto.BlsFp2Sgn0.X86_64
