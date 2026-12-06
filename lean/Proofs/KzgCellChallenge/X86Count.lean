import Proofs.KzgCellChallenge.X86Code
import Proofs.KzgCellChallenge.Workspace
import Proofs.KzgFrMul.X86SignedLow

namespace Crypto.Kzg.CellChallenge.X86_64

open X86
open Crypto.Kzg.FrMul.X86_64 (imul_low)

def countCode : List Instr :=
  [⟨.imulr .q .rax (.reg .r13) (some 48#64), 4⟩,
   ⟨.imulr .q .rcx (.reg .r14) (some 2112#64), 7⟩,
   ⟨.lea .q .rax {base := some .rax, index := some .rcx, disp := 48#64}, 5⟩]

theorem exact_count (image : Image) :
    ([31, 35, 42].mapM (decodeAt image)) = some countCode := by
  cases image <;> decide +kernel

structure CountResult (s t : Cpu) : Prop where
  value : t.regs.get .rax = (s.regs.get .r13 * 48#64 + s.regs.get .r14 * 2112#64) + 48#64
  stack : t.regs.get .rsp = s.regs.get .rsp
  pc : t.rip = s.rip + 16#64
  mem : t.mem = s.mem
  live : t.ms = s.ms

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
theorem arithmetic (s : Cpu) (live : s.ms = none) : CountResult s (run countCode s) := by
  change CountResult s (Crypto.ChaCha20.X86_64.execute countCode s)
  simp only [countCode, Crypto.ChaCha20.X86_64.execute, List.foldl_cons, List.foldl_nil]
  rw [step_imulr .q .rax (.reg .r13) (some 48#64) live (by decide) rfl]
  dsimp only
  rw [step_imulr .q .rcx (.reg .r14) (some 2112#64) (by exact live) (by decide) rfl]
  dsimp only
  rw [step_lea .q .rax {base := some .rax, index := some .rcx, disp := 48#64} (by exact live) rfl]
  constructor <;>
    simp (config := {decide := true}) [Cpu.readOperand, Cpu.getReg, Value.trunc_q, Value.writeView_q,
      Ea.addr, Ea.offset, Scale.toVal, Regs.get_set_same, Regs.get_set_ne, imul_low,
      BitVec.add_assoc, live]
  all_goals bv_omega

end Crypto.Kzg.CellChallenge.X86_64
