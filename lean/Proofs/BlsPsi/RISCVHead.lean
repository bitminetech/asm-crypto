import Proofs.BlsPsi.RISCVInvocation
import Proofs.BlsPsi.RISCVCapture

namespace Crypto.BlsPsi.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access Reg)
open Crypto.AES128CTR.RISCV64 (Op runDecoded DataGrants observations data_grants_append)
open Crypto.P256.ModAdd.RISCV64 (SizedWindows sizedPhaseChecked sized_phase_grants)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay Loaded fragment_replay checkFragment)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.BlsPsi2.RISCVScalar (addImmediate savedSlots savePacket step_addi)
open Crypto.HMACSHA256 (frame_base_end)
open Crypto.BlsFp2Inverse.RISCV64 (range_write)

def reserve : List Op := [addImmediate 2 2 (-400#64) 2]
def spills : List Op := savePacket psiSavedSlots

theorem push_windows :
    sizedPhaseChecked 400 [] [] reserve = true ∧ sizedPhaseChecked 400 [] [2] spills = true := by
  decide +kernel

private theorem frameAlign {base : Addr} (c : Invocation base) : (frame c.cpu).base.toNat % 8 = 0 := by
  have limit := frame_base_end (c.cpu.reg 2) stackBytes c.stackAvailable
  have align := c.stackAligned
  change (c.cpu.reg 2-2048#64).toNat % 8 = 0
  change (c.cpu.reg 2-2048#64).toNat + 2048 = (c.cpu.reg 2).toNat at limit
  omega

theorem stack_base (s : CPU) : s.reg 2-400#64 = (frame s).base+1648#64 := by
  change s.reg 2-400#64 = s.reg 2-2048#64+1648#64
  bv_omega

theorem frame_grants {base : Addr} (c : Invocation base) : DataGrants pushFrame c.cpu := by
  rw [show pushFrame = reserve ++ spills from rfl,data_grants_append]
  refine ⟨sized_phase_grants ⟨by simp,by simp⟩ push_windows.1,sized_phase_grants ?_ push_windows.2⟩
  refine ⟨by simp,?_⟩
  intro r member off aligned fits
  have reg : r = 2 := by simpa using member
  subst r
  have allocated : runDecoded reserve c.cpu = (c.cpu.advance 2).put 2 (c.cpu.reg 2-400#64) := by
    change (addImmediate 2 2 (-400#64) 2).step c.cpu = _
    rw [step_addi]
    exact congrArg ((c.cpu.advance 2).put 2) (BitVec.sub_eq_add_neg _ _).symm
  rw [allocated]
  change (Access.write (((c.cpu.advance 2).put 2 (c.cpu.reg 2-400#64)).reg 2+BitVec.ofNat 64 off)
    .double).permitted c.cpu.mem = true
  rw [Crypto.RISCV64.reg_put,if_neg (by decide),if_pos rfl,stack_base,BitVec.add_assoc,
    ← show BitVec.ofNat 64 1648 = 1648#64 from rfl,← BitVec.ofNat_add]
  exact range_write (frame_valid c) (frameAlign c) c.writeStack _ (by omega)
    (by change 1648+off+8 ≤ 2048; omega)

theorem frame_replay {base : Addr} (c : Invocation base) :
    Replay riscvInstructions base c.cpu (observations pushFrame c.cpu) (runDecoded pushFrame c.cpu) := by
  have atPC : c.cpu.pc = base+BitVec.ofNat 64 0 := by simpa using c.pc
  exact fragment_replay frame_code atPC (c.mapped.loaded .wrapper)
    (c.mapped.grants .wrapper) (frame_grants c)

theorem scan_args_replay {base : Addr} {s : CPU} (pc : s.pc = base+28#64)
    (code : Loaded riscvInstructions base s.mem) (grants : CodeGrants riscvInstructions base s) :
    Replay riscvInstructions base s (observations scanArgs s) (runDecoded scanArgs s) :=
  fragment_replay scan_args_code pc code grants
    (sized_phase_grants ⟨by simp,by simp⟩ (by decide +kernel : sizedPhaseChecked 400 [] [] scanArgs = true))

end Crypto.BlsPsi.RISCV64
