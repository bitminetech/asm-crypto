import Proofs.BlsFpFromBytes64.RISCVChildAccess
import Proofs.ModularAdd.RISCVAccess

namespace Crypto.BlsFpFromBytes64.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations runDecoded run_append run_core observations_append)
open Crypto.P256.ModAdd.RISCV64 (SizedWindows sizedPhaseChecked sized_phase_grants)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)
open Crypto.X25519.Add.RISCV64 (scalar)

def allocating : List Op := [.core (scalar (.addi 2 2 (-256#64)) 2)]
def saving : List Op := (saveStores saved.zipIdx ++ captureArgs).map .core

private theorem checked_allocating : checkFragment Image.wrapper.bytes 0 allocating = true := by decide +kernel
private theorem checked_saving : checkFragment Image.wrapper.bytes 2 saving = true := by decide +kernel
private theorem allocating_windows : sizedPhaseChecked 248 [] [] allocating = true := by decide +kernel
private theorem saving_windows : sizedPhaseChecked 248 [] [2] saving = true := by decide +kernel

theorem local_stack_address (s : CPU) : s.reg 2#5 - 256#64 = (stack s).base + 80#64 := by
  change s.reg 2#5 - 256#64 = s.reg 2 - 336#64 + 80#64
  bv_omega

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3800000 in
theorem capture_path {base : Addr} (c : Invocation base) (placed : Placed c.cpu c.cpu) :
    Path c.cpu c.cpu (observations (capture.map .core) c.cpu) (captured c.cpu) := by
  let s := c.cpu
  have pc : s.pc = Image.wrapper.addr s + BitVec.ofNat 64 0 := by simp [Image.addr, Image.address]
  have first := Path.one placed .wrapper checked_allocating pc
    (sized_phase_grants ⟨by simp, by simp⟩ allocating_windows)
  have reserved : runDecoded allocating s = reserve s := reserve_effect s
  rw [reserved] at first
  have work : (reserve s).reg 2#5 = s.reg 2#5 - 256#64 := by
    change (s.put 2 (s.reg 2#5 - 256#64)).reg 2 = _
    rw [Crypto.RISCV64.reg_put]
    rfl
  have slots : SizedWindows 248 [] [2] (reserve s) := by
    constructor
    · simp
    · intro r member off multiple within
      obtain rfl : r = 2#5 := by simpa using member
      rw [work, local_stack_address, BitVec.add_assoc, ← show BitVec.ofNat 64 80 = 80#64 by rfl, ← BitVec.ofNat_add]
      exact first.keeps_grant _ (double_write_window c.stackValid (original_stack_base_aligned c) c.writeStack
        (80 + off) (by omega) (by change _ ≤ 336; omega))
  have nextPc : (reserve s).pc = Image.wrapper.addr s + BitVec.ofNat 64 2 := rfl
  have suffix := Path.one (first.keeps_placed placed) .wrapper checked_saving nextPc (sized_phase_grants slots saving_windows)
  have combined := first.append suffix
  have partition : capture.map Op.core = allocating ++ saving := by decide +kernel
  have final : runDecoded saving (reserve s) = captured s := by
    rw [← reserved, ← run_append, ← partition, run_core, capture_effect]
  rw [final] at combined
  rw [partition, observations_append, reserved]
  exact combined

end Crypto.BlsFpFromBytes64.RISCV64
