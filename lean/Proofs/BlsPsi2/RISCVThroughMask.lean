import Proofs.BlsPsi2.RISCVHeadFrame

namespace Crypto.BlsPsi2.RISCV64

open Crypto.RISCV64 (Addr CPU Reg Access reg_put reg_advance pc_put pc_advance memory_put memory_advance)
open Crypto.AES128CTR.RISCV64 (runDecoded observations)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay)
open Crypto.P256.ModAdd.RISCV64 (sizedPhaseChecked sized_phase_public)

def maskedCPU (s : CPU) := runDecoded maskCode (scannedCPU s)
def affineCPU (s : CPU) := Child.affine.entered (maskedCPU s)

structure MaskState (s t : CPU) : Prop where
  pc : t.pc = s.pc+8#64
  mem : t.mem = s.mem
  stable : ∀ r : Reg, r ≠ 18 → t.reg r = s.reg r
  mask : t.reg 18 = finiteMask (s.reg 5 != 0)

theorem mask_effect (s : CPU) : MaskState s (runDecoded maskCode s) := by
  refine ⟨?_,rfl,?_,scan_mask s⟩
  · simp only [maskCode,runDecoded,List.foldl_cons,List.foldl_nil,lt_step,sub_step,
      pc_put,pc_advance,BitVec.add_assoc]
    rfl
  · intro r h
    by_cases zero : r = 0
    · subst r; simp only [Crypto.RISCV64.reg_zero]
    · simp only [maskCode,runDecoded,List.foldl_cons,List.foldl_nil,lt_step,sub_step,reg_put,reg_advance,
        if_neg zero,if_neg h]

structure MaskedEntry (s t : CPU) : Prop where
  pc : t.pc = s.pc+62#64
  memory : t.mem = (scannedCPU s).mem
  point : t.reg 9 = s.reg 10
  sp : t.reg 2 = s.reg 2-304#64
  bits : t.reg 18 = finiteMask (reduce (scanCPU s) 12 != 0)

theorem masked_entry (s : CPU) : MaskedEntry s (maskedCPU s) := by
  have entered := scan_entry s
  have loop := scan_many (scanCPU s) entered.count 12 (by decide)
  have effect := mask_effect (scannedCPU s)
  have placed : (scannedCPU s).pc = s.pc+54#64 := by
    change (scanMany (scanCPU s) 12).pc = _
    rw [loop.pc,if_pos rfl,entered.pc,BitVec.add_assoc]
    rfl
  refine ⟨effect.pc.trans (by rw [placed,BitVec.add_assoc]; rfl),effect.mem,?_,?_,?_⟩
  · exact (effect.stable _ (by decide)).trans
      ((loop.stable _ (by decide) (by decide) (by decide) (by decide)).trans entered.point)
  · exact (effect.stable _ (by decide)).trans
      ((loop.stable _ (by decide) (by decide) (by decide) (by decide)).trans entered.sp)
  · change (runDecoded maskCode (scannedCPU s)).reg 18 = _
    rw [effect.mask]
    exact congrArg (fun a : Addr => finiteMask (a != 0)) loop.accumulator

def affineTrace (s : CPU) : List (List Access) :=
  headTrace s ++ observations maskCode (scannedCPU s) ++
    observations (Child.affine.args ++ [Child.affine.call]) (maskedCPU s)

theorem through_affine_setup {base : Addr} (c : Invocation base) :
    Replay riscvInstructions base c.cpu (affineTrace c.cpu) (affineCPU c.cpu) := by
  have head := through_scan c
  have mid := (Context.initial c).advance head
  have entry := scan_entry c.cpu
  have run := scan_many (scanCPU c.cpu) entry.count 12 (by decide)
  have site : (scannedCPU c.cpu).pc = base+54#64 := by
    change (scanMany (scanCPU c.cpu) 12).pc = _
    rw [run.pc,if_pos rfl,entry.pc,c.pc,BitVec.add_assoc]
    rfl
  have mask := scanned_mask_replay site (mid.mapped.loaded .wrapper) (mid.mapped.grants .wrapper)
  have after := mid.advance mask
  have effect := masked_entry c.cpu
  have call := child_setup_replay .affine (effect.pc.trans (congrArg (· + 62#64) c.pc))
    (after.mapped.loaded .wrapper) (after.mapped.grants .wrapper)
  exact append_replay (append_replay head mask) call

end Crypto.BlsPsi2.RISCV64
