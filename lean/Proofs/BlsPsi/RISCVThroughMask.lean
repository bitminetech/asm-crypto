import Proofs.BlsPsi.RISCVThroughScan
import Proofs.BlsPsi2.RISCVScan

namespace Crypto.BlsPsi.RISCV64

open Crypto.BlsPsi2 (finiteMask)
open Crypto.BlsPsi2.RISCV64 (scanMany scan_many reduce)
open Crypto.RISCV64 (Addr CPU Reg Access reg_zero reg_write reg_put reg_advance pc_put pc_advance memory_put memory_advance)
open Crypto.AES128CTR.RISCV64 (Op runDecoded observations)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay)
open Crypto.P256.ModAdd.RISCV64 (sizedPhaseChecked sized_phase_public)

def maskCode : List Op := [.core (.sltu 20 0 5),.core (.core (.core (.sub 20 0 20 false)))]

theorem mask_image : Crypto.P256.ModAdd.RISCV64.Linked.checkFragment riscvInstructions 56 maskCode = true := by
  decide +kernel

def maskedCPU (s : CPU) := runDecoded maskCode (scannedCPU s)

private theorem lt_step (s : CPU) :
    (Op.core (.sltu 20 0 5)).step s = (s.put 20 (if s.reg 0 < s.reg 5 then 1#64 else 0#64)).advance 4 := rfl

private theorem sub_step (s : CPU) :
    (Op.core (.core (.core (.sub 20 0 20 false)))).step s =
      (s.put 20 (s.reg 0-s.reg 20)).advance 4 := rfl

theorem scan_mask (s : CPU) :
    (runDecoded maskCode s).reg 20 = finiteMask (s.reg 5 != 0) := by
  simp only [maskCode,runDecoded,List.foldl_cons,List.foldl_nil,lt_step,sub_step,reg_advance,reg_put,
    reg_write,if_true,if_false,show (20 : Reg) ≠ 0 by decide,reg_zero]
  have positive (x : Addr) : 0#64 < x ↔ x ≠ 0 := by
    change 0 < x.toNat ↔ x ≠ 0
    constructor
    · intro h e; subst x; exact (Nat.lt_irrefl 0) h
    · intro nz
      have h : x.toNat ≠ 0 := fun eq => nz (BitVec.eq_of_toNat_eq eq)
      omega
  change (0#64 - (if 0#64 < s.reg 5 then 1#64 else 0#64)) = finiteMask (s.reg 5 != 0)
  by_cases hz : s.reg 5 = 0#64
  · rw [if_neg (fun h => (positive _).mp h hz)]
    rw [hz]
    decide +kernel
  · rw [if_pos ((positive _).mpr hz)]
    change _ = finiteMask (s.reg 5 != 0#64)
    simp [show s.reg 5#5 ≠ 0#64 from hz,finiteMask]


structure MaskState (s t : CPU) : Prop where
  pc : t.pc = s.pc+8#64
  mem : t.mem = s.mem
  stable : ∀ r : Reg, r ≠ 20 → t.reg r = s.reg r
  mask : t.reg 20 = finiteMask (s.reg 5 != 0)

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
  pc : t.pc = s.pc+64#64
  memory : t.mem = (scannedCPU s).mem
  point : t.reg 18 = s.reg 10
  result : t.reg 9 = s.reg 11
  sp : t.reg 2 = s.reg 2-400#64
  bits : t.reg 20 = finiteMask (reduce (scanCPU s) 12 != 0)

set_option maxRecDepth 16000 in
theorem masked_entry (s : CPU) : MaskedEntry s (maskedCPU s) := by
  have entered := scan_entry s
  have loop := scan_many (scanCPU s) entered.count 12 (by decide)
  have effect := mask_effect (scannedCPU s)
  have placed : (scannedCPU s).pc = s.pc+56#64 := by
    change (scanMany (scanCPU s) 12).pc = _
    rw [loop.pc,if_pos rfl,entered.pc,BitVec.add_assoc]
    rfl
  refine ⟨effect.pc.trans (by rw [placed,BitVec.add_assoc]; rfl),effect.mem,?_,?_,?_,?_⟩
  · exact (effect.stable _ (by decide)).trans
      ((loop.stable _ (by decide) (by decide) (by decide) (by decide)).trans entered.point)
  · exact (effect.stable _ (by decide)).trans
      ((loop.stable _ (by decide) (by decide) (by decide) (by decide)).trans entered.result)
  · exact (effect.stable _ (by decide)).trans
      ((loop.stable _ (by decide) (by decide) (by decide) (by decide)).trans entered.sp)
  · change (runDecoded maskCode (scannedCPU s)).reg 20 = _
    rw [effect.mask]
    exact congrArg (fun a : Addr => finiteMask (a != 0)) loop.accumulator

def headMaskTrace (s : CPU) : List (List Access) :=
  headTrace s ++ [[Access.fetch (s.pc+56#64) 4],[Access.fetch (s.pc+60#64) 4]]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem through_mask {base : Addr} (c : Invocation base) :
    Replay riscvInstructions base c.cpu (headMaskTrace c.cpu) (maskedCPU c.cpu) := by
  have head := through_scan c
  have mid := (Context.initial c).advance head
  have entry := scan_entry c.cpu
  have run := scan_many (scanCPU c.cpu) entry.count 12 (by decide)
  have site : (scannedCPU c.cpu).pc = base+56#64 := by
    change (scanMany (scanCPU c.cpu) 12).pc = _
    rw [run.pc,if_pos rfl,entry.pc,c.pc,BitVec.add_assoc]
    rfl
  have grants : Crypto.AES128CTR.RISCV64.DataGrants maskCode (scannedCPU c.cpu) := Crypto.AES128CTR.RISCV64.DataGrants.no_memory _ _ rfl
  have mask := Crypto.P256.ModAdd.RISCV64.Linked.fragment_replay mask_image site
    (mid.mapped.loaded .wrapper) (mid.mapped.grants .wrapper) grants
  have trace : observations maskCode (scannedCPU c.cpu) =
      [[Access.fetch (c.cpu.pc+56#64) 4],[Access.fetch (c.cpu.pc+60#64) 4]] := by
    change [[Access.fetch (scannedCPU c.cpu).pc 4],[Access.fetch ((scannedCPU c.cpu).pc+4#64) 4]] = _
    rw [site,c.pc,BitVec.add_assoc]
    rfl
  rw [trace] at mask
  exact append_replay head mask

end Crypto.BlsPsi.RISCV64
