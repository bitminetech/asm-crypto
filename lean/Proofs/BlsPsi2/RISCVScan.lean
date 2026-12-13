import Proofs.BlsPsi2.RISCVSelectReplay

namespace Crypto.BlsPsi2.RISCV64

open Crypto.RISCV64 (Addr CPU Access Reg reg_zero reg_put reg_write reg_advance pc_put pc_write pc_advance
  memory_put memory_advance memory_write)
open Crypto.AES128CTR.RISCV64 (Op runDecoded observations run_append observations_append DataGrants)
open Crypto.Poly1305.RISCV64 (scalar)
open Crypto.BlsPsi2.RISCVScalar (addImmediate step_addi)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)

def scanPrefix : List Op :=
  [.core (scalar (.load .double 6 29 0#64) 4),.core (scalar (.or 5 5 6) 4),
    addImmediate 29 29 8 2, addImmediate 7 7 (-1#64) 2]

def scanBranch : Op := .core (scalar (.branch .ne 7 0 (-12#64)) 4)
def scanPacket : List Op := scanPrefix ++ [scanBranch]

theorem scan_image : checkFragment riscvInstructions 38 scanPacket = true := by decide +kernel

private theorem load_effect (s : CPU) :
    (Op.core (scalar (.load .double 6 29 0#64) 4)).step s =
      (s.put 6 (s.mem.read64 (s.reg 29+0#64))).advance 4 := rfl

private theorem or_effect (s : CPU) :
    (Op.core (scalar (.or 5 5 6) 4)).step s = (s.put 5 (s.reg 5 ||| s.reg 6)).advance 4 := rfl

private theorem branch_effect (s : CPU) :
    scanBranch.step s = if s.reg 7 = 0 then s.advance 4 else {s with pc := s.pc-12#64} := by
  change (if s.reg 7 != s.reg 0 then {s with pc := s.pc+(-12#64)} else s.advance 4) = _
  rw [reg_zero]
  by_cases h : s.reg 7 = 0 <;> simp [h,BitVec.sub_eq_add_neg]

structure Scanned (s t : CPU) : Prop where
  count : t.reg 7 = s.reg 7-1#64
  input : t.reg 29 = s.reg 29+8#64
  accum : t.reg 5 = s.reg 5 ||| s.mem.read64 (s.reg 29)
  pc : t.pc = s.pc+12#64
  mem : t.mem = s.mem
  stable : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 29 → t.reg r = s.reg r

set_option maxRecDepth 18000 in
theorem scanned (s : CPU) : Scanned s (runDecoded scanPrefix s) := by
  constructor <;>
    simp (config := {decide := true}) only [scanPrefix,runDecoded,List.foldl_cons,List.foldl_nil,
      load_effect,or_effect,step_addi,reg_put,reg_write,reg_advance,pc_put,pc_write,pc_advance,
      memory_put,memory_advance,if_pos,if_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg,BitVec.add_zero]
  · rfl
  · rfl
  · intro r h5 h6 h7 h29
    by_cases zero : r = 0
    · subst r; exact (reg_zero s).symm
    · change r ≠ 0#5 at zero
      change r ≠ 5#5 at h5
      change r ≠ 6#5 at h6
      change r ≠ 7#5 at h7
      change r ≠ 29#5 at h29
      simp only [if_neg (show r ≠ (0 : Reg) from zero),if_neg (show r ≠ (5 : Reg) from h5),
        if_neg (show r ≠ (6 : Reg) from h6),if_neg (show r ≠ (7 : Reg) from h7),
        if_neg (show r ≠ (29 : Reg) from h29),if_false,if_neg zero,if_neg h5,if_neg h6,if_neg h7,if_neg h29]

def scanner (s : CPU) : CPU := scanBranch.step (runDecoded scanPrefix s)

structure ScanStep (s t : CPU) (left : Nat) : Prop where
  count : t.reg 7 = BitVec.ofNat 64 left
  input : t.reg 29 = s.reg 29+8#64
  accum : t.reg 5 = s.reg 5 ||| s.mem.read64 (s.reg 29)
  pc : t.pc = if left = 0 then s.pc+16#64 else s.pc
  mem : t.mem = s.mem
  stable : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 29 → t.reg r = s.reg r

private theorem scan_finish (s mid : CPU) (p : Scanned s mid) {left : Nat}
    (fits : left < 12) (counter : mid.reg 7 = BitVec.ofNat 64 left) :
    ScanStep s (scanBranch.step mid) left := by
  rw [branch_effect]
  by_cases final : left = 0
  · subst left
    rw [if_pos (show mid.reg 7 = 0 from counter)]
    exact ⟨(reg_advance _ _ _).trans counter,(reg_advance _ _ _).trans p.input,
      (reg_advance _ _ _).trans p.accum,by rw [pc_advance,p.pc,BitVec.add_assoc]; rfl,
      (memory_advance _ _).trans p.mem,fun _ a b c d => (reg_advance _ _ _).trans (p.stable _ a b c d)⟩
  · have nonzero : mid.reg 7 ≠ 0 := by
      intro z
      have same := congrArg BitVec.toNat (counter.symm.trans z)
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : left < 2^64)] at same
      exact final same
    rw [if_neg nonzero]
    exact ⟨counter,p.input,p.accum,by rw [if_neg final]; change mid.pc-12#64 = _; rw [p.pc,BitVec.add_sub_cancel],
      p.mem,p.stable⟩

attribute [local irreducible] runDecoded in
theorem scan_step (s : CPU) {left : Nat} (fits : left < 12)
    (start : s.reg 7 = BitVec.ofNat 64 (left+1)) : ScanStep s (scanner s) left := by
  let mid := runDecoded scanPrefix s
  have p : Scanned s mid := scanned s
  have counter : mid.reg 7 = BitVec.ofNat 64 left := by
    rw [p.count,start,BitVec.ofNat_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact BitVec.add_zero _
  exact scan_finish s mid p fits counter

def maskCode : List Op := [.core (.sltu 18 0 5),.core (.core (.core (.sub 18 0 18 false)))]

theorem mask_image : checkFragment riscvInstructions 54 maskCode = true := by decide +kernel

theorem lt_step (s : CPU) :
    (Op.core (.sltu 18 0 5)).step s = (s.put 18 (if s.reg 0 < s.reg 5 then 1#64 else 0#64)).advance 4 := rfl

theorem sub_step (s : CPU) :
    (Op.core (.core (.core (.sub 18 0 18 false)))).step s = (s.put 18 (s.reg 0-s.reg 18)).advance 4 := rfl

theorem scan_mask (s : CPU) :
    (runDecoded maskCode s).reg 18 = finiteMask (s.reg 5 != 0) := by
  simp only [maskCode,runDecoded,List.foldl_cons,List.foldl_nil,lt_step,sub_step,reg_advance,reg_put,
    reg_write,if_true,if_false,show (18 : Reg) ≠ 0 by decide,reg_zero]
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

end Crypto.BlsPsi2.RISCV64
