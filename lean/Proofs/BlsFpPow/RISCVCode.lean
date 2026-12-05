import Models.BlsFpPowImage
import Proofs.RISCV64.SailOperandProof

namespace Crypto.BlsFpPow.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.SailPort
open LeanRV64D LeanRV64D.Functions

inductive Op
  | core (instruction : Crypto.Poly1305.RISCV64.Op)
  | shiftNibble
  | branchSigned (nonnegative : Bool) (offset : BitVec 13)
  deriving DecidableEq

def Op.width : Op → Nat
  | .core i => i.width
  | _ => 4

def Op.branchCode (nonnegative : Bool) : bop := if nonnegative then .BGE else .BLT

def Op.step : Op → CPU → CPU
  | .core i, s => i.step s
  | .shiftNibble, s => (s.advance 4).put 5 (s.reg 5 >>> ((s.reg 6).setWidth 6).toNat)
  | .branchSigned nonnegative off, s =>
      if branchTaken (Op.branchCode nonnegative) (s.reg 19) (s.reg 0)
      then {s with pc := s.pc + off.signExtend 64} else s.advance 4

def Op.accesses : Op → CPU → List Access
  | .core i, s => i.accesses s
  | _, s => [.fetch s.pc 4]

def decodeChunk (bytes : Array UInt8) : Option Op :=
  if bytes = #[0xb3, 0xd2, 0x62, 0x00] then some .shiftNibble
  else if bytes = #[0xe3, 0xd1, 0x09, 0xfe] then some (.branchSigned true (-30#13))
  else if bytes = #[0x63, 0xc3, 0x09, 0x06] then some (.branchSigned false 102)
  else if bytes = #[0xe3, 0xd1, 0x09, 0xfa] then some (.branchSigned true (-94#13))
  else (Crypto.Poly1305.RISCV64.decodeChunk bytes).map .core

def project (decoded : Nat × instruction) : Option Op :=
  match decoded with
  | (4, .RTYPE (.Regidx 6#5, .Regidx 5#5, .Regidx 5#5, .SRL)) => some .shiftNibble
  | (4, .BTYPE (off, .Regidx 0#5, .Regidx 19#5, .BGE)) => some (.branchSigned true off)
  | (4, .BTYPE (off, .Regidx 0#5, .Regidx 19#5, .BLT)) => some (.branchSigned false off)
  | _ => (polyInstruction decoded).map .core

def Op.valid : Op → Bool
  | .core i => validPoly i
  | .shiftNibble => true
  | .branchSigned _ off => off.toNat % 2 == 0

theorem operand_forms : (riscvInstructions.all fun bytes => (decodeChunk bytes).any Op.valid) = true := by
  decide +kernel

theorem shift_nibble_retires (m : Machine) (s : CPU) (view : StateAgrees m s) :
    RetiresTo m 4 (.RTYPE (.Regidx 6, .Regidx 5, .Regidx 5, .SRL)) (Op.shiftNibble.step s) := by
  let next := setNextPC m (s.advance 4).pc
  have effect := run_RTYPE next s (view.regs.next _) 5 5 6 .SRL
  exact retireGpr_to m s view 4 _ 5 _ effect

theorem signed_branch_retires (m : Machine) (s : CPU) (view : StateAgrees m s)
    (nonnegative : Bool) (off : BitVec 13) (misaValue : Addr)
    (hmisa : m.regs.get? .misa = some misaValue)
    (compressed : _get_Misa_C misaValue = 1#1)
    (aligned : Sail.BitVec.access (s.pc + off.signExtend 64) 0 = 0#1) :
    RetiresTo m 4 (.BTYPE (off, .Regidx 0, .Regidx 19, Op.branchCode nonnegative))
      ((Op.branchSigned nonnegative off).step s) := by
  let continuation := (s.advance 4).pc
  let target := s.pc + off.signExtend 64
  let prepared := setNextPC m continuation
  let ast : instruction := .BTYPE (off, .Regidx 0, .Regidx 19, Op.branchCode nonnegative)
  have registers := view.regs.next continuation
  have preserves := SystemRegistersAgree.setNextPC m continuation
  have misa : prepared.regs.get? .misa = some misaValue :=
    (preserves .misa (by decide)).trans hmisa
  have effect := run_BTYPE prepared s registers 19 0 off (Op.branchCode nonnegative)
    misaValue aligned misa compressed
  cases taken : branchTaken (Op.branchCode nonnegative) (s.reg 19) (s.reg 0)
  · have run : (executeSupported ast).run prepared = .ok (.Retire_Success ()) prepared := by
      simpa only [taken, Bool.false_eq_true, if_false] using effect
    have retired := run_retireScalar m prepared s view.regs 4 ast continuation
      run (lookup_setNextPC m continuation)
    simp only [Op.step, taken, Bool.false_eq_true, if_false]
    exact ⟨_, retired, ⟨registers.setPC continuation, view.ram.of_mem_eq rfl⟩,
      preserves.trans (SystemRegistersAgree.setPC prepared continuation)⟩
  · have run : (executeSupported ast).run prepared =
        .ok (.Retire_Success ()) (setNextPC prepared target) := by
      simpa only [taken, if_true] using effect
    have retired := run_retireScalar m (setNextPC prepared target) s view.regs 4 ast target
      run (lookup_setNextPC prepared target)
    simp only [Op.step, taken, if_true]
    refine ⟨_, retired, ⟨(registers.next target).setPC target, view.ram.of_mem_eq rfl⟩, ?_⟩
    exact (preserves.trans (SystemRegistersAgree.setNextPC prepared target)).trans
      (SystemRegistersAgree.setPC _ _)

end Crypto.BlsFpPow.RISCV64
