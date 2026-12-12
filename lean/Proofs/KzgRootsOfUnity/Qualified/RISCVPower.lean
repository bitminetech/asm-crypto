import Proofs.KzgRootsOfUnity.Qualified.RISCVPowerInvoke
import Proofs.KzgRootsOfUnity.ExponentValue
import Proofs.KzgFrPow.RISCVFinish

import Proofs.KzgFrPow.RISCVTraceBound

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.RootsOfUnity.Qualified.RISCV64

open Crypto.RISCV64 (Addr CPU Access Reg reg_put reg_advance memory_advance)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint regionSlice_inside)
open Crypto.Kzg.FrPow (ExponentWords)
open Crypto.Kzg.FrInverse (encodeValue decode_encodeValue)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)

def powerCall := preparePower ++ [nearCall riscvPowerDelta riscvPowerCall]

theorem power_fragment : checkFragment Routine.roots 0x8e powerCall = true := by
  decide +kernel

private theorem power_effect {base : Addr} {s : CPU} (site : s.pc = base + 0x8e#64) :
    let t := runCode powerCall s
    t.pc = powerBase base ∧ t.reg 1#5 = base + 0x98#64 ∧ t.mem = s.mem ∧
      t.reg 2#5 = s.reg 2#5 ∧ t.reg 10#5 = s.reg 9#5 ∧ t.reg 11#5 = s.reg 2#5 ∧
      t.reg 12#5 = s.reg 2#5 + 32#64 ∧ t.reg 9#5 = s.reg 9#5 ∧ t.reg 18#5 = s.reg 18#5 := by
  dsimp only
  rw [powerCall, run_append, show ∀ (op : Op) (x : CPU), runCode [op] x = op.step x from fun _ _ => rfl]
  let pre := runCode preparePower s
  have pp : pre.pc = s.pc + 6#64 := congrArg CPU.pc (power_args s)
  have role (r : Reg) : pre.reg r = (((s.put 10#5 (s.reg 9#5)).put 11#5 (s.reg 2#5)).put 12#5 (s.reg 2#5 + 32#64)).reg r := by
    dsimp only [pre]
    rw [power_args, reg_advance]
  change let t := (nearCall riscvPowerDelta riscvPowerCall).step pre; _
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [near_call_pc, pp, site, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  · rw [near_call_reg, reg_put, if_pos rfl, pp, site, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  · rw [near_call_mem]
    rw [power_args, memory_advance]
    rfl
  all_goals rw [near_call_reg, reg_put, if_neg (by decide), role] <;> simp [reg_put]

theorem enter_power {base : Addr} {entry before s : CPU} {order : Nat}
    (c : ScopedInvocation base entry order) (prepared : Prepared base entry before order)
    (converted : Converted base entry before s) :
    ∃ out, PowerArgs entry out base order ∧ out.reg 9#5 = entry.reg 11#5 ∧
      out.reg 18#5 = BitVec.ofNat 64 order ∧ out.mem = s.mem ∧
      (∃ events : List (List Access), events.length ≤ 210 + Crypto.Kzg.FrFromU64.RISCV64.stepBound ∧ LinkedReplay base entry events out) ∧ LinkedReplay base s (observations powerCall s) out := by
  obtain ⟨_, prepBudget, first⟩ := prepared.path
  obtain ⟨_, genBudget, gen⟩ := converted.trace
  have previous := first.append gen
  obtain ⟨pc, link, memory, sp, arg, exp, dest, table, size⟩ := power_effect converted.pc
  have front := fragment_replay power_fragment converted.pc (previous.keeps_code c.code)
    (previous.keep_fetch c.root_fetch) (show DataGrants powerCall s from ⟨rfl, rfl, rfl, rfl, trivial⟩)
  refine ⟨_, ⟨pc, link, sp.trans converted.sp, dest.trans (congrArg (· + 32#64) converted.sp),
    arg.trans converted.output, exp.trans converted.sp, ?_, ?_⟩, table.trans converted.output,
    size.trans (converted.orderReg.trans prepared.orderReg), memory, ⟨_, by simp only [List.length_append, observations_length]; have len : powerCall.length ≤ 10 := (by decide); omega, previous.append front⟩, front⟩
  · rw [memory]
    exact converted.encoded
  · intro i
    rw [memory]
    refine (Crypto.HMACSHA256.ARM64.read64_eq_of_cells _ ?_).trans (prepared.exponentWords i)
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have valid := regionSlice_valid _ _ _ c.stack_valid (by change 288 + 32 ≤ 480; decide)
    have loc := exponent_slice entry
    have inside := Crypto.ARM64.Imported.caller_region_contains_offset _ (loc.symm ▸ valid) (8 * i.val + j.val)
      (by change 8 * i.val + j.val < 32; have := i.isLt; have := j.isLt; omega)
    change (⟨locals entry, 32⟩ : Region).Contains (locals entry + BitVec.ofNat 64 (8 * i.val + j.val)) at inside
    rw [loc] at inside
    apply converted.frame
    · exact fun h => regionSlices_disjoint _ 64 224 288 32 c.stack_valid
        (by decide) (by change 288 + 32 ≤ 480; decide) _ ⟨h, inside⟩
    · intro h
      have orderPos : 0 < order := by
        obtain ⟨k, _, _, rfl⟩ := c.validOrder
        exact Nat.two_pow_pos k
      exact c.stackTable _ ⟨regionSlice_inside _ _ _ c.stack_valid
        (by change 288 + 32 ≤ 480; decide) _ inside, element_contains c.tableValid orderPos h⟩

theorem point_exponent {entry s : CPU} {base : Addr} {order : Nat} (args : PowerArgs entry s base order) :
    (Crypto.Kzg.FrPow.RISCV64.exponentAt s).value = exponent order := by
  apply exponent_value_eq
  · exact (readLimbs s.mem (Crypto.Kzg.FrPow.RISCV64.exponentInput s).base).value_lt
  · intro i within
    have word := Crypto.Kzg.FrPow.RISCV64.exponent_at_word s ⟨i, within⟩
    change s.mem.read64 (s.reg 11#5 + BitVec.ofNat 64 (8 * i)) = _ at word
    rw [args.exponentPtr] at word
    exact word.symm.trans (args.exponentValue ⟨i, within⟩)

private theorem point_answer {entry s : CPU} {base : Addr} {order : Nat} (args : PowerArgs entry s base order) :
    Crypto.Kzg.FrPow.RISCV64.answer s = encodeValue (root order) := by
  rw [Crypto.Kzg.FrPow.RISCV64.answer, point_exponent args, Crypto.Kzg.FrPow.RISCV64.originalFr]
  change encodeValue (EthLib.Cryptography.Bls.Fr.powNat
    (Crypto.Kzg.FrInverse.decodeValue (readLimbs s.mem (s.reg 10#5)).value) (exponent order)) = _
  rw [args.input, args.generatorValue, decode_encodeValue]
  rfl

structure Powered (base : Addr) (entry before out : CPU) (order : Nat) : Prop where
  trace : ∃ events : List (List Access), events.length ≤ Crypto.Kzg.FrPow.RISCV64.serialBound ∧ LinkedReplay base before events out
  canonicalTrace : LinkedReplay base before (Crypto.Kzg.FrPow.RISCV64.serialEvents before) out
  pc : out.pc = base + 0x98#64
  sp : out.reg 2#5 = locals entry
  table : out.reg 9#5 = entry.reg 11#5
  orderReg : out.reg 18#5 = BitVec.ofNat 64 order
  value : (readLimbs out.mem (locals entry + 32#64)).value = encodeValue (root order)
  frame : ∀ p, ¬(regionSlice (stackArea entry) 0 288).Contains p →
    ¬(regionSlice (stackArea entry) 320 32).Contains p → out.mem.cells p = before.mem.cells p

theorem run_power {base : Addr} {entry s : CPU} {order : Nat}
    (c : ScopedInvocation base entry order) {events : List (List Access)}
    (path : LinkedReplay base entry events s) (args : PowerArgs entry s base order)
    (table : s.reg 9#5 = entry.reg 11#5) (size : s.reg 18#5 = BitVec.ofNat 64 order) :
    ∃ out, Powered base entry s out order := by
  obtain ⟨child, rfl⟩ := power_invocation c path args
  obtain ⟨native, actual⟩ := child.serial_result
  have point := actual.result
  change (readLimbs _ (child.cpu.reg 12#5)).value = _ at point
  rw [args.output, point_answer args] at point
  have tableReg := (actual.saved (2 : Fin 13)).trans table
  have sizeReg := (actual.saved (3 : Fin 13)).trans size
  refine ⟨_, ⟨⟨_, Crypto.Kzg.FrPow.RISCV64.serial_events_bound child.cpu, of_power native⟩, of_power native, actual.pc.trans args.link, actual.stack.trans args.stack, tableReg, sizeReg, point, ?_⟩⟩
  intro p offStack offPoint
  have stackPlace : Crypto.Kzg.FrPow.RISCV64.totalStack child.cpu = regionSlice (stackArea entry) 0 288 := by
    change (⟨child.cpu.reg 2#5 - 288#64, 288⟩ : Region) = _
    rw [args.stack]
    exact power_stack_slice entry
  have pointPlace : Crypto.Kzg.FrPow.RISCV64.resultArea child.cpu = regionSlice (stackArea entry) 320 32 := by
    change (⟨child.cpu.reg 12#5, 32⟩ : Region) = _
    rw [args.output]
    exact point_slice entry
  exact actual.frame p (fun h => offStack (stackPlace ▸ h)) (fun h => offPoint (pointPlace ▸ h))

end Crypto.Kzg.RootsOfUnity.Qualified.RISCV64
