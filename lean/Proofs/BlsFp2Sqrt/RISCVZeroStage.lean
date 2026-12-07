import Proofs.BlsFp2Sqrt.RISCVMidpoint
import Proofs.BlsFp2Sqrt.RISCVZeroResult

namespace Crypto.BlsFp2Sqrt.RISCV64

open Crypto.RISCV64 (Addr CPU Reg Access reg_zero reg_put reg_advance pc_put pc_advance memory_put memory_advance)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations observations_length runDecoded run_append run_keeps_register)
open Crypto.P256.ModAdd.RISCV64 (sized_phase_public sizedPhaseChecked)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay checkFragment fragment_replay)
open Crypto.BlsFp2Inverse.RISCV64 (range_read)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFp6Mul (fromFp)

def zeroArgs : List Op :=
  [addImmediate 29 18 48#64 4, addImmediate 7 0 6#64 2, addImmediate 5 0 0#64 2]

private theorem zero_args_code : checkFragment riscvInstructions 148 zeroArgs = true := by decide +kernel

structure ZeroPrepared (s t : CPU) : Prop where
  ptr : t.reg 29 = s.reg 18#5+48#64
  count : t.reg 7 = 6#64
  clear : t.reg 5 = 0#64
  pc : t.pc = s.pc+8#64
  memory : t.mem = s.mem

private theorem zero_args_values (s : CPU) : ZeroPrepared s (runDecoded zeroArgs s) := by
  constructor <;>
    simp (config := {decide := true}) only [zeroArgs, runDecoded, List.foldl_cons, List.foldl_nil,
      step_addi, reg_zero, reg_put, reg_advance, pc_put, pc_advance, memory_put, memory_advance,
      BitVec.zero_add, BitVec.add_assoc]
  all_goals rfl

private theorem zero_args_run {base : Addr} {c : Invocation base} {s : CPU} (ctx : Context c s) (pc : s.pc = base+148#64) :
    Replay riscvInstructions base s (observations zeroArgs s) (runDecoded zeroArgs s) :=
  fragment_replay zero_args_code pc (ctx.mapped.encoded .wrapper) (ctx.mapped.grants c .wrapper)
    ⟨rfl, rfl, rfl, trivial⟩

private theorem zero_kept (r : Reg) (h : ∀ i ∈ zeroPacket, i.registerTarget ≠ some r) (s : CPU) (n : Nat) :
    (zeroMany n s).reg r = s.reg r := by
  have one (t : CPU) : (zeroIteration t).reg r = t.reg r := by
    have preserved := run_keeps_register zeroPacket t r h
    rw [zeroPacket, run_append] at preserved
    exact preserved
  induction n generalizing s with
  | zero => rfl
  | succ _ ih => exact (ih (zeroIteration s)).trans (one s)

structure ZeroScanned {base : Addr} (c : Invocation base) (s out : CPU) : Prop where
  pc : out.pc = base+172#64
  context : Context c out
  pointers : Pointers c out
  tag : out.reg 19 = s.reg 19
  memory : out.mem = s.mem
  isReal : out.reg 5 = 0#64 ↔ (inputFp c.cpu 1).isZero = true

theorem zero_stage {base : Addr} {c d : Invocation base} (pub : SamePublic c d) {s t : CPU}
    (a : Midpoint c s) (b : Midpoint d t) :
    ∃ x y trace, trace.length = 33 ∧ Native c s trace x ∧ Native d t trace y ∧ ZeroScanned c s x ∧ ZeroScanned d t y := by
  have headTrace : observations zeroArgs s = observations zeroArgs t :=
    sized_phase_public (show sizedPhaseChecked 48 [] [] zeroArgs = true by decide +kernel)
      (by decide +kernel) (a.pc.trans b.pc.symm) (by intro r h; change r ∈ ([] : List Reg) at h; simp at h)
  let u := runDecoded zeroArgs s
  let v := runDecoded zeroArgs t
  have prescan {k : Invocation base} {before : CPU} (pt : Midpoint k before) :
      let middle := runDecoded zeroArgs before
      middle.pc = base+156#64 ∧ middle.reg 29 = (coefficient k.cpu 1).base ∧ ZeroReads middle 6 := by
    let middle := runDecoded zeroArgs before
    have result := zero_args_values before
    have pc : middle.pc = base+156#64 := by
      rw [show middle.pc = _ from result.pc, pt.pc, BitVec.add_assoc]; rfl
    have ptr : middle.reg 29 = (coefficient k.cpu 1).base := by
      rw [show middle.reg 29 = _ from result.ptr, pt.pointers.input]
      rfl
    have ctx := pt.context.advance (zero_args_run pt.context pt.pc)
    have w := coefficient_window k 1
    have read := range_read w.extent w.aligned (fun p h => ctx.canRead p (k.readInput p (coefficient_inside k 1 h)))
    exact ⟨pc, ptr, fun i fits => by
      rw [show middle.reg 29 = _ from ptr]
      exact read (8 * i) (by omega) (by change 8 * i+8 ≤ 48; omega)⟩
  have headS := zero_args_run a.context a.pc
  have headT := zero_args_run b.context b.pc
  obtain ⟨uPC, uPtr, uRead⟩ := prescan a
  obtain ⟨vPC, vPtr, vRead⟩ := prescan b
  have ctxS := a.context.advance headS
  have ctxT := b.context.advance headT
  have paramsS := zero_args_values s
  have bs := zero_args_values t
  have childS := zero_linked c ctxS.mapped 6 paramsS.count (by decide) uRead uPC
  have childT := zero_linked d ctxT.mapped 6 bs.count (by decide) vRead vPC
  have finish {k : Invocation base} {before : CPU} (pt : Midpoint k before) :
      let mid := runDecoded zeroArgs before
      ZeroScanned k before (zeroMany 6 mid) := by
    let mid := runDecoded zeroArgs before
    obtain ⟨pc, ptr, read⟩ := prescan pt
    have above := zero_args_values before
    have atLoop := pt.context.advance (zero_args_run pt.context pt.pc)
    have path := zero_linked k atLoop.mapped 6 above.count (by decide) read pc
    have effect := zero_many 6 mid above.count (by decide)
    have keep (r : Reg) (allowed : r ∈ ([2, 9, 18, 19, 21] : List Reg)) : (zeroMany 6 mid).reg r = before.reg r := by
      have unaffected : (∀ i ∈ zeroPacket, i.registerTarget ≠ some r) ∧
          (∀ i ∈ zeroArgs, i.registerTarget ≠ some r) := by
        have cases : ∀ r ∈ ([2, 9, 18, 19, 21] : List Reg),
            (∀ i ∈ zeroPacket, i.registerTarget ≠ some r) ∧ (∀ i ∈ zeroArgs, i.registerTarget ≠ some r) :=
          by decide +kernel
        exact cases r allowed
      exact (zero_kept r unaffected.1 mid 6).trans (run_keeps_register zeroArgs before r unaffected.2)
    have test := scanned_zero mid above.count above.clear
    rw [ptr, above.memory, input_at pt.input 1, zero_value] at test
    have next : (zeroMany 6 mid).pc = base+172#64 := by
      rw [effect.pc, if_neg (by decide : (6 : Nat) ≠ 0), pc, BitVec.add_assoc]; rfl
    exact ⟨next, atLoop.advance path,
      ⟨(keep 2 (by decide)).trans pt.pointers.work, (keep 18 (by decide)).trans pt.pointers.input,
        (keep 9 (by decide)).trans pt.pointers.output, (keep 21 (by decide)).trans pt.pointers.exponent⟩,
      keep 19 (by decide), effect.memory.trans above.memory, test⟩
  have tailTrace : zeroTrace u.pc (u.reg 29) 6 = zeroTrace v.pc (v.reg 29) 6 := by
    have address : coefficient c.cpu 1 = coefficient d.cpu 1 := operand_public pub (.input 1)
    rw [uPC, vPC, uPtr, vPtr, address]
  have p : Native c s (observations zeroArgs s) u :=
    .segment (i := .wrapper) a.context.mapped a.context.scopePermissions wrapper_sail headS
  have q : Native d t (observations zeroArgs t) v :=
    .segment (i := .wrapper) b.context.mapped b.context.scopePermissions wrapper_sail headT
  have x : Native c u _ _ := .segment (i := .wrapper) ctxS.mapped ctxS.scopePermissions wrapper_sail childS
  have y : Native d v _ _ := .segment (i := .wrapper) ctxT.mapped ctxT.scopePermissions wrapper_sail childT
  rw [← headTrace] at q
  rw [← tailTrace] at y
  refine ⟨_, _, _, ?_, .append p x, .append q y, finish a, finish b⟩
  rw [List.length_append, observations_length]
  rfl

end Crypto.BlsFp2Sqrt.RISCV64
