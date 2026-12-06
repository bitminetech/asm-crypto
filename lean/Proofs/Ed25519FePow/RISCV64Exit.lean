import Proofs.Ed25519FePow.RISCV64Result
import Proofs.Ed25519FePow.RISCV64ExitBindings
import Proofs.RISCV64.Generated.SailEd25519FePowOutputDecode
import Proofs.RISCV64.Generated.SailEd25519FePowStatusDecode
import Proofs.RISCV64.Generated.SailEd25519FePowReturnDecode

namespace Crypto.Ed25519.FePow.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta caller_region_write)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.Ed25519.PublicKey.RISCV64
  (BorrowedPhase PointByteArea PowerOutputAccess powerLoop powerLoop_control powerLoop_stack powerLoop_keeps
    powerSelected powerSelected_pc checkedPowerRoundGeometry exponentAdvance exponentAdvance_effect powerOutputCode powerReturnCode
    borrowedSegmentFromPermissions output_prefix powerOutput_value PowerIterationPlacement)
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64 (SegmentAccess wordOffset)
open EthLib.Base.ByteOrder (ofLE)

attribute [local irreducible] powerLoop powerEntered powerComputed

structure Powered {base : Addr} (call : Invocation base) where
  stack : (powerComputed call.cpu).reg 2#5 = reservedStack call.cpu 64
  destination : (powerComputed call.cpu).reg 8#5 = call.cpu.reg 12#5
  pc : (powerComputed call.cpu).pc = base + 120#64
  path : BorrowedPhase (scope base call.cpu).protected call.cpu (powerComputed call.cpu)
  rounds : ∀ i < 255, PowerIterationPlacement (powerLoop (powerEntered call.cpu) i)

set_option maxRecDepth 8192 in
noncomputable def run_power {base : Addr} (call : Invocation base) : Powered call := by
  let s := call.cpu
  let initial := powerEntered s
  have head := entry_run call
  have ready := loop_start call head
  let loop := run_loop ready (call.permissions.preserved head.permissions) 255 (by decide)
  let geometry := (round_inputs call).round
  have preserves := entry_operands s
  have stack := (powerLoop_stack initial 255 geometry).trans preserves.1
  have dest := (powerLoop_keeps initial 255 8#5 (.inl rfl) geometry).trans preserves.2.1
  have even : initial.pc.toNat % 2 = 0 := by rw [ready.pc]; exact Crypto.Ed25519.PublicKey.RISCV64.forwardEven base 70 call.even (by decide)
  have mid := powerLoop_control initial even ready.counter 254 (by decide)
  let final := powerLoop initial 254
  let i : Fin 255 := ⟨0, by decide⟩
  have lastEven : final.pc.toNat % 2 = 0 := by
    rw [show final.pc = initial.pc from mid.1]
    exact even
  let last := checkedPowerRoundGeometry final i mid.2 lastEven
  have atEnd : last.index.val = 0 := rfl
  have next := (exponentAdvance_effect (powerSelected final) last.index last.indexReg).1
  have tailPC : (powerComputed s).pc = base + 120#64 := by
    unfold powerComputed powerLoop
    change (exponentAdvance (powerSelected final)).pc = _
    rw [next, atEnd, if_neg (by decide : ¬0 < 0), powerSelected_pc final last, mid.1, ready.pc]
    simp only [BitVec.add_assoc]
    rfl
  have shape : powerComputed s = powerLoop initial 255 := by unfold powerComputed; rfl
  have path : BorrowedPhase (scope base s).protected s (powerLoop initial 255) :=
    head.trans loop.borrowed
  exact ⟨shape.symm ▸ stack, shape.symm ▸ dest, tailPC, shape.symm ▸ path, loop.rounds⟩

theorem accumulator_copy_apart {base : Addr} (call : Invocation base) (run : Powered call) :
    PowerOutputAccess (powerComputed call.cpu) := by
  let s := call.cpu
  let last := powerComputed s
  refine ⟨fun i j => ?_⟩
  let off := 96 + 8 * i.val + j.val
  have valid : (stackRegion s).Valid := call.stack.ram.noWrap
  have stackCell := caller_region_contains_offset (stackRegion s) valid off (by
    change off < 240
    dsimp [off]
    have := i.isLt
    have := j.isLt
    omega)
  have localSP : (stackRegion s).base + 64#64 = reservedStack s 64 := stack_pointer s 64 176 (by decide)
  have place : (stackRegion s).base + BitVec.ofNat 64 off =
      last.reg 2#5 + 32#64 + wordOffset i.val + BitVec.ofNat 64 j.val := by
    rw [run.stack, ← localSP]
    simp only [off, wordOffset, BitVec.ofNat_add, BitVec.add_assoc]
    rw [← BitVec.add_assoc 64#64 32#64, show 64#64 + 32#64 = 96#64 from rfl]
  rw [place] at stackCell
  rw [run.destination]
  exact caller_outside_delta (outputRegion s) call.outputRAM.noWrap _
    (fun inOutput => call.stackOutput _ ⟨stackCell, inOutput⟩)

private theorem output_word {base : Addr} (call : Invocation base) (run : Powered call) (i : Fin 4) :
    let s := powerComputed call.cpu
    let store := Access.write (s.reg 8#5 + wordOffset i.val) .double
    store.permitted s.mem = true ∧ RAMWindow store.span.1 store.span.2 := by
  let entry := call.cpu
  let s := powerComputed entry
  let address := (outputRegion entry).base + BitVec.ofNat 64 (8 * i.val)
  have invalid : 8 * i.val + 8 ≤ 32 := by have := i.isLt; omega
  have ready : entry.mem.canWrite address 8 = true :=
    caller_region_write _ _ call.outputRAM.noWrap call.outputWrite _ _ invalid
  have path := Classical.choose_spec run.path
  have writable : s.mem.canWrite address 8 = true := by
    change s.mem.allPerm (fun p => p.w && !p.x) address 8 = true
    rw [allPerm_eq_of_perm path.permissions]
    exact ready
  have aligned : address.toNat % 8 = 0 := by
    have limit : (outputRegion entry).base.toNat + 32 ≤ 2 ^ 64 := call.outputRAM.noWrap
    have sum : (outputRegion entry).base.toNat + 8 * i.val < 2 ^ 64 := by omega
    have small : 8 * i.val < 2 ^ 64 := by omega
    unfold address
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt sum,
      Nat.add_mod, call.outputAligned, Nat.mul_mod_right, Nat.zero_add, Nat.zero_mod]
  have wordRAM := call.outputRAM.offset invalid (by decide : 0 < 8)
  change (Access.write (s.reg 8#5 + wordOffset i.val) .double).permitted s.mem = true ∧ _
  rw [run.destination]
  have accept : ((address.toNat % 8 == 0) && s.mem.canWrite address 8) = true := by rw [aligned, writable]; rfl
  exact ⟨accept, wordRAM⟩

private theorem copy_pc (s : CPU) : (execute powerOutputCode s).pc = s.pc + 24#64 := by
  change s.pc + 2#64 + 4#64 + 2#64 + 4#64 + 2#64 + 4#64 + 2#64 + 4#64 = _
  simp only [BitVec.add_assoc]
  rfl

structure ExitSteps (last : CPU) (held : Addr → Prop) where
  copy : SegmentAccess outputImage powerOutputCode last (execute powerOutputCode last)
  status : SegmentAccess statusImage [successStatus] (execute powerOutputCode last)
    (execute [successStatus] (execute powerOutputCode last))
  restore : SegmentAccess returnImage powerReturnCode (powerCopied last) (powerReturned last)
  path : BorrowedPhase held last (powerReturned last)

set_option maxRecDepth 8192 in
noncomputable def exit_steps {base : Addr} (call : Invocation base) (run : Powered call) :
    ExitSteps (powerComputed call.cpu) (scope base call.cpu).protected := by
  let s := call.cpu
  let last := powerComputed s
  let afterOutput := execute powerOutputCode last
  let ready := powerCopied last
  have done : ready = execute [successStatus] afterOutput := by
    unfold ready powerCopied
    rw [execute_append]
  have path := Classical.choose_spec run.path
  have rights := call.permissions.preserved path.permissions
  have text := call.text.native path
  have localSP : (stackRegion s).base + 64#64 = reservedStack s 64 := stack_pointer s 64 176 (by decide)
  have acc : (stackRegion s).base + 96#64 = last.reg 2#5 + 32#64 := by rw [run.stack, ← localSP, BitVec.add_assoc]; rfl
  have read := (call.stack.slice 96 32 (by decide) (by decide) (by decide)).copy path.permissions path.keepsRead
  have source : PointByteArea last (last.reg 2#5 + 32#64) 32 := acc ▸ read
  have apart := accumulator_copy_apart call run
  have output := copy_from_memory text run.pc call.even source (output_word call run) apart
  have copied : BorrowedPhase (scope base s).protected last afterOutput := by
    apply borrowedSegmentFromPermissions output (by decide +kernel) (by decide +kernel) _ rights
    intro m n profile index
    apply ed25519fepowoutputDecodeAtStarts m profile
    rw [← Option.some.inj ed25519fepowoutputDecodeStartsComplete]
    exact List.mem_range.mpr index
  have copyPC : afterOutput.pc = base + 144#64 := by
    rw [show afterOutput.pc = _ from copy_pc last, run.pc, BitVec.add_assoc]
    rfl
  have copyTrace := Classical.choose_spec copied
  have zero := status_from_text (text.native copyTrace) copyPC call.even
  have status : BorrowedPhase (scope base s).protected afterOutput ready := by
    rw [done]
    apply borrowedSegmentFromPermissions zero (by decide +kernel) (by decide +kernel) _
      (rights.preserved copyTrace.permissions)
    intro m n profile index
    apply ed25519fepowstatusDecodeAtStarts m profile
    rw [← Option.some.inj ed25519fepowstatusDecodeStartsComplete]
    exact List.mem_range.mpr index
  have body := copied.trans status
  have trace := Classical.choose_spec body
  have outPC : ready.pc = base + 146#64 := by
    rw [done]
    change afterOutput.pc + 2#64 = _
    rw [copyPC, BitVec.add_assoc]
    rfl
  have localStack : ready.reg 2#5 = last.reg 2#5 := by
    rw [done]
    exact (execute_keeps_register [successStatus] _ _ (by decide +kernel)).trans
      ((output_prefix last apart 4 (by decide)).2 2#5 (by decide))
  have frameAddress : (stackRegion s).base + 128#64 = ready.reg 2#5 + 64#64 := by
    rw [localStack, run.stack, ← localSP, BitVec.add_assoc]
    rfl
  have frameBefore := (call.stack.slice 128 104 (by decide) (by decide) (by decide)).copy path.permissions path.keepsRead
  have frame := frameBefore.copy trace.permissions trace.keepsRead
  have tail := return_from_memory (text.native trace) outPC call.even (frameAddress ▸ frame)
  have returned : BorrowedPhase (scope base s).protected ready (powerReturned last) := by
    apply borrowedSegmentFromPermissions tail (by decide +kernel) (by decide +kernel) _
      (rights.preserved trace.permissions)
    intro m n profile index
    apply ed25519fepowreturnDecodeAtStarts m profile
    rw [← Option.some.inj ed25519fepowreturnDecodeStartsComplete]
    exact List.mem_range.mpr index
  exact ⟨output, zero, tail, body.trans returned⟩

theorem exit_run {base : Addr} (call : Invocation base) (run : Powered call) :
    BorrowedPhase (scope base call.cpu).protected (powerComputed call.cpu) (powerReturned (powerComputed call.cpu)) :=
  (exit_steps call run).path

end Crypto.Ed25519.FePow.RISCV64
