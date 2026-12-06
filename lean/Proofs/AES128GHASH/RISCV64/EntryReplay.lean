import Proofs.AES128GHASH.RISCV64.AccessGrants
import Proofs.AES128GHASH.RISCV64.FullReplay

namespace AES128GHASH.RV64

open Crypto.RISCV64 (Addr CPU Reg Access)
open Crypto.AES128CTR.RISCV64 (Op)
open Crypto.ARM64.Imported (caller_region_contains_offset)

private def scalarGhash (op : Crypto.RISCV64.Op) (width : Nat) : GhashOp :=
  .aes (.core (Crypto.Poly1305.RISCV64.scalar op width))

private theorem stack_enter_ops :
    stackEnter.map GhashOp.aes =
    [scalarGhash (.addi 2 2 (-32#64)) 2, scalarGhash (.store .double 8 2 16) 2,
      scalarGhash (.store .double 9 2 24) 2] := rfl

private theorem stack_grants {base : Addr} (call : SerialInvocation base) :
    OperandGrants (stackEnter.map GhashOp.aes) call.cpu := by
  let allocated := (scalarGhash (.addi 2 2 (-32#64)) 2).step call.cpu
  let saved := (scalarGhash (.store .double 8 2 16) 2).step allocated
  have floor : allocated.reg 2#5 = stackFloor call.cpu := by
    change ((call.cpu.advance 2).put 2#5 (call.cpu.reg 2#5 + -32#64)).reg 2#5 = _
    have nonzero : (2#5 : Reg) ≠ 0 := by decide
    simp only [Crypto.RISCV64.reg_put, if_neg nonzero, if_true, stackFloor, BitVec.sub_eq_add_neg]
  have savedFloor : saved.reg 2#5 = allocated.reg 2#5 := rfl
  have first : (Access.write (allocated.reg 2#5 + 16#64) .double).permitted allocated.mem = true := by
    rw [floor, show allocated.mem = call.cpu.mem from rfl]
    exact call.stack_write_double 16 (by decide) (by decide)
  have second : (Access.write (saved.reg 2#5 + 24#64) .double).permitted saved.mem = true := by
    rw [savedFloor, floor]
    apply GhashOp.permitted_after _ allocated
    rw [show allocated.mem = call.cpu.mem from rfl]
    exact call.stack_write_double 24 (by decide) (by decide)
  rw [stack_enter_ops]
  refine ⟨rfl, ?_, ?_, trivial⟩
  · change ((Access.write (allocated.reg 2#5 + 16#64) .double).permitted allocated.mem && true) = true
    exact Bool.and_eq_true_iff.mpr ⟨first, rfl⟩
  · change ((Access.write (saved.reg 2#5 + 24#64) .double).permitted saved.mem && true) = true
    exact Bool.and_eq_true_iff.mpr ⟨second, rfl⟩

private theorem keeps_register (code : List Op) (s : CPU) (r : Reg)
    (checked : code.all (fun op => decide (op.registerTarget ≠ some r)) = true) :
    (runDecoded code s).reg r = s.reg r :=
  Crypto.AES128CTR.RISCV64.run_keeps_register code s r
    (fun op inside => of_decide_eq_true (List.all_eq_true.mp checked op inside))

private theorem pair_grants (s : CPU) (hi lo ptr : Reg)
    (layout1 : LoadRegs hi ptr 31#5) (layout2 : LoadRegs lo ptr 31#5)
    (readable : ∀ i < 16, (Access.read (s.reg ptr + BitVec.ofNat 64 i) .byte).permitted s.mem = true) :
    OperandGrants ((loadPair hi lo ptr).map GhashOp.aes) s := by
  unfold loadPair
  rw [operand_grants_map_append]
  constructor
  · apply load_be_grants _ _ _ _ _ layout1
    intro i inside
    change (Access.read (s.reg ptr + 0#64 + BitVec.ofNat 64 i) .byte).permitted s.mem = true
    rw [BitVec.add_zero]
    exact readable i (by omega)
  · let mid := runDecoded (loadBE hi ptr 31 0) s
    have state := read_be_effect s hi ptr 31 0 layout1 7
    have stablePtr : mid.reg ptr = s.reg ptr := state.2.1
    have stableMem : mid.mem = s.mem := state.2.2.1
    apply load_be_grants mid _ _ _ _ layout2
    intro i within
    change (Access.read (mid.reg ptr + BitVec.ofNat 64 8 + BitVec.ofNat 64 i) .byte).permitted mid.mem = true
    rw [stablePtr, stableMem, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact readable _ (by omega)

private theorem enter_grants {base : Addr} (call : SerialInvocation base) :
    OperandGrants (enterCode.map GhashOp.aes) call.cpu := by
  let initial := call.cpu
  let pushed := runDecoded stackEnter initial
  let yLoaded := runDecoded (loadPair 14 15 10) pushed
  let hLoaded := runDecoded (loadPair 16 17 11) yLoaded
  have yPtr : pushed.reg 10#5 = initial.reg 10#5 := keeps_register stackEnter initial 10#5 (by decide +kernel)
  have hPtr : yLoaded.reg 11#5 = initial.reg 11#5 :=
    (keeps_register (loadPair 14 15 10) pushed 11#5 (by decide +kernel)).trans
      (keeps_register stackEnter initial 11#5 (by decide +kernel))
  have yData : OperandGrants ((loadPair 14 15 10).map GhashOp.aes) pushed := by
    apply pair_grants _ _ _ _ ⟨by decide, by decide, by decide, by decide, by decide⟩
      ⟨by decide, by decide, by decide, by decide, by decide⟩
    intro i inY
    change (Access.read (pushed.reg 10#5 + BitVec.ofNat 64 i) .byte).permitted pushed.mem = true
    rw [yPtr]
    have permitted : (Access.read (initial.reg 10#5 + BitVec.ofNat 64 i) .byte).permitted initial.mem = true := by
      apply read_byte_grant
      exact call.stateRead _ (caller_region_contains_offset _ call.stateValid i inY)
    have used := grant_after (stackEnter.map GhashOp.aes) initial _ permitted
    rwa [map_run] at used
  have hData : OperandGrants ((loadPair 16 17 11).map GhashOp.aes) yLoaded := by
    apply pair_grants _ _ _ _ ⟨by decide, by decide, by decide, by decide, by decide⟩
      ⟨by decide, by decide, by decide, by decide, by decide⟩
    intro i inH
    change (Access.read (yLoaded.reg 11#5 + BitVec.ofNat 64 i) .byte).permitted yLoaded.mem = true
    rw [hPtr]
    have permitted : (Access.read (initial.reg 11#5 + BitVec.ofNat 64 i) .byte).permitted initial.mem = true := by
      apply read_byte_grant
      exact call.keyRead _ (caller_region_contains_offset _ call.keyValid i inH)
    have one := grant_after (stackEnter.map GhashOp.aes) initial _ permitted
    rw [map_run] at one
    have two := grant_after ((loadPair 14 15 10).map GhashOp.aes) pushed _ one
    rwa [map_run] at two
  have reduction : OperandGrants (reductionSetup.map GhashOp.aes) hLoaded :=
    register_grants (by decide +kernel) hLoaded
  have fold (a b : List Op) (s : CPU) :
      runDecoded (a ++ b) s = runDecoded b (runDecoded a s) := by
    simp only [runDecoded, List.foldl_append]
  unfold enterCode
  rw [operand_grants_map_append, operand_grants_map_append, operand_grants_map_append]
  simp only [fold]
  exact ⟨⟨⟨stack_grants call, yData⟩, hData⟩, reduction⟩

theorem replay_serial_entry {base : Addr} (call : SerialInvocation base) :
    Replay base call.cpu (enterCode.map GhashOp.aes) (observations (enterCode.map GhashOp.aes) call.cpu)
      (runDecoded enterCode call.cpu) := by
  have links : checkMemoryFragment 0 (enterCode.map GhashOp.aes) = true := by decide +kernel
  have address : call.cpu.pc = base + BitVec.ofNat 64 0 := by
    change call.cpu.pc = base + 0#64
    rw [BitVec.add_zero]
    exact call.entry
  have path := replay_memory_fragment links address call.code call.executable (enter_grants call)
  rwa [map_run] at path

theorem replay_entry {base : Addr} (call : Invocation base) :
    Replay base call.cpu (enterCode.map GhashOp.aes) (observations (enterCode.map GhashOp.aes) call.cpu)
      (runDecoded enterCode call.cpu) := replay_serial_entry call.serial

#print axioms replay_entry
end AES128GHASH.RV64
