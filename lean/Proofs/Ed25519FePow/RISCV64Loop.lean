import Proofs.Ed25519FePow.RISCV64LoopBindings
import Proofs.Ed25519PublicKey.RISCV64CallerPowerLoop

namespace Crypto.Ed25519.FePow.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.Ed25519.PublicKey.RISCV64
  (FieldOperation CallerText PointByteArea PowerCallArgs PowerIterationPlacement ExponentWordMemory
    fieldMul_fromAreas field_borrowed field_result forwardEven BorrowedPhase borrowedSegmentFromPermissions
    powerSquareCallImage squareCall powerSquareEntry powerSquared powerSquare_args powerSquare_decode
    powerProductCallImage productCall powerProductEntry powerProduct powerProduct_args powerProduct_decode
    powerProbeResult powerSelected exponentProbe_borrowedPublic exponentProbe_effect exponentBit
    checkedPowerRoundGeometry powerSelected_pc powerLoop powerLoop_control powerLoop_roundGeometry
    PowerRoundGeometry powerLoop_stack powerLoop_keeps powerIteration_borrowed)

private abbrev mul := FieldOperation.mul

structure RoundMemory (base sp exponent : Addr) (s : CPU) : Prop where
  text : CallerText instructions base 178 s
  mul : CallerText FieldOperation.mul.image (base + 368#64) 660 s
  even : base.toNat % 2 = 0
  scratch : PointByteArea s (sp - 64#64) 64
  accumulator : PointByteArea s (sp + 32#64) 32
  input : PointByteArea s sp 32
  exponentWords : ∀ j : Fin 4, ExponentWordMemory s (exponent + BitVec.ofNat 64 (8 * j.val))

theorem RoundMemory.follow {base sp exponent : Addr} {s t : CPU} {P}
    (memory : RoundMemory base sp exponent s) (run : BorrowedPhase P s t) :
    RoundMemory base sp exponent t := by
  obtain ⟨_, path⟩ := run
  exact ⟨memory.text.native path, memory.mul.native path, memory.even,
    memory.scratch.copy path.permissions path.keepsRead, memory.accumulator.copy path.permissions path.keepsRead,
    memory.input.copy path.permissions path.keepsRead, fun j =>
      ⟨(memory.exponentWords j).ram, (memory.exponentWords j).aligned,
        path.keepsRead _ _ (memory.exponentWords j).read⟩⟩

set_option maxRecDepth 8192 in
private theorem multiplier_placement {base sp exponent : Addr} {s t : CPU} {offset : Addr}
    (memory : RoundMemory base sp exponent s) (call : PowerCallArgs s t offset)
    (pc : t.pc = base + 368#64) (stack : s.reg 2#5 = sp)
    (input : PointByteArea s (sp + offset) 32) :
    SegmentAccess mul.image mul.program t (execute mul.program t) := by
  have leaf : CallerText mul.image t.pc 660 t := by
    rw [pc]
    refine ⟨?_, memory.mul.ram, ?_, memory.mul.length⟩
    · intro j fit
      change UInt8.ofBitVec (t.mem.read8 _) = _
      rw [call.memory]
      exact memory.mul.loaded j fit
    · rw [call.memory]
      exact memory.mul.exec
  have even : t.pc.toNat % 2 = 0 := by rw [pc]; exact forwardEven base 368 memory.even (by decide)
  have transfer (p : Addr) (n : Nat) (area : PointByteArea s p n) : PointByteArea t p n :=
    area.copy (fun a => congrArg (fun m : Arm64.Memory => m.perm a) call.memory)
      (fun a w h => by rw [call.memory]; exact h)
  have ws : t.reg 11#5 = sp + 32#64 := call.left.trans (congrArg (· + 32#64) stack)
  have wd : t.reg 10#5 = sp + 32#64 := call.dst.trans (congrArg (· + 32#64) stack)
  have ri : t.reg 12#5 = sp + offset := call.right.trans (congrArg (· + offset) stack)
  have stk : t.reg 2#5 = sp := call.stack.trans stack
  exact fieldMul_fromAreas leaf even (ws.symm ▸ transfer _ _ memory.accumulator)
    (ri.symm ▸ transfer _ _ input) (wd.symm ▸ transfer _ _ memory.accumulator)
    (stk.symm ▸ transfer _ _ memory.scratch)

structure RoundReady (base sp exponent : Addr) (i : Fin 255) (s : CPU) : Prop where
  memory : RoundMemory base sp exponent s
  pc : s.pc = base + 70#64
  stack : s.reg 2#5 = sp
  table : s.reg 18#5 = exponent
  counter : s.reg 9#5 = BitVec.ofNat 64 i.val

private theorem exponentWordOffset (i : Fin 255) :
    ((BitVec.ofNat 64 i.val >>> 6) <<< 3) = BitVec.ofNat 64 (8 * (i.val / 64)) := by
  revert i
  decide +kernel

private theorem exponentRead {base sp exponent : Addr} {i : Fin 255} {s : CPU}
    (memory : RoundMemory base sp exponent s)
    (table : s.reg 18#5 = exponent) (counter : s.reg 9#5 = BitVec.ofNat 64 i.val) :
    ExponentWordMemory s (((s.reg 9#5 >>> 6) <<< 3) + s.reg 18#5) := by
  rw [table, counter, exponentWordOffset, BitVec.add_comm]
  exact memory.exponentWords ⟨i.val / 64, by have fit := i.isLt; omega⟩

structure SquareRun (base sp exponent : Addr) (i : Fin 255) (s : CPU) (P : Addr → Prop) where
  dispatch : SegmentAccess powerSquareCallImage squareCall s (powerSquareEntry s)
  kernel : SegmentAccess mul.image mul.program (powerSquareEntry s) (powerSquared s)
  ran : BorrowedPhase P s (powerSquared s)
  memory : RoundMemory base sp exponent (powerSquared s)
  pc : (powerSquared s).pc = base + 80#64
  stack : (powerSquared s).reg 2#5 = sp
  table : (powerSquared s).reg 18#5 = exponent
  index : (powerSquared s).reg 9#5 = BitVec.ofNat 64 i.val

set_option maxRecDepth 8192 in
noncomputable def run_square {base sp exponent : Addr} {i : Fin 255} {s : CPU}
    (input : RoundReady base sp exponent i s)
    {scope : Crypto.Baseline.BorrowScope} (rights : ScopedPermissions scope s.mem) :
    SquareRun base sp exponent i s scope.protected := by
  let call := powerSquareEntry s
  let front := square_from_text input.memory.text input.pc input.memory.even
  have operands := powerSquare_args s
  have pc : call.pc = base + 368#64 := by
    rw [show call.pc = _ from operands.pc, if_neg (by decide : (32#64 : Addr) ≠ 0), input.pc, BitVec.add_assoc]
    rfl
  let body := multiplier_placement input.memory operands pc input.stack input.memory.accumulator
  have a : BorrowedPhase scope.protected s call :=
    borrowedSegmentFromPermissions front (by decide +kernel) (by decide +kernel) powerSquare_decode rights
  have b := field_borrowed .mul call body (rights.preserved a.permissions)
  have whole := a.trans b
  have aligned : (call.reg 1#5).toNat % 2 = 0 := by
    rw [show call.reg 1#5 = _ from operands.link, input.pc, BitVec.add_assoc]
    exact forwardEven base 80 input.memory.even (by decide)
  have result := field_result .mul call aligned
  have after : (powerSquared s).pc = base + 80#64 := by
    rw [show (powerSquared s).pc = _ from result.pc, show call.reg 1#5 = _ from operands.link,
      input.pc, BitVec.add_assoc]
    rfl
  have spOut : (powerSquared s).reg 2#5 = sp :=
    (result.registers 2#5 (by decide)).trans (operands.stack.trans input.stack)
  have expOut : (powerSquared s).reg 18#5 = exponent :=
    (result.registers 18#5 (by decide)).trans ((execute_keeps_register squareCall s 18#5 (by decide +kernel)).trans input.table)
  have idxOut : (powerSquared s).reg 9#5 = BitVec.ofNat 64 i.val :=
    (result.registers 9#5 (by decide)).trans ((execute_keeps_register squareCall s 9#5 (by decide +kernel)).trans input.counter)
  exact ⟨front, body, whole, input.memory.follow whole, after, spOut, expOut, idxOut⟩

structure ProductRun (base sp exponent : Addr) (s : CPU) (P : Addr → Prop) where
  dispatch : SegmentAccess powerProductCallImage productCall s (powerProductEntry s)
  kernel : SegmentAccess mul.image mul.program (powerProductEntry s) (powerProduct s)
  ran : BorrowedPhase P s (powerProduct s)

set_option maxRecDepth 8192 in
noncomputable def run_product {base sp exponent : Addr} {s : CPU}
    (memory : RoundMemory base sp exponent s) (site : s.pc = base + 104#64) (stack : s.reg 2#5 = sp)
    {scope : Crypto.Baseline.BorrowScope} (rights : ScopedPermissions scope s.mem) :
    ProductRun base sp exponent s scope.protected := by
  let call := powerProductEntry s
  let front := product_from_text memory.text site memory.even
  have operands := powerProduct_args s
  have pc : call.pc = base + 368#64 := by
    rw [show call.pc = _ from operands.pc, if_pos (by decide : (0#64 : Addr) = 0), site, BitVec.add_assoc]
    rfl
  have source : PointByteArea s (sp + 0#64) 32 := by simpa only [BitVec.add_zero] using memory.input
  let body := multiplier_placement memory operands pc stack source
  have a : BorrowedPhase scope.protected s call :=
    borrowedSegmentFromPermissions front (by decide +kernel) (by decide +kernel) powerProduct_decode rights
  have b := field_borrowed .mul call body (rights.preserved a.permissions)
  exact ⟨front, body, a.trans b⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def round_placement {base sp exponent : Addr} {i : Fin 255} {s : CPU}
    (input : RoundReady base sp exponent i s)
    {scope : Crypto.Baseline.BorrowScope} (rights : ScopedPermissions scope s.mem) : PowerIterationPlacement s := by
  let square := run_square input rights
  let u := powerSquared s
  let v := powerProbeResult s
  let t := powerSelected s
  let probe := probe_from_text square.memory.text square.pc square.memory.even
    (exponentRead square.memory square.table square.index)
  have granted := rights.preserved square.ran.permissions
  have a : BorrowedPhase scope.protected u v := ⟨_, exponentProbe_borrowedPublic u probe granted⟩
  have following := square.memory.follow a
  have control := exponentProbe_effect u
  have ptr : v.reg 2#5 = sp := control.stack.trans square.stack
  have productPC (bit : exponentBit u = true) : v.pc = base + 104#64 := by
    rw [show v.pc = _ from control.pc, if_pos bit, show u.pc = _ from square.pc, BitVec.add_assoc]
    rfl
  let product (bit : exponentBit u = true) := run_product following (productPC bit) ptr
    (granted.preserved a.permissions)
  have outcome : BorrowedPhase scope.protected v t := by
    change BorrowedPhase scope.protected v (if exponentBit u then powerProduct v else v)
    by_cases bit : exponentBit u = true
    · rw [if_pos bit]
      exact (product bit).ran
    · rw [if_neg bit]
      exact ⟨[], .nil _⟩
  have restored := following.follow outcome
  have entryEven : s.pc.toNat % 2 = 0 := by
    rw [input.pc]
    exact forwardEven base 70 input.memory.even (by decide)
  let g := checkedPowerRoundGeometry s i input.counter entryEven
  have pc : t.pc = base + 114#64 := by
    rw [show t.pc = _ from powerSelected_pc s g, input.pc, BitVec.add_assoc]
    rfl
  let latch := latch_from_text restored.text pc restored.even
  exact ⟨square.dispatch, square.kernel, probe, fun h => (product h).dispatch, fun h => (product h).kernel, latch⟩

structure LoopStart (base sp exponent : Addr) (s : CPU) : Prop where
  memory : RoundMemory base sp exponent s
  pc : s.pc = base + 70#64
  stack : s.reg 2#5 = sp
  table : s.reg 18#5 = exponent
  counter : s.reg 9#5 = 254#64

structure LoopRun (s : CPU) (scope : Crypto.Baseline.BorrowScope) (n : Nat) where
  borrowed : BorrowedPhase scope.protected s (powerLoop s n)
  rounds : ∀ i < n, PowerIterationPlacement (powerLoop s i)

set_option maxRecDepth 8192 in
theorem loop_round_ready {base sp exponent : Addr} {s : CPU} {P}
    (initial : LoopStart base sp exponent s)
    (n : Nat) (bound : n < 255) (ran : BorrowedPhase P s (powerLoop s n)) :
    RoundReady base sp exponent ⟨254 - n, by omega⟩ (powerLoop s n) := by
  have even : s.pc.toNat % 2 = 0 := by rw [initial.pc]; exact forwardEven base 70 initial.memory.even (by decide)
  have control := powerLoop_control s even initial.counter n bound
  have rounds (i : Nat) (fit : i < n) : PowerRoundGeometry (powerLoop s i) :=
    powerLoop_roundGeometry s even initial.counter i (by omega)
  have spKept := powerLoop_stack s n rounds
  have expKept := powerLoop_keeps s n 18#5 (.inr rfl) rounds
  exact ⟨initial.memory.follow ran, control.1.trans initial.pc, spKept.trans initial.stack,
    expKept.trans initial.table, control.2⟩

set_option maxRecDepth 8192 in
noncomputable def run_loop {base sp exponent : Addr} {s : CPU}
    (initial : LoopStart base sp exponent s)
    {scope : Crypto.Baseline.BorrowScope} (rights : ScopedPermissions scope s.mem)
    (n : Nat) (bound : n ≤ 255) : LoopRun s scope n := by
  induction n with
  | zero => exact ⟨⟨[], .nil _⟩, fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
  | succ n ih =>
    let front := ih (by omega)
    have fit : n < 255 := by omega
    have ready := loop_round_ready initial n fit front.borrowed
    have access := rights.preserved front.borrowed.permissions
    let round := round_placement ready access
    have step := powerIteration_borrowed _ round access
    refine ⟨front.borrowed.trans step, ?_⟩
    intro i lo
    by_cases early : i < n
    · exact front.rounds i early
    · have same : i = n := by omega
      exact same.symm ▸ round

end Crypto.Ed25519.FePow.RISCV64
