import Proofs.Secp256k1PointDouble.RISCVArguments
import Proofs.P256PointLoad.RISCVFramePath

namespace Crypto.Secp256k1.PointDouble.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg reg_put)
open Crypto.Poly1305.RISCV64 (Op execute Replay CodeGrants loaded dataEvents data_grants_of_events
  fragment_replay)
open Crypto.X25519.Add.RISCV64 (execute_append)

set_option maxRecDepth 15000
set_option maxHeartbeats 7000000

def displacement (i : CallIndex) : Addr :=
  BitVec.ofInt 64 (target (operation i).kind - (callOffset i : Int))

def entered (i : CallIndex) (s : CPU) : CPU :=
  (jump i).step (execute (arguments (operation i)) s)

structure Entered (base : Addr) (i : CallIndex) (s t : CPU) : Prop where
  pc : t.pc = base + BitVec.ofInt 64 (target (operation i).kind)
  link : t.reg 1 = base + BitVec.ofNat 64 (callOffset i + 4)
  stack : t.reg 2 = s.reg 2
  memory : t.mem = s.mem
  output : t.reg 13 = argumentAddress s (operation i).dst
  lhs : t.reg 10 = argumentAddress s (operation i).left
  rhs : t.reg 11 = argumentAddress s (operation i).right
  modulus : t.reg 12 = s.reg 27
  parentOutput : t.reg 9 = s.reg 9
  parentCoefficient : t.reg 26 = s.reg 26
  parentModulus : t.reg 27 = s.reg 27

private theorem site_geometry (i : CallIndex) :
    argumentOffset i + 8 = callOffset i ∧
      BitVec.ofNat 64 (callOffset i) + displacement i =
        BitVec.ofInt 64 (target (operation i).kind) := by
  have all : ∀ j : CallIndex, argumentOffset j + 8 = callOffset j ∧
      BitVec.ofNat 64 (callOffset j) + displacement j =
        BitVec.ofInt 64 (target (operation j).kind) := by decide +kernel
  exact all i

theorem entered_effect (base : Addr) (i : CallIndex) (s : CPU)
    (site : s.pc = base + BitVec.ofNat 64 (argumentOffset i)) :
    Entered base i s (entered i s) := by
  let args := execute (arguments (operation i)) s
  have setup : Prepared (operation i) s args := prepare _ _
  have ready : args.pc = base + BitVec.ofNat 64 (callOffset i) := by
    rw [setup.pc, site, BitVec.add_assoc, ← BitVec.ofNat_add, (site_geometry i).1]
  constructor
  · change args.pc + displacement i = _
    rw [ready, BitVec.add_assoc, (site_geometry i).2]
  · change (args.put 1 (args.pc + 4#64)).reg 1 = _
    simp [ready, BitVec.add_assoc, BitVec.ofNat_add]
  · change (args.put 1 (args.pc + 4#64)).reg 2 = _
    simpa (config := {decide := true}) only [reg_put] using setup.stack
  · exact setup.memory
  · change (args.put 1 (args.pc + 4#64)).reg 13 = _
    simpa (config := {decide := true}) only [reg_put] using setup.output
  · change (args.put 1 (args.pc + 4#64)).reg 10 = _
    simpa (config := {decide := true}) only [reg_put] using setup.lhs
  · change (args.put 1 (args.pc + 4#64)).reg 11 = _
    simpa (config := {decide := true}) only [reg_put] using setup.rhs
  · change (args.put 1 (args.pc + 4#64)).reg 12 = _
    simpa (config := {decide := true}) only [reg_put] using setup.modulus
  · change (args.put 1 (args.pc + 4#64)).reg 9 = _
    simpa (config := {decide := true}) only [reg_put] using setup.parentOutput
  · change (args.put 1 (args.pc + 4#64)).reg 26 = _
    simpa (config := {decide := true}) only [reg_put] using setup.parentCoefficient
  · change (args.put 1 (args.pc + 4#64)).reg 27 = _
    simpa (config := {decide := true}) only [reg_put] using setup.parentModulus

private theorem argument_no_data (dst : Reg) (slot : Slot) (s : CPU) :
    ((argument dst slot).accesses s).drop 1 = [] := by
  by_cases coefficient : slot.val = 9 <;> by_cases first : slot.val = 0 <;>
    simp [argument, coefficient, first, Crypto.P256.PointLoad.RISCV64.moveArgument,
      Crypto.P256.PointLoad.RISCV64.addressArgument, Crypto.Poly1305.RISCV64.scalar, Op.accesses,
      Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
      Crypto.RISCV64.Op.accesses]

theorem arguments_no_memory (i : CallIndex) (s : CPU) :
    dataEvents (arguments (operation i) ++ [jump i]) s = [] := by
  simp only [arguments, List.cons_append, List.nil_append, dataEvents, argument_no_data]
  rfl

theorem entered_replay {base : Addr} {s : CPU} (i : CallIndex)
    (site : s.pc = base + BitVec.ofNat 64 (argumentOffset i))
    (bytes : loaded image base s) (executable : CodeGrants image base s) :
    ∃ events, Replay image base s (arguments (operation i) ++ [jump i]) events (entered i s) := by
  have run : execute (arguments (operation i) ++ [jump i]) s = entered i s := by
    rw [execute_append]
    rfl
  rw [← run]
  apply fragment_replay (call_checked i) site bytes executable
  apply data_grants_of_events
  rw [arguments_no_memory]
  simp

end Crypto.Secp256k1.PointDouble.RISCV64
