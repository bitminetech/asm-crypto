import Proofs.Secp256k1PointAffine.RISCVArguments
import Proofs.P256PointLoad.RISCVFramePath

namespace Crypto.Secp256k1.PointAffine.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg reg_put)
open Crypto.Poly1305.RISCV64 (Op execute Replay CodeGrants loaded dataEvents data_grants_of_events
  )
open Crypto.RISCV64.Linked (Loaded)
open Crypto.Secp256k1.ModPow.RISCV64 (liftProduct)
open Crypto.X25519.Invert.RISCV64 (DataGrants observations)

set_option maxRecDepth 15000
set_option maxHeartbeats 7000000

def displacement (i : ProductIndex) : Addr :=
  BitVec.ofNat 64 (multiplyOffset - callOffset i)

def entered (i : ProductIndex) (s : CPU) : CPU :=
  (jump i).step (execute (arguments (product i)) s)

structure Entered (base : Addr) (i : ProductIndex) (s t : CPU) : Prop where
  pc : t.pc = base + BitVec.ofNat 64 multiplyOffset
  link : t.reg 1 = base + BitVec.ofNat 64 (callOffset i + 4)
  stack : t.reg 2 = s.reg 2
  memory : t.mem = s.mem
  output : t.reg 13 = slotAddress s (product i).output
  lhs : t.reg 10 = slotAddress s (product i).left
  rhs : t.reg 11 = slotAddress s (product i).right
  modulus : t.reg 12 = s.reg 21
  parentOutput : t.reg 9 = s.reg 9
  parentInput : t.reg 18 = s.reg 18
  parentModulus : t.reg 21 = s.reg 21
  r22 : t.reg 22 = s.reg 22
  r23 : t.reg 23 = s.reg 23
  r24 : t.reg 24 = s.reg 24
  r25 : t.reg 25 = s.reg 25
  r26 : t.reg 26 = s.reg 26
  r27 : t.reg 27 = s.reg 27

private theorem site_geometry (i : ProductIndex) :
    argumentOffset i + (((arguments (product i)).map Op.width).sum) = callOffset i ∧
      BitVec.ofNat 64 (callOffset i) + displacement i =
        BitVec.ofNat 64 multiplyOffset := by
  have all : ∀ j : ProductIndex, argumentOffset j + (((arguments (product j)).map Op.width).sum) = callOffset j ∧
      BitVec.ofNat 64 (callOffset j) + displacement j =
        BitVec.ofNat 64 multiplyOffset := by decide +kernel
  exact all i

theorem entered_effect (base : Addr) (i : ProductIndex) (s : CPU)
    (site : s.pc = base + BitVec.ofNat 64 (argumentOffset i)) :
    Entered base i s (entered i s) := by
  let args := execute (arguments (product i)) s
  have setup : Prepared (product i) s args := prepare _ _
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
  · change (args.put 1 (args.pc + 4#64)).reg 18 = _
    simpa (config := {decide := true}) only [reg_put] using setup.parentInput
  · change (args.put 1 (args.pc + 4#64)).reg 21 = _
    simpa (config := {decide := true}) only [reg_put] using setup.parentModulus
  · change (args.put 1 (args.pc + 4#64)).reg 22 = _
    simpa (config := {decide := true}) only [reg_put] using setup.r22
  · change (args.put 1 (args.pc + 4#64)).reg 23 = _
    simpa (config := {decide := true}) only [reg_put] using setup.r23
  · change (args.put 1 (args.pc + 4#64)).reg 24 = _
    simpa (config := {decide := true}) only [reg_put] using setup.r24
  · change (args.put 1 (args.pc + 4#64)).reg 25 = _
    simpa (config := {decide := true}) only [reg_put] using setup.r25
  · change (args.put 1 (args.pc + 4#64)).reg 26 = _
    simpa (config := {decide := true}) only [reg_put] using setup.r26
  · change (args.put 1 (args.pc + 4#64)).reg 27 = _
    simpa (config := {decide := true}) only [reg_put] using setup.r27

private theorem slot_no_data (dst : Reg) (src : Operand) (s : CPU) :
    ((liftProduct (slot dst src)).accesses s).drop 1 = [] := by
  cases src <;> rfl

private theorem site_checked {base : Addr} (i : ProductIndex) :
    Crypto.RISCV64.Linked.checkFragment (imagesAt base) .wrapper (argumentOffset i)
      ((arguments (product i) ++ [jump i]).map liftProduct) = true := by
  change Crypto.RISCV64.Linked.checkFragment (imagesAt 0) .wrapper (argumentOffset i)
    ((arguments (product i) ++ [jump i]).map liftProduct) = true
  exact (by decide +kernel : ∀ j : ProductIndex, Crypto.RISCV64.Linked.checkFragment
    (imagesAt 0) .wrapper (argumentOffset j) ((arguments (product j) ++ [jump j]).map liftProduct) = true) i

def enteredEvents (i : ProductIndex) (s : CPU) : List (List Access) :=
  observations ((arguments (product i) ++ [jump i]).map liftProduct) s

theorem entered_replay {base : Addr} {s : CPU} (i : ProductIndex)
    (site : s.pc = base + BitVec.ofNat 64 (argumentOffset i))
    (bytes : Loaded (imagesAt base) s.mem) (executable : CodeGrants ((imagesAt base).bytes .wrapper) base s) :
    Crypto.RISCV64.Linked.Replay (imagesAt base) s (enteredEvents i s) (entered i s) := by
  have ready : DataGrants ((arguments (product i) ++ [jump i]).map liftProduct) s := by
    have registerOnly (t : CPU) :
        ((liftProduct (Crypto.P256.PointLoad.RISCV64.moveArgument 12 21)).accesses t).drop 1 = [] := rfl
    have callOnly (t : CPU) : ((liftProduct (jump i)).accesses t).drop 1 = [] := rfl
    simp only [arguments, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      Crypto.X25519.Invert.RISCV64.DataGrants, slot_no_data, registerOnly, callOnly, List.all_nil, true_and]
  exact Crypto.RISCV64.Linked.fragment_replay (site_checked i) site bytes executable ready

end Crypto.Secp256k1.PointAffine.RISCV64
