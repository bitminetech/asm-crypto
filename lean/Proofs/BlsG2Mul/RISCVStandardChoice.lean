import Proofs.BlsG2Mul.RISCVStandardChoiceSetup

set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 18000

namespace Crypto.BlsG2Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU Access Addr)
open Crypto.RISCV64.Linked (Replay)
open Crypto.X25519.Invert.RISCV64 (execute observations)
open Crypto.BlsG2Double (pointRegion pointValue coordinates)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open EthLib.Cryptography.Bls (G1 G2)

def chosenEvents (s : CPU) := observations bitArgs s ++ selectTrace (execute bitArgs s) 36

structure Choice {base : Addr} (c : Invocation base) (s : CPU) (i : Fin 256) : Prop where
  run : Replay (linkedAt c.cpu) s (chosenEvents s) (chosen s)
  active : Active c (chosen s)
  pc : (chosen s).pc = c.cpu.pc+204#64
  counter : (chosen s).reg 19 = BitVec.ofNat 64 i.val
  value : Holds (chosen s).mem (Slot.selected.addr c.cpu) (pick c.cpu i)
  frame : ∀ p, ¬(Slot.selected.region c.cpu).Contains p → (chosen s).mem.cells p = s.mem.cells p

theorem chosen_pc {s : CPU} (i : Fin 256) (idx : s.reg 19 = BitVec.ofNat 64 i.val) :
    (chosen s).pc = s.pc + 68#64 := by
  have bit := bit_effect s i idx
  have regs := prefix_registers (execute bitArgs s) bit.2.2.1 36 (by decide)
  rw [chosen,regs.pc,bit.2.2.2.2.2,BitVec.add_assoc]
  rfl

attribute [local irreducible] chosen

theorem Active.choose {base : Addr} {c : Invocation base} {s : CPU} (a : Active c s) (i : Fin 256)
    (pc : s.pc = c.cpu.pc+136#64) (idx : s.reg 19 = BitVec.ofNat 64 i.val)
    (zero : Holds s.mem (Slot.selected.addr c.cpu) G1.zero) : Choice c s i := by
  have key : s.reg 18#5 = scalarPtr c.cpu := a.key
  have src : s.reg 20#5 = point c.cpu := a.src
  have dest : s.reg 2#5 + 288#64 = Slot.selected.addr c.cpu := congrArg (· + 288#64) a.sp
  have dv : (scratchRegion s).Valid := by rw [scratchRegion,dest]; exact c.selected_valid
  have sv : (inputRegion s).Valid := by rw [inputRegion,src]; exact c.sourceValid
  have sep : (scratchRegion s).Disjoint (inputRegion s) := by
    rw [scratchRegion,inputRegion,dest,src]
    exact c.slot_away .selected c.disjoint c.stackSource
  have run : Replay (linkedAt c.cpu) s (chosenEvents s) (chosen s) := by
    apply embed_main
    apply chosen_replay _ _ a.placed.main_code a.placed.grants pc i idx
    · unfold Crypto.P256.PointMul.RISCV64.scalarLimb
      rw [a.key]
      exact a.grants _ (c.readScalar (8 * (i.val/64)) (by omega) (by change _ ≤ 32; omega))
    · rw [dest,src]
      intro j hj
      exact ⟨a.grants _ (c.slot_read .selected (8 * j) (by omega) (by change _ ≤ 288; omega)),
        a.grants _ (c.readSource (8 * j) (by omega) (by change _ ≤ 288; omega)),
        a.grants _ (c.slot_write .selected (8 * j) (by omega) (by change _ ≤ 288; omega))⟩
  have frame (p : Addr) (out : ¬(Slot.selected.region c.cpu).Contains p) :
      (chosen s).mem.cells p = s.mem.cells p :=
    chosen_outside s i idx dv sv sep p (by rw [scratchRegion,dest]; exact out)
  have regs := chosen_saved s i idx
  refine ⟨run,a.update .selected run regs frame,?_,regs.index.trans idx,?_,frame⟩
  · rw [chosen_pc i idx,pc,BitVec.add_assoc]
    rfl
  · have value := chosen_point s i idx dv sv sep
    have bit : readLimbs s.mem (s.reg 18#5) = readLimbs c.cpu.mem (scalarPtr c.cpu) := a.bit
    have input := a.toCurrent.input
    unfold Holds at input zero ⊢
    rw [dest,src,bit,input,zero] at value
    rw [value,pick,inputScalar]
    split <;> rfl

#print axioms Active.choose
end Crypto.BlsG2Mul.Standard.RISCV64
