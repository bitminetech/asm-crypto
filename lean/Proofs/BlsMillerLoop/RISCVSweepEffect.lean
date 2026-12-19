import Proofs.BlsMillerLoop.RISCVSweepPath

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.Image
open Crypto.RISCV64 (CPU Instruction)
open Crypto.BlsFp12CyclotomicPow.RISCV64 (execute scalar scalar_step Op)
open Crypto.BlsFp12CyclotomicPow.RISCV64 (copyCycle zeroCycle loop loopObservations observations DataGrants)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsMiller (Allows)
open Crypto.RISCV64 (Branch reg_zero)
open Crypto.Keccak256 (byteLength)

def Sweep.next (phase : Sweep) (i n : Nat) :=
  if i+1 < n then phase.repeatAt else phase.leaveAt

theorem Sweep.effect (phase : Sweep) {s : Crypto.RISCV64.CPU} {b : Buffers} {i : Nat} {base : Word}
    (v : b.Valid) (hi : i < b.count)
    (pos : s.pc = base + BitVec.ofNat 64 phase.bumpAt)
    (row : s.reg 23 = b.row i) (left : s.reg 24 = BitVec.ofNat 64 (b.count - i)) :
    let t := execute bump s
    phase.advance s = {t with pc := base + BitVec.ofNat 64 (phase.next i b.count)} := by
  let t := execute bump s
  have flag : t.reg 24 ≠ 0#64 ↔ i+1 < b.count :=
    (next_row v hi row left).2.2
  obtain ⟨_,_,atPC,_⟩ := bumped s
  have here : t.pc = base + BitVec.ofNat 64 phase.branchAt := by
    unfold t
    rw [atPC,pos,BitVec.add_assoc,phase.positions.1]
  have fall : t.pc + 4#64 = base + BitVec.ofNat 64 phase.leaveAt := by
    rw [here,BitVec.add_assoc,phase.positions.2.1]
  have back : t.pc + (-BitVec.ofNat 64 phase.distance) =
      base + BitVec.ofNat 64 phase.repeatAt := by
    rw [here,BitVec.add_assoc,phase.positions.2.2]
  change phase.jump.step t = {t with pc := _}
  have effect : phase.jump.step t =
      if t.reg 24 ≠ 0#64 then {t with pc := t.pc + (-BitVec.ofNat 64 phase.distance)}
      else t.advance 4 := by
    simp [Sweep.jump,scalar_step,Instruction.step,Branch.taken,show t.reg 0#5 = 0#64 from reg_zero t]
  rw [effect]
  by_cases more : i+1 < b.count
  · rw [if_pos (flag.mpr more),back,Sweep.next,if_pos more]
  · rw [if_neg (mt flag.mp more),Sweep.next,if_neg more,← fall]
    rfl

#print axioms Sweep.effect

end Crypto.BlsMillerLoop.RISCV64
