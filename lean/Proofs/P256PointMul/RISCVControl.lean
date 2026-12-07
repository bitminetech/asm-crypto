import Proofs.P256PointMul.RISCVCall
import Proofs.P256PointMul.OtherScalar

namespace Crypto.P256.PointMul.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute observations DataGrants)
open Crypto.RISCV64.Linked (Replay checkFragment fragment_replay)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)

set_option maxRecDepth 19000
set_option maxHeartbeats 11000000

theorem inspect_exact :
    inspect = [scalar (.srli 5 19 6) 4, scalar (.slli 5 5 3) 2, scalar (.add 5 5 18) 2,
      scalar (.load .double 5 5 0) 4, .shiftRight 5 5 19] := by decide +kernel

theorem mask_exact :
    mask = [scalar (.andi 5 5 1) 4, .core (.core (.core (.core (.sub 5 0 5)))), scalar (.addi 6 0 0) 2] :=
  by decide +kernel

theorem select_exact :
    select = [scalar (.add 7 2 6) 4, scalar (.load .double 28 7 0) 4,
      scalar (.load .double 29 7 96) 4, scalar (.xor 29 29 28) 4, scalar (.and 29 29 5) 4,
      scalar (.xor 28 28 29) 4, scalar (.store .double 28 7 0) 4, scalar (.addi 6 6 8) 2,
      scalar (.addi 30 0 96) 4, scalar (.branch .ltu 6 30 (-34#64)) 4] := by decide +kernel

theorem latch_exact :
    latch = [scalar (.addi 19 19 (-1#64)) 2, .core (.branchNonnegative 19 (-84#64))] :=
  by decide +kernel

theorem local_checked (base : Addr) :
    checkFragment (imagesAt base) .main 174 inspect = true ∧
    checkFragment (imagesAt base) .main 190 mask = true ∧
    checkFragment (imagesAt base) .main 200 select = true ∧
    checkFragment (imagesAt base) .main 238 latch = true := by
  change checkFragment (imagesAt 0) .main 174 inspect = true ∧
    checkFragment (imagesAt 0) .main 190 mask = true ∧
    checkFragment (imagesAt 0) .main 200 select = true ∧
    checkFragment (imagesAt 0) .main 238 latch = true
  decide +kernel

structure RegisterFrame (s t : CPU) : Prop where
  stack : t.reg 2#5 = s.reg 2#5
  scalar : t.reg 18#5 = s.reg 18#5
  output : t.reg 9#5 = s.reg 9#5
  pool : t.reg 27#5 = s.reg 27#5

structure Inspected (s t : CPU) (i : Fin 256) : Prop where
  bit : (t.reg 5#5).getLsbD 0 = (readLimbs s.mem (s.reg 18#5)).value.testBit i.val
  memory : t.mem = s.mem
  frame : RegisterFrame s t
  counter : t.reg 19#5 = s.reg 19#5
  pc : t.pc = s.pc + 16#64

private theorem wordOffset (i : Fin 256) :
    ((BitVec.ofNat 64 i.val >>> 6) <<< 3) = BitVec.ofNat 64 (8 * (i.val / 64)) := by
  apply BitVec.eq_of_toNat_eq
  have bounded : i.val < 2 ^ 64 := by have := i.isLt; omega
  have reduce : i.val % 18446744073709551616 = i.val := Nat.mod_eq_of_lt bounded
  simp [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, Nat.mul_comm, reduce]

theorem inspect_effect (s : CPU) (i : Fin 256)
    (index : s.reg 19#5 = BitVec.ofNat 64 i.val) :
    Inspected s (execute inspect s) i := by
  have bound : i.val < 2^64 := by have := i.isLt; omega
  have low : (BitVec.ofNat 64 i.val).toNat % 64 = i.val % 64 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
  have shift : ((BitVec.ofNat 64 i.val).setWidth 6).toNat = i.val % 64 := by
    rw [BitVec.toNat_setWidth, low]
  have count : s.reg 19#5 = BitVec.ofNat 64 i.val := index
  refine ⟨?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [inspect_exact, execute, Op.step, scalar, Crypto.Poly1305.RISCV64.scalar,
     Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
     Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
     Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.reg,
     count, shift, wordOffset, BitVec.add_comm, BitVec.add_assoc]
  · change (s.mem.read64 (s.reg 18#5 + ((s.reg 19#5 >>> 6) <<< 3))).getLsbD
        ((s.reg 19#5).toNat % 64) = _
    rw [index, low, wordOffset]
    exact scalar_input_bit s i
  · bv_omega


structure Masked (s t : CPU) : Prop where
  value : t.reg 5#5 = if (s.reg 5#5).getLsbD 0 then -1#64 else 0#64
  cursor : t.reg 6#5 = 0#64
  frame : RegisterFrame s t
  counter : t.reg 19#5 = s.reg 19#5
  memory : t.mem = s.mem
  pc : t.pc = s.pc + 10#64

private theorem mask_bit (x : BitVec 64) :
    0#64 - (x &&& 1#64) = if x.getLsbD 0 then -1#64 else 0#64 := by
  rw [BitVec.and_one_eq_setWidth_ofBool_getLsbD]
  cases x.getLsbD 0 <;> decide +kernel

theorem mask_effect (s : CPU) : Masked s (execute mask s) := by
  refine ⟨?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [mask_exact, execute, Op.step, scalar,
      Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.step,
      Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.reg]
  all_goals first | exact mask_bit _ | bv_omega


theorem inspect_grants (s : CPU) (i : Fin 256)
    (index : s.reg 19#5 = BitVec.ofNat 64 i.val)
    (access : (Access.read (scalarLimb s i) .double).permitted s.mem = true) :
    DataGrants inspect s := by
  simp (config := {decide := true}) [inspect_exact, DataGrants, Op.accesses, Op.step, scalar,
    Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.accesses, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Op.accesses, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance,
    Crypto.RISCV64.CPU.reg]
  simpa [scalarLimb, Crypto.RISCV64.CPU.reg, wordOffset, BitVec.add_comm,
    show s.regs[19] = BitVec.ofNat 64 i.val from index] using access

theorem inspect_replay {base : Addr} {s : CPU} (w : Work base s)
    (pc : s.pc = base + 174#64) (i : Fin 256)
    (index : s.reg 19#5 = BitVec.ofNat 64 i.val)
    (access : (Access.read (scalarLimb s i) .double).permitted s.mem = true) :
    Replay (imagesAt base) s (observations inspect s) (execute inspect s) :=
  fragment_replay (local_checked base).1 pc w.loaded (w.executable .main) (inspect_grants s i index access)

theorem mask_replay {base : Addr} {s : CPU} (w : Work base s) (pc : s.pc = base + 190#64) :
    Replay (imagesAt base) s (observations mask s) (execute mask s) :=
  fragment_replay (local_checked base).2.1 pc w.loaded (w.executable .main) (by
    change DataGrants mask s
    rw [mask_exact]
    exact ⟨rfl, rfl, rfl, trivial⟩)

theorem latch_replay {base : Addr} {s : CPU} (w : Work base s) (pc : s.pc = base + 238#64) :
    Replay (imagesAt base) s (observations latch s) (execute latch s) :=
  fragment_replay (local_checked base).2.2.2 pc w.loaded (w.executable .main) (by
    change DataGrants latch s
    rw [latch_exact]
    exact ⟨rfl, rfl, trivial⟩)

end Crypto.P256.PointMul.RISCV64
