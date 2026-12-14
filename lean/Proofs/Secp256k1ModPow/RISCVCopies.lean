import Proofs.Secp256k1ModPow.RISCVFrame
import Proofs.X25519Invert.RISCV64Copy

namespace Crypto.Secp256k1.ModPow.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.X25519.Invert.RISCV64 (Op scalar copyPrefix copy_prefix transfer transfer_effect execute)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside read64_eq_of_cells)

def copyBase : List Op := copyWords 2 10 0 0 4 2
def copyOne : List Op := copyWords 2 19 32 40 4 2
def copyOut : List Op := copyWords 9 2 0 32 2 4

theorem copy_base_shape : copyBase = copyPrefix 10 2 0 0 4 2 4 := by decide +kernel
theorem copy_one_shape : copyOne = copyPrefix 19 2 40 32 4 2 4 := by decide +kernel
theorem copy_out_shape : copyOut = copyPrefix 2 9 32 0 2 4 4 := by decide +kernel

private theorem run_append (first rest : List Op) (s : CPU) :
    run (first ++ rest) s = run rest (run first s) := List.foldl_append

theorem copy_pc (s : CPU) (src dst : Reg) (offIn offOut loadWidth storeWidth n : Nat)
    (keep : dst ≠ 5#5) :
    (run (copyPrefix src dst offIn offOut loadWidth storeWidth n) s).pc =
      s.pc + BitVec.ofNat 64 (n * (loadWidth + storeWidth)) := by
  induction n with
  | zero => simp [copyPrefix, run]
  | succ n ih =>
    simp only [copyPrefix, run_append]
    let before := run (copyPrefix src dst offIn offOut loadWidth storeWidth n) s
    change (execute (transfer src dst (offIn + 8 * n) (offOut + 8 * n) loadWidth storeWidth) before).pc = _
    have next := (transfer_effect before src dst (offIn + 8 * n) (offOut + 8 * n)
      loadWidth storeWidth keep).1
    rw [next, show before.pc = _ from ih, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.succ_mul]

structure CopySeparation (s : CPU) : Prop where
  input : ∀ i < 4, ∀ j : Fin 8, 32 ≤
    (s.reg 10 + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j.val - s.reg 2).toNat
  oneFromBase : ∀ i < 4, ∀ j : Fin 8, 32 ≤
    (s.reg 19 + BitVec.ofNat 64 (40 + 8 * i) + BitVec.ofNat 64 j.val - s.reg 2).toNat
  oneFromAcc : ∀ i < 4, ∀ j : Fin 8, 32 ≤
    (s.reg 19 + BitVec.ofNat 64 (40 + 8 * i) + BitVec.ofNat 64 j.val - (s.reg 2 + 32#64)).toNat

def baseMemory (s : CPU) : Arm64.Memory := writeWords s.mem (s.reg 2)
  (fun i => s.mem.read64 (s.reg 10 + BitVec.ofNat 64 (8 * i))) 4

def initializedMemory (s : CPU) : Arm64.Memory := writeWords (baseMemory s) (s.reg 2 + 32#64)
  (fun i => s.mem.read64 (s.reg 19 + BitVec.ofNat 64 (40 + 8 * i))) 4

theorem word_writes_congr (m : Arm64.Memory) (p : Addr) (a b : Nat → Addr) (n : Nat)
    (same : ∀ i < n, a i = b i) : writeWords m p a n = writeWords m p b n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [writeWords, writeWords, ih (fun i hi => same i (by omega)), same n (by omega)]

def countValue : Op := scalar (.addi 20 0 255) 4

def readyState (s : CPU) : CPU := countValue.step (run (copyBase ++ copyOne) s)

structure Initialized (s t : CPU) : Prop where
  memory : t.mem = initializedMemory s
  pc : t.pc = s.pc + 52#64
  index : t.reg 20 = 255#64
  registers : ∀ r, r ≠ 5#5 → r ≠ 20#5 → t.reg r = s.reg r

private theorem counter_shape (s : CPU) : countValue.step s = (s.advance 4).put 20 255 := by
  change (s.advance 4).put 20 (s.reg 0 + 255#64) = _
  rw [Crypto.RISCV64.reg_zero]
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4200000 in
theorem initialized_effect (s : CPU) (apart : CopySeparation s) : Initialized s (readyState s) := by
  let first := run copyBase s
  have b := copy_prefix s 10 2 0 0 4 2 4 (by decide) (by decide)
    (by simpa only [Nat.zero_add, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using apart.input)
  rw [← copy_base_shape] at b
  have bMem : first.mem = baseMemory s := by
    simpa only [baseMemory, Nat.zero_add, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using b.memory
  have bPC : first.pc = s.pc + 24#64 := by
    change (run copyBase s).pc = _
    rw [copy_base_shape]
    exact copy_pc s 10 2 0 0 4 2 4 (by decide)
  have bReg (r : Reg) (safe : r ≠ 5#5) : first.reg r = s.reg r := b.regs r safe
  have oneSep (i : Nat) (fits : i < 4) (j : Fin 8) : 8 * 4 ≤
      ((first.reg 19 + BitVec.ofNat 64 (40 + 8 * i) + BitVec.ofNat 64 j.val) -
        (first.reg 2 + BitVec.ofNat 64 32)).toNat := by
    rw [bReg 19 (by decide), bReg 2 (by decide)]
    exact apart.oneFromAcc i fits j
  have a := copy_prefix first 19 2 40 32 4 2 4 (by decide) (by decide) oneSep
  rw [← copy_one_shape] at a
  let later := run copyOne first
  have aPC : later.pc = first.pc + 24#64 := by
    change (run copyOne first).pc = _
    rw [copy_one_shape]
    exact copy_pc first 19 2 40 32 4 2 4 (by decide)
  have words (i : Nat) (fits : i < 4) :
      first.mem.read64 (s.reg 19 + BitVec.ofNat 64 (40 + 8 * i)) =
        s.mem.read64 (s.reg 19 + BitVec.ofNat 64 (40 + 8 * i)) := by
    rw [bMem, baseMemory]
    apply read64_eq_of_cells
    intro j
    exact writeWords_outside _ _ _ _ _ (apart.oneFromBase i fits j)
  have memory : later.mem = initializedMemory s := by
    rw [show later.mem = _ from a.memory, bReg _ (by decide : (2 : Reg) ≠ 5),
      bReg _ (by decide : (19 : Reg) ≠ 5), initializedMemory, ← bMem]
    exact word_writes_congr _ _ _ _ _ words
  unfold readyState
  rw [run_append]
  change Initialized s (countValue.step later)
  rw [counter_shape]
  refine ⟨memory, ?_, by simp, ?_⟩
  · change later.pc + 4#64 = _
    rw [aPC, bPC, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  · intro r noCopy noCounter
    by_cases zero : r = (0 : Reg)
    · subst r
      exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · rw [Crypto.RISCV64.reg_put, if_neg zero, if_neg (show r ≠ (20 : Reg) from noCounter),
        Crypto.RISCV64.reg_advance]
      exact (a.regs _ noCopy).trans (bReg _ noCopy)

theorem enter_exec (s : CPU) : run enter s = readyState (opened s) := by
  have split : enter = (spill ++ argumentMoves) ++ ((copyBase ++ copyOne) ++ [countValue]) := by
    rw [entry_split, ← List.append_assoc]
    rfl
  rw [split, run_append, run_append]
  rfl

theorem output_copy (s : CPU)
    (apart : ∀ i < 4, ∀ j : Fin 8, 32 ≤
      ((s.reg 2 + BitVec.ofNat 64 (32 + 8 * i) + BitVec.ofNat 64 j.val) - s.reg 9).toNat) :
    let out := run copyOut s
    out.mem = writeWords s.mem (s.reg 9) (fun i => s.mem.read64 (s.reg 2 + BitVec.ofNat 64 (32 + 8 * i))) 4 ∧
      out.pc = s.pc + 24#64 ∧ (∀ r, r ≠ 5#5 → out.reg r = s.reg r) := by
  have e := copy_prefix s 2 9 32 0 2 4 4 (by decide) (by decide)
    (by simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using apart)
  rw [copy_out_shape]
  refine ⟨?_, copy_pc s 2 9 32 0 2 4 4 (by decide), e.regs⟩
  simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using e.memory

end Crypto.Secp256k1.ModPow.RISCV64
