import Proofs.Poly1305.RISCV64Code
import Proofs.Poly1305.State

namespace Crypto.Poly1305.RISCV64

open Crypto.RISCV64 (Addr Reg CPU)

def scalar (op : Crypto.RISCV64.Op) (width : Nat) : Op := .core (.core (.scalar ⟨op, width⟩))

def execute (code : List Op) (s : CPU) : CPU := code.foldl (fun before op => op.step before) s

theorem execute_append (a b : List Op) (s : CPU) : execute (a ++ b) s = execute b (execute a s) := by
  simp only [execute, List.foldl_append]

def readWord (dst base tmp : Reg) (offset : Addr) : List Op :=
  scalar (.load .byte dst base (offset + 7#64)) 4 ::
    [6#64, 5#64, 4#64, 3#64, 2#64, 1#64, 0#64].flatMap fun byte =>
      [scalar (.slli dst dst 8#6) 2, scalar (.load .byte tmp base (offset + byte)) 4,
       scalar (.or dst dst tmp) 4]

def initLoads : List Op :=
  readWord 12#5 10#5 31#5 0#64 ++ readWord 13#5 10#5 31#5 8#64 ++
    readWord 14#5 10#5 31#5 16#64 ++ readWord 15#5 10#5 31#5 24#64

def initClamp : List Op :=
  [scalar (.addi 5#5 0#5 (-63#64)) 4,
   scalar (.slli 5#5 5#5 32#6) 2,
   scalar (.addi 5#5 5#5 (-1#64)) 2,
   scalar (.srli 5#5 5#5 4#6) 4,
   scalar (.and 12#5 12#5 5#5) 4,
   scalar (.addi 5#5 0#5 (-63#64)) 4,
   scalar (.slli 5#5 5#5 32#6) 2,
   scalar (.addi 5#5 5#5 (-49#64)) 4,
   scalar (.srli 5#5 5#5 4#6) 4,
   scalar (.and 13#5 13#5 5#5) 4,
   scalar (.srli 5#5 13#5 2#6) 4,
   scalar (.add 5#5 5#5 13#5) 2]

def initStores : List Op :=
  [scalar (.store .double 0#5 11#5 0#64) 4,
   scalar (.store .double 0#5 11#5 8#64) 4,
   scalar (.store .double 0#5 11#5 16#64) 4,
   scalar (.store .double 12#5 11#5 24#64) 2,
   scalar (.store .double 13#5 11#5 32#64) 2,
   scalar (.store .double 5#5 11#5 40#64) 4,
   scalar (.store .double 14#5 11#5 48#64) 2,
   scalar (.store .double 15#5 11#5 56#64) 2]

def initBody : List Op := initLoads ++ initClamp ++ initStores

def initSuffix : List Op := [scalar (.addi 10#5 0#5 0#64) 2, scalar .ret 2]

def initProgram : List Op := initBody ++ initSuffix

set_option maxRecDepth 16384 in
set_option maxHeartbeats 14000000 in
theorem init_program_decoded : initInstructions.mapM decodeChunk = some initProgram := by
  decide +kernel

private theorem littleEndianBytes (a b c d e f g h : BitVec 8) :
    ((((((((h.setWidth 64 <<< 8 ||| g.setWidth 64) <<< 8 ||| f.setWidth 64)
      <<< 8 ||| e.setWidth 64) <<< 8 ||| d.setWidth 64) <<< 8 ||| c.setWidth 64)
      <<< 8 ||| b.setWidth 64) <<< 8) ||| a.setWidth 64) = h ++ g ++ f ++ e ++ d ++ c ++ b ++ a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  interval_cases i <;> simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_append] <;> simp (config := { decide := true })

private theorem advance_put (s : CPU) (r : Reg) (v : Addr) (n : Nat) :
    (s.put r v).advance n = (s.advance n).put r v := by cases s; rfl

private theorem advance_more (s : CPU) (n k : Nat) : (s.advance n).advance k = s.advance (n + k) := by
  cases s
  simp [Crypto.RISCV64.CPU.advance, BitVec.ofNat_add, BitVec.add_assoc]

private theorem put_again (s : CPU) (r : Reg) (u v : Addr) :
    (s.put r u).put r v = s.put r v := by
  cases s
  simp [Crypto.RISCV64.CPU.put, Vector.set_set]

private theorem put_swap (s : CPU) (a b : Reg) (u v : Addr) (same : a ≠ b) :
    (s.put a u).put b v = (s.put b v).put a u := by
  cases s
  simp only [Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.mk.injEq, true_and, and_true]
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_set]
  by_cases differentA : a.toNat = i <;> by_cases differentB : b.toNat = i <;> simp_all
  exact (same (BitVec.eq_of_toNat_eq (differentA.trans differentB.symm))).elim

set_option maxRecDepth 8192 in
set_option maxHeartbeats 7000000 in
theorem readWord_execute (s : CPU) (dst base tmp : Reg) (off : Addr)
    (dstNZ : dst ≠ 0) (tmpNZ : tmp ≠ 0) (baseNZ : base ≠ 0)
    (dstBase : dst ≠ base) (tmpBase : tmp ≠ base) (different : dst ≠ tmp) :
    execute (readWord dst base tmp off) s =
      ((s.advance 74).put tmp ((s.mem.read8 (s.reg base + off)).zeroExtend 64)).put dst
        (s.mem.read64 (s.reg base + off)) := by
  change dst ≠ 0#5 at dstNZ
  change tmp ≠ 0#5 at tmpNZ
  change base ≠ 0#5 at baseNZ
  simp (config := {decide := true}) [execute, readWord, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Width.load, dstNZ, tmpNZ, baseNZ, advance_put, advance_more,
    Ne.symm dstBase, Ne.symm tmpBase, different, Ne.symm different, BitVec.add_assoc,
    BitVec.reduceAdd, BitVec.zeroExtend, Arm64.Memory.read64, littleEndianBytes, put_again,
    put_swap _ dst tmp _ _ different]

def loadedKey (s : CPU) : CPU :=
  let p := s.reg 10#5
  let k := readKeyWords s.mem p
  let a := (s.advance 296).put 12#5 k.low
  let b := (a.put 13#5 k.high).put 14#5 k.addLo
  (b.put 15#5 k.addHi).put 31#5 ((s.mem.read8 (p + 24#64)).zeroExtend 64)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6100000 in
theorem init_load (s : CPU) : execute initLoads s = loadedKey s := by
  have first (u : CPU) := readWord_execute u 12#5 10#5 31#5 0#64
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have second (u : CPU) := readWord_execute u 13#5 10#5 31#5 8#64
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have third (u : CPU) := readWord_execute u 14#5 10#5 31#5 16#64
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have last (u : CPU) := readWord_execute u 15#5 10#5 31#5 24#64
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [initLoads, execute_append, first, second, third, last]
  simp (config := {decide := true}) [loadedKey, readKeyWords, advance_put, advance_more, put_again,
    put_swap _ 31#5 12#5 _ _ (by decide), put_swap _ 31#5 13#5 _ _ (by decide),
    put_swap _ 31#5 14#5 _ _ (by decide), put_swap _ 31#5 15#5 _ _ (by decide)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 11000000 in
theorem init_execution (s : CPU) :
    let out := execute initProgram s
    out.pc = (s.reg 1#5 &&& ~~~(1#64)) ∧
    out.mem = initStateMemory s.mem (s.reg 11#5) (readKeyWords s.mem (s.reg 10#5)) := by
  simp only [initProgram, initBody, execute_append, init_load]
  simp (config := {decide := true}) [initSuffix, initStores, initClamp, loadedKey, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Width.store, initStateMemory, Crypto.HMACSHA256.ARM64.writeWords, initWord,
    clampLow, clampHigh, lowMask, highMask, BitVec.add_comm]

private theorem init_suffix_status (s : CPU) : (execute initSuffix s).reg 10#5 = 0#64 := by
  simp (config := {decide := true}) [initSuffix, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put]

theorem init_status (s : CPU) : (execute initProgram s).reg 10#5 = 0#64 := by
  rw [initProgram, execute_append]
  exact init_suffix_status _

private def destination : Op → Reg
  | .core (.core (.scalar ⟨.load _ r _ _, _⟩)) => r
  | .core (.core (.scalar ⟨.addi r _ _, _⟩)) => r
  | .core (.core (.scalar ⟨.slli r _ _, _⟩)) => r
  | .core (.core (.scalar ⟨.srli r _ _, _⟩)) => r
  | .core (.core (.scalar ⟨.and r _ _, _⟩)) => r
  | .core (.core (.scalar ⟨.or r _ _, _⟩)) => r
  | .core (.core (.scalar ⟨.add r _ _, _⟩)) => r
  | _ => 0#5

private def initInstruction : Op → Bool
  | .core (.core (.scalar instr)) =>
    match instr.op with
    | .load .. | .addi .. | .slli .. | .srli .. | .and .. | .or .. | .add .. | .store .. | .ret => true
    | _ => false
  | _ => false

private theorem step_preserves (op : Op) (s : CPU) (r : Reg)
    (allowed : initInstruction op = true) (other : destination op ≠ r) : (op.step s).reg r = s.reg r := by
  cases op with
  | core chacha =>
    cases chacha with
    | core hmac =>
      cases hmac with
      | scalar ins =>
        obtain ⟨work, len⟩ := ins
        cases work <;> simp_all [initInstruction, destination, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
          Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step]
        all_goals first | rfl | (split <;> first | (subst r <;> rfl) | rw [if_neg (Ne.symm other)])
      | _ => simp [initInstruction] at allowed
    | _ => simp [initInstruction] at allowed
  | _ => simp [initInstruction] at allowed

private theorem execute_preserves (code : List Op) (s : CPU) (r : Reg)
    (allowed : code.all initInstruction = true) (other : ∀ i ∈ code, destination i ≠ r) :
    (execute code s).reg r = s.reg r := by
  induction code generalizing s with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at allowed
    change (execute rest (i.step s)).reg r = s.reg r
    rw [ih _ allowed.2 (fun op hit => other op (List.mem_cons_of_mem _ hit))]
    exact step_preserves i s r allowed.1 (other i (by simp))

theorem init_registers (s : CPU) (r : Reg) (nonzero : r ≠ 0#5)
    (h5 : r ≠ 5#5) (h10 : r ≠ 10#5) (h12 : r ≠ 12#5) (h13 : r ≠ 13#5) (h14 : r ≠ 14#5)
    (h15 : r ≠ 15#5) (h31 : r ≠ 31#5) : (execute initProgram s).reg r = s.reg r := by
  have allowed : initProgram.all initInstruction = true := by decide +kernel
  have targets : (initProgram.map destination).all (fun d => [0#5, 5#5, 10#5, 12#5, 13#5, 14#5, 15#5, 31#5].contains d) = true := by
    decide +kernel
  apply execute_preserves _ _ _ allowed
  intro op present same
  have target := List.all_eq_true.mp targets (destination op) (List.mem_map_of_mem (f := destination) present)
  rw [same] at target
  simp [List.contains_iff_mem, nonzero, h5, h10, h12, h13, h14, h15, h31] at target

end Crypto.Poly1305.RISCV64
