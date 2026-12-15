import Proofs.Secp256k1PointMul.RISCVBoundaryGrants
import Proofs.HMACSHA256.ARM64Memory

namespace Crypto.Secp256k1.PointMul.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute observations DataGrants dataGrants_append)
open Crypto.HMACSHA256.ARM64 (writeWords)

set_option maxRecDepth 15000
set_option maxHeartbeats 5000000

private def zeroWords (start n : Nat) : List Op :=
  (List.range n).map fun j => scalar (.store .double 0 2 (BitVec.ofNat 64 (start + 8*j))) 2

private theorem zeroWords_succ (start n : Nat) :
    zeroWords start (n + 1) = zeroWords start n ++
      [scalar (.store .double 0 2 (BitVec.ofNat 64 (start + 8*n))) 2] := by
  rw [zeroWords, List.range_succ, List.map_append]
  rfl

private theorem exec_append (one two : List Op) (s : CPU) :
    execute (one ++ two) s = execute two (execute one s) := by
  unfold execute
  exact List.foldl_append

private theorem zero_run (s : CPU) (start n : Nat) :
    let t := execute (zeroWords start n) s
    t.regs = s.regs ∧ t.pc = s.pc + BitVec.ofNat 64 (2*n) ∧
      t.mem = writeWords s.mem (s.reg 2#5 + BitVec.ofNat 64 start) (fun _ => 0#64) n := by
  induction n with
  | zero => exact ⟨rfl, by simp [zeroWords, execute], rfl⟩
  | succ n ih =>
    rw [zeroWords_succ, exec_append]
    let t := execute (zeroWords start n) s
    obtain ⟨registers, pc, memory⟩ := ih
    have stack : t.reg 2#5 = s.reg 2#5 := by simp only [t, Crypto.RISCV64.CPU.reg, registers]
    change t.regs = s.regs ∧ t.pc + 2#64 = _ ∧
      t.mem.write64 (t.reg 2#5 + BitVec.ofNat 64 (start + 8*n)) (t.reg 0#5) = _
    refine ⟨registers, ?_, ?_⟩
    · rw [pc, BitVec.add_assoc, Nat.mul_succ, BitVec.ofNat_add]
    · rw [show t.reg 0#5 = 0#64 from Crypto.RISCV64.reg_zero t, stack,
        show t.mem = _ from memory, BitVec.ofNat_add, ← BitVec.add_assoc]
      rfl

theorem zero_effect (s : CPU) (off : Nat) :
    let t := execute (zeroCoordinate off) s
    t.regs = s.regs ∧ t.pc = s.pc + 8#64 ∧
      t.mem = writeWords s.mem (s.reg 2#5 + BitVec.ofNat 64 off) (fun _ => 0#64) 4 :=
  zero_run s off 4

private theorem writeWords_write (m : Arm64.Memory) (base p : Addr) (word : Nat → Addr) (n : Nat) :
    (writeWords m base word n).canWrite p 8 = m.canWrite p 8 :=
  Crypto.HMACSHA256.ARM64.writeWords_canWrite _ _ _ _ _ _

private theorem zero_granted (s : CPU) (off n : Nat)
    (write : ∀ j < n, (Access.write (s.reg 2#5 + BitVec.ofNat 64 (off + 8*j)) .double).permitted s.mem = true) :
    DataGrants (zeroWords off n) s := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [zeroWords_succ, dataGrants_append]
    refine ⟨ih (fun j h => write j (by omega)), ?_⟩
    let t := execute (zeroWords off n) s
    obtain ⟨regs, _, mem⟩ := zero_run s off n
    have stack : t.reg 2#5 = s.reg 2#5 := by simp only [t, Crypto.RISCV64.CPU.reg, regs]
    have allowed := write n (by omega)
    have permit : (Access.write (t.reg 2#5 + BitVec.ofNat 64 (off + 8*n)) .double).permitted t.mem = true := by
      rw [stack, show t.mem = _ from mem]
      simp only [Access.permitted, Crypto.RISCV64.Width.bytes] at *
      rwa [writeWords_write]
    refine ⟨?_, trivial⟩
    change ((Access.write (t.reg 2#5 + BitVec.ofNat 64 (off + 8*n)) .double).permitted t.mem && true) = true
    rw [permit]
    rfl

theorem zero_grants (s : CPU) (off : Nat)
    (write : ∀ j < 4, (Access.write (s.reg 2#5 + BitVec.ofNat 64 (off + 8*j)) .double).permitted s.mem = true) :
    DataGrants (zeroCoordinate off) s :=
  zero_granted s off 4 write

theorem seed_effect (s : CPU) :
    execute seedIndex s = (s.advance 4).put 19#5 255#64 := by
  rfl

end Crypto.Secp256k1.PointMul.RISCV64
