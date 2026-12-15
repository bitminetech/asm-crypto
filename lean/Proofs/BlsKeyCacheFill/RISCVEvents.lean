import Proofs.BlsKeyCacheFill.RISCVEntryPath
import Proofs.BlsG1Mul.RISCVStandardCopyTrace

namespace Crypto.BlsKeyCacheFill.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (execute)
set_option maxRecDepth 23000
set_option maxHeartbeats 2800000

variable {s t u : CPU} {r : Request} {i : Nat}

open Crypto.RISCV64 (Access)
open Crypto.X25519.Invert.RISCV64 (Op scalar observations)
open Crypto.BlsG1Mul.Standard.RISCV64 (roundCopy copyPrefix copy_public)
set_option maxHeartbeats 1000000

theorem block_public (xy : Bool) {s t : CPU} (pc : s.pc = t.pc)
    (dst : s.reg 30#5 = t.reg 30#5) (src : s.reg 29#5 = t.reg 29#5)
    (countS : s.reg 7#5 = BitVec.ofNat 64 (limbs xy)) (countT : t.reg 7#5 = BitVec.ofNat 64 (limbs xy))
    (n : Nat) (bound : n ≤ limbs xy) : blockTrace s n = blockTrace t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ps := copy_prefix_registers xy s countS n (by omega)
    have pt := copy_prefix_registers xy t countT n (by omega)
    have samepc : (copyPrefix s n).pc = (copyPrefix t n).pc := by rw [ps.pc, pt.pc, pc]
    have samedst := ps.dest.trans (congrArg (fun p => p + BitVec.ofNat 64 (8 * n)) dst |>.trans pt.dest.symm)
    have samesrc := ps.source.trans (congrArg (fun p => p + BitVec.ofNat 64 (8 * n)) src |>.trans pt.source.symm)
    change blockTrace s n ++ observations roundCopy (copyPrefix s n) =
      blockTrace t n ++ observations roundCopy (copyPrefix t n)
    rw [ih (by omega), copy_public samepc samedst samesrc]


theorem ops_length (ops : List Op) (s : CPU) : (observations ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih => simp only [observations,List.length_cons,ih]

theorem block_length (s : CPU) (n : Nat) : (blockTrace s n).length = 6*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [blockTrace,List.length_append,ops_length,ih,Nat.mul_succ,show roundCopy.length = 6 by decide +kernel]

theorem obs_append (a b : List Op) (s : CPU) :
    observations (a ++ b) s = observations a s ++ observations b (execute a s) := by
  induction a generalizing s with
  | nil => simp [observations,execute]
  | cons op tail ih =>
    simp only [List.cons_append,observations,List.cons.injEq,true_and]
    rw [ih]
    rfl

theorem compareStart_public (pc : s.pc = t.pc) :
    observations compareStart s = observations compareStart t := by
  rw [compare_bytes.1]
  simp (config := {decide := true}) [
    observations,Op.accesses,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,CPU.reg,CPU.write,pc]

theorem compareWord_public (pc : s.pc = t.pc) (a29 : s.reg 29#5 = t.reg 29#5) (a30 : s.reg 30#5 = t.reg 30#5) :
    observations compareWord s = observations compareWord t := by
  rw [compare_bytes.2.1]
  have r29 : s.regs[29] = t.regs[29] := a29
  have r30 : s.regs[30] = t.regs[30] := a30
  simp (config := {decide := true}) [
    observations,Op.accesses,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,CPU.reg,CPU.write,r29,r30,pc]

theorem compareEnd_public (pc : s.pc = t.pc) :
    observations compareEnd s = observations compareEnd t := by
  rw [compare_bytes.2.2]
  simp (config := {decide := true}) [
    observations,Op.accesses,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,CPU.reg,CPU.write,pc]

theorem addresses_public (pc : s.pc = t.pc) (a19 : s.reg 19#5 = t.reg 19#5) :
    observations addresses s = observations addresses t := by
  have r19 : s.regs[19] = t.regs[19] := a19
  simp (config := {decide := true}) [addresses,
    observations,Op.accesses,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,CPU.reg,CPU.write,r19,pc]

theorem statusGate_public (pc : s.pc = t.pc) (a26 : s.reg 26#5 = t.reg 26#5) :
    observations statusGate s = observations statusGate t := by
  have r26 : s.regs[26] = t.regs[26] := a26
  simp (config := {decide := true}) [statusGate,
    observations,Op.accesses,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,CPU.reg,CPU.write,r26,pc]

theorem keyStart_public (pc : s.pc = t.pc) :
    observations keyStart s = observations keyStart t := by
  rw [copy_bytes.1]
  simp (config := {decide := true}) [
    observations,Op.accesses,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,CPU.reg,CPU.write,pc]

theorem pointStart_public (pc : s.pc = t.pc) :
    observations pointStart s = observations pointStart t := by
  rw [copy_bytes.2.2.1]
  simp (config := {decide := true}) [
    observations,Op.accesses,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,CPU.reg,CPU.write,pc]

theorem branch_public (pc : s.pc = t.pc) :
    observations branch s = observations branch t := by
  rw [store_bytes.1]
  simp (config := {decide := true}) [
    observations,Op.accesses,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,CPU.reg,CPU.write,pc]

theorem validEntry_public (pc : s.pc = t.pc) (a26 : s.reg 26#5 = t.reg 26#5) :
    observations validEntry s = observations validEntry t := by
  rw [store_bytes.2.1]
  have r26 : s.regs[26] = t.regs[26] := a26
  simp (config := {decide := true}) [storeStatus,
    observations,Op.accesses,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,CPU.reg,CPU.write,r26,pc]

theorem invalidEntry_public (pc : s.pc = t.pc) (a26 : s.reg 26#5 = t.reg 26#5) :
    observations invalidEntry s = observations invalidEntry t := by
  rw [store_bytes.2.2.1]
  have r26 : s.regs[26] = t.regs[26] := a26
  simp (config := {decide := true}) [storeStatus,
    observations,Op.accesses,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,CPU.reg,CPU.write,r26,pc]

theorem iterate_public (pc : s.pc = t.pc) :
    observations iterate s = observations iterate t := by
  rw [store_bytes.2.2.2]
  simp (config := {decide := true}) [
    observations,Op.accesses,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,CPU.reg,CPU.write,pc]

theorem validateArgs_public (pc : s.pc = t.pc) :
    observations validateArgs s = observations validateArgs t := by
  rw [validateArgs_bytes]
  simp (config := {decide := true}) [
    observations,Op.accesses,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,CPU.reg,CPU.write,pc]

theorem checkEnd_public (pc : s.pc = t.pc) :
    observations checkEnd s = observations checkEnd t := by
  rw [bounds_bytes.2.2]
  simp (config := {decide := true}) [
    observations,Op.accesses,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,CPU.reg,CPU.write,pc]

theorem compareCount_public (pc : s.pc = t.pc) :
    observations compareCount s = observations compareCount t := by
  rw [bounds_bytes.1]
  simp (config := {decide := true}) [
    observations,Op.accesses,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,CPU.reg,CPU.write,pc]

theorem clipEnd_public (pc : s.pc = t.pc) :
    observations clipEnd s = observations clipEnd t := by
  rw [bounds_bytes.2.1]
  simp (config := {decide := true}) [
    observations,Op.accesses,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,CPU.reg,CPU.write,pc]

theorem sumGate_public (pc : s.pc = t.pc) :
    observations sumGate s = observations sumGate t := by
  simp (config := {decide := true}) [sumGate,
    observations,Op.accesses,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,CPU.reg,CPU.write,pc]

theorem pointers_public (pc : s.pc = t.pc) (a11 : s.reg 11#5 = t.reg 11#5) (a12 : s.reg 12#5 = t.reg 12#5) (a13 : s.reg 13#5 = t.reg 13#5) :
    observations pointers s = observations pointers t := by
  have r11 : s.regs[11] = t.regs[11] := a11
  have r12 : s.regs[12] = t.regs[12] := a12
  have r13 : s.regs[13] = t.regs[13] := a13
  simp (config := {decide := true}) [pointers,
    observations,Op.accesses,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,CPU.reg,CPU.write,r11,r12,r13,pc]

theorem launch_public (pc : s.pc = t.pc) :
    launchTrace s = launchTrace t ∧ (launchTrace s).length = 3 := by
  have a := (prepare_effect s).2.2.1
  have b := (prepare_effect t).2.2.1
  have call (s t : CPU) (h : s.pc = t.pc) : Child.validate.events s = Child.validate.events t := by
    change [[Access.fetch s.pc 4]] = [[Access.fetch t.pc 4]]
    rw [h]
  rw [launchTrace,launchTrace,validateArgs_public pc,call (prepare s) (prepare t) (by rw [a,b,pc])]
  exact ⟨rfl,rfl⟩

end Crypto.BlsKeyCacheFill.RISCV64
