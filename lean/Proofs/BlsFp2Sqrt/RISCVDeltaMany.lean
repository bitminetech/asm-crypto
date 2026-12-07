import Proofs.BlsFp2Sqrt.RISCVDeltaLoop
import Proofs.BlsG1Double.SelectMemory
import Proofs.BlsFp2Mul.ScalarMemory

namespace Crypto.BlsFp2Sqrt.RISCV64

open Crypto.RISCV64 (Addr CPU Reg Access)
open Crypto.AES128CTR.RISCV64 (runDecoded run_append run_keeps_register)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay)
open Crypto.Baseline (Region)
open Crypto.BlsFp2Sqrt (mask)
open Crypto.BlsFp2Mul (read_field_written)
open Crypto.BlsFpNeg.ARM64 (readWords writeWords nthWord)
open Crypto.BlsG1Double (later_read)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead writeWords_canWrite)

def deltaMany (s : CPU) : Nat → CPU
  | 0 => s
  | n+1 => deltaIteration (deltaMany s n)

def deltaWord (s : CPU) (real : Bool) (i : Nat) : Addr :=
  s.mem.read64 ((if real then s.reg 12 else s.reg 11) + BitVec.ofNat 64 (8 * i))

def deltaMemory (s : CPU) (real : Bool) (n : Nat) :=
  Crypto.HMACSHA256.ARM64.writeWords s.mem (s.reg 11) (deltaWord s real) n

def deltaSchedule (pc dst src : Addr) : Nat → List (List Access)
  | 0 => []
  | n+1 => deltaSchedule pc dst src n ++
    deltaEvents pc (dst+BitVec.ofNat 64 (8 * n)) (src+BitVec.ofNat 64 (8 * n))

structure DeltaRights (s : CPU) : Prop where
  src : (Crypto.BlsFp2Mul.fieldRegion (s.reg 12)).Valid
  dst : (Crypto.BlsFp2Mul.fieldRegion (s.reg 11)).Valid
  apart : (Crypto.BlsFp2Mul.fieldRegion (s.reg 11)).Disjoint (Crypto.BlsFp2Mul.fieldRegion (s.reg 12))
  readSrc : ∀ i : Fin 6, s.mem.canRead (s.reg 12 + BitVec.ofNat 64 (8 * Fin.val i)) 8 = true
  readDst : ∀ i : Fin 6, s.mem.canRead (s.reg 11 + BitVec.ofNat 64 (8 * Fin.val i)) 8 = true
  writeDst : ∀ i : Fin 6, s.mem.canWrite (s.reg 11 + BitVec.ofNat 64 (8 * Fin.val i)) 8 = true
  alignedSrc : (s.reg 12).toNat % 8 = 0
  alignedDst : (s.reg 11).toNat % 8 = 0

structure DeltaMany (s t : CPU) (real : Bool) (n : Nat) : Prop where
  memory : t.mem = deltaMemory s real n
  reads : t.reg 12 = s.reg 12 + BitVec.ofNat 64 (8 * n)
  writes : t.reg 11 = s.reg 11 + BitVec.ofNat 64 (8 * n)
  tag : t.reg 15 = mask real
  count : t.reg 13 = BitVec.ofNat 64 (6-n)
  pc : t.pc = if n = 6 then s.pc+20#64 else s.pc

private theorem next_delta_word (s : CPU) (real : Bool) {n : Nat} (rights : DeltaRights s) (fits : n < 6) :
    (deltaMemory s real n).read64 ((if real then s.reg 12 else s.reg 11) + BitVec.ofNat 64 (8 * n)) =
      deltaWord s real n := by
  unfold deltaMemory deltaWord
  cases real
  · exact later_read _ _ _ _ _ _ 6 rights.dst rights.dst (.inl rfl) (Nat.le_refl n) fits
  · exact later_read _ _ _ _ _ _ 6 rights.dst rights.src (.inr rights.apart) (Nat.le_refl n) fits

theorem delta_many (s : CPU) (real : Bool) (oldMask : s.reg 15 = mask real) (count : s.reg 13 = 6#64)
    (rights : DeltaRights s) (n : Nat) (small : n ≤ 6) : DeltaMany s (deltaMany s n) real n := by
  induction n with
  | zero => exact ⟨rfl, (BitVec.add_zero _).symm, (BitVec.add_zero _).symm, oldMask, count, rfl⟩
  | succ n ih =>
    let t := deltaMany s n
    have prev := ih (by omega)
    have before : t.reg 13 = BitVec.ofNat 64 ((6-(n+1))+1) := by
      have same : (6-n) = (6-(n+1))+1 := by omega
      rw [show t.reg 13 = _ from prev.count, same]
    have step := delta_iteration t real prev.tag (n := 6-(n+1)) (by omega) before
    change DeltaMany s (deltaIteration t) real (n+1)
    refine ⟨?_, ?_, ?_, step.mask.trans prev.tag, step.count, ?_⟩
    · have numer : (if real then t.mem.read64 (t.reg 12) else t.mem.read64 (t.reg 11)) = deltaWord s real n := by
        rw [prev.memory, prev.reads, prev.writes]
        have atChoice := next_delta_word s real rights (by omega : n < 6)
        cases real <;> exact atChoice
      rw [step.effect, numer, prev.memory, prev.writes]
      rfl
    · rw [step.src, prev.reads, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    · rw [step.dst, prev.writes, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    · rw [step.pc, prev.pc, if_neg (by omega : n ≠ 6)]
      by_cases h : n+1 = 6
      · rw [if_pos h, if_pos (by omega : 6 - (n+1) = 0)]
      · rw [if_neg h, if_neg (by omega : 6 - (n+1) ≠ 0)]

private theorem plus_aligned (p : Addr) (aligned : p.toNat % 8 = 0) (i : Nat) :
    (p + BitVec.ofNat 64 (8 * i)).toNat % 8 = 0 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),
    Nat.add_mod, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64)]
  omega

theorem delta_permissions {s t : CPU} {n : Nat} {real : Bool} (rights : DeltaRights s)
    (step : DeltaMany s t real n) (fits : n < 6) : DeltaGrant t := by
  have rs : t.mem.canRead (t.reg 12) 8 = true := by
    rw [step.memory, step.reads, deltaMemory]
    exact writeWords_canRead _ _ _ _ _ _ (rights.readSrc ⟨n, fits⟩)
  have rd : t.mem.canRead (t.reg 11) 8 = true := by
    rw [step.memory, step.writes, deltaMemory]
    exact writeWords_canRead _ _ _ _ _ _ (rights.readDst ⟨n, fits⟩)
  have wr : t.mem.canWrite (t.reg 11) 8 = true := by
    rw [step.memory, step.writes, deltaMemory, writeWords_canWrite]
    exact rights.writeDst ⟨n, fits⟩
  have src : (t.reg 12).toNat % 8 = 0 := by
    rw [step.reads]; exact plus_aligned _ rights.alignedSrc _
  have dst : (t.reg 11).toNat % 8 = 0 := by
    rw [step.writes]; exact plus_aligned _ rights.alignedDst _
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [Access.permitted, Crypto.RISCV64.Width.bytes, Bool.and_eq_true, beq_iff_eq]
  · exact ⟨dst, rd⟩
  · exact ⟨src, rs⟩
  · exact ⟨dst, wr⟩

theorem delta_many_linked {base : Addr} {c : Invocation base} {s : CPU} (ctx : Context c s) (real : Bool)
    (oldMask : s.reg 15 = mask real) (count : s.reg 13 = 6#64) (rights : DeltaRights s) (pc : s.pc = base+186#64)
    (n : Nat) (small : n ≤ 6) :
    Replay riscvInstructions base s (deltaSchedule s.pc (s.reg 11) (s.reg 12) n) (deltaMany s n) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    let t := deltaMany s n
    have front := ih (by omega)
    have progress := delta_many s real oldMask count rights n (by omega)
    have anchored : t.pc = s.pc := progress.pc.trans (if_neg (by omega))
    have step := delta_replay c (ctx.advance front) (delta_permissions rights progress (by omega)) (anchored.trans pc)
    rw [anchored, progress.writes, progress.reads] at step
    exact append_replays front step

theorem delta_value (s : CPU) (real : Bool) :
    readWords (deltaMemory s real 6) (s.reg 11) = readWords s.mem (if real then s.reg 12 else s.reg 11) := by
  have stored : deltaMemory s real 6 =
      writeWords s.mem (s.reg 11) (readWords s.mem (if real then s.reg 12 else s.reg 11)) := by
    unfold deltaMemory writeWords deltaWord
    simp (config := {decide := true}) [Crypto.HMACSHA256.ARM64.writeWords, nthWord, readWords]
  rw [stored]
  exact read_field_written _ _ _

theorem delta_keeps (s : CPU) (n : Nat) (r : Reg)
    (retained : ∀ op ∈ deltaPacket, op.registerTarget ≠ some r) : (deltaMany s n).reg r = s.reg r := by
  have step (t : CPU) : (deltaIteration t).reg r = t.reg r := by
    have keep := run_keeps_register deltaPacket t r retained
    rw [deltaPacket, run_append] at keep
    exact keep
  induction n with
  | zero => rfl
  | succ _ ih => exact (step _).trans ih

end Crypto.BlsFp2Sqrt.RISCV64
