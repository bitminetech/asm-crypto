import Proofs.KzgChallenge.ARMMemory

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

namespace Crypto.Kzg.Challenge.ARM64.Accelerated
open Crypto.Baseline Crypto.ARM64.SHA
open Crypto.ARM64.Imported (canRead_write8 canRead_write64)
private theorem simd_load_mem (size : Arm64.SimdMemSize) (m : Arm64.Memory) (n : Nat)
    (r : BitVec 5) (addr : BitVec 64) (s : Arm64.State) :
    (Arm64.simdLoadRegs size m n r addr s).mem = s.mem := by
  induction n generalizing r addr s with
  | zero => rfl
  | succ n ih =>
    simp only [Arm64.simdLoadRegs, ih]
    rfl

@[local simp] private theorem setMem_simd_result (s : Arm64.State) (m : Arm64.Memory) (d : BitVec 5)
    (r : Except String (BitVec 128)) :
    Arm64.applySimdResult (s.setMem m) d r = (Arm64.applySimdResult s d r).setMem m := by
  cases r <;> rfl

@[local simp] private theorem setMem_simd_sat_result (s : Arm64.State) (m : Arm64.Memory) (d : BitVec 5)
    (r : Except String (BitVec 128)) (flags : Option (BitVec 32)) :
    Arm64.applySimdSatResult (s.setMem m) d r flags =
      (Arm64.applySimdSatResult s d r flags).setMem m := by
  cases r <;> cases flags <;> rfl

@[local simp] private theorem setMem_readV (s : Arm64.State) (m : Arm64.Memory) (r : BitVec 5) :
    (s.setMem m).readVReg128 r = s.readVReg128 r := rfl

set_option maxRecDepth 16384 in
private theorem pure_simd_setMem (i : Arm64.Instr) (pure_ : isSimdPure i = true)
    (s : Arm64.State) (m : Arm64.Memory) :
    Arm64.execInstWithSvc Arm64.noSyscalls i (s.setMem m) =
      (Arm64.execInstWithSvc Arm64.noSyscalls i s).setMem m := by
  cases i <;> simp only [isSimdPure, Bool.false_eq_true] at pure_
  case cryptoSha2Reg => exact setMem_simd_result _ _ _ _
  case cryptoSha3Reg => exact setMem_simd_result _ _ _ _
  case simdThreeSame q u size rm opcode rn rd =>
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at pure_
    obtain ⟨⟨⟨hq,hu⟩,hs⟩,h⟩ := pure_
    have hu' : u = false := by cases u <;> simp_all
    subst q u size
    rcases h with h | h
    · subst opcode; rfl
    · subst opcode; rfl
  case simdTwoRegMisc q u size opcode rn rd =>
    simp only [Bool.and_eq_true, beq_iff_eq] at pure_
    obtain ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩ := pure_
    rfl

private theorem pure_simd_memory (i : Arm64.Instr) (pure_ : isSimdPure i = true) (s : Arm64.State) :
    (Arm64.execInstWithSvc Arm64.noSyscalls i s).mem = s.mem := by
  have h := congrArg Arm64.State.mem (pure_simd_setMem i pure_ s s.mem)
  simpa only [Crypto.ARM64.Imported.locality_setMem_self, Crypto.ARM64.Imported.locality_mem_setMem] using h

set_option maxRecDepth 16384 in
private theorem local_eval (base : BitVec 64) (i : Arm64.Instr) (s : Arm64.State)
    (local_ : localInstruction i = true) :
    (program base).evalInst i s = Arm64.execInstWithSvc Arm64.noSyscalls i s := by
  cases i <;> simp only [localInstruction, isSimdPure, Bool.false_eq_true] at local_
  all_goals rfl


private theorem store_read (size : Arm64.SimdMemSize) (read : BitVec 5 → BitVec 128)
    (n : Nat) (dest : BitVec 5) (addr p : Address) (m : Arm64.Memory) (ok : m.canRead p 1 = true) :
    (Arm64.simdStoreRegs size read n dest addr m).canRead p 1 = true := by
  induction n generalizing dest addr m with
  | zero => exact ok
  | succ n ih =>
    rw [Arm64.simdStoreRegs]
    apply ih
    cases size <;> simp only [Arm64.Memory.writeSimdSized, Arm64.Memory.write128, Arm64.Memory.write16]
    all_goals repeat' first | exact ok | apply canRead_write64 | apply canRead_write8

private theorem read_step (i : Arm64.Instr) (admitted : localInstruction i = true)
    (s : Arm64.State) (p : Address) (ok : s.mem.canRead p 1 = true) :
    (Arm64.execInstWithSvc Arm64.noSyscalls i s).mem.canRead p 1 = true := by
  by_cases pureOp : isSimdPure i = true
  · rw [pure_simd_memory i pureOp s]
    exact ok
  cases i <;> simp only [localInstruction, Bool.false_eq_true, isSimdPure, not_true_eq_false] at admitted pureOp
  case neg.simdLdSt1Multi load q sz n r post rm dest =>
    simp only [Arm64.execInstWithSvc]
    repeat' split
    all_goals simp only [Arm64.State.advancePC, Arm64.State.setStatus, Arm64.State.setMem,
      Arm64.State.writeReg64, simd_load_mem]
    all_goals first | exact ok | exact store_read _ _ _ _ _ _ _ ok
  all_goals first | exact permitted_read _ rfl s p 1 ok | exact False.elim (pureOp admitted)

theorem grants {base : Address} {s t : Arm64.State} {events : List Event} {done : Bool}
    (run : ObservedSteps base s t events done) (p : Address) :
    t.mem.perm p = s.mem.perm p ∧ (s.mem.canRead p 1 = true → t.mem.canRead p 1 = true) := by
  induction run with
  | done => exact ⟨rfl, id⟩
  | @step s out i trace returned live fetch form next tail ih =>
    rw [local_eval base i s form] at ih
    exact ⟨ih.1.trans (instruction_preserves_permissions i form s p), fun read => ih.2 (read_step i form s p read)⟩
  | @ret s i running fetch form returned =>
    rw [local_eval base i s form]
    exact ⟨instruction_preserves_permissions i form s p, read_step i form s p⟩

#print axioms grants

end Crypto.Kzg.Challenge.ARM64.Accelerated
