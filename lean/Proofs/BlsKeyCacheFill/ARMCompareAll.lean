import Proofs.BlsKeyCacheFill.ARMCompare

namespace Crypto.BlsKeyCacheFill.ARM64
open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (addImm run_append)
open Arm64 (State)
open Crypto.BlsFpNeg.ARM64 (readWords)
set_option maxRecDepth 18000
set_option maxHeartbeats 3200000

theorem Compared.stepPair {s t : State} {a b c n : Word} (h : Compared s t a b c n)
    (a₁ : s.mem.canRead a 8 = true) (a₂ : s.mem.canRead (a+8#64) 8 = true)
    (b₁ : s.mem.canRead b 8 = true) (b₂ : s.mem.canRead (b+8#64) 8 = true) :
    Compared s (runDecoded comparePair t) (a+16#64) (b+16#64) (compareTwo s.mem a b c) (n+24#64) := by
  have k := compare_pair t (by rw [h.memory,h.lhs];exact a₁) (by rw [h.memory,h.lhs];exact a₂)
    (by rw [h.memory,h.rhs];exact b₁) (by rw [h.memory,h.rhs];exact b₂)
  rw [h.lhs,h.rhs,h.diff,h.memory] at k
  exact ⟨by rw [k.pc,h.pc,BitVec.add_assoc],k.memory.trans h.memory,k.live.trans h.live,
    k.stack.trans h.stack,k.keys.trans h.keys,k.index.trans h.index,k.bound.trans h.bound,
    k.cache.trans h.cache,k.key.trans h.key,k.entry.trans h.entry,k.lhs,k.rhs,k.diff⟩

def HasKey (m : Arm64.Memory) (p : Word) := ∀ i : Nat, i < 6 →
  m.canRead (p+BitVec.ofNat 64 (8 * i)) 8 = true

def comparison := compareStart ++ comparePair ++ comparePair ++ comparePair

theorem compare_all (s : State) (a : HasKey s.mem (s.readReg64 .x24+8#64)) (b : HasKey s.mem (s.readReg64 .x23)) :
    Compared s (runDecoded comparison s) (s.readReg64 .x24+56#64) (s.readReg64 .x23+48#64)
      (compareAt s.mem (s.readReg64 .x24) (s.readReg64 .x23)) 84#64 := by
  simp only [comparison,run_append]
  have h0 := compare_initial s
  have h1 := h0.stepPair
    (by simpa [BitVec.add_assoc] using a 0 (by decide))
    (by simpa [BitVec.add_assoc] using a 1 (by decide))
    (by simpa [BitVec.add_assoc] using b 0 (by decide))
    (by simpa [BitVec.add_assoc] using b 1 (by decide))
  have h2 := h1.stepPair
    (by simpa [BitVec.add_assoc] using a 2 (by decide))
    (by simpa [BitVec.add_assoc] using a 3 (by decide))
    (by simpa [BitVec.add_assoc] using b 2 (by decide))
    (by simpa [BitVec.add_assoc] using b 3 (by decide))
  have h3 := h2.stepPair
    (by simpa [BitVec.add_assoc] using a 4 (by decide))
    (by simpa [BitVec.add_assoc] using a 5 (by decide))
    (by simpa [BitVec.add_assoc] using b 4 (by decide))
    (by simpa [BitVec.add_assoc] using b 5 (by decide))
  simpa [compareTwo,compareAt,difference,readWords,BitVec.add_assoc] using h3

theorem compare_end (s : State) :
    runDecoded compareEnd s =
      (s.setPState (Arm64.AddWithCarry64 (s.readReg64 .x15) (18446744073709551615#64) true).2).setPC
        (s.pc + if s.readReg64 .x15 = 0#64 then 124#64 else 8#64) := by
  have zero (x : BitVec 64) : (Arm64.AddWithCarry64 x (18446744073709551615#64) true).2.z = (x == 0#64) := by
    change ((Arm64.AddWithCarry64 x (18446744073709551615#64) true).1 == 0#64) = _
    exact congrArg (fun y => y == 0#64) ((addWithCarry64_sub x 0#64).trans (BitVec.sub_zero _))
  simp (config := {decide := true}) [compareEnd,runDecoded,Arm64.execInstWithSvc,Arm64.execAddSubImm,
    Arm64.evalAddSub,State.readReg,State.readReg64,State.writeReg,State.writeReg64,
    State.setPState,Arm64.RegFile.read,Arm64.RegFile.write,State.setPC,State.advancePC,
    Arm64.ConditionHolds,zero,BitVec.add_assoc]
  split <;> rfl

end Crypto.BlsKeyCacheFill.ARM64
