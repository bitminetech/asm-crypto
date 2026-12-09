import Proofs.BlsG1Double.ARMStandardSelect
import Proofs.BlsG1Double.SelectMemory

set_option autoImplicit false
set_option maxRecDepth 16000

namespace Crypto.BlsG1Double.Standard.ARM64

open Arm64 (State Instr)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canRead writeWords_canWrite)

structure SelectionRights (s : State) : Prop where
  sourceValid : (copiedRegion (original s) 18).Valid
  computedValid : (copiedRegion (computed s) 18).Valid
  outputValid : (copiedRegion (target s) 18).Valid
  aliases : target s = original s ∨
    (copiedRegion (target s) 18).Disjoint (copiedRegion (original s) 18)
  computedApart : (copiedRegion (target s) 18).Disjoint (copiedRegion (computed s) 18)
  sourceRead : ∀ i : Fin 18, s.mem.canRead (original s + BitVec.ofNat 64 (8*i.val)) 8 = true
  computedRead : ∀ i : Fin 18, s.mem.canRead (computed s + BitVec.ofNat 64 (8*i.val)) 8 = true
  outputWrite : ∀ i : Fin 18, s.mem.canWrite (target s + BitVec.ofNat 64 (8*i.val)) 8 = true

def pairs : Nat → List Instr
  | 0 => []
  | n+1 => pairs n ++ selectPair

theorem select_pairs : select = pairs 9 := rfl

structure Selected (s t : State) (n : Nat) : Prop where
  memory : t.mem = selectMemory s.mem (target s) (original s) (computed s) s.pstate.z (2*n)
  original : original t = original s + BitVec.ofNat 64 (16*n)
  computed : computed t = computed s + BitVec.ofNat 64 (16*n)
  target : target t = target s + BitVec.ofNat 64 (16*n)
  pc : t.pc = s.pc + BitVec.ofNat 64 (20*n)
  sp : t.sp = s.sp
  flag : t.pstate.z = s.pstate.z
  live : t.status = s.status

theorem selection (s : State) (grants : SelectionRights s) (n : Nat) (bound : n ≤ 9) :
    Selected s (runDecoded (pairs n) s) n := by
  induction n with
  | zero =>
    refine ⟨rfl, ?_, ?_, ?_, ?_, rfl, rfl, rfl⟩ <;> simp [pairs, runDecoded]
  | succ k ih =>
    let mid := runDecoded (pairs k) s
    have prior : Selected s mid k := ih (by omega)
    have low : 2*k < 18 := by omega
    have high : 2*k+1 < 18 := by omega
    have lowOff : 8*(2*k) = 16*k := by omega
    have highOff : 8*(2*k+1) = 16*k+8 := by omega
    have sourceRead (i : Fin 18) : mid.mem.canRead (original s + BitVec.ofNat 64 (8*i.val)) 8 = true := by
      rw [prior.memory, selectMemory]
      exact writeWords_canRead _ _ _ _ _ _ (grants.sourceRead i)
    have computedRead (i : Fin 18) : mid.mem.canRead (computed s + BitVec.ofNat 64 (8*i.val)) 8 = true := by
      rw [prior.memory, selectMemory]
      exact writeWords_canRead _ _ _ _ _ _ (grants.computedRead i)
    have outputWrite (i : Fin 18) : mid.mem.canWrite (target s + BitVec.ofNat 64 (8*i.val)) 8 = true := by
      rw [prior.memory, selectMemory, writeWords_canWrite]
      exact grants.outputWrite i
    have lo1 := sourceRead ⟨2*k, low⟩
    have hi1 := sourceRead ⟨2*k+1, high⟩
    have lo2 := computedRead ⟨2*k, low⟩
    have hi2 := computedRead ⟨2*k+1, high⟩
    have lo3 := outputWrite ⟨2*k, low⟩
    have hi3 := outputWrite ⟨2*k+1, high⟩
    simp only [lowOff, highOff, BitVec.ofNat_add, ← BitVec.add_assoc] at lo1 hi1 lo2 hi2 lo3 hi3
    have step := select_pair mid (prior.original.symm ▸ lo1) (prior.original.symm ▸ hi1)
      (prior.computed.symm ▸ lo2) (prior.computed.symm ▸ hi2)
      (prior.target.symm ▸ lo3) (prior.target.symm ▸ hi3)
    have word (i : Nat) (later : 2*k ≤ i) (fit : i < 18) :
        (if s.pstate.z then mid.mem.read64 (original s + BitVec.ofNat 64 (8*i))
          else mid.mem.read64 (computed s + BitVec.ofNat 64 (8*i))) =
          BlsG1Double.selectWord s.mem (original s) (computed s) s.pstate.z i := by
      rw [prior.memory, selectMemory]
      cases z : s.pstate.z
      · exact later_read _ _ _ _ _ _ _ grants.outputValid grants.computedValid (.inr grants.computedApart) later fit
      · exact later_read _ _ _ _ _ _ _ grants.outputValid grants.sourceValid grants.aliases later fit
    rw [pairs, run_append]
    refine ⟨?_, ?_, ?_, ?_, ?_, step.sp.trans prior.sp, step.flag.trans prior.flag, step.live.trans prior.live⟩
    · rw [step.memory, prior.target, selectedWord, selectedWord, prior.flag, prior.original, prior.computed]
      simp only [BitVec.add_zero, ← BitVec.ofNat_add, BitVec.add_assoc]
      rw [← lowOff, show 8*(2*k)+8 = 8*(2*k+1) by omega,
        word _ (by omega) low, word _ (by omega) high, prior.memory]
      unfold selectMemory
      rw [show 2*(k+1) = (2*k+1)+1 by omega, writeWords, writeWords]
    · rw [step.original, prior.original, BitVec.add_assoc]
      change _ + (BitVec.ofNat 64 (16*k) + BitVec.ofNat 64 16) = _
      rw [← BitVec.ofNat_add]
      congr 2
    · rw [step.computed, prior.computed, BitVec.add_assoc]
      change _ + (BitVec.ofNat 64 (16*k) + BitVec.ofNat 64 16) = _
      rw [← BitVec.ofNat_add]
      congr 2
    · rw [step.target, prior.target, BitVec.add_assoc]
      change _ + (BitVec.ofNat 64 (16*k) + BitVec.ofNat 64 16) = _
      rw [← BitVec.ofNat_add]
      congr 2
    · rw [step.pc, prior.pc, BitVec.add_assoc]
      change _ + (BitVec.ofNat 64 (20*k) + BitVec.ofNat 64 20) = _
      rw [← BitVec.ofNat_add]
      congr 2

end Crypto.BlsG1Double.Standard.ARM64
