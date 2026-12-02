import Proofs.AES128CTR.ARM64CTREntry
import Proofs.Poly1305.ARM64Replay

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.Poly1305.ARM64 (Replay callerEnter callerLeave checkStraightLine checkStraightLine_permitted routineImage
  fragment_replay run_append)

def emptyXorPrefix : List Arm64.Instr :=
  callerEnter ctrXorLocals ++ xorArguments ++ loadCounterCode ++ [ctrExhausted]

def emptyXorPath : List Arm64.Instr := emptyXorPrefix ++ callerLeave ctrXorLocals

set_option maxRecDepth 8192 in
theorem empty_xor_path_bound :
    checkStraightLine (routineImage ctrXorInstructions) 0 emptyXorPrefix = true ∧
      checkStraightLine (routineImage ctrXorInstructions) 0xd8 (callerLeave ctrXorLocals) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem empty_xor_replay (base : BitVec 64) (s : Arm64.State) (access : CtrXorEntryAccess s)
    (savedRead : ∀ i : Fin 12, s.mem.canRead (savedFrame s + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (empty : s.readReg64 .x4 = 0#64) (pc : s.pc = base) (live : s.status = .Running)
    (loaded : ((routineImage ctrXorInstructions) base).CodeLoaded s.mem) :
    ∃ seen : List InstructionObservation,
      Replay ((routineImage ctrXorInstructions) base) s emptyXorPath seen (executeEmptyXor s) := by
  let branched := runDecoded [ctrExhausted] (ctrXorEntry s)
  have prefixEffect : runDecoded emptyXorPrefix s = branched := by
    unfold emptyXorPrefix branched ctrXorEntry
    simp only [run_append]
  have branchLive : branched.status = .Running := by
    have result := exhausted_effect (ctrXorEntry s)
    change branched = _ at result
    rw [result]
    exact (ctr_xor_entry_effect s access).2.2.2.2.2.2.2.2.1.trans live
  obtain ⟨front, ranFront⟩ := fragment_replay empty_xor_path_bound.1
    (by simpa using pc) loaded (by rw [prefixEffect]; exact branchLive)
  rw [prefixEffect] at ranFront
  have loadedAfter := ranFront.keeps_code (checkStraightLine_permitted empty_xor_path_bound.1) loaded
  obtain ⟨branchPC, _, _, finalStatus, _, _, _⟩ := empty_xor_effect s access savedRead empty
  have whereNext : branched.pc = base + BitVec.ofNat 64 0xd8 := branchPC.trans (congrArg (· + 0xd8#64) pc)
  have finalLive : (runDecoded (callerLeave ctrXorLocals) branched).status = .Running := finalStatus.trans live
  obtain ⟨back, ranBack⟩ := fragment_replay empty_xor_path_bound.2 whereNext loadedAfter finalLive
  exact ⟨front ++ back, ranFront.append ranBack⟩

end Crypto.AES128CTR.ARM64
