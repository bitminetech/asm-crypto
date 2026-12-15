import Proofs.BlsKeyCacheFill.RISCVRestore
import Proofs.BlsKeyCacheFill.RISCVEntryPath

namespace Crypto.BlsKeyCacheFill.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (execute)
set_option maxRecDepth 23000
set_option maxHeartbeats 2800000

variable {s t u : CPU} {r : Request} {i : Nat}

open Crypto.BlsEthAggregatePubkeys (Stack)
open Crypto.BlsG1Uncompress.ARM64 (word_of_same_cells)
open Crypto.HMACSHA256.ARM64 (writeWords_word)
variable {origin : CPU} {base : Word}

def zeroed (s : CPU) := execute success s
def exitState (s : CPU) := execute restore s

def Saved (origin s : CPU) := ∀ p, (layoutAt origin).savedArea.Contains p →
  s.mem.cells p = (savedMemory origin).cells p

theorem save_valid (good : (layoutAt origin).Good) : (layoutAt origin).savedArea.Valid :=
  good.extent _ _ (by change 2912+112 ≤ 3024;decide)

open Crypto.HMACSHA256.RISCV64 (frameSlot frameSlots)
open Crypto.Poly1305.RISCV64 (frameSlotAddress)
open Crypto.RISCV64 (Access)
open Crypto.RISCV64.Linked (Loaded Replay fragment_replay)
open Crypto.X25519.Invert.RISCV64 (scalar Op DataGrants observations)

theorem success_bytes : success = [scalar (.addi 10 0 0) 2] := by decide +kernel

theorem zero_effect (s : CPU) :
    zeroed s = (s.advance 2).put 10#5 0#64 := by
  simp (config := {decide := true}) [zeroed,success_bytes,execute,Op.step,scalar,
    Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,CPU.reg]

theorem zero_status (s : CPU) : (zeroed s).reg 10#5 = 0#64 := by
  simp (config := {decide := true}) [zero_effect,CPU.put,CPU.reg]

theorem exit_eq (s : CPU) : exitState s = execute leaveFrame (zeroed s) := by
  simp only [exitState,restore_split,zeroed,execute,List.foldl_append]

theorem Saved.word (h : Saved origin s) (good : (layoutAt origin).Good) (i : Fin 13) :
    s.mem.read64 (origin.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * i.val)) = origin.reg (frameSlot i.val).register := by
  have fits : 8 * i.val + 8 ≤ (layoutAt origin).savedArea.bytes := by
    change 8 * i.val + 8 ≤ 112
    have := i.isLt
    omega
  have start : (layoutAt origin).savedArea.base = origin.reg 2#5 - 112#64 := by rw [good.saved_eq];rfl
  have eq := word_of_same_cells _ (save_valid good) _ fits h
  rw [start] at eq
  rw [eq,savedMemory,(save_effect origin).memory]
  exact writeWords_word _ _ _ 13 _ i.isLt (by decide)

theorem exit_effect (h : Saved origin s) (good : (layoutAt origin).Good)
    (sp : s.reg 2#5 = (layoutAt origin).low)
    (align : origin.reg 1#5 &&& ~~~(1#64) = origin.reg 1#5) :
    Restored origin (zeroed s) (exitState s) := by
  rw [exit_eq]
  apply restore_effect
  · simpa (config := {decide := true}) [zero_effect,CPU.put,CPU.advance,CPU.reg,layoutAt,Stack.low] using sp
  · exact align
  · rw [zero_effect];exact h.word good

theorem exit_path (entry s : CPU) (site : s.pc = entry.pc+218#64)
    (code : Loaded (imagesAt entry) s.mem) (exec : Executable entry s)
    (read : ∀ slot ∈ frameSlots, (Access.read (frameSlotAddress 144 (zeroed s) slot) .double).permitted
      (zeroed s).mem = true) :
    Replay (imagesAt entry) s (observations restore s) (exitState s) := by
  refine fragment_replay (fragments entry).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 site code exec ?_
  rw [restore_split,grants_append]
  exact ⟨by rw [success_bytes];exact ⟨rfl,trivial⟩,restore_grants _ read⟩

end Crypto.BlsKeyCacheFill.RISCV64
