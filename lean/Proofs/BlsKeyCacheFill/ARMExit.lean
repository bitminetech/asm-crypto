import Proofs.BlsKeyCacheFill.ARMRestore
import Proofs.BlsKeyCacheFill.ARMEntryPath

namespace Crypto.BlsKeyCacheFill.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (run_append)
set_option maxRecDepth 23000
set_option maxHeartbeats 2800000

variable {s t u : State} {r : Request} {i : Nat}

open Crypto.BlsEthAggregatePubkeys (Stack)
open Crypto.BlsG1Uncompress.ARM64 (word_of_same_cells)
open Crypto.HMACSHA256.ARM64 (writeWords_word)
variable {origin : State} {base : Word}

def zeroed (s : State) := runDecoded success s
def exitState (s : State) := runDecoded restore s

def Saved (origin s : State) := ∀ p, (layoutAt origin).savedArea.Contains p →
  s.mem.cells p = (savedMemory origin).cells p

theorem save_valid (good : (layoutAt origin).Good) : (layoutAt origin).savedArea.Valid :=
  good.extent _ _ (by change 2784+96 ≤ 2880;decide)

open Crypto.HMACSHA256.ARM64 (frameMem savedRegister decodedEvents)
open Crypto.ARM64.Linked (LinkedExecution)

theorem success_bytes : success = [.moveWide .W64 .MOVZ .x0 0 0] := by decide +kernel

theorem zero_effect (s : State) :
    zeroed s = (s.writeReg64 .x0 0#64).advancePC := by
  simp (config := {decide := true}) [zeroed,success_bytes,runDecoded,Arm64.execInstWithSvc,
    Arm64.execMoveWide,State.advancePC,State.writeReg,State.writeReg64]

theorem zero_status (s : State) : (zeroed s).readReg64 .x0 = 0#64 := by
  simp (config := {decide := true}) [zero_effect,State.advancePC,State.readReg64,
    State.writeReg64,Arm64.RegFile.read,Arm64.RegFile.write]

theorem exit_eq (s : State) : exitState s = returned (zeroed s) := by
  rw [exitState,restore_split,run_append];rfl

theorem Saved.word (h : Saved origin s) (good : (layoutAt origin).Good) (i : Fin 12) :
    s.mem.read64 (origin.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) = origin.readReg64 (savedRegister i.val) := by
  have fits : 8 * i.val + 8 ≤ (layoutAt origin).savedArea.bytes := by
    change 8 * i.val + 8 ≤ 96
    have := i.isLt
    omega
  have start : (layoutAt origin).savedArea.base = origin.sp - 96#64 := by rw [good.saved_eq];rfl
  have eq := word_of_same_cells _ (save_valid good) _ fits h
  rw [start] at eq
  rw [eq,savedMemory,frameMem]
  exact writeWords_word _ _ _ 12 _ i.isLt (by decide)

theorem exit_effect (h : Saved origin s) (good : (layoutAt origin).Good)
    (sp : s.sp = (layoutAt origin).low) (align : origin.spAligned = true) (live : s.status = .Running)
    (read : ∀ i : Fin 12, s.mem.canRead (origin.sp-96#64+BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    Returned origin (zeroed s) := by
  apply finish_effect
  · rw [zero_effect];exact sp
  · exact align
  · rw [zero_effect];exact live
  · rw [zero_effect];exact read
  · rw [zero_effect];exact h.word good

theorem exit_path (site : s.pc = base+328#64) (code : (wrapper base).CodeLoaded s.mem)
    (h : Returned origin (zeroed s)) :
    LinkedExecution (imageAt base) s (decodedEvents restore s) (exitState s) := by
  apply segment fragments.2.2.2.2.2.2.2.2.2.2.2.2 site code
  change (exitState s).status = _
  rw [exit_eq];exact h.live

end Crypto.BlsKeyCacheFill.ARM64
