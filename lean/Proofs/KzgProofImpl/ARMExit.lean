import Proofs.KzgG1Lincomb.ARMRestore
import Proofs.KzgProofImpl.ARMFrame

namespace Crypto.Kzg.ProofImpl.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (run_append)
set_option maxRecDepth 23000
set_option maxHeartbeats 2800000

variable {s t u : State} {r : Request} {i : Nat}

open Crypto.Kzg.BatchInverse (Stack load_same)
open Crypto.HMACSHA256.ARM64 (writeWords_word)
open Crypto.Kzg.G1Lincomb (FrameFit)
open Crypto.Kzg.G1Lincomb.ARM64 (RestoredFrame finish_effect)

variable {origin : State}

def savedMemory (s : State) := Crypto.HMACSHA256.ARM64.frameMem s 96#64

theorem same_leave : leave = G1Lincomb.ARM64.leave := by decide +kernel

def exitState (s : State) := runDecoded leave s

def Saved (origin s : State) := ∀ p, (layoutAt origin).savedArea.Contains p →
  s.mem.cells p = (savedMemory origin).cells p

theorem save_valid (good : FrameFit (layoutAt origin)) : (layoutAt origin).savedArea.Valid :=
  good.extent _ _ (by change 1520+96 ≤ 1616; decide)

open Crypto.HMACSHA256.ARM64 (frameMem savedRegister decodedEvents)
open Crypto.ARM64.Linked (LinkedExecution)

theorem Saved.word (h : Saved origin s) (good : FrameFit (layoutAt origin)) (i : Fin 12) :
    s.mem.read64 (origin.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) = origin.readReg64 (savedRegister i.val) := by
  have fits : 8 * i.val + 8 ≤ (layoutAt origin).savedArea.bytes := by
    change 8 * i.val + 8 ≤ 96
    have := i.isLt
    omega
  have start : (layoutAt origin).savedArea.base = origin.sp - 96#64 := by rw [good.saved_eq];rfl
  have eq := load_same _ (save_valid good) _ fits h
  rw [start] at eq
  rw [eq,savedMemory,frameMem]
  exact writeWords_word _ _ _ 12 _ i.isLt (by decide)

theorem exit_effect (h : Saved origin s) (good : FrameFit (layoutAt origin))
    (sp : s.sp = (layoutAt origin).low) (align : origin.spAligned = true) (live : s.status = .Running)
    (read : ∀ i : Fin 12, s.mem.canRead (origin.sp-96#64+BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    RestoredFrame origin s := by
  apply finish_effect
  · exact sp
  · exact align
  · exact live
  · exact read
  · exact h.word good

#print axioms exit_effect
end Crypto.Kzg.ProofImpl.ARM64
