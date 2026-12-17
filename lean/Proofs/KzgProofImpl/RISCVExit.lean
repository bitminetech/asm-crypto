import Proofs.KzgG1Lincomb.RISCVRestore
import Proofs.KzgG1Lincomb.RISCVSave
import Proofs.KzgProofImpl.RISCVFrame

namespace Crypto.Kzg.ProofImpl.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (execute)
set_option maxRecDepth 23000
set_option maxHeartbeats 2800000

variable {s t u : CPU} {r : Request} {i : Nat}

open Crypto.Kzg.BatchInverse (Stack load_same)
open Crypto.HMACSHA256.ARM64 (writeWords_word)
open Crypto.Kzg.G1Lincomb (FrameFit)
open Crypto.Kzg.G1Lincomb.RISCV64 (saved save_effect Restored restore_effect)

variable {origin : CPU}



def savedMemory (s : CPU) := (saved s).mem

theorem same_leave : leave = G1Lincomb.RISCV64.leave := by decide +kernel

def exitState (s : CPU) := execute leave s

def Saved (origin s : CPU) := ∀ p, (layoutAt origin).savedArea.Contains p →
  s.mem.cells p = (savedMemory origin).cells p

theorem save_valid (good : FrameFit (layoutAt origin)) : (layoutAt origin).savedArea.Valid :=
  good.extent _ _ (by change 1616+112 ≤ 1728; decide)

open Crypto.HMACSHA256.RISCV64 (frameSlot frameSlots)
open Crypto.Poly1305.RISCV64 (frameSlotAddress)
open Crypto.RISCV64 (Access)
open Crypto.RISCV64.Linked (Loaded Replay fragment_replay)
open Crypto.X25519.Invert.RISCV64 (scalar Op DataGrants observations)

theorem Saved.word (h : Saved origin s) (good : FrameFit (layoutAt origin)) (i : Fin 13) :
    s.mem.read64 (origin.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * i.val)) = origin.reg (frameSlot i.val).register := by
  have fits : 8 * i.val + 8 ≤ (layoutAt origin).savedArea.bytes := by
    change 8 * i.val + 8 ≤ 112
    have := i.isLt
    omega
  have start : (layoutAt origin).savedArea.base = origin.reg 2#5 - 112#64 := by rw [good.saved_eq];rfl
  have eq := load_same _ (save_valid good) _ fits h
  rw [start] at eq
  rw [eq,savedMemory,(save_effect origin).memory]
  exact writeWords_word _ _ _ 13 _ i.isLt (by decide)

theorem exit_effect (h : Saved origin s) (good : FrameFit (layoutAt origin))
    (sp : s.reg 2#5 = (layoutAt origin).low)
    (align : origin.reg 1#5 &&& ~~~(1#64) = origin.reg 1#5) :
    Restored origin s (exitState s) := by
  rw [exitState,same_leave]
  apply restore_effect
  · exact sp
  · exact align
  · exact h.word good

#print axioms exit_effect
end Crypto.Kzg.ProofImpl.RISCV64
