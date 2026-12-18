import Proofs.BlsExpandMessageXmd.ARMEntry
import Proofs.BlsXmd.ARMFull

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000
namespace Crypto.BlsExpandMessageXmd.ARM64

open Arm64 (Reg State Instr Memory)
open Crypto.ARM64.Imported

open Crypto.BlsXmd hiding State
open Crypto.BlsXmd.ARM64 (outer addr Address fragment)
open Crypto.HMACSHA256.ARM64 (programAt decodedEvents saveCode restoreCode)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine checkStraightLine_permitted localInstruction)

open Crypto.Baseline
open Crypto.BlsXmd.ARM64 (Context Plan Part Input Stack Saved Plain ProfileABI ReadyCode Code
  Access Writes Same Holds Enter WorkerPost WorkerTrace WorkerPublic Return Schedule
  lengthRegion domainRegion programRegion vector_registers hashText Window)
open Crypto.HMACSHA256.ARM64 (frameEnterEvents frameReturnEvents restoreState savedRegister
  writeWords_canRead writeWords_word)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.BlsFp12Mul.ARM64 (code_view)
open Crypto.HMACSHA256 (stackRegion EncodedByteList BorrowedNative)
open Crypto.Reference (ByteList)
open EthLib.Cryptography.Bls.HashToCurve (oversizeDstPrefix)
open Crypto.Kzg.FrPow.ARM64 (modelStep modelEnvironment)
local notation "Machine" => Crypto.ARM64.CallFrame.State

variable {c : Context} {s t u : State} {log : List InstructionObservation}

abbrev wrapper (c : Context) := c.base+4320#64
def target (c : Context) := addr (wrapper c) 100

theorem link {code : List Instr}
    (run : Replay (programAt outer (wrapper c)) s code log t)
    (allowed : code.all localInstruction = true) : c.Local s log t :=
  replay_linked (imageAt := c.code) (routine := Part.wrapper) run allowed

theorem gate_plain (s : State) (p : Path) : Plain s (lastState s p) := by
  cases p <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem initial_plain (s : State) : Plain s (before s) :=
  Plain.trans (show Plain s (start s) from ⟨rfl,rfl,rfl,rfl⟩) (gate_plain _ _)

theorem Front.head (h : Front (wrapper c) s) : c.Local s (events s) (before s) := by
  apply link h.entry_replay
  rw [List.all_append,gate_allowed,checkStraightLine_permitted fragments.1];rfl

def jump : Instr := .bl (-4416#64)

def workerEntry (c : Context) (s : State) :=
  ((before s).writeReg64 .lr (target c)).setPC c.base

def callLog (s : State) := events s ++ [instructionObservation jump (before s)]

theorem Front.jump_pc (h : Front (wrapper c) s) (ok : route s = .expand) :
    execute jump (before s) = workerEntry c s := by
  have pc := (h.success ok).1
  change ((before s).writeReg64 .lr ((before s).pc+4#64)).setPC ((before s).pc+ -4416#64) = _
  unfold workerEntry target wrapper
  unfold wrapper at pc
  rw [pc,addr,addr]
  simp only [BitVec.add_assoc,show 4320#64+(96#64+ -4416#64) = 0#64 from rfl,BitVec.add_zero]
  rfl

theorem Front.call (h : Front (wrapper c) s) (ok : route s = .expand) :
    c.Local s (callLog s) (workerEntry c s) := by
  have pc := (h.success ok).1
  have loaded := h.head.keeps_code (show (c.code .wrapper).CodeLoaded s.mem from h.loaded)
  have fetch : (c.code .wrapper).fetch (before s).pc = some jump := by
    change (((programAt outer (wrapper c)).readWordOff
      ((before s).pc-wrapper c).toNat).bind Arm64.decode) = _
    rw [pc,addr,address_delta]
    exact fragments.2.2.2.2.2.2.1
  have mem := loaded_fetch_of_fetch loaded fetch
  have live : (before s).status = .Running := (gate_stable _ _).live.trans h.live
  have step : c.Local (before s) [instructionObservation jump (before s)] (workerEntry c s) :=
    (h.jump_pc ok) ▸ LinkedExecution.step (imageAt := c.code) (routine := Part.wrapper)
      (.call _) live fetch mem (.nil _ ((congrArg State.status (h.jump_pc ok)).trans live))
  exact h.head.append step

theorem finish (saved : Saved s t)
    (pc : t.pc = target c) (loaded : (c.code .wrapper).CodeLoaded t.mem)
    (live : t.status = .Running) :
    c.Local t (frameReturnEvents (target c) (s.sp-96#64) 96 (s.readReg64 .lr))
      (restoreState t 96) := by
  have check := fragments.2.2.2.2.2.2.2.1
  have run := saved.leave check pc loaded live
  rw [pc,saved.sp] at run
  exact link run (checkStraightLine_permitted check)

#print axioms link
#print axioms gate_plain
#print axioms initial_plain
#print axioms Front.head
#print axioms Front.jump_pc
#print axioms Front.call
#print axioms finish

end Crypto.BlsExpandMessageXmd.ARM64
