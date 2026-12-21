import Proofs.KzgRecoverCellsAndKzgProofs.ARMZeroLoop

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Clear

open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open Blocks (Context Installed Path)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)

def code : Site → List Instr
  | .extended => [.addSubImm .W64 .ADD .x28 .x22 64 true,
    .logicalShift .W64 .ORR .x9 .xzr .x28 .LSL 0,.moveWide .W64 .MOVZ .x10 16384 0]
  | .coefficients => [.addSubImm .W64 .ADD .x27 .x22 192 true,
    .logicalShift .W64 .ORR .x9 .xzr .x27 .LSL 0,.moveWide .W64 .MOVZ .x10 16384 0]

def setupCheck (b : Site) :=
  checkStraightLine (Calls.program .recover) b.start (code b)

theorem setupLinked (b : Site) : setupCheck b = true := by
  cases b <;> decide +kernel

def SetupGrants (_c : Context) (b : Site) (s : State) :=
  (runDecoded (code b) s).status = .Running

theorem setupReplay {c : Context} (b : Site) (s : State)
    (pc : s.pc = c.base + BitVec.ofNat 64 b.start)
    (image : Installed c s) (grants : SetupGrants c b s) :
    Path c s (decodedEvents (code b) s) (runDecoded (code b) s) := by
  exact Placed.sequence (instructions := code b) (start := b.start)
    (setupLinked b) pc image grants

#print axioms setupLinked
#print axioms setupReplay
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Clear
