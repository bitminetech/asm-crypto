import Proofs.BlsPairingCheck.ARMWalk
import Proofs.BlsPairingCheck.Unit

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.BlsMillerLoop (Stack Dispatch Within Unchanged)
open Crypto.BlsMillerLoop.ARM64 (Carried Returned entered entered_saved call_sp)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)

variable {start s t u : Arm64.State} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
variable {other : Arm64.State}
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Arm64 (Instr)
open Crypto.ARM64.Imported (instructionObservation dataAccesses addWithCarry64_sub)
open Arm64

variable {q : Probe} {j : Nat} {a : Word}
open Crypto.ARM64.Imported (caller_region_read)
open Crypto.BlsMiller (Allows)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsMillerLoop (OneAccess)

structure OneData (start : Arm64.State) (l : Layout) : Prop where
  pool : UnitPool l (stack start).full (memory start) (oneBase start.pc)
  reads : Allows (fun p => start.mem.canRead p 1 = true) (copiedRegion (oneBase start.pc) 6)

theorem Cursor.one_access {off : Nat} (h : Cursor start l off i n k s) (d : OneData start l) :
    UnitPool l (stack start).full (memory s) (oneBase start.pc) ∧
    OneAccess (fun p => s.mem.canRead p 1 = true) (fun p => s.mem.canWrite p 1 = true) l.work (oneBase start.pc) 66 := by
  have p := d.pool.keep h.travel.kept
  exact ⟨p,p.access h.active.access (fun a hit => h.travel.reads a (d.reads a hit))⟩

def checkStart := compareOne.take 5
def checkEnd : List Arm64.Instr := [.addSubImm .W64 .SUBS .xzr .x15 0 false,.bCond .NE 412]

def checks (n : Nat) := (List.replicate n comparePair).flatten

theorem checks_next (j : Nat) : checks (j+1) = checks j ++ comparePair := by
  simp only [checks,List.replicate_succ',List.flatten_append,List.flatten_cons,List.flatten_nil,
    List.append_nil]

set_option maxHeartbeats 18000000 in
theorem comparison_checked :
    checkStraightLine program 540 checkStart = true ∧ checkStraightLine program 560 (checks 3) = true ∧
    checkStraightLine program 632 checkEnd = true := by
  decide +kernel

structure Comparing (l : Layout) (src : Word) (j : Nat) (s : Arm64.State) : Prop where
  left : s.readReg64 .x13 = word l.temp j
  right : s.readReg64 .x14 = word src j
  value : s.readReg64 .x15 = differences (memory s) l.temp src j

#print axioms Cursor.one_access
#print axioms checks_next
#print axioms comparison_checked

end Crypto.BlsPairingCheck.ARM64
