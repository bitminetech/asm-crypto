import Proofs.BlsG1Mul.ARMStandardBoundaryTrace
import Proofs.BlsG1Mul.ARMStandardFunctional

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
namespace Crypto.BlsG1Mul.ARM64.Standard
open Arm64
open Crypto.Poly1305 (Word)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsG1Double (pointValue coordinates readPoint)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

structure EntryPairResources (base : Word) (s : State) : Prop where
  aligned : (s.sp-96#64) &&& 15#64 = 0#64
  writable : ∀ i : Fin 12, s.mem.canWrite (s.sp-96#64+BitVec.ofNat 64 (8 * (i.val : Nat))) 8 = true
  cap : Capture s (captured s)
  path : LinkedExecution base s (decodedEvents capture s) (captured s)
  work : Workspace (captured s)
  doubleCode : DoubleCode base (captured s)
  addCode : AddCode base (captured s)
  resources : SelectionResources (captured s)
  output : OutputResources base (captured s)
  original : pointValue (captured s).mem ((captured s).readReg64 .x20) = coordinates (inputPoint s)
  scalar : (readLimbs (captured s).mem ((captured s).readReg64 .x22)).value = scalarValue s

theorem entry_pair_resources {base : Word} {s : State} (pc : s.pc = base)
    (loaded : (program base).CodeLoaded s.mem) (live : s.status = .Running)
    (aligned : s.spAligned = true) (mem : EntryMemory base s) (code : EntryCode base s)
    (canonical : BlsG1Neg.Valid (readPoint s.mem (s.readReg64 .x0))) : EntryPairResources base s := by
  have savedValid := saved_valid s mem.stackValid
  have writable (i : Fin 12) : s.mem.canWrite (s.sp-96#64+BitVec.ofNat 64 (8 * (i.val : Nat))) 8 = true := by
    apply caller_region_write _ (callerSaved s) savedValid
    · intro a hit; exact mem.stackWrite a (saved_inside s mem.stackValid a hit)
    · change 8 * (i.val : Nat)+8 ≤ 96; have := i.isLt; omega
  have frameAligned : (s.sp-96#64) &&& 15#64 = 0#64 :=
    BlsG1Double.ARM64.aligned_sub _ _ (beq_iff_eq.mp aligned) (by decide)
  have cap := capture_effect s aligned frameAligned writable
  have path := capture_replay pc loaded live aligned frameAligned writable
  obtain ⟨work,res,output⟩ := entry_workspace mem aligned cap path
  obtain ⟨doubleCode,addCode⟩ := entry_code mem code cap path
  have original : pointValue s.mem (s.readReg64 .x0) = coordinates (inputPoint s) :=
    (BlsG1Double.point_value s.mem (s.readReg64 .x0)).trans
      (BlsG1Double.decode_coordinates _ canonical).symm
  have capturedPoint := capture_input mem cap original
  have capturedScalar : (readLimbs (captured s).mem ((captured s).readReg64 .x22)).value = scalarValue s := by
    rw [capture_scalar mem cap]; rfl
  exact ⟨frameAligned,writable,cap,path,work,doubleCode,addCode,res,output,capturedPoint,capturedScalar⟩

#print axioms entry_pair_resources
end Crypto.BlsG1Mul.ARM64.Standard
