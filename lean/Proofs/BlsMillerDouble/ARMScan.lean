import Proofs.BlsMillerDouble.ARMFrameTrace
import Proofs.BlsMillerDouble.ARMGrants

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000
namespace Crypto.BlsMillerDouble.ARM64

open Crypto.BlsMiller (Layout)
open Crypto.BlsMiller.ARM64 (Path Trace replay_main)
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted checkStraightLine run_append)
open Crypto.ARM64.Imported (runDecoded instructionObservation InstructionObservation)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.BlsG2Double.ARM64 (zeroTest zero_trace zero_effect observed)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.BlsFp6Mul.ARM64 (keepPlatform)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame)
open Arm64 (State)

def scan := zeroTest ++ [skip]
def routed (s : State) := runDecoded scan s
def scanEvents (s : State) := decodedEvents scan s

variable {base : Word} {l : Layout} {own : Nat} {s t : State}

theorem routed_eq (s : State) : routed s = execute skip (tested s) := by
  rw [routed,scan,run_append]
  rfl

theorem scan_frame (s : State) : RegisterFrame keepPlatform s (routed s) :=
  decoded_register_frame _ _ _ (by decide +kernel)

theorem scan_sp (a : Ready base l own s 272) :
    (routed s).sp = s.sp ∧ (routed s).status = .Running := by
  have z := zero_effect s (zero_reads a.ctx.memory a.pointers)
  rw [routed_eq]
  exact ⟨(skip_effect _).2.2.2.1.trans z.stack,(skip_effect _).2.2.2.2.trans (z.status.trans a.live)⟩

theorem scan_pointers (a : Ready base l own s 272) : Pointers l (routed s) := by
  have f := scan_frame s
  exact ⟨(f.regs 20#5 (by decide)).trans a.pointers.point,
    (f.regs 21#5 (by decide)).trans a.pointers.affine,
    (f.regs 21#5 (by decide)).trans a.pointers.scalar,
    (f.regs 19#5 (by decide)).trans a.pointers.line,
    (f.regs 22#5 (by decide)).trans a.pointers.work,(scan_sp a).1.trans a.pointers.sp⟩

theorem scan_path (a : Ready base l own s 272) :
    Path false base s (scanEvents s) (routed s) := by
  have check : checkStraightLine program 272 scan = true := by decide +kernel
  obtain ⟨es,r⟩ := fragment_replay (bytes := Image.arm64Instructions) check a.pc
    (a.ctx.code .main) (scan_sp a).2
  have path := replay_main (k := false) (base := base) r (checkStraightLine_permitted check)
  rw [observed r] at path
  exact path

private theorem events (a : Ready base l own s 272) :
    scanEvents s = BlsG2Double.ARM64.scanEvents (base + 272#64) l.work (l.t + 192#64) ++
      [⟨base + 356#64,(routed s).pc,l.work,l.work,[]⟩] := by
  have rights := zero_reads a.ctx.memory a.pointers
  have z := zero_effect s rights
  rw [scanEvents,scan,decodedEvents_append,zero_trace _ rights,a.pc,a.pointers.sp,a.pointers.point]
  change _ ++ [InstructionObservation.mk (tested s).pc (execute skip (tested s)).pc
    (tested s).sp (execute skip (tested s)).sp []] = _
  rw [← routed_eq,(scan_sp a).1,show (tested s).pc = _ from z.pc,
    show (tested s).sp = _ from z.stack,a.pc,a.pointers.sp,BitVec.add_assoc]
  rfl

theorem scan_events_public (a : Ready base l own s 272) (b : Ready base l own t 272)
    (same : (routed s).pc = (routed t).pc) : scanEvents s = scanEvents t := by
  rw [events a,events b,same]

#print axioms routed_eq
#print axioms scan_frame
#print axioms scan_sp
#print axioms scan_pointers
#print axioms scan_path
#print axioms scan_events_public

end Crypto.BlsMillerDouble.ARM64
