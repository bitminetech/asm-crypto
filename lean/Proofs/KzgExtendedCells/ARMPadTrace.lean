import Proofs.KzgExtendedCells.ARMAdvance
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.ExtendedCells.ARM64
open Arm64 (State)
open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint stackRegion stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.Fft (Request Layout)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.Keccak256 (byteLength)
open Arm64 (State Reg)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_outside writeWords_canWrite)
open Crypto.ARM64.Imported (CPUProjection)
open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_outside_delta canRead_cells_eq canWrite_cells_eq
  canWrite_write64)
open Crypto.HMACSHA256 (regionSlice_valid)

open Arm64
open Crypto.ARM64.Imported (InstructionObservation instructionObservation dataAccesses runDecoded observedAccessEvent)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Baseline (CallAccess)

def padTrace (base sp : Word) (src dst : Region) (i : Nat) : List InstructionObservation :=
  [⟨base + 48,base + 52,sp,sp,[⟨false,limb src i,8⟩]⟩,
   ⟨base + 52,base + 56,sp,sp,[⟨true,limb dst i,8⟩]⟩,
   ⟨base + 56,base + 60,sp,sp,[⟨true,limb dst (16384 + i),8⟩]⟩,
   straightObs (base+60) sp,straightObs (base+64) sp,straightObs (base+68) sp,straightObs (base+72) sp,
   ⟨base+76,base + (if i+1 < 16384 then 48 else 80),sp,sp,[]⟩]

private theorem body (s : State) (r : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (w : s.mem.canWrite (s.readReg64 .x1) 8 = true) (z : s.mem.canWrite (s.readReg64 .x9) 8 = true) :
    decodedEvents padCode s =
      [⟨s.pc,s.pc + 4,s.sp,s.sp,[⟨false,s.readReg64 .x0,8⟩]⟩,
       ⟨s.pc + 4,s.pc + 8,s.sp,s.sp,[⟨true,s.readReg64 .x1,8⟩]⟩,
       ⟨s.pc + 8,s.pc + 12,s.sp,s.sp,[⟨true,s.readReg64 .x9,8⟩]⟩,
       straightObs (s.pc+12) s.sp,straightObs (s.pc+16) s.sp,
       straightObs (s.pc+20) s.sp,straightObs (s.pc+24) s.sp] := by
  simp (config := {decide := true}) [State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x9] at r w z
  simp (config := {decide := true}) [padCode,decodedEvents,instructionObservation,dataAccesses,straightObs,execInstWithSvc,execLdr,execStr,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,State.writeReg,State.readReg,
    Memory.readSized,Memory.writeSized,execAddSubImm,evalAddSub,
    State.setMem,State.readReg64,State.writeReg64,RegFile.read,RegFile.write,State.advancePC,State.setPC,
    Reg.x0,Reg.x1,Reg.x9,Reg.x10,Reg.x11,Reg.xzr,r,w,z,canWrite_write64,BitVec.add_assoc]
  all_goals rfl

variable {base : Word} {s u : State} {i : Nat} (c : Invocation base s) (p : Pad base s u i)

include c p in
theorem Pad.path (hi : i < 16384) :
    LinkedExecution (imageAt base) u (padTrace base (localStack s) (coeff s) (poly s) i) (padOut u) := by
  have r := p.readable c hi
  have w := p.write i (by omega)
  have z := p.write (16384 + i) (by omega)
  rw [←p.src] at r
  rw [←p.low] at w
  rw [←p.high] at z
  have eff := pad_effect u r w z
  have loaded : (imageAt base .wrapper).CodeLoaded u.mem := by
    apply Crypto.ARM64.Imported.codeLoaded_of_cells (c.code .wrapper)
    intro k hk
    have listed : codeRegion base ∈ fixedRegions base s := List.mem_cons_self
    exact p.fixed _ listed _ (caller_region_contains_offset _ (c.fixedValid _ listed) k hk)
  have head := straight pad_checked (p.position hi) loaded (by rw [eff];exact p.live)
  rw [eff,body u r w z,p.src,p.low,p.high,p.stack,p.position hi] at head
  have pos : (paddedStep u).pc = base + BitVec.ofNat 64 76 := by
    change u.pc + 28#64 = _
    rw [p.position hi,BitVec.add_assoc];rfl
  have tail := jump pad_decoded (.localStep (by decide)) pos (by decide) (head.keeps_code loaded) p.live
    (by rw [padAfter];exact p.live)
  have event : instructionObservation padBranch (paddedStep u) =
      ⟨base+76,base + (if i+1 < 16384 then 48 else 80),localStack s,localStack s,[]⟩ := by
    unfold instructionObservation
    change InstructionObservation.mk (paddedStep u).pc (Crypto.ChaCha20.ARM64.execute padBranch (paddedStep u)).pc
      u.sp (Crypto.ChaCha20.ARM64.execute padBranch (paddedStep u)).sp [] = _
    rw [padAfter,p.next_pc hi,pos]
    change InstructionObservation.mk _ _ u.sp u.sp _ = _
    rw [p.stack]
    rfl
  rw [event,padAfter] at tail
  have path := head.append tail
  simp only [BitVec.add_assoc] at path
  exact path

end Crypto.Kzg.ExtendedCells.ARM64
